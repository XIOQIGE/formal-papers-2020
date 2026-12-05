module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard 't Hooft, "Fast Vacuum Fluctuations
   and the Emergence of Quantum Mechanics", arXiv:2010.02019 (v2),
   https://arxiv.org/abs/2010.02019, DOI: https://doi.org/10.1007/s10701-021-00464-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases

/-!
# Qubits, c-bits, Involution Switches, and Two-State Pauli Embeddings

This module formalizes the mathematical constructions and identities from Section 3
("Qubits, c-bits, and the sign of the wave function") and the two-state embedded Pauli
operators from Section 4 ("The slowly evolving states") of Gerard 't Hooft's paper
"Fast Vacuum Fluctuations and the Emergence of Quantum Mechanics" (arXiv:2010.02019v2).

## Main contents

1. **c-bit identification and time reversal**: the real $2 \times 2$ matrix `cbitI` representing
   multiplication by $i$ on $(\mathrm{Re}\,\psi, \mathrm{Im}\,\psi)$, Born probability,
   conservation of the c-bit exclusively at zero energy, and time reversal under complex
   conjugation for real Hamiltonians.
2. **Involution exponentials and the c-bit switch**: closed-form exponential
   `exp_smul_of_sq_eq_one` ($\exp(z \sigma) = \cosh(z) I + \sinh(z) \sigma$) for any involutory
   matrix $\sigma^2 = I$, eigenvalue characterization of Hermitian involutions, and the c-bit
   switch generator.
3. **Real $4 \times 4$ qubit switches and Section 3 sign discrepancies**: canonical Pauli matrices
   via `TauCeti.pauli`, realification `realifyMat` on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$,
   corrected Kronecker-product identities for $i \sigma_a$, formal disproofs of the sign errors
   in the compiled equations for $i \sigma_1$ and $i \sigma_3$, antisymmetry, orthogonality,
   distinctness, and quaternion product relations.
4. **Two-state embedded Pauli operators**: the projector `twoStateProj` and embedding
   `pauliEmbed` into $N$-state space, closed-form exponential, $\pm \pi/2$ unitary switch
   operators, and commutativity on disjoint pairs.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_02019

open Matrix Complex
open scoped Kronecker Matrix

/-! ### Section 1: c-bit Identification and Time Reversal -/

/-- The real $2 \times 2$ matrix representing multiplication by $i$ on the c-bit basis
$(|\mathrm{Re}\rangle, |\mathrm{Im}\rangle)$. -/
def cbitI : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- Definitional expansion of `cbitI`. -/
theorem cbitI_def : cbitI = !![0, -1; 1, 0] := by rfl

@[simp] theorem cbitI_apply_zero_zero : cbitI 0 0 = 0 := by rfl
@[simp] theorem cbitI_apply_zero_one : cbitI 0 1 = -1 := by rfl
@[simp] theorem cbitI_apply_one_zero : cbitI 1 0 = 1 := by rfl
@[simp] theorem cbitI_apply_one_one : cbitI 1 1 = 0 := by rfl

/-- Action of `cbitI` on a real 2-vector. -/
@[simp] theorem cbitI_mulVec (a b : ℝ) : cbitI *ᵥ ![a, b] = ![-b, a] := by
  ext i
  fin_cases i <;> simp [cbitI_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Multiplication by `cbitI` on `(z.re, z.im)` agrees with multiplication by `Complex.I`. -/
theorem cbitI_mulVec_complex (z : ℂ) :
    cbitI *ᵥ ![z.re, z.im] = ![(Complex.I * z).re, (Complex.I * z).im] := by
  simp [Complex.mul_re, Complex.mul_im]

/-- Relation between `cbitI` and `Complex.equivRealProdCLM`. -/
theorem cbitI_equivRealProdCLM (z : ℂ) :
    ((cbitI *ᵥ ![(Complex.equivRealProdCLM z).1, (Complex.equivRealProdCLM z).2]) 0,
     (cbitI *ᵥ ![(Complex.equivRealProdCLM z).1, (Complex.equivRealProdCLM z).2]) 1) =
      Complex.equivRealProdCLM (Complex.I * z) := by
  simp [Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im]

/-- `cbitI` squares to `-1`. -/
@[simp] theorem cbitI_sq : cbitI * cbitI = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cbitI_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `cbitI` is skew-symmetric. -/
@[simp] theorem cbitI_transpose : cbitIᵀ = -cbitI := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cbitI_def]

/-- `cbitI` belongs to the real orthogonal group $O(2)$. -/
theorem cbitI_mem_orthogonalGroup : cbitI ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simp [cbitI_transpose, cbitI_sq]

/-- Born probability $|\psi|^2 = (\mathrm{Re}\,\psi)^2 + (\mathrm{Im}\,\psi)^2$ in terms of the
c-bit components. -/
theorem cbit_born_prob (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A nonzero stationary state preserves its c-bit phase for all real times if and only if its
energy vanishes. -/
theorem cbit_conserved_iff_zero_energy {z : ℂ} (hz : z ≠ 0) (E : ℝ) :
    (∀ t : ℝ, Complex.exp (-(Complex.I * (E : ℂ) * (t : ℂ))) * z = z) ↔ E = 0 := by
  constructor
  · intro h
    by_contra hE
    have h1 := h (Real.pi / E)
    have hEq : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE
    have harg : -(Complex.I * (E : ℂ) * ((Real.pi / E : ℝ) : ℂ)) = -(Complex.I * Real.pi) := by
      push_cast
      field_simp [hEq]
    rw [harg, Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at h1
    have hneg : (-1 : ℂ) * z = z := by simpa using h1
    have h2 : (2 : ℂ) * z = 0 := by linear_combination -hneg
    have h20 : (2 : ℂ) ≠ 0 := by norm_num
    exact hz ((mul_eq_zero.mp h2).resolve_left h20)
  · rintro rfl t
    simp

private theorem matrix_map_starRingEnd_exp {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) := by
  let f : Matrix α α ℂ →+* Matrix α α ℂ := (starRingEnd ℂ).mapMatrix
  have hf_cont : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))
  change f (NormedSpace.exp A) = NormedSpace.exp (f A)
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.map_exp f hf_cont A

private theorem star_mulVec_eq_map_conj {α : Type*} [Fintype α]
    (A : Matrix α α ℂ) (ψ : α → ℂ) :
    star (A *ᵥ ψ) = A.map (starRingEnd ℂ) *ᵥ star ψ := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Complex conjugation reverses unitary time evolution generated by any real Hamiltonian
matrix. -/
theorem complex_conj_reverses_evolution {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℝ) (t : ℝ) (ψ : α → ℂ) :
    star (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H.map Complex.ofReal) *ᵥ ψ) =
      NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • H.map Complex.ofReal) *ᵥ star ψ := by
  rw [star_mulVec_eq_map_conj, matrix_map_starRingEnd_exp]
  congr 2
  ext i j
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### Section 2: Involution Exponential and the c-bit Switch -/

private theorem idempotent_pow_succ {α : Type*} [Fintype α] [DecidableEq α]
    {E : Matrix α α ℂ} (hE : E * E = E) : ∀ n : ℕ, E ^ (n + 1) = E
  | 0 => pow_one E
  | n + 1 => by rw [pow_succ, idempotent_pow_succ hE n, hE]

private theorem exp_smul_idempotent {α : Type*} [Fintype α] [DecidableEq α]
    {E : Matrix α α ℂ} (hE : E * E = E) (w : ℂ) :
    NormedSpace.exp (w • E) = (1 - E) + Complex.exp w • E := by
  have hscalar : HasSum (fun n : ℕ => (n.factorial⁻¹ : ℂ) * w ^ n) (Complex.exp w) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [smul_eq_mul] using h
  have hE_sum : HasSum (fun n : ℕ => ((n.factorial⁻¹ : ℂ) * w ^ n) • E) (Complex.exp w • E) :=
    hscalar.smul_const E
  have h0_sum : HasSum (fun n : ℕ => if n = 0 then (1 - E) else 0) (1 - E) :=
    hasSum_ite_eq 0 (1 - E)
  have htot : HasSum
      (fun n : ℕ => (if n = 0 then (1 - E) else 0) + ((n.factorial⁻¹ : ℂ) * w ^ n) • E)
      ((1 - E) + Complex.exp w • E) :=
    h0_sum.add hE_sum
  have hterm :
      (fun n : ℕ => (if n = 0 then (1 - E) else 0) + ((n.factorial⁻¹ : ℂ) * w ^ n) • E) =
        fun n : ℕ => (n.factorial⁻¹ : ℂ) • (w • E) ^ n := by
    funext n
    cases n with
    | zero =>
      simp [sub_add_cancel]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, smul_pow, idempotent_pow_succ hE k,
        smul_smul]
  rw [hterm] at htot
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  exact htot.tsum_eq

private theorem exp_smul_of_sq_eq_proj {α : Type*} [Fintype α] [DecidableEq α]
    {σ P : Matrix α α ℂ} (hσ2 : σ * σ = P) (hP2 : P * P = P)
    (hσP : σ * P = σ) (hPσ : P * σ = σ) (z : ℂ) :
    NormedSpace.exp (z • σ) =
      (1 - P) + Complex.cosh z • P + Complex.sinh z • σ := by
  let Ep : Matrix α α ℂ := (2⁻¹ : ℂ) • (P + σ)
  let Em : Matrix α α ℂ := (2⁻¹ : ℂ) • (P - σ)
  have hEp2 : Ep * Ep = Ep := by
    simp only [Ep, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      hP2, hσ2, hσP, hPσ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hEm2 : Em * Em = Em := by
    simp only [Em, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
      hP2, hσ2, hσP, hPσ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hEpEm : Ep * Em = 0 := by
    simp only [Ep, Em, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
      hP2, hσ2, hσP, hPσ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hEmEp : Em * Ep = 0 := by
    simp only [Ep, Em, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add,
      hP2, hσ2, hσP, hPσ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hdecomp : z • σ = z • Ep + (-z) • Em := by
    ext i j
    simp only [Ep, Em, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hcomm : Commute (z • Ep) ((-z) • Em) := by
    rw [Commute, SemiconjBy]
    simp [hEpEm, hEmEp]
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm,
    exp_smul_idempotent hEp2 z, exp_smul_idempotent hEm2 (-z)]
  have hmul :
      ((1 - Ep) + Complex.exp z • Ep) * ((1 - Em) + Complex.exp (-z) • Em) =
        (1 - (Ep + Em)) + Complex.exp z • Ep + Complex.exp (-z) • Em := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hEpEm, smul_zero, sub_zero, add_zero]
    abel
  rw [hmul]
  ext i j
  simp only [Ep, Em, Complex.cosh, Complex.sinh, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- Exponential of a scalar multiple of an involutory matrix ($\sigma^2 = 1$). -/
theorem exp_smul_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ * σ = 1) (z : ℂ) :
    NormedSpace.exp (z • σ) = Complex.cosh z • (1 : Matrix α α ℂ) + Complex.sinh z • σ := by
  simpa using exp_smul_of_sq_eq_proj hσ (one_mul 1) (mul_one σ) (one_mul σ) z

/-- Quarter-turn involution exponential $\exp((i \pi / 2) \sigma) = i \sigma$. -/
theorem exp_I_pi_div_two_mul_involution {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ * σ = 1) :
    NormedSpace.exp ((Complex.I * (Real.pi / 2)) • σ) = Complex.I • σ := by
  rw [exp_smul_of_sq_eq_one hσ]
  have hc : Complex.cosh (Complex.I * (Real.pi / 2)) = 0 := by
    rw [mul_comm, Complex.cosh_mul_I]
    exact_mod_cast Real.cos_pi_div_two
  have hs : Complex.sinh (Complex.I * (Real.pi / 2)) = Complex.I := by
    rw [mul_comm, Complex.sinh_mul_I]
    have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast Real.sin_pi_div_two
    push_cast at hsin
    rw [hsin, one_mul]
  rw [hc, hs, zero_smul, zero_add]

/-- Inverse quarter-turn involution exponential $\exp(-(i \pi / 2) \sigma) = -i \sigma$. -/
theorem exp_neg_I_pi_div_two_mul_involution {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ * σ = 1) :
    NormedSpace.exp (-(Complex.I * (Real.pi / 2)) • σ) = -(Complex.I • σ) := by
  rw [show -(Complex.I * (Real.pi / 2)) • σ = (-(Complex.I * (Real.pi / 2))) • σ by
    simp [neg_smul]]
  rw [exp_smul_of_sq_eq_one hσ, Complex.cosh_neg, Complex.sinh_neg]
  have hc : Complex.cosh (Complex.I * (Real.pi / 2)) = 0 := by
    rw [mul_comm, Complex.cosh_mul_I]
    exact_mod_cast Real.cos_pi_div_two
  have hs : Complex.sinh (Complex.I * (Real.pi / 2)) = Complex.I := by
    rw [mul_comm, Complex.sinh_mul_I]
    have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast Real.sin_pi_div_two
    push_cast at hsin
    rw [hsin, one_mul]
  rw [hc, hs, zero_smul, zero_add, neg_smul]

/-- Half-turn involution exponential $\exp(i \pi \sigma) = -1$. -/
theorem exp_I_pi_mul_involution {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ * σ = 1) :
    NormedSpace.exp ((Complex.I * Real.pi) • σ) = -1 := by
  rw [exp_smul_of_sq_eq_one hσ]
  have hc : Complex.cosh (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.cosh_mul_I]
    exact_mod_cast Real.cos_pi
  have hs : Complex.sinh (Complex.I * Real.pi) = 0 := by
    rw [mul_comm, Complex.sinh_mul_I]
    have hsin : Complex.sin (Real.pi : ℂ) = 0 := by
      exact_mod_cast Real.sin_pi
    rw [hsin, zero_mul]
  rw [hc, hs, zero_smul, add_zero, neg_one_smul]

/-- A Hermitian matrix is an involution ($\sigma^2 = 1$) if and only if all of its eigenvalues are
$\pm 1$. -/
theorem isHermitian_sq_eq_one_iff_eigenvalues_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.IsHermitian) :
    σ * σ = 1 ↔ ∀ i, hσ.eigenvalues i = 1 ∨ hσ.eigenvalues i = -1 := by
  let U := hσ.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) U
  have hspec : σ = e (Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues)) := hσ.spectral_theorem
  calc
    σ * σ = 1 ↔ e (Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues)) = e 1 := by
      rw [map_mul, map_one, ← hspec]
    _ ↔ Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ hσ.eigenvalues) = 1 :=
      e.injective.eq_iff
    _ ↔ ∀ i, hσ.eigenvalues i * hσ.eigenvalues i = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      constructor
      · intro h i
        have hi := congr_arg (fun M : Matrix α α ℂ => M i i) h
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal] at hi
        exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hi)
      · intro h
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, h i]
        · simp [Matrix.diagonal_apply_ne _ hij]
    _ ↔ ∀ i, hσ.eigenvalues i = 1 ∨ hσ.eigenvalues i = -1 := by
      simp [mul_self_eq_one_iff]

/-- The Hermitian generator $\begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$ of the c-bit switch
Hamiltonian. -/
def cbitSwitchGen : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; -Complex.I, 0]

/-- Definitional expansion of `cbitSwitchGen`. -/
theorem cbitSwitchGen_def : cbitSwitchGen = !![0, Complex.I; -Complex.I, 0] := by rfl

@[simp] theorem cbitSwitchGen_apply_zero_zero : cbitSwitchGen 0 0 = 0 := by rfl
@[simp] theorem cbitSwitchGen_apply_zero_one : cbitSwitchGen 0 1 = Complex.I := by rfl
@[simp] theorem cbitSwitchGen_apply_one_zero : cbitSwitchGen 1 0 = -Complex.I := by rfl
@[simp] theorem cbitSwitchGen_apply_one_one : cbitSwitchGen 1 1 = 0 := by rfl

/-- `cbitSwitchGen` is Hermitian. -/
theorem cbitSwitchGen_isHermitian : cbitSwitchGen.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cbitSwitchGen_def]

/-- `cbitSwitchGen` is an involution. -/
@[simp] theorem cbitSwitchGen_sq : cbitSwitchGen * cbitSwitchGen = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cbitSwitchGen_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The c-bit switch Hamiltonian generates the real flip-flop matrix
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
theorem exp_cbitHam :
    NormedSpace.exp (-(Complex.I * (Real.pi / 2)) • cbitSwitchGen) = !![0, 1; -1, 0] := by
  rw [exp_neg_I_pi_div_two_mul_involution cbitSwitchGen_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cbitSwitchGen_def]

/-! ### Section 3: Qubit Real 4×4 Switches and Section 3 Errata Disproofs -/

/-- Canonical Pauli matrix $\sigma_{a+1}$ for $a \in \{0, 1, 2\}$, built on `TauCeti.pauli`. -/
def pauliMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

/-- Definitional expansion of `pauliMat`. -/
theorem pauliMat_def (a : Fin 3) : pauliMat a = TauCeti.pauli (Pi.single a 1) := by rfl

@[simp] theorem pauliMat_zero : pauliMat 0 = !![0, 1; 1, 0] := by
  rw [pauliMat_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem pauliMat_one : pauliMat 1 = !![0, -Complex.I; Complex.I, 0] := by
  rw [pauliMat_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem pauliMat_two : pauliMat 2 = !![1, 0; 0, -1] := by
  rw [pauliMat_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every canonical Pauli matrix is Hermitian. -/
theorem pauliMat_isHermitian (a : Fin 3) : (pauliMat a).IsHermitian :=
  TauCeti.isHermitian_pauli _

/-- Every canonical Pauli matrix squares to the identity. -/
@[simp] theorem pauliMat_sq (a : Fin 3) : pauliMat a * pauliMat a = 1 := by
  rw [pauliMat_def, TauCeti.pauli_mul_self]
  have h : (Pi.single a (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single a (1 : ℝ) = 1 := by
    fin_cases a <;> simp [dotProduct, Fin.sum_univ_three]
  simp [h]

/-- Extended Pauli basis $(I, \sigma_1, \sigma_2, \sigma_3)$ indexed by `Fin 4`. -/
def pauli4 (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => pauliMat 0
  | ⟨2, _⟩ => pauliMat 1
  | ⟨3, _⟩ => pauliMat 2

@[simp] theorem pauli4_zero : pauli4 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl
@[simp] theorem pauli4_one : pauli4 1 = pauliMat 0 := by rfl
@[simp] theorem pauli4_two : pauli4 2 = pauliMat 1 := by rfl
@[simp] theorem pauli4_three : pauli4 3 = pauliMat 2 := by rfl

/-- Every matrix in the extended Pauli basis is Hermitian. -/
theorem pauli4_isHermitian (a : Fin 4) : (pauli4 a).IsHermitian := by
  fin_cases a
  · exact Matrix.isHermitian_one
  · exact pauliMat_isHermitian 0
  · exact pauliMat_isHermitian 1
  · exact pauliMat_isHermitian 2

/-- Every matrix in the extended Pauli basis squares to the identity. -/
@[simp] theorem pauli4_sq (a : Fin 4) : pauli4 a * pauli4 a = 1 := by
  fin_cases a
  · exact one_mul 1
  · exact pauliMat_sq 0
  · exact pauliMat_sq 1
  · exact pauliMat_sq 2

/-- Realification of a $2 \times 2$ complex matrix into a $4 \times 4$ real matrix on the basis
order `(spin, cbit)`, i.e. $(|\mathrm{Re},+\tfrac12\rangle, |\mathrm{Im},+\tfrac12\rangle,
|\mathrm{Re},-\tfrac12\rangle, |\mathrm{Im},-\tfrac12\rangle)$. -/
def realifyMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (M.map Complex.re) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M.map Complex.im) ⊗ₖ cbitI

/-- Definitional expansion of `realifyMat`. -/
theorem realifyMat_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    realifyMat M =
      (M.map Complex.re) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M.map Complex.im) ⊗ₖ cbitI := by
  rfl

/-- Realification of a 2-component complex spinor into a 4-component real vector indexed by
`(spin, cbit)`. -/
def realifyVec (v : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℝ :=
  fun p => if p.2 = 0 then (v p.1).re else (v p.1).im

/-- Definitional expansion of `realifyVec`. -/
theorem realifyVec_def (v : Fin 2 → ℂ) :
    realifyVec v = fun p => if p.2 = 0 then (v p.1).re else (v p.1).im := by
  rfl

@[simp] theorem realifyVec_apply_zero (v : Fin 2 → ℂ) (s : Fin 2) :
    realifyVec v (s, 0) = (v s).re := by rfl

@[simp] theorem realifyVec_apply_one (v : Fin 2 → ℂ) (s : Fin 2) :
    realifyVec v (s, 1) = (v s).im := by rfl

/-- `realifyMat` intertwines complex matrix-vector multiplication with `realifyVec`. -/
theorem realifyMat_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    realifyMat M *ᵥ realifyVec v = realifyVec (M *ᵥ v) := by
  ext ⟨s, c⟩
  fin_cases c
  · simp [realifyMat_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_re]
    ring
  · simp [realifyMat_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_im]
    ring

/-- `realifyMat` is multiplicative. -/
theorem realifyMat_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    realifyMat (M * N) = realifyMat M * realifyMat N := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp [realifyMat_def, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;>
    ring

/-- `realifyMat` sends the complex identity to the real identity. -/
@[simp] theorem realifyMat_one :
    realifyMat (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [realifyMat_def]

/-- `realifyMat` preserves negation. -/
@[simp] theorem realifyMat_neg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    realifyMat (-M) = -realifyMat M := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases c₁ <;> fin_cases c₂ <;> simp [realifyMat_def]

/-- Transposition after realification equals realification of the conjugate transpose. -/
theorem realifyMat_transpose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (realifyMat M)ᵀ = realifyMat Mᴴ := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases c₁ <;> fin_cases c₂ <;> simp [realifyMat_def]

/-- `realifyMat` is injective. -/
theorem realifyMat_injective : Function.Injective realifyMat := by
  intro M N h
  ext s₁ s₂
  have hre := congr_arg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => A (s₁, 0) (s₂, 0)) h
  have him := congr_arg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => A (s₁, 1) (s₂, 0)) h
  simp only [realifyMat_def, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.one_apply_eq, cbitI_apply_zero_zero, mul_one, mul_zero,
    add_zero] at hre
  simp only [realifyMat_def, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), cbitI_apply_one_zero, mul_zero, mul_one,
    zero_add] at him
  exact Complex.ext hre him

/-- Corrected realification of $i \sigma_1$: Kronecker product of $\sigma_1$ with `cbitI`. -/
theorem realifyMat_I_pauli1 :
    realifyMat (Complex.I • pauliMat 0) = !![0, 1; 1, 0] ⊗ₖ cbitI := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [realifyMat_def]

/-- Realification of $i \sigma_2$: purely real spinor switch tensored with the c-bit identity. -/
theorem realifyMat_I_pauli2 :
    realifyMat (Complex.I • pauliMat 1) =
      !![0, 1; -1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [realifyMat_def]

/-- Corrected realification of $i \sigma_3$: Kronecker product of $\sigma_3$ with `cbitI`. -/
theorem realifyMat_I_pauli3 :
    realifyMat (Complex.I • pauliMat 2) = !![1, 0; 0, -1] ⊗ₖ cbitI := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [realifyMat_def]

/-- Realification of $i I$: spinor identity tensored with `cbitI`. -/
theorem realifyMat_I_one :
    realifyMat (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ cbitI := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [realifyMat_def]

/-- Sign discrepancy disproof for the compiled $i \sigma_1$ equation (Eq. (3.9)): using
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in the c-bit factor disagrees with
`realifyMat (I • pauliMat 0)`. -/
theorem erratum_sigma12i_sign :
    realifyMat (Complex.I • pauliMat 0) ≠ !![0, 1; 1, 0] ⊗ₖ !![0, 1; -1, 0] := by
  intro h
  have h01 := congr_arg
    (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => A (0, 0) (1, 1)) h
  rw [realifyMat_I_pauli1] at h01
  norm_num at h01

/-- The compiled right-hand side for $i \sigma_1$ equals `realifyMat (-(I • pauliMat 0))`. -/
theorem sigma12i_rhs_eq_neg_I_pauli1 :
    !![0, 1; 1, 0] ⊗ₖ !![0, 1; -1, 0] = realifyMat (-(Complex.I • pauliMat 0)) := by
  rw [realifyMat_neg, realifyMat_I_pauli1]
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp

/-- Sign discrepancy disproof for the compiled $i \sigma_3$ equation (Eq. (3.10)): using
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in the c-bit factor disagrees with
`realifyMat (I • pauliMat 2)`. -/
theorem erratum_sigma3i_sign :
    realifyMat (Complex.I • pauliMat 2) ≠ !![1, 0; 0, -1] ⊗ₖ !![0, 1; -1, 0] := by
  intro h
  have h01 := congr_arg
    (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => A (0, 0) (0, 1)) h
  rw [realifyMat_I_pauli3] at h01
  norm_num at h01

/-- The compiled right-hand side for $i \sigma_3$ equals `realifyMat (-(I • pauliMat 2))`. -/
theorem sigma3i_rhs_eq_neg_I_pauli3 :
    !![1, 0; 0, -1] ⊗ₖ !![0, 1; -1, 0] = realifyMat (-(Complex.I • pauliMat 2)) := by
  rw [realifyMat_neg, realifyMat_I_pauli3]
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp

/-- Every realified switch matrix `realifyMat (I • pauli4 a)` is antisymmetric. -/
theorem realifyMat_I_pauli4_antisymm (a : Fin 4) :
    (realifyMat (Complex.I • pauli4 a))ᵀ = -realifyMat (Complex.I • pauli4 a) := by
  rw [realifyMat_transpose, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    (pauli4_isHermitian a).eq, neg_smul, realifyMat_neg]

/-- Every realified switch matrix `realifyMat (I • pauli4 a)` is orthogonal. -/
theorem realifyMat_I_pauli4_mem_orthogonalGroup (a : Fin 4) :
    realifyMat (Complex.I • pauli4 a) ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, realifyMat_I_pauli4_antisymm, Matrix.mul_neg,
    ← realifyMat_mul]
  have hsq : (Complex.I • pauli4 a) * (Complex.I • pauli4 a) = -1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, pauli4_sq, neg_one_smul]
  rw [hsq, realifyMat_neg, realifyMat_one, neg_neg]

/-- The three Pauli switch matrices $i \sigma_1, i \sigma_2, i \sigma_3$ are pairwise distinct
real $4 \times 4$ operators. -/
theorem realifyMat_I_pauli_pairwise_ne :
    Pairwise (fun a b : Fin 3 =>
      realifyMat (Complex.I • pauliMat a) ≠ realifyMat (Complex.I • pauliMat b)) := by
  intro a b hab heq
  have h1 := realifyMat_injective heq
  have h2 : pauliMat a = pauliMat b := by
    have := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (-Complex.I) • M) h1
    simpa [smul_smul] using this
  have h3 : (Pi.single a (1 : ℝ) : Fin 3 → ℝ) = Pi.single b 1 :=
    TauCeti.pauli_injective h2
  have h4 := congr_fun h3 a
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hab] at h4

/-- Square of each imaginary Pauli switch matrix: $(i \sigma_a)^2 = -1$. -/
theorem I_pauliMat_sq (a : Fin 3) :
    (Complex.I • pauliMat a) * (Complex.I • pauliMat a) = -1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, pauliMat_sq, neg_one_smul]

/-- Cyclic quaternion product $(i \sigma_1)(i \sigma_2) = -i \sigma_3$. -/
theorem I_pauliMat_mul_01 :
    (Complex.I • pauliMat 0) * (Complex.I • pauliMat 1) = -(Complex.I • pauliMat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic quaternion product $(i \sigma_2)(i \sigma_3) = -i \sigma_1$. -/
theorem I_pauliMat_mul_12 :
    (Complex.I • pauliMat 1) * (Complex.I • pauliMat 2) = -(Complex.I • pauliMat 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic quaternion product $(i \sigma_3)(i \sigma_1) = -i \sigma_2$. -/
theorem I_pauliMat_mul_20 :
    (Complex.I • pauliMat 2) * (Complex.I • pauliMat 0) = -(Complex.I • pauliMat 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticyclic quaternion product $(i \sigma_2)(i \sigma_1) = i \sigma_3$. -/
theorem I_pauliMat_mul_10 :
    (Complex.I • pauliMat 1) * (Complex.I • pauliMat 0) = Complex.I • pauliMat 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticyclic quaternion product $(i \sigma_3)(i \sigma_2) = i \sigma_1$. -/
theorem I_pauliMat_mul_21 :
    (Complex.I • pauliMat 2) * (Complex.I • pauliMat 1) = Complex.I • pauliMat 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticyclic quaternion product $(i \sigma_1)(i \sigma_3) = i \sigma_2$. -/
theorem I_pauliMat_mul_02 :
    (Complex.I • pauliMat 0) * (Complex.I • pauliMat 2) = Complex.I • pauliMat 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Section 4: Two-State Embedded Pauli Matrices `pauliEmbed` -/

/-- Orthogonal projector onto the two-state subspace $\mathrm{span}\{|i\rangle, |j\rangle\}$
in $\mathbb{C}^N$. -/
def twoStateProj {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k => if k = i ∨ k = j then 1 else 0)

/-- Definitional expansion of `twoStateProj`. -/
theorem twoStateProj_def {N : ℕ} (i j : Fin N) :
    twoStateProj i j = Matrix.diagonal (fun k => if k = i ∨ k = j then 1 else 0) := by
  rfl

/-- Entry formula for `twoStateProj`. -/
@[simp] theorem twoStateProj_apply {N : ℕ} (i j r c : Fin N) :
    twoStateProj i j r c = if r = c then (if r = i ∨ r = j then 1 else 0) else 0 := by
  rw [twoStateProj_def, Matrix.diagonal_apply]

/-- `twoStateProj` is idempotent. -/
@[simp] theorem twoStateProj_sq {N : ℕ} (i j : Fin N) :
    twoStateProj i j * twoStateProj i j = twoStateProj i j := by
  rw [twoStateProj_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hk : k = i ∨ k = j <;> simp [hk]

/-- `twoStateProj` is Hermitian. -/
theorem twoStateProj_isHermitian {N : ℕ} (i j : Fin N) :
    (twoStateProj i j).IsHermitian := by
  ext r c
  by_cases hrc : r = c
  · subst hrc
    by_cases hr : r = i ∨ r = j <;> simp [hr]
  · simp [hrc, Ne.symm hrc]

/-- Two-state embedding of `pauli4 a` acting on the ordered basis $(|i\rangle, |j\rangle)$ of
$\mathbb{C}^N$ (with $i \neq j$), vanishing on the orthogonal complement. -/
def pauliEmbed {N : ℕ} (a : Fin 4) (i j : Fin N) (_hij : i ≠ j) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c =>
    if r = i ∧ c = i then pauli4 a 0 0
    else if r = i ∧ c = j then pauli4 a 0 1
    else if r = j ∧ c = i then pauli4 a 1 0
    else if r = j ∧ c = j then pauli4 a 1 1
    else 0

/-- Definitional expansion of `pauliEmbed`. -/
theorem pauliEmbed_def {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij = Matrix.of fun r c =>
      if r = i ∧ c = i then pauli4 a 0 0
      else if r = i ∧ c = j then pauli4 a 0 1
      else if r = j ∧ c = i then pauli4 a 1 0
      else if r = j ∧ c = j then pauli4 a 1 1
      else 0 := by
  rfl

@[simp] theorem pauliEmbed_apply_ii {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij i i = pauli4 a 0 0 := by
  simp [pauliEmbed_def]

@[simp] theorem pauliEmbed_apply_ij {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij i j = pauli4 a 0 1 := by
  simp [pauliEmbed_def, hij.symm]

@[simp] theorem pauliEmbed_apply_ji {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij j i = pauli4 a 1 0 := by
  simp [pauliEmbed_def, hij, hij.symm]

@[simp] theorem pauliEmbed_apply_jj {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij j j = pauli4 a 1 1 := by
  simp [pauliEmbed_def, hij.symm]

/-- Any entry of `pauliEmbed` outside $\{i, j\} \times \{i, j\}$ vanishes. -/
theorem pauliEmbed_apply_other {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j)
    {r c : Fin N} (h : (r ≠ i ∧ r ≠ j) ∨ (c ≠ i ∧ c ≠ j)) :
    pauliEmbed a i j hij r c = 0 := by
  rcases h with ⟨hri, hrj⟩ | ⟨hci, hcj⟩
  · simp [pauliEmbed_def, hri, hrj]
  · simp [pauliEmbed_def, hci, hcj]

/-- Every two-state embedded Pauli matrix is Hermitian. -/
theorem pauliEmbed_isHermitian {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    (pauliEmbed a i j hij).IsHermitian := by
  have hH := pauli4_isHermitian a
  ext r c
  simp only [Matrix.conjTranspose_apply]
  rcases eq_or_ne r i with rfl | hri
  · rcases eq_or_ne c r with rfl | hcr
    · simpa using congr_fun (congr_fun hH 0) 0
    · rcases eq_or_ne c j with rfl | hcj
      · simpa [hij] using congr_fun (congr_fun hH 0) 1
      · simp [pauliEmbed_apply_other a r j hij (Or.inr ⟨hcr, hcj⟩),
          pauliEmbed_apply_other a r j hij (Or.inl ⟨hcr, hcj⟩)]
  · rcases eq_or_ne r j with rfl | hrj
    · rcases eq_or_ne c i with rfl | hci
      · simpa [hij] using congr_fun (congr_fun hH 1) 0
      · rcases eq_or_ne c r with rfl | hcr
        · simpa [hij] using congr_fun (congr_fun hH 1) 1
        · simp [pauliEmbed_apply_other a i r hij (Or.inr ⟨hci, hcr⟩),
            pauliEmbed_apply_other a i r hij (Or.inl ⟨hci, hcr⟩)]
    · simp [pauliEmbed_apply_other a i j hij (Or.inl ⟨hri, hrj⟩),
        pauliEmbed_apply_other a i j hij (Or.inr ⟨hri, hrj⟩)]

private theorem sum_pair_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) (f : Fin N → ℂ)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin N, f k = f i + f j := by
  rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
  · rw [Finset.sum_pair hij]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2

/-- The square of a two-state embedded Pauli matrix is the two-state projector. -/
@[simp] theorem pauliEmbed_mul_self {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij * pauliEmbed a i j hij = twoStateProj i j := by
  have hsq := pauli4_sq a
  ext r c
  rw [Matrix.mul_apply, sum_pair_eq hij _ (fun k hki hkj => by
    rw [pauliEmbed_apply_other a i j hij (Or.inr ⟨hki, hkj⟩), zero_mul])]
  rcases eq_or_ne r i with rfl | hri
  · rcases eq_or_ne c r with rfl | hcr
    · have h00 := congr_fun (congr_fun hsq 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    · rcases eq_or_ne c j with rfl | hcj
      · have h01 := congr_fun (congr_fun hsq 0) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hij] using h01
      · simp [pauliEmbed_apply_other a r j hij (Or.inr ⟨hcr, hcj⟩), hcr.symm]
  · rcases eq_or_ne r j with rfl | hrj
    · rcases eq_or_ne c i with rfl | hci
      · have h10 := congr_fun (congr_fun hsq 1) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hij.symm] using h10
      · rcases eq_or_ne c r with rfl | hcr
        · have h11 := congr_fun (congr_fun hsq 1) 1
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11
        · simp [pauliEmbed_apply_other a i r hij (Or.inr ⟨hci, hcr⟩), hcr.symm]
    · simp [pauliEmbed_apply_other a i j hij (Or.inl ⟨hri, hrj⟩), hri, hrj]

/-- Right multiplication by `twoStateProj` leaves `pauliEmbed` invariant. -/
@[simp] theorem pauliEmbed_mul_twoStateProj {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    pauliEmbed a i j hij * twoStateProj i j = pauliEmbed a i j hij := by
  ext r c
  rw [twoStateProj_def, Matrix.mul_diagonal]
  by_cases hc : c = i ∨ c = j
  · simp [hc]
  · push Not at hc
    simp [hc.1, hc.2, pauliEmbed_apply_other a i j hij (Or.inr hc)]

/-- Left multiplication by `twoStateProj` leaves `pauliEmbed` invariant. -/
@[simp] theorem twoStateProj_mul_pauliEmbed {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) :
    twoStateProj i j * pauliEmbed a i j hij = pauliEmbed a i j hij := by
  ext r c
  rw [twoStateProj_def, Matrix.diagonal_mul]
  by_cases hr : r = i ∨ r = j
  · simp [hr]
  · push Not at hr
    simp [hr.1, hr.2, pauliEmbed_apply_other a i j hij (Or.inl hr)]

/-- Closed-form matrix exponential of a scalar multiple of `pauliEmbed`. -/
theorem exp_smul_pauliEmbed {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j) (z : ℂ) :
    NormedSpace.exp (z • pauliEmbed a i j hij) =
      (1 - twoStateProj i j) + Complex.cosh z • twoStateProj i j +
        Complex.sinh z • pauliEmbed a i j hij :=
  exp_smul_of_sq_eq_proj
    (pauliEmbed_mul_self a i j hij)
    (twoStateProj_sq i j)
    (pauliEmbed_mul_twoStateProj a i j hij)
    (twoStateProj_mul_pauliEmbed a i j hij) z

/-- Exact $\pm \pi/2$ switch operator generated by a two-state embedded Pauli matrix. -/
theorem exp_pauliEmbed_switch {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    NormedSpace.exp (-(Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) • pauliEmbed a i j hij) =
      (1 - twoStateProj i j) - (Complex.I * (s : ℂ)) • pauliEmbed a i j hij := by
  rw [show -(Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) • pauliEmbed a i j hij =
    (-(Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ))) • pauliEmbed a i j hij by simp [neg_smul]]
  rw [exp_smul_pauliEmbed, Complex.cosh_neg, Complex.sinh_neg]
  rcases hs with rfl | rfl
  · have hc : Complex.cosh (Complex.I * (((1 * (Real.pi / 2) : ℝ) : ℂ))) = 0 := by
      rw [one_mul, mul_comm, Complex.cosh_mul_I]
      exact_mod_cast Real.cos_pi_div_two
    have hs' : Complex.sinh (Complex.I * (((1 * (Real.pi / 2) : ℝ) : ℂ))) = Complex.I := by
      rw [one_mul, mul_comm, Complex.sinh_mul_I]
      have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast Real.sin_pi_div_two
      rw [hsin, one_mul]
    rw [hc, hs']
    simp [sub_eq_add_neg, neg_smul]
  · have hc : Complex.cosh (Complex.I * (((-1 * (Real.pi / 2) : ℝ) : ℂ))) = 0 := by
      rw [neg_one_mul, Complex.ofReal_neg, mul_neg, Complex.cosh_neg, mul_comm,
        Complex.cosh_mul_I]
      exact_mod_cast Real.cos_pi_div_two
    have hs' : Complex.sinh (Complex.I * (((-1 * (Real.pi / 2) : ℝ) : ℂ))) = -Complex.I := by
      rw [neg_one_mul, Complex.ofReal_neg, mul_neg, Complex.sinh_neg, mul_comm,
        Complex.sinh_mul_I]
      have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast Real.sin_pi_div_two
      rw [hsin, one_mul]
    rw [hc, hs']
    simp [sub_eq_add_neg, neg_smul]

/-- Unitary evolution operator generated by `pauliEmbed` for any real angle $s \pi / 2$. -/
theorem exp_pauliEmbed_switch_mem_unitaryGroup {N : ℕ} (a : Fin 4) (i j : Fin N) (hij : i ≠ j)
    (s : ℝ) :
    NormedSpace.exp (-(Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) • pauliEmbed a i j hij) ∈
      Matrix.unitaryGroup (Fin N) ℂ := by
  let A : Matrix (Fin N) (Fin N) ℂ :=
    -(Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) • pauliEmbed a i j hij
  have hskew : Aᴴ = -A := by
    simp only [A, neg_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
      (pauliEmbed_isHermitian a i j hij).eq, Complex.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg]
  rw [Matrix.mem_unitaryGroup_iff']
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  rw [← Matrix.exp_conjTranspose, hskew,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (@Commute.refl _ _ A)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- Two embedded Pauli matrices acting on disjoint state pairs have zero product. -/
theorem pauliEmbed_mul_of_disjoint {N : ℕ} {a b : Fin 4} {i j i' j' : Fin N}
    (hij : i ≠ j) (hij' : i' ≠ j')
    (h1 : i ≠ i') (h2 : i ≠ j') (h3 : j ≠ i') (h4 : j ≠ j') :
    pauliEmbed a i j hij * pauliEmbed b i' j' hij' = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · subst hki
    rw [pauliEmbed_apply_other b i' j' hij' (Or.inl ⟨h1, h2⟩), mul_zero]
  · by_cases hkj : k = j
    · subst hkj
      rw [pauliEmbed_apply_other b i' j' hij' (Or.inl ⟨h3, h4⟩), mul_zero]
    · rw [pauliEmbed_apply_other a i j hij (Or.inr ⟨hki, hkj⟩), zero_mul]

/-- Two embedded Pauli matrices acting on disjoint state pairs commute. -/
theorem pauliEmbed_commute_of_disjoint {N : ℕ} {a b : Fin 4} {i j i' j' : Fin N}
    (hij : i ≠ j) (hij' : i' ≠ j')
    (h1 : i ≠ i') (h2 : i ≠ j') (h3 : j ≠ i') (h4 : j ≠ j') :
    Commute (pauliEmbed a i j hij) (pauliEmbed b i' j' hij') := by
  rw [Commute, SemiconjBy,
    pauliEmbed_mul_of_disjoint hij hij' h1 h2 h3 h4,
    pauliEmbed_mul_of_disjoint hij' hij h1.symm h3.symm h2.symm h4.symm]

end Papers.arxiv_2010_02019
