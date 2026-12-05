module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kirby, Andrew Tranter, Peter J.
   Love, "Contextual Subspace Variational Quantum Eigensolver", arXiv:2011.10027,
   https://arxiv.org/abs/2011.10027, DOI: https://doi.org/10.22331/q-2021-05-14-456. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh
public import CslibFrontier.Foundations.Quantum.DensityMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Pauli Algebra, Hamiltonians, Expectation Values, and Lemma 1

This module sets up the algebraic and spectral foundations for the Contextual Subspace Variational
Quantum Eigensolver (CS-VQE) of Kirby, Tranter, and Love (`arXiv:2011.10027`), building directly on
`InformationTheory.Coding.PauliOp`, `InformationTheory.Coding.QubitHilbert`,
`Cslib.Quantum.IsDensityMatrix`, and `PaperLib.Matrix.IsHermitian.minEigenval`.

## Main definitions

* `Papers.arxiv_2011_10027.IsHermitianPauli`: signed Hermitian Pauli operators (`P * P = 1`).
* `Papers.arxiv_2011_10027.UnsignedPauli`: unsigned multi-qubit Pauli tensor products
  $\bigotimes_{q \in \iota} \sigma_q \in \{I, X, Y, Z\}^{\otimes \iota}$, embedded faithfully into
  `InformationTheory.Coding.PauliOp` via `PauliOp.ofLocalFactors 0`.
* `Papers.arxiv_2011_10027.PauliHamiltonian`: finite real linear combinations of unsigned Pauli
  operators, with Hermitian matrix realization and ground state energy.
* `Papers.arxiv_2011_10027.pureExpect`, `Papers.arxiv_2011_10027.stateExpect`: real
  expectation values for pure states and density matrices.
* `Papers.arxiv_2011_10027.rotatedAnticommutingOp`: $\mathcal{A} = \sum_{i=1}^N a_i P_i$.

## Main results

* `Papers.arxiv_2011_10027.minEigenval_le_stateExpect`: variational lower bound
  $\lambda_{\min}(A) \le \mathrm{Tr}(\rho A)$ for every Hermitian matrix $A$ and density matrix
  $\rho$.
* `Papers.arxiv_2011_10027.blochball_eigenvalues`, `Papers.arxiv_2011_10027.blochball_pure`,
  `Papers.arxiv_2011_10027.blochball_mixed`: **Lemma 1** (`\label{blochball}`, `main.tex:447-452`)
  for both pure and mixed quantum states.
* `Papers.arxiv_2011_10027.stateExpect_rotatedAnticommutingOp_eq_one_iff`,
  `Papers.arxiv_2011_10027.pureExpect_rotatedAnticommutingOp_eq_one_iff`: equivalence between
  $\langle \mathcal{A} \rangle = 1$ and $\langle A_i \rangle = r_i$ (`main.tex:148`).
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding Cslib.Quantum PaperLib.Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2011_10027

/-! ### 1. Signed Hermitian Pauli operators and commutation/anticommutation -/

section SignedPauli

variable {ι : Type*} [Fintype ι]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- A signed multi-qubit Pauli operator `P : PauliOp ι` is **Hermitian** when `P * P = 1`,
equivalently its global phase yields eigenvalues `±1` (`P.toMatrix.IsHermitian`). -/
def IsHermitianPauli (P : PauliOp ι) : Prop :=
  P * P = 1

/-- Characterization of `IsHermitianPauli`. -/
theorem isHermitianPauli_iff {P : PauliOp ι} : IsHermitianPauli P ↔ P * P = 1 := by
  exact Iff.rfl

/-- The identity Pauli operator is Hermitian. -/
theorem isHermitianPauli_one : IsHermitianPauli (1 : PauliOp ι) := by
  rw [isHermitianPauli_iff, mul_one]

/-- `-I` is a Hermitian Pauli operator. -/
theorem isHermitianPauli_negOne : IsHermitianPauli (PauliOp.negOne : PauliOp ι) := by
  rw [isHermitianPauli_iff]
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.xVec_negOne,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, add_zero,
      PauliOp.phase_one]
    decide
  · simp only [PauliOp.xVec_mul, PauliOp.xVec_negOne, Pi.add_apply, Pi.zero_apply, add_zero,
      PauliOp.xVec_one]
  · simp only [PauliOp.zVec_mul, PauliOp.zVec_negOne, Pi.add_apply, Pi.zero_apply, add_zero,
      PauliOp.zVec_one]

/-- Every Hermitian Pauli operator equals its group inverse. -/
theorem IsHermitianPauli.inv_eq {P : PauliOp ι} (hP : IsHermitianPauli P) : P⁻¹ = P :=
  inv_eq_of_mul_eq_one_right hP

/-- The matrix of a Pauli operator satisfies `P.toMatrixᴴ = (P⁻¹).toMatrix`. -/
theorem pauliOp_conjTranspose_eq_inv (P : PauliOp ι) :
    P.toMatrixᴴ = (P⁻¹).toMatrix := by
  classical
  calc P.toMatrixᴴ
      = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
    _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
        rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
    _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- The computational-basis matrix of a Hermitian Pauli operator is Hermitian. -/
theorem IsHermitianPauli.toMatrix_isHermitian {P : PauliOp ι} (hP : IsHermitianPauli P) :
    P.toMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, pauliOp_conjTranspose_eq_inv, hP.inv_eq]

/-- A Hermitian Pauli matrix squares to the identity matrix. -/
theorem IsHermitianPauli.toMatrix_mul_self [DecidableEq ι] {P : PauliOp ι}
    (hP : IsHermitianPauli P) : P.toMatrix * P.toMatrix = 1 := by
  rw [← PauliOp.toMatrix_mul, hP, PauliOp.toMatrix_one]

/-- Every Pauli matrix belongs to the unitary group. -/
theorem pauliOp_toMatrix_mem_unitaryGroup [DecidableEq ι] (P : PauliOp ι) :
    P.toMatrix ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa only [Matrix.star_eq_conjTranspose] using PauliOp.toMatrix_conjTranspose_mul_self P

/-- `-I` commutes with every Pauli operator. -/
theorem commute_negOne (P : PauliOp ι) : Commute (PauliOp.negOne : PauliOp ι) P := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticVec_negOne,
    PauliOp.symplecticInner_def]
  simp

/-- Multiplying a Hermitian Pauli operator by `-I` preserves Hermiticity. -/
theorem IsHermitianPauli.negOne_mul {P : PauliOp ι} (hP : IsHermitianPauli P) :
    IsHermitianPauli (PauliOp.negOne * P) := by
  rw [isHermitianPauli_iff]
  calc PauliOp.negOne * P * (PauliOp.negOne * P)
      = PauliOp.negOne * (P * PauliOp.negOne) * P := by simp only [mul_assoc]
    _ = PauliOp.negOne * (PauliOp.negOne * P) * P := by rw [(commute_negOne P).symm.eq]
    _ = (PauliOp.negOne * PauliOp.negOne) * (P * P) := by simp only [mul_assoc]
    _ = 1 := by rw [isHermitianPauli_negOne, hP, mul_one]

/-- The product of two commuting Hermitian Pauli operators is Hermitian. -/
theorem IsHermitianPauli.mul_commute {P Q : PauliOp ι} (hP : IsHermitianPauli P)
    (hQ : IsHermitianPauli Q) (hcomm : Commute P Q) : IsHermitianPauli (P * Q) := by
  rw [isHermitianPauli_iff]
  calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
    _ = P * (P * Q) * Q := by rw [hcomm.symm.eq]
    _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
    _ = 1 := by rw [hP, hQ, mul_one]

/-- Commutation relation in `PauliOp`: `P * Q = (-1)^{⟨P, Q⟩_ω} Q * P`. -/
theorem pauliOp_mul_comm_symplectic (P Q : PauliOp ι) :
    P * Q =
      (if PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 then 1
        else PauliOp.negOne) * (Q * P) := by
  by_cases h : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0
  · simp only [h, ↓reduceIte, one_mul]
    exact (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h
  · simp only [h, ↓reduceIte]
    have h1 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 :=
      (zmod2_cases _).resolve_left h
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
        add_zero]
      have hsum : (∑ q : ι, P.zVec q * Q.xVec q) + (∑ q : ι, Q.zVec q * P.xVec q) = 1 := by
        rw [PauliOp.symplecticInner_def] at h1
        rw [← Finset.sum_add_distrib]
        simpa [PauliOp.symplecticVec_apply, add_comm, mul_comm] using h1
      have hdiff : ∀ a b : ZMod 2, a + b = 1 →
          (2 : ZMod 4) * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
      have heq := hdiff _ _ hsum
      rw [heq]; ring
    · simp only [PauliOp.xVec_mul, PauliOp.xVec_negOne, Pi.add_apply, Pi.zero_apply, zero_add]
      exact add_comm _ _
    · simp only [PauliOp.zVec_mul, PauliOp.zVec_negOne, Pi.add_apply, Pi.zero_apply, zero_add]
      exact add_comm _ _

/-- Any two Pauli operators either commute or anticommute. -/
theorem pauliOp_commute_or_anticommute (P Q : PauliOp ι) :
    Commute P Q ∨ P * Q = PauliOp.negOne * (Q * P) := by
  by_cases h : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0
  · exact Or.inl ((PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h)
  · right
    have heq := pauliOp_mul_comm_symplectic P Q
    simpa [h] using heq

/-- Two Pauli operators anticommute iff their symplectic inner product equals `1`. -/
theorem pauliOp_anticommute_iff_symplecticInner_eq_one (P Q : PauliOp ι) :
    P * Q = PauliOp.negOne * (Q * P) ↔
      PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 := by
  constructor
  · intro hanti
    rcases zmod2_cases (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec) with h0 | h1
    · exfalso
      have hcomm : P * Q = Q * P := (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h0
      rw [hcomm] at hanti
      have h1 : (1 : PauliOp ι) = PauliOp.negOne := by
        have h := congrArg (· * (Q * P)⁻¹) hanti
        rw [mul_inv_cancel, mul_assoc, mul_inv_cancel, mul_one] at h
        exact h
      exact PauliOp.negOne_ne_one h1.symm
    · exact h1
  · intro h1
    have hne : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec ≠ 0 := by
      rw [h1]; decide
    simpa [hne] using pauliOp_mul_comm_symplectic P Q

/-- Matrix anticommutation for Pauli operators is equivalent to group anticommutation. -/
theorem pauliOp_toMatrix_anticommute_iff [DecidableEq ι] (P Q : PauliOp ι) :
    P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) ↔
      P * Q = PauliOp.negOne * (Q * P) := by
  rw [← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul]
  have hneg : -(Q * P).toMatrix = (PauliOp.negOne * (Q * P)).toMatrix := by
    rw [PauliOp.toMatrix_mul PauliOp.negOne (Q * P), PauliOp.toMatrix_negOne, Matrix.neg_mul,
      Matrix.one_mul]
  rw [hneg]
  exact PauliOp.toMatrix_injective.eq_iff

/-- Matrix non-commutation of Pauli operators is equivalent to matrix anticommutation. -/
theorem pauliOp_not_commute_iff_toMatrix_anticommute [DecidableEq ι] (P Q : PauliOp ι) :
    ¬ Commute P Q ↔ P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
  rw [pauliOp_toMatrix_anticommute_iff, pauliOp_anticommute_iff_symplecticInner_eq_one,
    PauliOp.commute_iff_symplecticInner_eq_zero]
  rcases zmod2_cases (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec) with h | h <;>
    simp [h]

/-- The central phase factor `i • I = ⟨1, 0, 0⟩` in `PauliOp ι`. -/
def pauliI : PauliOp ι := ⟨1, 0, 0⟩

/-- `pauliI` acts on matrices as `Complex.I • 1`. -/
theorem toMatrix_pauliI :
    (pauliI : PauliOp ι).toMatrix = Complex.I • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  classical
  ext u v
  have h1 : (1 : ZMod 4).val = 1 := by decide
  by_cases huv : u = v
  · subst huv; simp [pauliI, h1]
  · simp [pauliI, huv]

/-- `pauliI` is central in `PauliOp ι`. -/
theorem commute_pauliI (P : PauliOp ι) : Commute (pauliI : PauliOp ι) P := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp [pauliI]

/-- `pauliI * pauliI = negOne`. -/
theorem pauliI_mul_pauliI : (pauliI : PauliOp ι) * pauliI = PauliOp.negOne := by
  ext q
  · simp only [PauliOp.phase_mul, pauliI, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_negOne]
    decide
  · simp only [PauliOp.xVec_mul, pauliI, Pi.add_apply, Pi.zero_apply, add_zero,
      PauliOp.xVec_negOne]
  · simp only [PauliOp.zVec_mul, pauliI, Pi.add_apply, Pi.zero_apply, add_zero,
      PauliOp.zVec_negOne]

/-- If `P` and `Q` are anticommuting Hermitian Pauli operators, then `i P Q` is a Hermitian Pauli
operator whose matrix is `Complex.I • (P.toMatrix * Q.toMatrix)`. -/
theorem isHermitianPauli_iMul_of_anticommute {P Q : PauliOp ι}
    (hP : IsHermitianPauli P) (hQ : IsHermitianPauli Q)
    (hanti : P * Q = PauliOp.negOne * (Q * P)) :
    IsHermitianPauli (pauliI * P * Q) := by
  have hQP : Q * P = PauliOp.negOne * (P * Q) := by
    rw [hanti, ← mul_assoc, isHermitianPauli_negOne, one_mul]
  rw [isHermitianPauli_iff]
  calc pauliI * P * Q * (pauliI * P * Q)
      = (pauliI * pauliI) * (P * (Q * P) * Q) := by
        have hc1 := (commute_pauliI P).eq
        have hc2 := (commute_pauliI Q).eq
        calc pauliI * P * Q * (pauliI * P * Q)
            = pauliI * P * (Q * pauliI) * P * Q := by simp only [mul_assoc]
          _ = pauliI * P * (pauliI * Q) * P * Q := by rw [← hc2]
          _ = pauliI * (P * pauliI) * Q * P * Q := by simp only [mul_assoc]
          _ = pauliI * (pauliI * P) * Q * P * Q := by rw [← hc1]
          _ = (pauliI * pauliI) * (P * (Q * P) * Q) := by simp only [mul_assoc]
    _ = PauliOp.negOne * (P * (PauliOp.negOne * (P * Q)) * Q) := by rw [pauliI_mul_pauliI, hQP]
    _ = (PauliOp.negOne * PauliOp.negOne) * ((P * P) * (Q * Q)) := by
        rw [← mul_assoc P PauliOp.negOne, (commute_negOne P).symm.eq]
        simp only [mul_assoc]
    _ = 1 := by rw [isHermitianPauli_negOne, hP, hQ, mul_one, mul_one]

/-- Matrix representation of `pauliI * P * Q`. -/
theorem toMatrix_pauliI_mul [DecidableEq ι] (P Q : PauliOp ι) :
    (pauliI * P * Q).toMatrix = Complex.I • (P.toMatrix * Q.toMatrix) := by
  rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, toMatrix_pauliI, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul]

/-- The symplectic vector of `pauliI * P * Q` equals `P.symplecticVec + Q.symplecticVec`. -/
theorem symplecticVec_pauliI_mul (P Q : PauliOp ι) :
    (pauliI * P * Q).symplecticVec = P.symplecticVec + Q.symplecticVec := by
  ext q <;> simp [pauliI]

end SignedPauli

/-! ### 2. Unsigned multi-qubit Pauli operators -/

/-- An **unsigned multi-qubit Pauli operator** $\bigotimes_{q \in \iota} \sigma_q$ with
$\sigma_q \in \{I, X, Y, Z\}$, parameterized by its bit-flip (`xVec`) and phase-flip (`zVec`)
indicator vectors in `ι → ZMod 2`. -/
@[ext]
structure UnsignedPauli (ι : Type*) where
  /-- Bit-flip (`X`) component at each qubit. -/
  xVec : ι → ZMod 2
  /-- Phase-flip (`Z`) component at each qubit. -/
  zVec : ι → ZMod 2

namespace UnsignedPauli

section Basic

variable {ι : Type*}

/-- Canonical equivalence `UnsignedPauli ι ≃ (ι → ZMod 2) × (ι → ZMod 2)`. -/
def equivProd : UnsignedPauli ι ≃ (ι → ZMod 2) × (ι → ZMod 2) where
  toFun P := (P.xVec, P.zVec)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instOne : One (UnsignedPauli ι) := ⟨⟨0, 0⟩⟩

instance instInhabited : Inhabited (UnsignedPauli ι) := ⟨1⟩

@[simp] theorem xVec_one : (1 : UnsignedPauli ι).xVec = 0 := by rfl
@[simp] theorem zVec_one : (1 : UnsignedPauli ι).zVec = 0 := by rfl

/-- Binary symplectic vector `q ↦ (P.xVec q, P.zVec q)` of an unsigned Pauli operator. -/
def symplecticVec (P : UnsignedPauli ι) : ι → ZMod 2 × ZMod 2 :=
  fun q ↦ (P.xVec q, P.zVec q)

@[simp] theorem symplecticVec_apply (P : UnsignedPauli ι) (q : ι) :
    P.symplecticVec q = (P.xVec q, P.zVec q) := by rfl

@[simp] theorem symplecticVec_one : (1 : UnsignedPauli ι).symplecticVec = 0 := by
  ext q <;> rfl

/-- `symplecticVec` is injective on `UnsignedPauli ι`. -/
theorem symplecticVec_injective : Function.Injective (symplecticVec (ι := ι)) := by
  intro P Q h
  ext q
  · exact congrArg Prod.fst (congrFun h q)
  · exact congrArg Prod.snd (congrFun h q)

/-- Unsigned Pauli multiplication (ignoring global phase): coordinatewise addition mod 2. -/
def unsignedMul (P Q : UnsignedPauli ι) : UnsignedPauli ι :=
  ⟨P.xVec + Q.xVec, P.zVec + Q.zVec⟩

@[simp] theorem xVec_unsignedMul (P Q : UnsignedPauli ι) :
    (P.unsignedMul Q).xVec = P.xVec + Q.xVec := by rfl

@[simp] theorem zVec_unsignedMul (P Q : UnsignedPauli ι) :
    (P.unsignedMul Q).zVec = P.zVec + Q.zVec := by rfl

@[simp] theorem symplecticVec_unsignedMul (P Q : UnsignedPauli ι) :
    (P.unsignedMul Q).symplecticVec = P.symplecticVec + Q.symplecticVec := by
  ext q <;> rfl

theorem unsignedMul_comm (P Q : UnsignedPauli ι) : P.unsignedMul Q = Q.unsignedMul P := by
  ext q <;> exact add_comm _ _

theorem unsignedMul_assoc (P Q R : UnsignedPauli ι) :
    (P.unsignedMul Q).unsignedMul R = P.unsignedMul (Q.unsignedMul R) := by
  ext q <;> exact add_assoc _ _ _

@[simp] theorem unsignedMul_self (P : UnsignedPauli ι) : P.unsignedMul P = 1 := by
  ext q <;> exact (by decide : ∀ a : ZMod 2, a + a = 0) _

@[simp] theorem one_unsignedMul (P : UnsignedPauli ι) :
    (1 : UnsignedPauli ι).unsignedMul P = P := by
  ext q <;> exact zero_add _

@[simp] theorem unsignedMul_one (P : UnsignedPauli ι) :
    P.unsignedMul 1 = P := by
  ext q <;> exact add_zero _

theorem unsignedMul_left_cancel {P Q R : UnsignedPauli ι}
    (h : P.unsignedMul Q = P.unsignedMul R) : Q = R := by
  have h' := congrArg (P.unsignedMul ·) h
  simpa only [← unsignedMul_assoc, unsignedMul_self, one_unsignedMul] using h'

/-- Single-qubit Pauli `X` on qubit `q` (and `I` elsewhere). -/
def singleX [DecidableEq ι] (q : ι) : UnsignedPauli ι :=
  ⟨Pi.single q 1, 0⟩

/-- Single-qubit Pauli `Z` on qubit `q` (and `I` elsewhere). -/
def singleZ [DecidableEq ι] (q : ι) : UnsignedPauli ι :=
  ⟨0, Pi.single q 1⟩

/-- Single-qubit Pauli `Y` on qubit `q` (and `I` elsewhere). -/
def singleY [DecidableEq ι] (q : ι) : UnsignedPauli ι :=
  ⟨Pi.single q 1, Pi.single q 1⟩

@[simp] theorem xVec_singleZ [DecidableEq ι] (q : ι) : (singleZ q).xVec = 0 := by rfl
@[simp] theorem zVec_singleZ [DecidableEq ι] (q : ι) :
    (singleZ q).zVec = Pi.single q 1 := by rfl
@[simp] theorem xVec_singleX [DecidableEq ι] (q : ι) :
    (singleX q).xVec = Pi.single q 1 := by rfl
@[simp] theorem zVec_singleX [DecidableEq ι] (q : ι) : (singleX q).zVec = 0 := by rfl
@[simp] theorem xVec_singleY [DecidableEq ι] (q : ι) :
    (singleY q).xVec = Pi.single q 1 := by rfl
@[simp] theorem zVec_singleY [DecidableEq ι] (q : ι) :
    (singleY q).zVec = Pi.single q 1 := by rfl

/-- Extracting the unsigned part of any `PauliOp ι`. -/
def ofPauliOp (P : PauliOp ι) : UnsignedPauli ι :=
  ⟨P.xVec, P.zVec⟩

@[simp] theorem xVec_ofPauliOp (P : PauliOp ι) : (ofPauliOp P).xVec = P.xVec := by rfl
@[simp] theorem zVec_ofPauliOp (P : PauliOp ι) : (ofPauliOp P).zVec = P.zVec := by rfl

/-- Reconstructing an `UnsignedPauli ι` from its binary symplectic vector. -/
def ofSymplecticVec (v : ι → ZMod 2 × ZMod 2) : UnsignedPauli ι :=
  ⟨fun q ↦ (v q).1, fun q ↦ (v q).2⟩

@[simp] theorem symplecticVec_ofSymplecticVec (v : ι → ZMod 2 × ZMod 2) :
    (ofSymplecticVec v).symplecticVec = v := by
  ext q <;> rfl

@[simp] theorem ofSymplecticVec_symplecticVec (P : UnsignedPauli ι) :
    ofSymplecticVec P.symplecticVec = P := by
  ext q <;> rfl

@[simp] theorem ofSymplecticVec_zero :
    ofSymplecticVec (0 : ι → ZMod 2 × ZMod 2) = 1 := by
  ext q <;> rfl

@[simp] theorem ofSymplecticVec_add (u v : ι → ZMod 2 × ZMod 2) :
    ofSymplecticVec (u + v) = (ofSymplecticVec u).unsignedMul (ofSymplecticVec v) := by
  ext q <;> rfl

end Basic

section FiniteOnly

variable {ι : Type*} [Fintype ι]

/-- Faithful embedding of an unsigned Pauli operator into `PauliOp ι` with phase `+1` on local
factors (`PauliOp.ofLocalFactors 0`). -/
def toPauliOp (P : UnsignedPauli ι) : PauliOp ι :=
  PauliOp.ofLocalFactors 0 P.symplecticVec

@[simp] theorem symplecticVec_toPauliOp (P : UnsignedPauli ι) :
    P.toPauliOp.symplecticVec = P.symplecticVec :=
  PauliOp.symplecticVec_ofLocalFactors 0 P.symplecticVec

@[simp] theorem xVec_toPauliOp (P : UnsignedPauli ι) : P.toPauliOp.xVec = P.xVec := by
  ext q
  have h := congrArg Prod.fst (congrFun (symplecticVec_toPauliOp P) q)
  simpa only [PauliOp.symplecticVec_apply, symplecticVec_apply] using h

@[simp] theorem zVec_toPauliOp (P : UnsignedPauli ι) : P.toPauliOp.zVec = P.zVec := by
  ext q
  have h := congrArg Prod.snd (congrFun (symplecticVec_toPauliOp P) q)
  simpa only [PauliOp.symplecticVec_apply, symplecticVec_apply] using h

theorem phase_toPauliOp (P : UnsignedPauli ι) :
    P.toPauliOp.phase = ∑ q : ι, ((P.xVec q * P.zVec q).val : ZMod 4) := by
  simp [toPauliOp, PauliOp.ofLocalFactors_def, symplecticVec_apply]

@[simp] theorem ofPauliOp_toPauliOp (P : UnsignedPauli ι) : ofPauliOp P.toPauliOp = P := by
  ext q <;> simp

@[simp] theorem toPauliOp_one : (1 : UnsignedPauli ι).toPauliOp = 1 := by
  ext <;> simp [toPauliOp, PauliOp.ofLocalFactors_def]

theorem toPauliOp_injective : Function.Injective (toPauliOp (ι := ι)) := by
  intro P Q h
  exact symplecticVec_injective (by simpa using congrArg PauliOp.symplecticVec h)

/-- Every unsigned Pauli operator is a Hermitian Pauli operator. -/
theorem isHermitianPauli_toPauliOp (P : UnsignedPauli ι) : IsHermitianPauli P.toPauliOp :=
  PauliOp.ofLocalFactors_zero_mul_self P.symplecticVec

/-- Computational-basis matrix of an unsigned Pauli operator. -/
def toMatrix (P : UnsignedPauli ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  P.toPauliOp.toMatrix

theorem toPauliOp_toMatrix (P : UnsignedPauli ι) : P.toPauliOp.toMatrix = P.toMatrix := by rfl

@[simp] theorem toMatrix_one : (1 : UnsignedPauli ι).toMatrix = 1 := by
  rw [toMatrix, toPauliOp_one, PauliOp.toMatrix_one]

theorem toMatrix_isHermitian (P : UnsignedPauli ι) : P.toMatrix.IsHermitian :=
  (isHermitianPauli_toPauliOp P).toMatrix_isHermitian

theorem toMatrix_injective : Function.Injective (toMatrix (ι := ι)) :=
  PauliOp.toMatrix_injective.comp toPauliOp_injective

/-- Support of an unsigned Pauli operator (qubits where it acts nontrivially). -/
def support (P : UnsignedPauli ι) : Finset ι :=
  P.toPauliOp.support

theorem mem_support_iff {P : UnsignedPauli ι} {q : ι} :
    q ∈ P.support ↔ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 := by
  simp [support, PauliOp.mem_support_iff]

/-- Two unsigned Pauli operators commute iff their embedded `PauliOp` operators commute. -/
def commutes (P Q : UnsignedPauli ι) : Prop :=
  Commute P.toPauliOp Q.toPauliOp

theorem commutes_iff_symplecticInner_eq_zero {P Q : UnsignedPauli ι} :
    P.commutes Q ↔ PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 := by
  simpa [commutes] using PauliOp.commute_iff_symplecticInner_eq_zero P.toPauliOp Q.toPauliOp

instance instDecidableRelCommutes : DecidableRel (commutes (ι := ι)) :=
  fun _ _ ↦ decidable_of_iff _ commutes_iff_symplecticInner_eq_zero.symm

theorem commutes_refl (P : UnsignedPauli ι) : P.commutes P :=
  Commute.refl _

theorem commutes_symm {P Q : UnsignedPauli ι} (h : P.commutes Q) : Q.commutes P :=
  h.symm

theorem commutes.symm {P Q : UnsignedPauli ι} (h : P.commutes Q) : Q.commutes P :=
  Commute.symm h

theorem commutes_iff_commute {P Q : UnsignedPauli ι} :
    P.commutes Q ↔ Commute P.toPauliOp Q.toPauliOp := by
  exact Iff.rfl

theorem toPauliOp_mul_self (P : UnsignedPauli ι) : P.toPauliOp * P.toPauliOp = 1 :=
  isHermitianPauli_toPauliOp P

omit [Fintype ι] in
@[simp] theorem symplecticVec_ofPauliOp (P : PauliOp ι) :
    (ofPauliOp P).symplecticVec = P.symplecticVec := by
  ext q <;> simp

theorem symplecticInner_add_left (u v w : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner (u + v) w =
      PauliOp.symplecticInner u w + PauliOp.symplecticInner v w := by
  simpa only [PauliOp.symplecticBilin_apply] using
    (LinearMap.BilinForm.add_left (B := PauliOp.symplecticBilin) u v w)

theorem symplecticInner_add_right (u v w : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner u (v + w) =
      PauliOp.symplecticInner u v + PauliOp.symplecticInner u w := by
  simpa only [PauliOp.symplecticBilin_apply] using
    (LinearMap.BilinForm.add_right (B := PauliOp.symplecticBilin) u v w)

theorem symplecticInner_smul_left (c : ZMod 2) (u v : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner (c • u) v = c * PauliOp.symplecticInner u v := by
  simpa only [PauliOp.symplecticBilin_apply, smul_eq_mul] using
    (LinearMap.BilinForm.smul_left (B := PauliOp.symplecticBilin) c u v)

theorem symplecticInner_smul_right (c : ZMod 2) (u v : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner u (c • v) = c * PauliOp.symplecticInner u v := by
  simpa only [PauliOp.symplecticBilin_apply, smul_eq_mul] using
    (LinearMap.BilinForm.smul_right (B := PauliOp.symplecticBilin) c u v)

theorem symplecticInner_sum_left {α : Type*} (s : Finset α)
    (f : α → ι → ZMod 2 × ZMod 2) (v : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner (∑ a ∈ s, f a) v =
      ∑ a ∈ s, PauliOp.symplecticInner (f a) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [PauliOp.symplecticInner_def]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, symplecticInner_add_left, ih, Finset.sum_insert hat]

theorem symplecticInner_sum_right {α : Type*} (s : Finset α)
    (u : ι → ZMod 2 × ZMod 2) (f : α → ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner u (∑ a ∈ s, f a) =
      ∑ a ∈ s, PauliOp.symplecticInner u (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PauliOp.symplecticInner_def]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, symplecticInner_add_right, ih, Finset.sum_insert hat]

theorem commutes_one_left (P : UnsignedPauli ι) : (1 : UnsignedPauli ι).commutes P := by
  rw [commutes, toPauliOp_one]; exact Commute.one_left _

theorem commutes_one_right (P : UnsignedPauli ι) : P.commutes 1 :=
  (commutes_one_left P).symm

theorem commutes_unsignedMul_left {P Q R : UnsignedPauli ι}
    (hPR : P.commutes R) (hQR : Q.commutes R) : (P.unsignedMul Q).commutes R := by
  rw [commutes_iff_symplecticInner_eq_zero] at hPR hQR ⊢
  rw [symplecticVec_unsignedMul, ← PauliOp.symplecticBilin_apply, map_add, LinearMap.add_apply,
    PauliOp.symplecticBilin_apply, PauliOp.symplecticBilin_apply, hPR, hQR, add_zero]

theorem commutes_unsignedMul_right {P Q R : UnsignedPauli ι}
    (hPQ : P.commutes Q) (hPR : P.commutes R) : P.commutes (Q.unsignedMul R) :=
  (commutes_unsignedMul_left hPQ.symm hPR.symm).symm

/-- Real sign `s(P, Q) ∈ {+1, -1}` in the product `P * Q = s(P, Q) • (P.unsignedMul Q)` of two
commuting unsigned Pauli operators. -/
def commSign (P Q : UnsignedPauli ι) : ℝ :=
  if (P.toPauliOp * Q.toPauliOp).phase = (P.unsignedMul Q).toPauliOp.phase then 1 else -1

theorem commSign_eq_one_or_neg_one (P Q : UnsignedPauli ι) :
    commSign P Q = 1 ∨ commSign P Q = -1 := by
  unfold commSign; split_ifs <;> simp

theorem commSign_sq (P Q : UnsignedPauli ι) : commSign P Q ^ 2 = 1 := by
  rcases commSign_eq_one_or_neg_one P Q with h | h <;> rw [h] <;> norm_num

/-- Product of two commuting unsigned Pauli operators in `PauliOp ι`. -/
theorem toPauliOp_mul_of_commutes {P Q : UnsignedPauli ι} (h : P.commutes Q) :
    P.toPauliOp * Q.toPauliOp =
      (if commSign P Q = 1 then 1 else PauliOp.negOne) * (P.unsignedMul Q).toPauliOp := by
  have hH1 : IsHermitianPauli (P.toPauliOp * Q.toPauliOp) :=
    (isHermitianPauli_toPauliOp P).mul_commute (isHermitianPauli_toPauliOp Q) h
  have hH2 : IsHermitianPauli (P.unsignedMul Q).toPauliOp :=
    isHermitianPauli_toPauliOp (P.unsignedMul Q)
  set A := P.toPauliOp * Q.toPauliOp
  set B := (P.unsignedMul Q).toPauliOp
  have hAx : A.xVec = B.xVec := by simp [A, B]
  have hAz : A.zVec = B.zVec := by simp [A, B]
  have hsq1 := congrArg PauliOp.phase hH1
  have hsq2 := congrArg PauliOp.phase hH2
  simp only [PauliOp.phase_mul, hAx, hAz, PauliOp.phase_one] at hsq1 hsq2
  have hdiff : 2 * (A.phase - B.phase) = 0 := by
    have h1 : 2 * A.phase + 2 * ((∑ q : ι, B.zVec q * B.xVec q).val : ZMod 4) = 0 := by
      linear_combination hsq1
    have h2 : 2 * B.phase + 2 * ((∑ q : ι, B.zVec q * B.xVec q).val : ZMod 4) = 0 := by
      linear_combination hsq2
    linear_combination h1 - h2
  have hcases : A.phase = B.phase ∨ A.phase = 2 + B.phase := by
    have hd : ∀ δ : ZMod 4, 2 * δ = 0 → δ = 0 ∨ δ = 2 := by decide
    rcases hd (A.phase - B.phase) hdiff with h0 | h2
    · left; exact sub_eq_zero.mp h0
    · right; linear_combination h2
  rcases hcases with heq | hneg
  · have hs : commSign P Q = 1 := by
      change (if A.phase = B.phase then (1 : ℝ) else -1) = 1
      simp only [heq, ↓reduceIte]
    simp only [hs, ↓reduceIte, one_mul]
    exact PauliOp.ext heq hAx hAz
  · have hne : A.phase ≠ B.phase := by
      intro hc; rw [hc] at hneg
      have h0 : (2 : ZMod 4) = 0 := by linear_combination -hneg
      revert h0; decide
    have hs : commSign P Q = -1 := by
      change (if A.phase = B.phase then (1 : ℝ) else -1) = -1
      simp only [hne, ↓reduceIte]
    have hsne : commSign P Q ≠ 1 := by rw [hs]; norm_num
    simp only [hsne, ↓reduceIte]
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
        add_zero]
      exact hneg
    · simp [hAx]
    · simp [hAz]

theorem commSign_comm {P Q : UnsignedPauli ι} (h : P.commutes Q) :
    commSign P Q = commSign Q P := by
  unfold commSign
  rw [h.eq, unsignedMul_comm]

@[simp] theorem commSign_self (P : UnsignedPauli ι) : commSign P P = 1 := by
  unfold commSign
  rw [isHermitianPauli_toPauliOp P, unsignedMul_self, toPauliOp_one]
  simp

@[simp] theorem commSign_one_left (P : UnsignedPauli ι) : commSign 1 P = 1 := by
  unfold commSign
  rw [toPauliOp_one, one_mul, one_unsignedMul]
  simp

@[simp] theorem commSign_one_right (P : UnsignedPauli ι) : commSign P 1 = 1 := by
  rw [commSign_comm (commutes_one_right P), commSign_one_left]

/-- Sign `±1` of a Hermitian `PauliOp ι` relative to its unsigned part. -/
def hermitianSign (P : PauliOp ι) : ℝ := by
  classical
  exact if P = (ofPauliOp P).toPauliOp then 1 else -1

theorem hermitianSign_eq_one_or_neg_one (P : PauliOp ι) :
    hermitianSign P = 1 ∨ hermitianSign P = -1 := by
  unfold hermitianSign; split_ifs <;> simp

@[simp] theorem hermitianSign_toPauliOp (P : UnsignedPauli ι) :
    hermitianSign P.toPauliOp = 1 := by
  unfold hermitianSign
  simp only [ofPauliOp_toPauliOp, ↓reduceIte]

@[simp] theorem hermitianSign_one :
    hermitianSign (1 : PauliOp ι) = 1 := by
  simpa only [toPauliOp_one] using hermitianSign_toPauliOp (1 : UnsignedPauli ι)

end FiniteOnly

section FiniteDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance instDecidableEq : DecidableEq (UnsignedPauli ι) :=
  fun P Q ↦ decidable_of_iff (P.equivProd = Q.equivProd) equivProd.injective.eq_iff

instance instFintype : Fintype (UnsignedPauli ι) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Computational-basis linear operator of an unsigned Pauli operator on `QubitHilbert ι`. -/
def toLin (P : UnsignedPauli ι) : QubitHilbert ι →ₗ[ℂ] QubitHilbert ι :=
  P.toPauliOp.toLin

theorem toMatrix_mul_self (P : UnsignedPauli ι) : P.toMatrix * P.toMatrix = 1 :=
  (isHermitianPauli_toPauliOp P).toMatrix_mul_self

theorem toMatrix_mem_unitaryGroup (P : UnsignedPauli ι) :
    P.toMatrix ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ :=
  pauliOp_toMatrix_mem_unitaryGroup P.toPauliOp

/-- Trace of an unsigned Pauli matrix: `2 ^ |ι|` for `P = 1`, and `0` for `P ≠ 1`. -/
theorem trace_toMatrix (P : UnsignedPauli ι) :
    P.toMatrix.trace = if P = 1 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  rw [toMatrix, PauliOp.trace_toMatrix]
  have hiff : (P.toPauliOp.xVec = 0 ∧ P.toPauliOp.zVec = 0) ↔ P = 1 := by
    constructor
    · rintro ⟨hx, hz⟩; rw [xVec_toPauliOp] at hx; rw [zVec_toPauliOp] at hz
      ext q <;> simp [hx, hz]
    · rintro rfl; simp
  by_cases hP : P = 1
  · subst hP; simp
  · have hnot : ¬ (P.toPauliOp.xVec = 0 ∧ P.toPauliOp.zVec = 0) := fun h ↦ hP (hiff.mp h)
    simp only [hP, hnot, ↓reduceIte]

theorem commutes_iff_toMatrix {P Q : UnsignedPauli ι} :
    P.commutes Q ↔ P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix := by
  rw [commutes, commute_iff_eq, toMatrix, toMatrix, ← PauliOp.toMatrix_mul,
    ← PauliOp.toMatrix_mul]
  exact PauliOp.toMatrix_injective.eq_iff.symm

theorem not_commutes_iff_toMatrix_anticommute {P Q : UnsignedPauli ι} :
    ¬ P.commutes Q ↔ P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) :=
  pauliOp_not_commute_iff_toMatrix_anticommute P.toPauliOp Q.toPauliOp

/-- Matrix product of two commuting unsigned Pauli operators:
`P.toMatrix * Q.toMatrix = (commSign P Q : ℂ) • (P.unsignedMul Q).toMatrix`. -/
theorem toMatrix_mul_of_commutes {P Q : UnsignedPauli ι} (h : P.commutes Q) :
    P.toMatrix * Q.toMatrix = (commSign P Q : ℂ) • (P.unsignedMul Q).toMatrix := by
  rw [toMatrix, toMatrix, toMatrix, ← PauliOp.toMatrix_mul, toPauliOp_mul_of_commutes h]
  rcases commSign_eq_one_or_neg_one P Q with hs | hs
  · simp [hs]
  · rw [hs]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hne, ↓reduceIte, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, Matrix.neg_mul,
      Matrix.one_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- Matrix trace orthogonality of unsigned Pauli operators:
`(P.toMatrix * Q.toMatrix).trace = if P = Q then 2 ^ |ι| else 0`. -/
theorem trace_toMatrix_mul (P Q : UnsignedPauli ι) :
    (P.toMatrix * Q.toMatrix).trace = if P = Q then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases hPQ : P = Q
  · subst hPQ
    simp only [↓reduceIte, toMatrix_mul_self, Matrix.trace_one, Fintype.card_fun, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hPQ, ↓reduceIte, toMatrix, ← PauliOp.toMatrix_mul, PauliOp.trace_toMatrix]
    rw [ite_eq_right_iff]
    rintro ⟨hx, hz⟩
    exfalso
    apply hPQ
    ext q
    · have := congrFun hx q
      simp only [PauliOp.xVec_mul, xVec_toPauliOp, Pi.add_apply, Pi.zero_apply] at this
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ this
    · have := congrFun hz q
      simp only [PauliOp.zVec_mul, zVec_toPauliOp, Pi.add_apply, Pi.zero_apply] at this
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ this

omit [DecidableEq ι] in
/-- Cocycle identity for `commSign` on three pairwise commuting unsigned Pauli operators. -/
theorem commSign_assoc {P Q R : UnsignedPauli ι}
    (hPQ : P.commutes Q) (hPR : P.commutes R) (hQR : Q.commutes R) :
    commSign P Q * commSign (P.unsignedMul Q) R =
      commSign Q R * commSign P (Q.unsignedMul R) := by
  classical
  have h1 : (P.toMatrix * Q.toMatrix) * R.toMatrix =
      ((commSign P Q * commSign (P.unsignedMul Q) R : ℝ) : ℂ) •
        ((P.unsignedMul Q).unsignedMul R).toMatrix := by
    rw [toMatrix_mul_of_commutes hPQ, Matrix.smul_mul,
      toMatrix_mul_of_commutes (commutes_unsignedMul_left hPR hQR), smul_smul, Complex.ofReal_mul]
  have h2 : P.toMatrix * (Q.toMatrix * R.toMatrix) =
      ((commSign Q R * commSign P (Q.unsignedMul R) : ℝ) : ℂ) •
        (P.unsignedMul (Q.unsignedMul R)).toMatrix := by
    rw [toMatrix_mul_of_commutes hQR, Matrix.mul_smul,
      toMatrix_mul_of_commutes (commutes_unsignedMul_right hPQ hPR), smul_smul, Complex.ofReal_mul]
  rw [Matrix.mul_assoc, h2, unsignedMul_assoc] at h1
  set M := (P.unsignedMul (Q.unsignedMul R)).toMatrix
  have htr := congrArg (fun X ↦ (X * M).trace) h1
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, M, toMatrix_mul_self,
    Matrix.trace_one, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at htr
  have hpow : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  exact Complex.ofReal_injective (mul_right_cancel₀ hpow htr.symm)

/-- Single-qubit `Z` matrix at qubit `q`: diagonal with `(-1)^(v q)`. -/
theorem singleZ_toMatrix_apply (q : ι) (u v : ι → ZMod 2) :
    (singleZ q).toMatrix u v = if u = v then (-1 : ℂ) ^ (v q).val else 0 := by
  have h0 : (singleZ q).toPauliOp.phase = 0 := by
    simp [toPauliOp, PauliOp.ofLocalFactors_def, singleZ]
  rw [toMatrix, PauliOp.toMatrix_apply, h0, xVec_toPauliOp, xVec_singleZ, add_zero,
    ZMod.val_zero, pow_zero, one_mul]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · simp [singleZ]
    · intro r _ hr; simp [singleZ, Pi.single_eq_of_ne hr]
    · intro hc; exact (hc (Finset.mem_univ q)).elim
  · rfl

/-- Single-qubit `Z` operators at any qubits commute. -/
theorem singleZ_commutes (q₁ q₂ : ι) : (singleZ q₁).commutes (singleZ q₂) := by
  rw [commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  simp [singleZ]

/-- A Pauli operator commutes with `singleZ q` iff its `X` component at `q` is `0`. -/
theorem commutes_singleZ_iff (P : UnsignedPauli ι) (q : ι) :
    P.commutes (singleZ q) ↔ P.xVec q = 0 := by
  rw [commutes_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  rw [Finset.sum_eq_single q]
  · simp [singleZ]
  · intro r _ hr; simp [singleZ, Pi.single_eq_of_ne hr]
  · intro hc; exact (hc (Finset.mem_univ q)).elim

end FiniteDecidable

end UnsignedPauli

/-- Every Hermitian `PauliOp ι` equals its `hermitianSign` times its unsigned Pauli matrix. -/
theorem IsHermitianPauli.toMatrix_eq_hermitianSign {ι : Type*} [Fintype ι]
    {P : PauliOp ι} (hP : IsHermitianPauli P) :
    P.toMatrix = (UnsignedPauli.hermitianSign P : ℂ) • (UnsignedPauli.ofPauliOp P).toMatrix := by
  classical
  set B := (UnsignedPauli.ofPauliOp P).toPauliOp
  have hH2 : IsHermitianPauli B := UnsignedPauli.isHermitianPauli_toPauliOp _
  have hPx : P.xVec = B.xVec := by simp [B]
  have hPz : P.zVec = B.zVec := by simp [B]
  have hsq1 := congrArg PauliOp.phase hP
  have hsq2 := congrArg PauliOp.phase hH2
  simp only [PauliOp.phase_mul, hPx, hPz, PauliOp.phase_one] at hsq1 hsq2
  have hdiff : 2 * (P.phase - B.phase) = 0 := by
    have h1 : 2 * P.phase + 2 * ((∑ q : ι, B.zVec q * B.xVec q).val : ZMod 4) = 0 := by
      linear_combination hsq1
    have h2 : 2 * B.phase + 2 * ((∑ q : ι, B.zVec q * B.xVec q).val : ZMod 4) = 0 := by
      linear_combination hsq2
    linear_combination h1 - h2
  rcases (by decide : ∀ δ : ZMod 4, 2 * δ = 0 → δ = 0 ∨ δ = 2) (P.phase - B.phase) hdiff with
    h0 | h2
  · have heq : P = B := PauliOp.ext (sub_eq_zero.mp h0) hPx hPz
    have hs : UnsignedPauli.hermitianSign P = 1 := by
      rw [heq]; exact UnsignedPauli.hermitianSign_toPauliOp _
    rw [hs, Complex.ofReal_one, one_smul, UnsignedPauli.toMatrix]
    exact congrArg PauliOp.toMatrix heq
  · have hph : P.phase = 2 + B.phase := by linear_combination h2
    have hne : P ≠ B := fun hc ↦ by
      have h0 : (2 : ZMod 4) = 0 := by linear_combination congrArg PauliOp.phase hc - hph
      revert h0; decide
    have hs : UnsignedPauli.hermitianSign P = -1 := by
      unfold UnsignedPauli.hermitianSign; split_ifs with hc
      · exact (hne hc).elim
      · rfl
    have hPeq : P = PauliOp.negOne * B := by
      ext q
      · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
          zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
        exact hph
      · simpa only [PauliOp.xVec_mul, PauliOp.xVec_negOne, Pi.add_apply, Pi.zero_apply, zero_add]
          using congrFun hPx q
      · simpa only [PauliOp.zVec_mul, PauliOp.zVec_negOne, Pi.add_apply, Pi.zero_apply, zero_add]
          using congrFun hPz q
    rw [hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, UnsignedPauli.toMatrix]
    calc P.toMatrix = (PauliOp.negOne * B).toMatrix := congrArg PauliOp.toMatrix hPeq
      _ = -B.toMatrix := by
          rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne, Matrix.neg_mul, Matrix.one_mul]

/-! ### 3. Pauli Hamiltonians and quantum expectation values -/

/-- A **Pauli Hamiltonian** $H = \sum_{P \in \mathcal{S}} h_P P$ on qubits indexed by `ι`. -/
@[ext]
structure PauliHamiltonian (ι : Type*) [Fintype ι] where
  /-- Finite set of Pauli terms $\mathcal{S}$ in the Hamiltonian. -/
  terms : Finset (UnsignedPauli ι)
  /-- Real coefficients $h_P \in \mathbb{R}$. -/
  coeff : UnsignedPauli ι → ℝ

section HamiltonianAndExpect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace PauliHamiltonian

/-- Matrix realization $H = \sum_{P \in \mathcal{S}} h_P P$ on `ι → ZMod 2`. -/
def toMatrix (H : PauliHamiltonian ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ∑ P ∈ H.terms, (H.coeff P : ℂ) • P.toMatrix

omit [DecidableEq ι] in
theorem toMatrix_eq_sum (H : PauliHamiltonian ι) :
    H.toMatrix = ∑ P ∈ H.terms, (H.coeff P : ℂ) • P.toMatrix := by rfl

omit [DecidableEq ι] in
/-- Every Pauli Hamiltonian with real coefficients is Hermitian. -/
theorem isHermitian (H : PauliHamiltonian ι) : H.toMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, toMatrix, conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, P.toMatrix_isHermitian.eq]

/-- Ground state energy $\lambda_{\min}(H)$ of a Pauli Hamiltonian. -/
def groundEnergy (H : PauliHamiltonian ι) : ℝ :=
  PaperLib.Matrix.IsHermitian.minEigenval H.isHermitian

/-- Restrict a Hamiltonian to a subset of its terms. -/
def restrictTerms (H : PauliHamiltonian ι) (S : Finset (UnsignedPauli ι)) :
    PauliHamiltonian ι :=
  ⟨S, H.coeff⟩

omit [DecidableEq ι] in
@[simp] theorem terms_restrictTerms (H : PauliHamiltonian ι) (S : Finset (UnsignedPauli ι)) :
    (H.restrictTerms S).terms = S := by rfl

omit [DecidableEq ι] in
@[simp] theorem coeff_restrictTerms (H : PauliHamiltonian ι) (S : Finset (UnsignedPauli ι)) :
    (H.restrictTerms S).coeff = H.coeff := by rfl

omit [DecidableEq ι] in
/-- Decomposition $H = H_{\mathrm{nc}} + H_{\mathrm{c}}$ (`main.tex:113`) induced by a subset
`S_nc ⊆ H.terms`. -/
theorem toMatrix_decomp (H : PauliHamiltonian ι) {S_nc : Finset (UnsignedPauli ι)}
    (hsub : S_nc ⊆ H.terms) :
    H.toMatrix =
      (H.restrictTerms S_nc).toMatrix + (H.restrictTerms (H.terms \ S_nc)).toMatrix := by
  classical
  simp only [toMatrix, restrictTerms]
  rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]

end PauliHamiltonian

/-- Real expectation value $\mathrm{Re} \langle \psi | A | \psi \rangle$ of an operator `A`
in a pure state `ψ : QubitHilbert ι`. -/
def pureExpect (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) : ℝ :=
  (⟪ψ, A.toEuclideanLin ψ⟫_ℂ).re

theorem pureExpect_eq_re_inner (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) :
    pureExpect A ψ = (⟪ψ, A.toEuclideanLin ψ⟫_ℂ).re := by rfl

/-- Real expectation value $\mathrm{Re} \mathrm{Tr}(\rho A)$ of an operator `A` in a
density matrix `ρ`. -/
def stateExpect (A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℝ :=
  (ρ * A).trace.re

theorem stateExpect_eq_re_trace (A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    stateExpect A ρ = (ρ * A).trace.re := by rfl

/-- Expectation value in a pure state `ψ` coincides with `stateExpect` on `pureState ψ`. -/
theorem stateExpect_pureState (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) :
    stateExpect A (pureState ψ) = pureExpect A ψ := by
  rw [stateExpect, pureExpect]
  congr 1
  rw [Matrix.trace, PiLp.inner_apply]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply, RCLike.inner_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem pureExpect_add (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) :
    pureExpect (A + B) ψ = pureExpect A ψ + pureExpect B ψ := by
  simp [pureExpect, map_add, inner_add_right]

theorem pureExpect_smul_real (c : ℝ) (A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) :
    pureExpect ((c : ℂ) • A) ψ = c * pureExpect A ψ := by
  rw [pureExpect, pureExpect, map_smul, LinearMap.smul_apply, inner_smul_right,
    Complex.re_ofReal_mul]

theorem pureExpect_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) :
    pureExpect (∑ a ∈ s, f a) ψ = ∑ a ∈ s, pureExpect (f a) ψ := by
  induction s using Finset.cons_induction with
  | empty => simp [pureExpect]
  | cons a s ha ih => rw [Finset.sum_cons, pureExpect_add, ih, Finset.sum_cons]

theorem stateExpect_add (A B ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    stateExpect (A + B) ρ = stateExpect A ρ + stateExpect B ρ := by
  simp [stateExpect, mul_add, Matrix.trace_add]

theorem stateExpect_smul_real (c : ℝ) (A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    stateExpect ((c : ℂ) • A) ρ = c * stateExpect A ρ := by
  simp [stateExpect, Matrix.trace_smul]

theorem stateExpect_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    stateExpect (∑ a ∈ s, f a) ρ = ∑ a ∈ s, stateExpect (f a) ρ := by
  induction s using Finset.cons_induction with
  | empty => simp [stateExpect]
  | cons a s ha ih => rw [Finset.sum_cons, stateExpect_add, ih, Finset.sum_cons]

theorem PauliHamiltonian.stateExpect_toMatrix (H : PauliHamiltonian ι)
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    stateExpect H.toMatrix ρ = ∑ P ∈ H.terms, H.coeff P * stateExpect P.toMatrix ρ := by
  rw [PauliHamiltonian.toMatrix, stateExpect_sum]
  exact Finset.sum_congr rfl fun P _ ↦ stateExpect_smul_real _ _ _

theorem PauliHamiltonian.pureExpect_toMatrix (H : PauliHamiltonian ι) (ψ : QubitHilbert ι) :
    pureExpect H.toMatrix ψ = ∑ P ∈ H.terms, H.coeff P * pureExpect P.toMatrix ψ := by
  rw [PauliHamiltonian.toMatrix, pureExpect_sum]
  exact Finset.sum_congr rfl fun P _ ↦ pureExpect_smul_real _ _ _

private lemma toEuclideanLin_one_apply (ψ : QubitHilbert ι) :
    (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ).toEuclideanLin ψ = ψ := by
  ext x
  simp

private lemma toEuclideanLin_mul_apply (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem pureExpect_one {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    pureExpect 1 ψ = 1 := by
  rw [pureExpect, toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem stateExpect_one {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsDensityMatrix ρ) :
    stateExpect 1 ρ = 1 := by
  rw [stateExpect, Matrix.mul_one, hρ.trace_eq_one, Complex.one_re]

/-- Unitary invariance of pure-state expectation values:
`pureExpect (U * A * Uᴴ) (U ψ) = pureExpect A ψ`. -/
theorem pureExpect_conj_unitary {A U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) :
    pureExpect (U * A * Uᴴ) (U.toEuclideanLin ψ) = pureExpect A ψ := by
  have hUhU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hadj : ∀ x y : QubitHilbert ι,
      ⟪U.toEuclideanLin x, y⟫_ℂ = ⟪x, Uᴴ.toEuclideanLin y⟫_ℂ := fun x y ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
      Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [pureExpect, pureExpect]
  congr 1
  rw [hadj, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  have hmat : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc Uᴴ * (U * A * Uᴴ) * U
        = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  rw [hmat]

/-- Unitary invariance of density-matrix expectation values. -/
theorem stateExpect_conj_unitary {A U ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ) :
    stateExpect (U * A * Uᴴ) (U * ρ * Uᴴ) = stateExpect A ρ := by
  have hUhU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [stateExpect, stateExpect]
  congr 1
  calc (U * ρ * Uᴴ * (U * A * Uᴴ)).trace
      = (U * ρ * (Uᴴ * U) * A * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (U * ρ * A * Uᴴ).trace := by rw [hUhU, Matrix.mul_one]
    _ = (Uᴴ * (U * ρ * A)).trace := Matrix.trace_mul_comm (U * ρ * A) Uᴴ
    _ = ((Uᴴ * U) * (ρ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * A).trace := by rw [hUhU, Matrix.one_mul]

/-- Pure expectation value of a unit vector equals its Rayleigh quotient. -/
theorem pureExpect_eq_rayleighQuot {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    pureExpect A ψ = PaperLib.Matrix.IsHermitian.rayleighQuot (𝕜 := ℂ) hA ψ :=
  (PaperLib.Matrix.IsHermitian.rayleighQuot_of_norm_eq_one (𝕜 := ℂ) hA hψ).symm

/-- **Variational lower bound (pure states)**: `minEigenval hA ≤ pureExpect A ψ` for unit `ψ`. -/
theorem minEigenval_le_pureExpect {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    PaperLib.Matrix.IsHermitian.minEigenval hA ≤ pureExpect A ψ := by
  have h := PaperLib.Matrix.IsHermitian.minEigenval_mul_sq_norm_le_re_inner hA ψ
  rw [hψ, one_pow, mul_one] at h
  exact h

theorem PauliHamiltonian.groundEnergy_le_pureExpect (H : PauliHamiltonian ι)
    {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    H.groundEnergy ≤ pureExpect H.toMatrix ψ :=
  minEigenval_le_pureExpect H.isHermitian hψ

/-- Every Pauli Hamiltonian attains its ground energy `H.groundEnergy` on some unit pure state. -/
theorem PauliHamiltonian.exists_unit_pureExpect_eq_groundEnergy (H : PauliHamiltonian ι) :
    ∃ ψ : QubitHilbert ι, ‖ψ‖ = 1 ∧ pureExpect H.toMatrix ψ = H.groundEnergy := by
  obtain ⟨ψ, hψ_norm, hψ_eig, _⟩ :=
    PaperLib.Matrix.IsHermitian.exists_unit_eigenvector_minEigenval (𝕜 := ℂ) H.isHermitian
  refine ⟨ψ, hψ_norm, ?_⟩
  rw [pureExpect_eq_re_inner, show H.toMatrix.toEuclideanLin ψ = (H.groundEnergy : ℂ) • ψ by
    simpa [PauliHamiltonian.groundEnergy, Complex.real_smul] using hψ_eig,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hψ_norm]
  simp

/-- **Variational upper bound (pure states)**: `pureExpect A ψ ≤ maxEigenval hA` for unit `ψ`. -/
theorem pureExpect_le_maxEigenval {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    pureExpect A ψ ≤ PaperLib.Matrix.IsHermitian.maxEigenval hA := by
  have h := PaperLib.Matrix.IsHermitian.re_inner_le_maxEigenval_mul_sq_norm hA ψ
  rw [hψ, one_pow, mul_one] at h
  exact h

private lemma star_eigenvectorUnitary_mul_mul_apply
    {A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hA : A.IsHermitian) (i : ι → ZMod 2) :
    (star hA.eigenvectorUnitary.val * ρ * hA.eigenvectorUnitary.val) i i =
      ⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Complex.star_def,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hx : (hA.eigenvectorBasis i).ofLp x = hA.eigenvectorUnitary.val x i :=
    (hA.eigenvectorUnitary_apply x i).symm
  have hy : (hA.eigenvectorBasis i).ofLp y = hA.eigenvectorUnitary.val y i :=
    (hA.eigenvectorUnitary_apply y i).symm
  rw [hx, hy]; ring

/-- Spectral expansion of `(ρ * A).trace` in the eigenbasis of a Hermitian matrix `A`. -/
private theorem trace_mul_isHermitian_eq_sum_eigenvalues
    {A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hA : A.IsHermitian) :
    (ρ * A).trace =
      ∑ i : ι → ZMod 2, (hA.eigenvalues i : ℂ) *
        ⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ := by
  set U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := hA.eigenvectorUnitary.val
  have hAeq : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have htr :
      (ρ * A).trace =
        (star U * ρ * U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
    have h1 : (ρ * A).trace =
        (ρ * (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U)).trace :=
      congrArg (fun M ↦ (ρ * M).trace) hAeq
    have h2 : ρ * (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) =
        (ρ * U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * star U := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.trace_mul_comm]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  rw [mul_comm, star_eigenvectorUnitary_mul_mul_apply (ρ := ρ) hA i]

/-- Trace of `ρ` equals the sum of its diagonal matrix elements in `hA.eigenvectorBasis`. -/
private theorem trace_eq_sum_inner_eigenvectorBasis
    {A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hA : A.IsHermitian) :
    ρ.trace =
      ∑ i : ι → ZMod 2,
        ⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ := by
  set U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := hA.eigenvectorUnitary.val
  have hU_inv' : U * star U = 1 := by simp [U]
  have htr : ρ.trace = (star U * ρ * U).trace := by
    rw [Matrix.trace_mul_comm (star U * ρ) U, ← Matrix.mul_assoc, hU_inv', Matrix.one_mul]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply]
  exact star_eigenvectorUnitary_mul_mul_apply (ρ := ρ) hA i

private lemma inner_posSemidef_re_nonneg {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hρ : ρ.PosSemidef) (v : QubitHilbert ι) :
    0 ≤ (⟪v, ρ.toEuclideanLin v⟫_ℂ).re := by
  let f : (ι → ZMod 2) →₀ ℂ := Finsupp.equivFunOnFinite.symm v.ofLp
  have hf : ∀ x, f x = v.ofLp x := fun _ ↦ rfl
  have hq := hρ.2 f
  have heq :
      ⟪v, ρ.toEuclideanLin v⟫_ℂ =
        f.sum fun x vx ↦ f.sum fun y vy ↦ star vx * ρ x y * vy := by
    rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    simp only [hf, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Complex.star_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [heq]
  exact (Complex.le_def.mp hq).1

/-- **Variational lower bound (density matrices)**: `minEigenval hA ≤ stateExpect A ρ` for every
Hermitian matrix `A` and density matrix `ρ`. -/
theorem minEigenval_le_stateExpect {A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (hρ : IsDensityMatrix ρ) :
    PaperLib.Matrix.IsHermitian.minEigenval hA ≤ stateExpect A ρ := by
  rw [stateExpect, trace_mul_isHermitian_eq_sum_eigenvalues hA, Complex.re_sum]
  have htr1 : ∑ i : ι → ZMod 2,
      (⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re = 1 := by
    have h := congrArg Complex.re (trace_eq_sum_inner_eigenvectorBasis (ρ := ρ) hA)
    rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at h; exact h.symm
  rw [← mul_one (PaperLib.Matrix.IsHermitian.minEigenval hA), ← htr1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (PaperLib.Matrix.IsHermitian.minEigenval_le_eigenvalues hA i)
    (inner_posSemidef_re_nonneg hρ.posSemidef _)

theorem PauliHamiltonian.groundEnergy_le_stateExpect (H : PauliHamiltonian ι)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsDensityMatrix ρ) :
    H.groundEnergy ≤ stateExpect H.toMatrix ρ :=
  minEigenval_le_stateExpect H.isHermitian hρ

/-- **Variational upper bound (density matrices)**: `stateExpect A ρ ≤ maxEigenval hA` for every
Hermitian matrix `A` and density matrix `ρ`. -/
theorem stateExpect_le_maxEigenval {A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (hρ : IsDensityMatrix ρ) :
    stateExpect A ρ ≤ PaperLib.Matrix.IsHermitian.maxEigenval hA := by
  rw [stateExpect, trace_mul_isHermitian_eq_sum_eigenvalues hA, Complex.re_sum]
  have htr1 : ∑ i : ι → ZMod 2,
      (⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re = 1 := by
    have h := congrArg Complex.re (trace_eq_sum_inner_eigenvectorBasis (ρ := ρ) hA)
    rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at h
    exact h.symm
  calc ∑ i : ι → ZMod 2,
          ((hA.eigenvalues i : ℂ) *
            ⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re
      ≤ ∑ i : ι → ZMod 2, PaperLib.Matrix.IsHermitian.maxEigenval hA *
          (⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_right
          (PaperLib.Matrix.IsHermitian.eigenvalues_le_maxEigenval hA i)
          (inner_posSemidef_re_nonneg hρ.posSemidef _)
    _ = PaperLib.Matrix.IsHermitian.maxEigenval hA *
          ∑ i : ι → ZMod 2,
            (⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ).re := by
        rw [Finset.mul_sum]
    _ = PaperLib.Matrix.IsHermitian.maxEigenval hA := by rw [htr1, mul_one]

/-- Every eigenvalue of a Hermitian involution (`A * A = 1`) is `+1` or `-1`. -/
theorem isHermitian_involution_eigenvalues_mem {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (hsq : A * A = 1) (x : ι → ZMod 2) :
    hA.eigenvalues x = 1 ∨ hA.eigenvalues x = -1 := by
  have hv : A *ᵥ (hA.eigenvectorBasis x).ofLp =
      (hA.eigenvalues x : ℂ) • (hA.eigenvectorBasis x).ofLp := by
    have h := hA.mulVec_eigenvectorBasis x
    ext k
    have hk := congrFun h k
    simpa [Complex.real_smul] using hk
  have hne : (hA.eigenvectorBasis x).ofLp ≠ 0 := by
    intro h0
    have h1 : ‖hA.eigenvectorBasis x‖ = 1 := hA.eigenvectorBasis.orthonormal.1 x
    have hzero : hA.eigenvectorBasis x = 0 := by ext k; exact congrFun h0 k
    rw [hzero, norm_zero] at h1; norm_num at h1
  have h2 : A *ᵥ (A *ᵥ (hA.eigenvectorBasis x).ofLp) =
      ((hA.eigenvalues x : ℂ) * (hA.eigenvalues x : ℂ)) • (hA.eigenvectorBasis x).ofLp := by
    rw [hv, Matrix.mulVec_smul, hv, smul_smul]
  rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec] at h2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk_eq := congrFun h2 k
  simp only [Pi.smul_apply, smul_eq_mul] at hk_eq
  have hsq_c : (hA.eigenvalues x : ℂ) * (hA.eigenvalues x : ℂ) = 1 := by
    have : ((hA.eigenvalues x : ℂ) * (hA.eigenvalues x : ℂ) - 1) *
        (hA.eigenvectorBasis x).ofLp k = 0 := by
      linear_combination -hk_eq
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact (hk h).elim
  have hsq_r : hA.eigenvalues x * hA.eigenvalues x = 1 := by
    exact_mod_cast hsq_c
  rcases mul_eq_zero.mp (show (hA.eigenvalues x - 1) * (hA.eigenvalues x + 1) = 0 by
    linear_combination hsq_r) with h | h
  · left; linarith
  · right; linarith

/-- Every expectation value of a Hermitian involution in a density matrix lies in `[-1, 1]`. -/
theorem abs_stateExpect_le_one_of_sq_eq_one {A ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (hsq : A * A = 1) (hρ : IsDensityMatrix ρ) :
    |stateExpect A ρ| ≤ 1 := by
  have hlo : -1 ≤ PaperLib.Matrix.IsHermitian.minEigenval hA := by
    rw [PaperLib.Matrix.IsHermitian.minEigenval_eq_inf']
    refine Finset.le_inf' _ _ fun x _ ↦ ?_
    rcases isHermitian_involution_eigenvalues_mem hA hsq x with h | h <;> linarith
  have hhi : PaperLib.Matrix.IsHermitian.maxEigenval hA ≤ 1 := by
    rw [PaperLib.Matrix.IsHermitian.maxEigenval_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    rcases isHermitian_involution_eigenvalues_mem hA hsq x with h | h <;> linarith
  rw [abs_le]
  exact ⟨hlo.trans (minEigenval_le_stateExpect hA hρ),
    (stateExpect_le_maxEigenval hA hρ).trans hhi⟩

/-- Every expectation value of a Hermitian involution in a unit pure state lies in `[-1, 1]`. -/
theorem abs_pureExpect_le_one_of_sq_eq_one {A : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hA : A.IsHermitian) (hsq : A * A = 1) {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    |pureExpect A ψ| ≤ 1 := by
  rw [← stateExpect_pureState]
  exact abs_stateExpect_le_one_of_sq_eq_one hA hsq (isDensityMatrix_pureState hψ)

end HamiltonianAndExpect

/-! ### 4. Lemma 1 (`\label{blochball}`, `main.tex:447-452`) -/

section BlochBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real linear combination $\mathcal{A} = \sum_{i=1}^N a_i P_i$ of Pauli operators (`main.tex:145`,
`main.tex:450`). -/
def rotatedAnticommutingOp {N : ℕ} (P : Fin N → UnsignedPauli ι) (a : Fin N → ℝ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ∑ i : Fin N, (a i : ℂ) • (P i).toMatrix

omit [DecidableEq ι] in
theorem rotatedAnticommutingOp_eq_sum {N : ℕ} (P : Fin N → UnsignedPauli ι) (a : Fin N → ℝ) :
    rotatedAnticommutingOp P a = ∑ i : Fin N, (a i : ℂ) • (P i).toMatrix := by rfl

omit [DecidableEq ι] in
/-- `rotatedAnticommutingOp P a` is Hermitian for any real vector `a`. -/
theorem rotatedAnticommutingOp_isHermitian {N : ℕ} (P : Fin N → UnsignedPauli ι)
    (a : Fin N → ℝ) : (rotatedAnticommutingOp P a).IsHermitian := by
  rw [Matrix.IsHermitian, rotatedAnticommutingOp, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (P i).toMatrix_isHermitian.eq]

/-- For pairwise anticommuting Pauli operators `P`, `(∑ a_i P_i)^2 = (∑ a_i^2) • 1`. -/
theorem rotatedAnticommutingOp_mul_self {N : ℕ} {P : Fin N → UnsignedPauli ι}
    (hanti : Pairwise fun i j ↦ ¬ (P i).commutes (P j)) (a : Fin N → ℝ) :
    rotatedAnticommutingOp P a * rotatedAnticommutingOp P a =
      ((∑ i : Fin N, a i ^ 2 : ℝ) : ℂ) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  set M := rotatedAnticommutingOp P a
  have h1 : M * M =
      ∑ i : Fin N, ∑ j : Fin N, ((a i * a j : ℝ) : ℂ) • ((P i).toMatrix * (P j).toMatrix) := by
    dsimp only [M, rotatedAnticommutingOp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  have h2 : M * M =
      ∑ i : Fin N, ∑ j : Fin N, ((a i * a j : ℝ) : ℂ) • ((P j).toMatrix * (P i).toMatrix) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (a j) (a i)]
  have hdouble : M * M + M * M =
      (2 : ℂ) • (((∑ i : Fin N, a i ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) := by
    conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, ((a i * a j : ℝ) : ℂ) • ((P i).toMatrix * (P j).toMatrix)) +
          (∑ j : Fin N, ((a i * a j : ℝ) : ℂ) • ((P j).toMatrix * (P i).toMatrix)) =
          ((a i ^ 2 : ℝ) : ℂ) • ((2 : ℂ) • (1 : Matrix _ _ ℂ)) := fun i ↦ by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i]
      · rw [(P i).toMatrix_mul_self, ← sq, ← smul_add, two_smul]
      · intro j _ hji
        have hneg : (P i).toMatrix * (P j).toMatrix = -((P j).toMatrix * (P i).toMatrix) :=
          (UnsignedPauli.not_commutes_iff_toMatrix_anticommute).mp (hanti hji.symm)
        rw [hneg, smul_neg, neg_add_cancel]
      · intro hc; exact (hc (Finset.mem_univ i)).elim
    simp_rw [hinner]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, smul_comm]
  calc M * M = (2⁻¹ : ℂ) • (M * M + M * M) := by
        rw [← two_smul ℂ (M * M), smul_smul]; norm_num
    _ = ((∑ i : Fin N, a i ^ 2 : ℝ) : ℂ) • 1 := by rw [hdouble, smul_smul]; norm_num

/-- **Lemma 1 (`\label{blochball}`, part 1, `main.tex:447-450`)**: for pairwise anticommuting
Pauli operators $P_1, \dots, P_N$ and any unit vector $\vec{a} \in \mathbb{R}^N$, the operator
$\mathcal{A} = \sum_{i=1}^N a_i P_i$ squares to $I$, so every eigenvalue of $\mathcal{A}$ is
$\pm 1$; moreover, if every $P_i \neq I$ (automatic for $N \ge 2$), both $+1$ and $-1$ occur as
eigenvalues. -/
theorem blochball_eigenvalues {N : ℕ} {P : Fin N → UnsignedPauli ι}
    (hanti : Pairwise fun i j ↦ ¬ (P i).commutes (P j))
    {a : Fin N → ℝ} (ha : ∑ i : Fin N, a i ^ 2 = 1) :
    (∀ x, (rotatedAnticommutingOp_isHermitian P a).eigenvalues x = 1 ∨
      (rotatedAnticommutingOp_isHermitian P a).eigenvalues x = -1) ∧
    ((∀ i, P i ≠ 1) →
      (∃ x, (rotatedAnticommutingOp_isHermitian P a).eigenvalues x = 1) ∧
      (∃ x, (rotatedAnticommutingOp_isHermitian P a).eigenvalues x = -1)) := by
  have hA := rotatedAnticommutingOp_isHermitian P a
  have hsq : rotatedAnticommutingOp P a * rotatedAnticommutingOp P a = 1 := by
    rw [rotatedAnticommutingOp_mul_self hanti a, ha, Complex.ofReal_one, one_smul]
  have hmem : ∀ x, hA.eigenvalues x = 1 ∨ hA.eigenvalues x = -1 :=
    isHermitian_involution_eigenvalues_mem hA hsq
  refine ⟨hmem, fun hne1 ↦ ?_⟩
  have htr : (rotatedAnticommutingOp P a).trace = 0 := by
    rw [rotatedAnticommutingOp, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.trace_smul, (P i).trace_toMatrix]
    simp only [hne1 i, ↓reduceIte, smul_zero]
  have hsum_eig : ∑ x : ι → ZMod 2, hA.eigenvalues x = 0 := by
    have htr_eig := hA.trace_eq_sum_eigenvalues
    rw [htr] at htr_eig
    have hre := congrArg Complex.re htr_eig
    simpa [Complex.re_sum] using hre.symm
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → ZMod 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι → ZMod 2)
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ x, hA.eigenvalues x = -1 := fun x ↦ (hmem x).resolve_left (hno x)
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one] at hsum_eig
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ x, hA.eigenvalues x = 1 := fun x ↦ (hmem x).resolve_right (hno x)
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_eig
    linarith

/-- **Lemma 1 (`\label{blochball}`, part 2, density matrices, `main.tex:451`)**: for any
pairwise anticommuting set of Pauli operators $P_1, \dots, P_N$ and any quantum state (density
matrix) $\rho$, $\sum_{i=1}^N \langle P_i \rangle_\rho^2 \le 1$. -/
theorem blochball_mixed {N : ℕ} {P : Fin N → UnsignedPauli ι}
    (hanti : Pairwise fun i j ↦ ¬ (P i).commutes (P j))
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ i : Fin N, stateExpect (P i).toMatrix ρ ^ 2 ≤ 1 := by
  set v : Fin N → ℝ := fun i ↦ stateExpect (P i).toMatrix ρ
  set S : ℝ := ∑ i : Fin N, v i ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    set r : ℝ := Real.sqrt S
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
    have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_nonneg
    set a : Fin N → ℝ := fun i ↦ v i / r
    have ha_unit : ∑ i : Fin N, a i ^ 2 = 1 := by
      have : ∑ i : Fin N, (v i / r) ^ 2 = S / r ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]; rfl
      rw [this, hr_sq, div_self hS0]
    have hsq : rotatedAnticommutingOp P a * rotatedAnticommutingOp P a = 1 := by
      rw [rotatedAnticommutingOp_mul_self hanti a, ha_unit, Complex.ofReal_one, one_smul]
    have hle := abs_stateExpect_le_one_of_sq_eq_one
      (rotatedAnticommutingOp_isHermitian P a) hsq hρ
    have hexp : stateExpect (rotatedAnticommutingOp P a) ρ = r := by
      rw [rotatedAnticommutingOp, stateExpect_sum]
      calc ∑ i : Fin N, stateExpect ((a i : ℂ) • (P i).toMatrix) ρ
          = ∑ i : Fin N, (v i / r) * v i := by
            refine Finset.sum_congr rfl fun i _ ↦ stateExpect_smul_real _ _ _
        _ = (∑ i : Fin N, v i ^ 2) / r := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = r := by
            change S / r = r
            rw [← hr_sq, sq, mul_div_cancel_right₀ r hr_pos.ne']
    rw [hexp, abs_of_pos hr_pos] at hle
    have : r ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hr_pos.le hle 2
    linarith

/-- **Lemma 1 (`\label{blochball}`, part 2, pure states, `main.tex:451`)**: for any pairwise
anticommuting set of Pauli operators $P_1, \dots, P_N$ and any unit pure state $|\psi\rangle$,
$\sum_{i=1}^N \langle \psi | P_i | \psi \rangle^2 \le 1$. -/
theorem blochball_pure {N : ℕ} {P : Fin N → UnsignedPauli ι}
    (hanti : Pairwise fun i j ↦ ¬ (P i).commutes (P j))
    {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    ∑ i : Fin N, pureExpect (P i).toMatrix ψ ^ 2 ≤ 1 := by
  simp_rw [← stateExpect_pureState]
  exact blochball_mixed hanti (isDensityMatrix_pureState hψ)

/-- Equivalence (`main.tex:148`): for a unit vector $\vec{r}$ and density matrix $\rho$,
$\langle \mathcal{A} \rangle_\rho = 1$ iff $\langle P_i \rangle_\rho = r_i$ for all $i$. -/
theorem stateExpect_rotatedAnticommutingOp_eq_one_iff {N : ℕ} {P : Fin N → UnsignedPauli ι}
    (hanti : Pairwise fun i j ↦ ¬ (P i).commutes (P j))
    {r : Fin N → ℝ} (hr : ∑ i : Fin N, r i ^ 2 = 1)
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hρ : IsDensityMatrix ρ) :
    stateExpect (rotatedAnticommutingOp P r) ρ = 1 ↔
      ∀ i : Fin N, stateExpect (P i).toMatrix ρ = r i := by
  have hexp : stateExpect (rotatedAnticommutingOp P r) ρ =
      ∑ i : Fin N, r i * stateExpect (P i).toMatrix ρ := by
    rw [rotatedAnticommutingOp, stateExpect_sum]
    exact Finset.sum_congr rfl fun i _ ↦ stateExpect_smul_real _ _ _
  rw [hexp]
  constructor
  · intro h1
    have hball := blochball_mixed hanti hρ
    have hsum_sq : ∑ i : Fin N, (stateExpect (P i).toMatrix ρ - r i) ^ 2 ≤ 0 := by
      have hexpand : ∑ i : Fin N, (stateExpect (P i).toMatrix ρ - r i) ^ 2 =
          (∑ i : Fin N, stateExpect (P i).toMatrix ρ ^ 2) -
            2 * (∑ i : Fin N, r i * stateExpect (P i).toMatrix ρ) +
            (∑ i : Fin N, r i ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hsum_eq : ∑ i : Fin N, (stateExpect (P i).toMatrix ρ - r i) ^ 2 = 0 :=
      le_antisymm hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum_eq i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro hall
    calc ∑ i : Fin N, r i * stateExpect (P i).toMatrix ρ
        = ∑ i : Fin N, r i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hall i, sq]
      _ = 1 := hr

/-- Equivalence (`main.tex:148`) for pure states $|\psi\rangle$:
$\langle \psi | \mathcal{A} | \psi \rangle = 1$ iff $\langle \psi | P_i | \psi \rangle = r_i$
for all $i$. -/
theorem pureExpect_rotatedAnticommutingOp_eq_one_iff {N : ℕ} {P : Fin N → UnsignedPauli ι}
    (hanti : Pairwise fun i j ↦ ¬ (P i).commutes (P j))
    {r : Fin N → ℝ} (hr : ∑ i : Fin N, r i ^ 2 = 1)
    {ψ : QubitHilbert ι} (hψ : ‖ψ‖ = 1) :
    pureExpect (rotatedAnticommutingOp P r) ψ = 1 ↔
      ∀ i : Fin N, pureExpect (P i).toMatrix ψ = r i := by
  simp_rw [← stateExpect_pureState]
  exact stateExpect_rotatedAnticommutingOp_eq_one_iff hanti hr (isDensityMatrix_pureState hψ)

end BlochBall

end Papers.arxiv_2011_10027
