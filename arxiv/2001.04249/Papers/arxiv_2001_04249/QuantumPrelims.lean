module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Haider, Syed Asad Raza Kazmi, "An
   extended quantum process algebra (eQPAlg) approach for distributed quantum systems",
   arXiv:2001.04249, https://arxiv.org/abs/2001.04249. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Mechanics Preliminaries and Multi-Qubit Register Operations

Formalizes Section 2 (Preliminaries, `main.tex:99-278`) of Haider & Kazmi,
*An Extended Quantum Process Algebra (eQPAlg) Approach For Distributed Quantum Systems*
(`arXiv:2001.04249`), together with finite-register density-matrix operations needed for
Sections 3–5.

Upstream carriers from `CslibFrontier` (`Cslib.Quantum.IsDensityMatrix`, `pureState`,
`partialTraceLeft`, `partialTraceRight`, `bell`, `ket`, `prodState`, `pauliX`, `pauliZ`,
`Gate.hadamardMatrix`, `Gate.cnotMatrix`, `POVM`) are reused directly.

## Main definitions

- `ket0`, `ket1`, `ketPlus`, `ketMinus`, `ketAlpha11`: computational, Hadamard, and Bell states.
- `phaseShiftMatrix`, `pauliI`, `pauliY`, `pauliYPaper`: single-qubit phase-shift and Pauli gates.
- `MeasurementOps`: Kraus-complete quantum measurement operator family (`∑ m, M_m† M_m = I`).
- `splitOneEquiv`, `splitTwoEquiv`, `insertQubitEquiv`: canonical register-splitting equivalences.
- `applyGate1`, `applyGate2`, `embedState1`, `embedState2`, `adjoinQubit`, `traceOutQubit`,
  `projectQubit`: multi-qubit density-matrix operations on a finite qubit register `q : Finset Var`.

## Main results

- `hadamardMatrix_conj_ket1`: `H |1⟩⟨1| H† = |-⟩⟨-|`.
- `cnotMatrix_conj_ketMinus_ket1`: `CNOT (|-⟩⟨-| ⊗ |1⟩⟨1|) CNOT† = |α₁₁⟩⟨α₁₁|`.
- `ketAlpha11_not_separable`, `bell_not_separable`: entanglement of `|α₁₁⟩` and `|Φ⁺⟩`.
- `applyGate1_conj_embedState1`, `applyGate2_conj_embedState2`: local gate action on factored
  multi-qubit density matrices.
- `isDensityMatrix_adjoinQubit`, `isDensityMatrix_traceOutQubit`, `isDensityMatrix_projectQubit`:
  density-matrix preservation for qubit adjoining, partial trace, and projective measurement.
-/

public section

namespace Papers.arxiv_2001_04249

open Matrix Finset Cslib.Quantum Cslib.Quantum.Gate
open scoped Kronecker ComplexOrder

/-! ### Standard Qubit States and Gates (Section 2, `main.tex:105-278`) -/

/-- Computational basis state `|0⟩` in `ℂ²`. -/
noncomputable abbrev ket0 : EuclideanSpace ℂ Bool := ket false

/-- Computational basis state `|1⟩` in `ℂ²`. -/
noncomputable abbrev ket1 : EuclideanSpace ℂ Bool := ket true

/-- Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun b => if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Entangled Bell state `|α₁₁⟩ = (|01⟩ - |10⟩) / √2` (also written `|Ψ⁻⟩`, `main.tex:700`). -/
noncomputable def ketAlpha11 : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (false, true) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    | (true, false) => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    | _ => 0

@[simp] theorem ketPlus_apply (b : Bool) :
    ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

@[simp] theorem ketMinus_apply (b : Bool) :
    ketMinus.ofLp b =
      if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

@[simp] theorem ketAlpha11_apply (p : Bool × Bool) :
    ketAlpha11.ofLp p =
      match p with
      | (false, true) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | (true, false) => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | _ => 0 := by rfl

private theorem inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `|+⟩` is a unit vector. -/
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ketPlus_apply, Complex.norm_real]
  nlinarith [norm_nonneg ketPlus]

/-- `|-⟩` is a unit vector. -/
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ketMinus_apply, Complex.norm_real]
    norm_num
  nlinarith [norm_nonneg ketMinus]

/-- `|α₁₁⟩ = (|01⟩ - |10⟩) / √2` is a unit vector. -/
theorem norm_ketAlpha11 : ‖ketAlpha11‖ = 1 := by
  have hsq : ‖ketAlpha11‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [ketAlpha11_apply, Complex.norm_real]
    norm_num
  nlinarith [norm_nonneg ketAlpha11]

/-- Pure-state density matrix `|1⟩⟨1|` is a density matrix. -/
theorem isDensityMatrix_ket1 : IsDensityMatrix (pureState ket1) :=
  isDensityMatrix_pureState (norm_ket true)

/-- Pure-state density matrix `|0⟩⟨0|` is a density matrix. -/
theorem isDensityMatrix_ket0 : IsDensityMatrix (pureState ket0) :=
  isDensityMatrix_pureState (norm_ket false)

/-- Pure-state density matrix `|-⟩⟨-|` is a density matrix. -/
theorem isDensityMatrix_ketMinus : IsDensityMatrix (pureState ketMinus) :=
  isDensityMatrix_pureState norm_ketMinus

/-- Pure-state density matrix `|α₁₁⟩⟨α₁₁|` is a density matrix. -/
theorem isDensityMatrix_ketAlpha11 : IsDensityMatrix (pureState ketAlpha11) :=
  isDensityMatrix_pureState norm_ketAlpha11

/-- Identity Pauli operator `σ₀ = I` on a single qubit (`main.tex:239`). -/
def pauliI : Matrix Bool Bool ℂ := 1

/-- Standard Pauli `Y = [[0, -i], [i, 0]]` operator on a single qubit. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    match b, c with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Pauli `Y` with the sign convention stated in `main.tex:249` (`Y|0⟩ = -i|1⟩`, `Y|1⟩ = i|0⟩`). -/
def pauliYPaper : Matrix Bool Bool ℂ := -pauliY

/-- Phase-shift gate `R_φ = diag(1, e^{iφ})` (`main.tex:225-235`). -/
noncomputable def phaseShiftMatrix (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    if b = c then (if b then Complex.exp (Complex.I * φ) else 1) else 0

@[simp] theorem pauliY_apply (b c : Bool) :
    pauliY b c =
      match b, c with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0 := by rfl

@[simp] theorem pauliYPaper_apply (b c : Bool) :
    pauliYPaper b c =
      match b, c with
      | false, true => Complex.I
      | true, false => -Complex.I
      | _, _ => 0 := by
  cases b <;> cases c <;> simp [pauliYPaper, pauliY]

@[simp] theorem phaseShiftMatrix_apply (φ : ℝ) (b c : Bool) :
    phaseShiftMatrix φ b c =
      if b = c then (if b then Complex.exp (Complex.I * φ) else 1) else 0 := by rfl

/-- Standard Pauli `Y` is Hermitian (`main.tex:262`). -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, pauliY]

/-- Paper-convention Pauli `Y` (`main.tex:249`) is Hermitian (`main.tex:262`). -/
theorem pauliYPaper_isHermitian : pauliYPaper.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, pauliYPaper, pauliY]

/-- Standard Pauli `Y` satisfies `Y * Y = 1`. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY]

/-- Paper-convention Pauli `Y` satisfies `Y_p * Y_p = 1`. -/
theorem pauliYPaper_mul_self : pauliYPaper * pauliYPaper = 1 := by
  simp [pauliYPaper, pauliY_mul_self]

/-- Standard Pauli `Y` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Paper-convention Pauli `Y` is unitary. -/
theorem pauliYPaper_mem_unitaryGroup : pauliYPaper ∈ unitaryGroup Bool ℂ :=
  pauliYPaper_isHermitian.mem_unitaryGroup_of_mul_self pauliYPaper_mul_self

/-- Action of `pauliYPaper` matches `main.tex:249`: `Y|0⟩ = -i|1⟩`. -/
theorem pauliYPaper_mulVec_ket0 :
    pauliYPaper *ᵥ ket0.ofLp = (-Complex.I) • ket1.ofLp := by
  funext b
  cases b <;> simp [mulVec, dotProduct, ket0, ket1, ket_apply, pauliYPaper]

/-- Action of `pauliYPaper` on `|1⟩` matches `main.tex:249`: `Y|1⟩ = i|0⟩`. -/
theorem pauliYPaper_mulVec_ket1 :
    pauliYPaper *ᵥ ket1.ofLp = Complex.I • ket0.ofLp := by
  funext b
  cases b <;> simp [mulVec, dotProduct, ket0, ket1, ket_apply, pauliYPaper]

/-- Phase-shift gate `R_φ` is unitary for every `φ : ℝ` (`main.tex:225-235`). -/
theorem phaseShiftMatrix_mem_unitaryGroup (φ : ℝ) :
    phaseShiftMatrix φ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff']
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, phaseShiftMatrix, ← Complex.exp_conj, ← Complex.exp_add]

/-- Phase-shift at `φ = π` is Pauli `Z` (`main.tex:235`). -/
theorem phaseShiftMatrix_pi : phaseShiftMatrix Real.pi = pauliZ := by
  ext b c
  cases b <;> cases c <;>
    simp [phaseShiftMatrix, pauliZ_apply, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]

/-- Hadamard maps `|0⟩` to `|+⟩` (`main.tex:203`). -/
theorem hadamardMatrix_mulVec_ket0 : hadamardMatrix *ᵥ ket0.ofLp = ketPlus.ofLp := by
  funext b
  cases b <;> simp [hadamardMatrix_mulVec, ket0, ket_apply, ketPlus_apply]

/-- Hadamard maps `|1⟩` to `|-⟩` (`main.tex:203`). -/
theorem hadamardMatrix_mulVec_ket1 : hadamardMatrix *ᵥ ket1.ofLp = ketMinus.ofLp := by
  funext b
  cases b <;> simp [hadamardMatrix_mulVec, ket1, ket_apply, ketMinus_apply]

/-- Pure-state conjugation by any matrix `U` satisfies `U |ψ⟩⟨ψ| U† = |Uψ⟩⟨Uψ|`. -/
theorem conj_pureState {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    U * pureState ψ * Uᴴ = pureState (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, mulVec, dotProduct,
    star_sum, star_mul']
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Kronecker product of two pure-state density matrices is the pure state of their tensor
product. -/
theorem pureState_prodState {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    pureState (prodState ψ φ) = pureState ψ ⊗ₖ pureState φ := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
  ring

/-- Hadamard conjugation maps `|1⟩⟨1|` to `|-⟩⟨-|` (`main.tex:671`). -/
theorem hadamardMatrix_conj_ket1 :
    hadamardMatrix * pureState ket1 * hadamardMatrixᴴ = pureState ketMinus := by
  rw [conj_pureState, hadamardMatrix_mulVec_ket1]

/-- CNOT maps `|-⟩ ⊗ |1⟩` to the Bell state `|α₁₁⟩ = (|01⟩ - |10⟩) / √2` (`main.tex:700`). -/
theorem cnotMatrix_mulVec_ketMinus_ket1 :
    cnotMatrix *ᵥ (prodState ketMinus ket1).ofLp = ketAlpha11.ofLp := by
  funext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [cnotMatrix_mulVec, prodState_apply, ketMinus_apply, ket1, ket_apply, ketAlpha11_apply]

/-- CNOT conjugation maps `|-⟩⟨-| ⊗ |1⟩⟨1|` to `|α₁₁⟩⟨α₁₁|` (`main.tex:685,700`). -/
theorem cnotMatrix_conj_ketMinus_ket1 :
    cnotMatrix * (pureState ketMinus ⊗ₖ pureState ket1) * cnotMatrixᴴ = pureState ketAlpha11 := by
  rw [← pureState_prodState, conj_pureState, cnotMatrix_mulVec_ketMinus_ket1]

/-! ### Entanglement and Separability Properties -/

/-- A bipartite pure state `Ψ` is separable if it factors as `prodState u v`. -/
def IsSeparablePure {ι κ : Type*} (Ψ : EuclideanSpace ℂ (ι × κ)) : Prop :=
  ∃ u : EuclideanSpace ℂ ι, ∃ v : EuclideanSpace ℂ κ, prodState u v = Ψ

/-- The pre-CNOT state `|-⟩ ⊗ |1⟩` in Theorem `T₃` (`main.tex:705`) is separable. -/
theorem isSeparablePure_ketMinus_ket1 : IsSeparablePure (prodState ketMinus ket1) :=
  ⟨ketMinus, ket1, rfl⟩

/-- The Bell state `|α₁₁⟩ = (|01⟩ - |10⟩) / √2` is entangled (not separable, `main.tex:705`). -/
theorem ketAlpha11_not_separable : ¬ IsSeparablePure ketAlpha11 := by
  rintro ⟨u, v, huv⟩
  have h00 : u.ofLp false * v.ofLp false = 0 := by
    have := congrArg (fun w : EuclideanSpace ℂ (Bool × Bool) => w.ofLp (false, false)) huv
    simpa [prodState_apply, ketAlpha11_apply] using this
  have h01 : u.ofLp false * v.ofLp true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have := congrArg (fun w : EuclideanSpace ℂ (Bool × Bool) => w.ofLp (false, true)) huv
    simpa [prodState_apply, ketAlpha11_apply] using this
  have h10 : u.ofLp true * v.ofLp false = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have := congrArg (fun w : EuclideanSpace ℂ (Bool × Bool) => w.ofLp (true, false)) huv
    simpa [prodState_apply, ketAlpha11_apply] using this
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  rcases mul_eq_zero.mp h00 with hu | hv
  · rw [hu, zero_mul] at h01; exact hne h01.symm
  · rw [hv, mul_zero] at h10; exact neg_ne_zero.mpr hne h10.symm

/-- The Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` is entangled (not separable). -/
theorem bell_not_separable : ¬ IsSeparablePure bell := by
  rintro ⟨u, v, huv⟩
  have h01 : u.ofLp false * v.ofLp true = 0 := by
    have := congrArg (fun w : EuclideanSpace ℂ (Bool × Bool) => w.ofLp (false, true)) huv
    simpa [prodState_apply, bell_apply] using this
  have h00 : u.ofLp false * v.ofLp false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have := congrArg (fun w : EuclideanSpace ℂ (Bool × Bool) => w.ofLp (false, false)) huv
    simpa [prodState_apply, bell_apply] using this
  have h11 : u.ofLp true * v.ofLp true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have := congrArg (fun w : EuclideanSpace ℂ (Bool × Bool) => w.ofLp (true, true)) huv
    simpa [prodState_apply, bell_apply] using this
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  rcases mul_eq_zero.mp h01 with hu | hv
  · rw [hu, zero_mul] at h00; exact hne h00.symm
  · rw [hv, mul_zero] at h11; exact hne h11.symm

/-- The left reduced state of `|α₁₁⟩⟨α₁₁|` is maximally mixed `(1/2) I`. -/
theorem partialTraceLeft_pureState_ketAlpha11 :
    partialTraceLeft (pureState ketAlpha11) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  ext a b
  cases a <;> cases b <;>
    simp [partialTraceLeft_apply, pureState_apply, ketAlpha11_apply,
      inv_sqrt_two_mul_self_complex]

/-- The right reduced state of `|α₁₁⟩⟨α₁₁|` is maximally mixed `(1/2) I`. -/
theorem partialTraceRight_pureState_ketAlpha11 :
    partialTraceRight (pureState ketAlpha11) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  ext a b
  cases a <;> cases b <;>
    simp [partialTraceRight_apply, pureState_apply, ketAlpha11_apply,
      inv_sqrt_two_mul_self_complex]

/-! ### Quantum Measurement Operators (Section 2.2.6, `main.tex:274-278`) -/

/-- A quantum measurement family `{M_m}` satisfying completeness `∑ m, M_m† M_m = I`
(`main.tex:274-278`). -/
@[ext]
structure MeasurementOps (M ι : Type*) [Fintype M] [Fintype ι] [DecidableEq ι] where
  /-- The measurement operator `M_m` associated with outcome `m`. -/
  op : M → Matrix ι ι ℂ
  /-- Completeness relation `∑ m, M_m† M_m = I`. -/
  complete : ∑ m, (op m)ᴴ * op m = 1

/-- Every Kraus-complete measurement operator family induces a `Cslib.Quantum.POVM` via
`E_m = M_m† M_m`. -/
def MeasurementOps.toPOVM {M ι : Type*} [Fintype M] [Fintype ι] [DecidableEq ι]
    (meas : MeasurementOps M ι) : POVM M ι where
  effect m := (meas.op m)ᴴ * meas.op m
  posSemidef m := posSemidef_conjTranspose_mul_self (meas.op m)
  sum_effect := meas.complete

@[simp] theorem MeasurementOps.toPOVM_effect {M ι : Type*} [Fintype M] [Fintype ι] [DecidableEq ι]
    (meas : MeasurementOps M ι) (m : M) :
    meas.toPOVM.effect m = (meas.op m)ᴴ * meas.op m := by rfl

/-- Tensor (Kronecker) product of two local measurement operator families on a distributed
bipartite system (`main.tex:401-419`). -/
def MeasurementOps.kronecker {M N ι κ : Type*} [Fintype M] [Fintype N] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (mP : MeasurementOps M ι) (mQ : MeasurementOps N κ) : MeasurementOps (M × N) (ι × κ) where
  op p := mP.op p.1 ⊗ₖ mQ.op p.2
  complete := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a b, (mP.op a ⊗ₖ mQ.op b)ᴴ * (mP.op a ⊗ₖ mQ.op b) =
        ((mP.op a)ᴴ * mP.op a) ⊗ₖ ((mQ.op b)ᴴ * mQ.op b) := fun a b => by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    simp_rw [hterm]
    ext ⟨i, k⟩ ⟨i', k'⟩
    change (∑ a : M, ∑ b : N, (((mP.op a)ᴴ * mP.op a) ⊗ₖ ((mQ.op b)ᴴ * mQ.op b))) (i, k) (i', k') =
      (1 : Matrix (ι × κ) (ι × κ) ℂ) (i, k) (i', k')
    rw [Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, kroneckerMap_apply]
    rw [← Finset.sum_mul_sum, ← Matrix.sum_apply, ← Matrix.sum_apply, mP.complete, mQ.complete]
    rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all

/-- The induced `POVM` of a Kronecker measurement equals the `POVM.kronecker` of the local POVMs. -/
theorem MeasurementOps.toPOVM_kronecker {M N ι κ : Type*} [Fintype M] [Fintype N]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (mP : MeasurementOps M ι) (mQ : MeasurementOps N κ) :
    (mP.kronecker mQ).toPOVM = mP.toPOVM.kronecker mQ.toPOVM := by
  ext ⟨a, b⟩
  simp only [toPOVM_effect, POVM.kronecker, MeasurementOps.kronecker]
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

/-- Computational-basis projective measurement `{|b⟩⟨b|}` on a single qubit. -/
noncomputable def compBasisMeasurement : MeasurementOps Bool Bool where
  op b := single b b (1 : ℂ)
  complete := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.sum_apply]

/-! ### Finite-Register Qubit Equivalences and Multi-Qubit Operations -/

section Registers

variable {Var : Type*} [DecidableEq Var]

private theorem conjTranspose_reindex {ι κ : Type*} (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (A.reindex e e)ᴴ = Aᴴ.reindex e e := by
  ext i j
  simp [reindex_apply, submatrix_apply, conjTranspose_apply]

private theorem reindex_mul_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext i j
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x => A (e.symm i) x * B x (e.symm j))

/-- Split a finite qubit register `q` into one distinguished qubit `x ∈ q` and the rest
`q.erase x`. -/
def splitOneEquiv {q : Finset Var} {x : Var} (hx : x ∈ q) :
    (q → Bool) ≃ Bool × (↑(q.erase x) → Bool) where
  toFun f := (f ⟨x, hx⟩, fun w => f ⟨w.1, Finset.mem_of_mem_erase w.2⟩)
  invFun p w :=
    if h : w.1 = x then p.1 else p.2 ⟨w.1, Finset.mem_erase.mpr ⟨h, w.2⟩⟩
  left_inv f := by
    funext ⟨w, hw⟩
    by_cases h : w = x
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨b, g⟩
    ext
    · simp
    · rename_i w
      have hne : w.1 ≠ x := (Finset.mem_erase.mp w.2).1
      simp [hne]

@[simp] theorem splitOneEquiv_apply_fst {q : Finset Var} {x : Var} (hx : x ∈ q) (f : q → Bool) :
    (splitOneEquiv hx f).1 = f ⟨x, hx⟩ := by rfl

@[simp] theorem splitOneEquiv_apply_snd {q : Finset Var} {x : Var} (hx : x ∈ q) (f : q → Bool)
    (w : ↑(q.erase x)) :
    (splitOneEquiv hx f).2 w = f ⟨w.1, Finset.mem_of_mem_erase w.2⟩ := by rfl

@[simp] theorem splitOneEquiv_symm_apply_self {q : Finset Var} {x : Var} (hx : x ∈ q)
    (p : Bool × (↑(q.erase x) → Bool)) :
    (splitOneEquiv hx).symm p ⟨x, hx⟩ = p.1 := by
  simp [splitOneEquiv]

@[simp] theorem splitOneEquiv_symm_apply_of_ne {q : Finset Var} {x : Var} (hx : x ∈ q)
    (p : Bool × (↑(q.erase x) → Bool)) {w : Var} (hw : w ∈ q) (hne : w ≠ x) :
    (splitOneEquiv hx).symm p ⟨w, hw⟩ = p.2 ⟨w, Finset.mem_erase.mpr ⟨hne, hw⟩⟩ := by
  simp [splitOneEquiv, hne]

/-- Split a finite qubit register `q` into two distinct qubits `x, z ∈ q` and the remaining register
`(q.erase x).erase z`. -/
def splitTwoEquiv {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q) (hxz : x ≠ z) :
    (q → Bool) ≃ (Bool × Bool) × (↑((q.erase x).erase z) → Bool) where
  toFun f :=
    ((f ⟨x, hx⟩, f ⟨z, hz⟩),
      fun w => f ⟨w.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase w.2)⟩)
  invFun p w :=
    if h1 : w.1 = x then p.1.1
    else if h2 : w.1 = z then p.1.2
    else p.2 ⟨w.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, w.2⟩⟩⟩
  left_inv f := by
    funext ⟨w, hw⟩
    by_cases h1 : w = x
    · subst h1; simp
    · by_cases h2 : w = z
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    rcases p with ⟨⟨bx, bz⟩, g⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [hxz.symm]
    · funext ⟨w, hw⟩
      have h2 : w ≠ z := (Finset.mem_erase.mp hw).1
      have h1 : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [h1, h2]

@[simp] theorem splitTwoEquiv_apply_fst {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q)
    (hxz : x ≠ z) (f : q → Bool) :
    (splitTwoEquiv hx hz hxz f).1 = (f ⟨x, hx⟩, f ⟨z, hz⟩) := by rfl

@[simp] theorem splitTwoEquiv_apply_snd {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q)
    (hxz : x ≠ z) (f : q → Bool) (w : ↑((q.erase x).erase z)) :
    (splitTwoEquiv hx hz hxz f).2 w =
      f ⟨w.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase w.2)⟩ := by rfl

/-- Adjoin a fresh qubit `v ∉ q` to a finite register `q`, ordering the product as `(q, v)`. -/
def insertQubitEquiv {q : Finset Var} {v : Var} (hv : v ∉ q) :
    (↑(insert v q) → Bool) ≃ (↑q → Bool) × Bool where
  toFun f := (fun w => f ⟨w.1, Finset.mem_insert_of_mem w.2⟩, f ⟨v, Finset.mem_insert_self v q⟩)
  invFun p w :=
    if h : w.1 = v then p.2
    else p.1 ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left h⟩
  left_inv f := by
    funext ⟨w, hw⟩
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨g, b⟩
    refine Prod.ext ?_ ?_
    · funext ⟨w, hw⟩
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [hne]
    · simp

/-- Lift a single-qubit matrix `U` to act on qubit `x ∈ q` and trivially on `q.erase x`. -/
def applyGate1 {q : Finset Var} {x : Var} (hx : x ∈ q) (U : Matrix Bool Bool ℂ) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  (U ⊗ₖ (1 : Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ)).reindex
    (splitOneEquiv hx).symm (splitOneEquiv hx).symm

@[simp] theorem applyGate1_apply {q : Finset Var} {x : Var} (hx : x ∈ q)
    (U : Matrix Bool Bool ℂ) (f g : q → Bool) :
    applyGate1 hx U f g =
      U (splitOneEquiv hx f).1 (splitOneEquiv hx g).1 *
        (1 : Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ)
          (splitOneEquiv hx f).2 (splitOneEquiv hx g).2 := by
  simp [applyGate1, reindex_apply, submatrix_apply, kroneckerMap_apply]

/-- Lift a two-qubit matrix `U` to act on distinct qubits `x, z ∈ q` and trivially on the rest. -/
def applyGate2 {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q) (hxz : x ≠ z)
    (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  (U ⊗ₖ (1 : Matrix (↑((q.erase x).erase z) → Bool) (↑((q.erase x).erase z) → Bool) ℂ)).reindex
    (splitTwoEquiv hx hz hxz).symm (splitTwoEquiv hx hz hxz).symm

@[simp] theorem applyGate2_apply {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q)
    (hxz : x ≠ z) (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) (f g : q → Bool) :
    applyGate2 hx hz hxz U f g =
      U (splitTwoEquiv hx hz hxz f).1 (splitTwoEquiv hx hz hxz g).1 *
        (1 : Matrix (↑((q.erase x).erase z) → Bool) (↑((q.erase x).erase z) → Bool) ℂ)
          (splitTwoEquiv hx hz hxz f).2 (splitTwoEquiv hx hz hxz g).2 := by
  simp [applyGate2, reindex_apply, submatrix_apply, kroneckerMap_apply]

/-- Embed a product density matrix `ρ_x ⊗ ρ'` onto register `q` with `x ∈ q`. -/
def embedState1 {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρx : Matrix Bool Bool ℂ)
    (ρrest : Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  (ρx ⊗ₖ ρrest).reindex (splitOneEquiv hx).symm (splitOneEquiv hx).symm

/-- Embed a product density matrix `ρ_xz ⊗ γ'` onto register `q` with distinct `x, z ∈ q`. -/
def embedState2 {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q) (hxz : x ≠ z)
    (ρxz : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (γrest : Matrix (↑((q.erase x).erase z) → Bool) (↑((q.erase x).erase z) → Bool) ℂ) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  (ρxz ⊗ₖ γrest).reindex (splitTwoEquiv hx hz hxz).symm (splitTwoEquiv hx hz hxz).symm

/-- Tensor a fresh qubit state `σ` onto register `q` at `v ∉ q` (`Q-IN1`, `main.tex:571`). -/
def adjoinQubit {q : Finset Var} {v : Var} (hv : v ∉ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (σ : Matrix Bool Bool ℂ) :
    Matrix (↑(insert v q) → Bool) (↑(insert v q) → Bool) ℂ :=
  (ρ ⊗ₖ σ).reindex (insertQubitEquiv hv).symm (insertQubitEquiv hv).symm

/-- Partial trace over qubit `x ∈ q` (`main.tex:610`), leaving a state on `q.erase x`. -/
def traceOutQubit {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) :
    Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ :=
  partialTraceLeft (ρ.reindex (splitOneEquiv hx) (splitOneEquiv hx))

@[simp] theorem traceOutQubit_apply {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (g₁ g₂ : ↑(q.erase x) → Bool) :
    traceOutQubit hx ρ g₁ g₂ =
      ∑ b : Bool, ρ ((splitOneEquiv hx).symm (b, g₁)) ((splitOneEquiv hx).symm (b, g₂)) := by
  simp [traceOutQubit, partialTraceLeft_apply, reindex_apply, submatrix_apply]

/-- Reduced single-qubit density matrix of qubit `x ∈ q` (tracing out `q.erase x`). -/
def reducedQubit {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) : Matrix Bool Bool ℂ :=
  partialTraceRight (ρ.reindex (splitOneEquiv hx) (splitOneEquiv hx))

@[simp] theorem reducedQubit_apply {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (a b : Bool) :
    reducedQubit hx ρ a b =
      ∑ g : ↑(q.erase x) → Bool,
        ρ ((splitOneEquiv hx).symm (a, g)) ((splitOneEquiv hx).symm (b, g)) := by
  simp [reducedQubit, partialTraceRight_apply, reindex_apply, submatrix_apply]

/-- Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (ι × κ) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU hV ⊢
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hU, hV, one_kronecker_one]

/-- Reindexing a unitary matrix by an equivalence preserves unitarity. -/
theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    U.reindex e e ∈ unitaryGroup κ ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose, conjTranspose_reindex, reindex_mul_reindex,
    ← star_eq_conjTranspose, hU]
  ext i j
  simp [reindex_apply, submatrix_apply, Matrix.one_apply]

/-- Reindexing a density matrix by an equivalence preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ρ.reindex e e) := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.reindex_apply] using hρ.posSemidef.submatrix e.symm
  · rw [Matrix.trace]
    simpa [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      (Equiv.sum_comp e.symm (fun i => ρ i i)).trans hρ.trace_eq_one

/-- Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) := by
  refine ⟨hρ.posSemidef.kronecker hσ.posSemidef, ?_⟩
  rw [trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

/-- Lifting a 1-qubit unitary to register `q` produces a unitary matrix. -/
theorem applyGate1_mem_unitaryGroup {q : Finset Var} {x : Var} (hx : x ∈ q)
    {U : Matrix Bool Bool ℂ} (hU : U ∈ unitaryGroup Bool ℂ) :
    applyGate1 hx U ∈ unitaryGroup (q → Bool) ℂ :=
  reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hU (one_mem _))

/-- Lifting a 2-qubit unitary to register `q` produces a unitary matrix. -/
theorem applyGate2_mem_unitaryGroup {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q)
    (hxz : x ≠ z) {U : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hU : U ∈ unitaryGroup (Bool × Bool) ℂ) :
    applyGate2 hx hz hxz U ∈ unitaryGroup (q → Bool) ℂ :=
  reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hU (one_mem _))

/-- `embedState1` of density matrices is a density matrix. -/
theorem isDensityMatrix_embedState1 {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρx : Matrix Bool Bool ℂ} {ρrest : Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ}
    (hρx : IsDensityMatrix ρx) (hrest : IsDensityMatrix ρrest) :
    IsDensityMatrix (embedState1 hx ρx ρrest) :=
  isDensityMatrix_reindex _ (isDensityMatrix_kronecker hρx hrest)

/-- `embedState2` of density matrices is a density matrix. -/
theorem isDensityMatrix_embedState2 {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q)
    (hxz : x ≠ z) {ρxz : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    {γrest : Matrix (↑((q.erase x).erase z) → Bool) (↑((q.erase x).erase z) → Bool) ℂ}
    (hρxz : IsDensityMatrix ρxz) (hrest : IsDensityMatrix γrest) :
    IsDensityMatrix (embedState2 hx hz hxz ρxz γrest) :=
  isDensityMatrix_reindex _ (isDensityMatrix_kronecker hρxz hrest)

/-- Applying a 1-qubit gate `U` at qubit `x` to `ρ_x ⊗ ρ'` transforms only `ρ_x` to `U ρ_x U†`. -/
theorem applyGate1_conj_embedState1 {q : Finset Var} {x : Var} (hx : x ∈ q)
    (U : Matrix Bool Bool ℂ) (ρx : Matrix Bool Bool ℂ)
    (ρrest : Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ) :
    applyGate1 hx U * embedState1 hx ρx ρrest * (applyGate1 hx U)ᴴ =
      embedState1 hx (U * ρx * Uᴴ) ρrest := by
  simp only [applyGate1, embedState1]
  rw [conjTranspose_reindex, reindex_mul_reindex, reindex_mul_reindex,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, mul_one]

/-- Applying a 2-qubit gate `U` at `(x, z)` to `ρ_xz ⊗ γ'` transforms only `ρ_xz` to `U ρ_xz U†`. -/
theorem applyGate2_conj_embedState2 {q : Finset Var} {x z : Var} (hx : x ∈ q) (hz : z ∈ q)
    (hxz : x ≠ z) (U : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (ρxz : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (γrest : Matrix (↑((q.erase x).erase z) → Bool) (↑((q.erase x).erase z) → Bool) ℂ) :
    applyGate2 hx hz hxz U * embedState2 hx hz hxz ρxz γrest * (applyGate2 hx hz hxz U)ᴴ =
      embedState2 hx hz hxz (U * ρxz * Uᴴ) γrest := by
  simp only [applyGate2, embedState2]
  rw [conjTranspose_reindex, reindex_mul_reindex, reindex_mul_reindex,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, mul_one]

/-- Adjoining a fresh qubit state `σ` preserves `IsDensityMatrix` (`Q-IN1`, `main.tex:571`). -/
theorem isDensityMatrix_adjoinQubit {q : Finset Var} {v : Var} (hv : v ∉ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} {σ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (adjoinQubit hv ρ σ) :=
  isDensityMatrix_reindex _ (isDensityMatrix_kronecker hρ hσ)

/-- Partial trace of `adjoinQubit hv ρ σ` over the fresh qubit `v` recovers `ρ`. -/
theorem partialTraceRight_adjoinQubit {q : Finset Var} {v : Var} (hv : v ∉ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) {σ : Matrix Bool Bool ℂ} (hσ : IsDensityMatrix σ) :
    partialTraceRight ((adjoinQubit hv ρ σ).reindex (insertQubitEquiv hv) (insertQubitEquiv hv)) =
      ρ := by
  simp [adjoinQubit, partialTraceRight_kronecker, hσ.trace_eq_one]

/-- Partial trace of `adjoinQubit hv ρ σ` over the original register `q` recovers `σ`. -/
theorem partialTraceLeft_adjoinQubit {q : Finset Var} {v : Var} (hv : v ∉ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : IsDensityMatrix ρ) (σ : Matrix Bool Bool ℂ) :
    partialTraceLeft ((adjoinQubit hv ρ σ).reindex (insertQubitEquiv hv) (insertQubitEquiv hv)) =
      σ := by
  simp [adjoinQubit, partialTraceLeft_kronecker, hρ.trace_eq_one]

/-- Tracing out a qubit preserves `IsDensityMatrix` (`main.tex:610`). -/
theorem isDensityMatrix_traceOutQubit {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (traceOutQubit hx ρ) :=
  (isDensityMatrix_reindex _ hρ).partialTraceLeft

/-- The reduced density matrix of a single qubit is a density matrix. -/
theorem isDensityMatrix_reducedQubit {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reducedQubit hx ρ) :=
  (isDensityMatrix_reindex _ hρ).partialTraceRight

/-- Reduced state of qubit `x` in `embedState1 hx ρx ρrest` is `ρx`. -/
theorem reducedQubit_embedState1 {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρx : Matrix Bool Bool ℂ)
    {ρrest : Matrix (↑(q.erase x) → Bool) (↑(q.erase x) → Bool) ℂ}
    (hrest : IsDensityMatrix ρrest) :
    reducedQubit hx (embedState1 hx ρx ρrest) = ρx := by
  simp [reducedQubit, embedState1, partialTraceRight_kronecker, hrest.trace_eq_one]

/-- Projector `P_b = |b⟩⟨b| ⊗ I` onto computational basis outcome `b` at qubit `x ∈ q`. -/
def qubitProjector {q : Finset Var} {x : Var} (hx : x ∈ q) (b : Bool) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  applyGate1 hx (single b b (1 : ℂ))

/-- Probability of measuring outcome `b : Bool` on qubit `x ∈ q` in density matrix `ρ`. -/
def measureQubitProb {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (b : Bool) : ℝ :=
  (qubitProjector hx b * ρ * (qubitProjector hx b)ᴴ).trace.re

/-- Unnormalized post-measurement state `P_b ρ P_b†` for outcome `b` at qubit `x ∈ q`. -/
def projectQubitUnnorm {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (b : Bool) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  qubitProjector hx b * ρ * (qubitProjector hx b)ᴴ

theorem projectQubitUnnorm_eq {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (b : Bool) :
    projectQubitUnnorm hx ρ b =
      applyGate1 hx (single b b (1 : ℂ)) * ρ * (applyGate1 hx (single b b (1 : ℂ)))ᴴ := by
  rfl

/-- Normalized post-measurement state `(P_b ρ P_b†) / Tr(P_b ρ P_b†)` for outcome `b` at `x ∈ q`. -/
noncomputable def projectQubit {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (b : Bool) :
    Matrix (q → Bool) (q → Bool) ℂ :=
  (((measureQubitProb hx ρ b)⁻¹ : ℝ) : ℂ) • projectQubitUnnorm hx ρ b

theorem projectQubit_eq {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (b : Bool) :
    projectQubit hx ρ b =
      (((measureQubitProb hx ρ b)⁻¹ : ℝ) : ℂ) • projectQubitUnnorm hx ρ b := by rfl

theorem measureQubitProb_eq {q : Finset Var} {x : Var} (hx : x ∈ q)
    (ρ : Matrix (q → Bool) (q → Bool) ℂ) (b : Bool) :
    measureQubitProb hx ρ b = (projectQubitUnnorm hx ρ b).trace.re := by rfl

/-- `projectQubitUnnorm` is positive semidefinite whenever `ρ` is positive semidefinite. -/
theorem posSemidef_projectQubitUnnorm {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : ρ.PosSemidef) (b : Bool) :
    (projectQubitUnnorm hx ρ b).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (qubitProjector hx b)

/-- The trace of `projectQubitUnnorm hx ρ b` equals its real part `measureQubitProb hx ρ b`. -/
theorem trace_projectQubitUnnorm {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : ρ.PosSemidef) (b : Bool) :
    (projectQubitUnnorm hx ρ b).trace = (measureQubitProb hx ρ b : ℂ) := by
  have hpsd := posSemidef_projectQubitUnnorm hx hρ b
  have htr : 0 ≤ (projectQubitUnnorm hx ρ b).trace := hpsd.trace_nonneg
  have him : (projectQubitUnnorm hx ρ b).trace.im = 0 := (Complex.le_def.mp htr).2.symm
  exact Complex.ext rfl (by simpa using him)

/-- Measuring qubit `x ∈ q` with positive-probability outcome `b` yields a density matrix. -/
theorem isDensityMatrix_projectQubit {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : IsDensityMatrix ρ) (b : Bool)
    (hpos : 0 < measureQubitProb hx ρ b) :
    IsDensityMatrix (projectQubit hx ρ b) := by
  refine ⟨?_, ?_⟩
  · have hinv : (0 : ℂ) ≤ (((measureQubitProb hx ρ b)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr hpos.le
    exact (posSemidef_projectQubitUnnorm hx hρ.posSemidef b).smul hinv
  · simp only [projectQubit, trace_smul, smul_eq_mul,
      trace_projectQubitUnnorm hx hρ.posSemidef b]
    exact_mod_cast inv_mul_cancel₀ hpos.ne'

/-- Projective measurement probabilities sum to `1` on any density matrix. -/
theorem sum_measureQubitProb {q : Finset Var} {x : Var} (hx : x ∈ q)
    {ρ : Matrix (q → Bool) (q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ b : Bool, measureQubitProb hx ρ b = 1 := by
  have hsum : ∑ b : Bool, (qubitProjector hx b)ᴴ * qubitProjector hx b = 1 := by
    have hproj : ∀ b : Bool,
        (qubitProjector hx b)ᴴ * qubitProjector hx b =
          applyGate1 hx (single b b (1 : ℂ)) := fun b => by
      simp only [qubitProjector, applyGate1]
      rw [conjTranspose_reindex, reindex_mul_reindex, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, one_mul]
      congr 2
      ext a c
      cases a <;> cases b <;> cases c <;> simp [Matrix.mul_apply]
    simp_rw [hproj]
    ext f g
    change (∑ b : Bool, applyGate1 hx (single b b (1 : ℂ))) f g =
      (1 : Matrix (q → Bool) (q → Bool) ℂ) f g
    rw [Matrix.sum_apply]
    simp only [applyGate1, reindex_apply, submatrix_apply, kroneckerMap_apply, Equiv.symm_symm]
    rw [← Finset.sum_mul]
    have h1 : ∀ a c : Bool,
        (∑ b : Bool, single b b (1 : ℂ) a c) = (1 : Matrix Bool Bool ℂ) a c := fun a c => by
      cases a <;> cases c <;> simp
    rw [h1, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hfg : f = g
    · subst hfg; simp
    · have hne : splitOneEquiv hx f ≠ splitOneEquiv hx g :=
        fun h => hfg ((splitOneEquiv hx).injective h)
      have hne' : ¬ ((splitOneEquiv hx f).1 = (splitOneEquiv hx g).1 ∧
          (splitOneEquiv hx f).2 = (splitOneEquiv hx g).2) :=
        fun ⟨h1', h2'⟩ => hne (Prod.ext h1' h2')
      simp only [hfg, ↓reduceIte]
      by_cases h1' : (splitOneEquiv hx f).1 = (splitOneEquiv hx g).1
      · have h2' : (splitOneEquiv hx f).2 ≠ (splitOneEquiv hx g).2 := fun h => hne' ⟨h1', h⟩
        rw [ite_eq_left h1', ite_eq_right h2', mul_zero]
      · rw [ite_eq_right h1', zero_mul]
  have hc : (∑ b : Bool, (projectQubitUnnorm hx ρ b).trace) = 1 := by
    calc ∑ b : Bool, (projectQubitUnnorm hx ρ b).trace
        = ∑ b : Bool, ((qubitProjector hx b)ᴴ * qubitProjector hx b * ρ).trace := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [projectQubitUnnorm, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ((∑ b : Bool, (qubitProjector hx b)ᴴ * qubitProjector hx b) * ρ).trace := by
            rw [Finset.sum_mul, trace_sum]
      _ = 1 := by rw [hsum, one_mul, hρ.trace_eq_one]
  have hre := congrArg Complex.re hc
  simpa [measureQubitProb, projectQubitUnnorm, Complex.re_sum] using hre

end Registers

end Papers.arxiv_2001_04249
