module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Bordg, Hanna Lachnitt, Yijun He,
   "Certified Quantum Computation in Isabelle/HOL", arXiv:2012.13925v1,
   https://arxiv.org/abs/2012.13925v1, DOI: https://doi.org/10.1007/s10817-020-09584-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qubits, Quantum States, Quantum Gates, Bell States, and Entanglement

Formalization of Sections 2 and 3 (`sec:qubits`, `sec:gates`) of Anthony Bordg, Hanna Lachnitt,
and Yijun He, *"Certified Quantum Computation in Isabelle/HOL"* (`arXiv:2012.13925`,
`main.tex`, lines 117–334), built directly on canonical carriers
from `Mathlib` and `CslibFrontier` under standard Lean axioms.

## Main definitions

- `QuantumState`, `stateQbit`: normalized `n`-qubit quantum states in `Cslib.Quantum.Qubits n`.
- `ketCol`, `braRow`: Dirac ket column matrix and bra conjugate-transpose row matrix.
- `ket0`, `ket1`, `ket00`, `ket01`, `ket10`, `ket11`: 1- and 2-qubit computational basis states.
- `QuantumGate`, `hadamardGate`, `cnotGate`, `pauliXGate`, `pauliYGate`, `pauliZGate`,
  `phaseSGate`, `phaseTGate`: canonical single- and two-qubit quantum gates.
- `bell00`, `bell01`, `bell10`, `bell11`: the four Bell / EPR states.
- `IsProductState`, `IsEntangled`: separability and entanglement for bipartite quantum states.

## Main results

- `QuantumState.mem_stateQbit`, `zero_not_mem_stateQbit`: state-set membership and non-normality
  of the zero vector (`lem_state_to_state_qbit`).
- `norm_superposition_oneQubit_iff`, `norm_superposition_twoQubit_iff`: normalization equations
  for 1- and 2-qubit superpositions.
- `unitary_is_length_preserving`, `dagger_of_mat_on_ket`, `length_preserving_is_unitary`:
  characterization of unitary matrices via Euclidean length preservation.
- `hadamardGate_mem_unitaryGroup`, `hadamardGate_isHermitian`, `hadamardGate_ket0`,
  `hadamardGate_ket1`, `hadamardGate_superposition`: unitarity, self-adjointness, and basis action
  of the Hadamard gate.
- `cnotGate_mem_unitaryGroup`, `cnotGate_isHermitian`, `cnotGate_ket`, `cnot_hadamard_ket00`:
  properties of the controlled-NOT gate and preparation of `|β₀₀⟩`.
- `kronecker_mem_unitaryGroup`: closure of quantum gates under the Kronecker product.
- `bell00_isEntangled`, `bell01_isEntangled`, `bell10_isEntangled`, `bell11_isEntangled`:
  entanglement of all four Bell states (`lem_bell00_is_entangled2`).
-/

public section

namespace Papers.arxiv_2012_13925

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Section 2: Qubits and Quantum States -/

/-- The set of normalized `n`-qubit quantum states (`state_qbit` in Section 2). -/
def stateQbit (n : ℕ) : Set (Qubits n) :=
  {ψ | ‖ψ‖ = 1}

/-- Membership characterization for `stateQbit`. -/
theorem mem_stateQbit_iff {n : ℕ} {ψ : Qubits n} : ψ ∈ stateQbit n ↔ ‖ψ‖ = 1 :=
  Iff.rfl

/-- An `n`-qubit quantum state: a normalized vector in `Qubits n` (`locale state` in Section 2). -/
@[ext]
structure QuantumState (n : ℕ) where
  /-- Underlying state vector in the `2^n`-dimensional computational basis space. -/
  vec : Qubits n
  /-- Normalization condition `‖vec‖ = 1`. -/
  norm_eq_one : ‖vec‖ = 1

/-- Every `QuantumState n` belongs to `stateQbit n` (`lem_state_to_state_qbit`, Section 2). -/
theorem QuantumState.mem_stateQbit {n : ℕ} (ψ : QuantumState n) : ψ.vec ∈ stateQbit n :=
  ψ.norm_eq_one

/-- The zero vector is not normalized and hence is not a quantum state (Section 2, p. 3). -/
theorem zero_not_mem_stateQbit (n : ℕ) : (0 : Qubits n) ∉ stateQbit n := by
  simp [stateQbit]

/-- Dirac ket column matrix `|v⟩` as a `|ι| × 1` complex matrix (`def_ket_vec`, Section 2). -/
def ketCol {ι : Type*} (v : EuclideanSpace ℂ ι) : Matrix ι (Fin 1) ℂ :=
  Matrix.of fun i _ => v.ofLp i

/-- Entry formula for `ketCol`. -/
theorem ketCol_apply {ι : Type*} (v : EuclideanSpace ℂ ι) (i : ι) (j : Fin 1) :
    ketCol v i j = v.ofLp i := by
  rfl

/-- Dirac bra row matrix `⟨v| = |v⟩†` as a `1 × |ι|` complex matrix (`def_bra`, Section 3). -/
def braRow {ι : Type*} (v : EuclideanSpace ℂ ι) : Matrix (Fin 1) ι ℂ :=
  (ketCol v)ᴴ

/-- Entry formula for `braRow`. -/
theorem braRow_apply {ι : Type*} (v : EuclideanSpace ℂ ι) (j : Fin 1) (i : ι) :
    braRow v j i = star (v.ofLp i) := by
  rfl

/-- Computational basis state `|0⟩` of a single qubit. -/
noncomputable abbrev ket0 : EuclideanSpace ℂ Bool :=
  ket false

/-- Computational basis state `|1⟩` of a single qubit. -/
noncomputable abbrev ket1 : EuclideanSpace ℂ Bool :=
  ket true

/-- Computational basis state `|00⟩` of two qubits. -/
noncomputable abbrev ket00 : EuclideanSpace ℂ (Bool × Bool) :=
  ket (false, false)

/-- Computational basis state `|01⟩` of two qubits. -/
noncomputable abbrev ket01 : EuclideanSpace ℂ (Bool × Bool) :=
  ket (false, true)

/-- Computational basis state `|10⟩` of two qubits. -/
noncomputable abbrev ket10 : EuclideanSpace ℂ (Bool × Bool) :=
  ket (true, false)

/-- Computational basis state `|11⟩` of two qubits. -/
noncomputable abbrev ket11 : EuclideanSpace ℂ (Bool × Bool) :=
  ket (true, true)

/-- Coordinate evaluation of `|0⟩`. -/
theorem ket0_apply (b : Bool) : ket0.ofLp b = if b = false then 1 else 0 :=
  ket_apply false b

/-- Coordinate evaluation of `|1⟩`. -/
theorem ket1_apply (b : Bool) : ket1.ofLp b = if b = true then 1 else 0 :=
  ket_apply true b

/-- Coordinate evaluation of `|00⟩`. -/
theorem ket00_apply (p : Bool × Bool) : ket00.ofLp p = if p = (false, false) then 1 else 0 :=
  ket_apply (false, false) p

/-- Coordinate evaluation of `|01⟩`. -/
theorem ket01_apply (p : Bool × Bool) : ket01.ofLp p = if p = (false, true) then 1 else 0 :=
  ket_apply (false, true) p

/-- Coordinate evaluation of `|10⟩`. -/
theorem ket10_apply (p : Bool × Bool) : ket10.ofLp p = if p = (true, false) then 1 else 0 :=
  ket_apply (true, false) p

/-- Coordinate evaluation of `|11⟩`. -/
theorem ket11_apply (p : Bool × Bool) : ket11.ofLp p = if p = (true, true) then 1 else 0 :=
  ket_apply (true, true) p

/-- A 1-qubit superposition `α₀ |0⟩ + α₁ |1⟩` is normalized iff `‖α₀‖² + ‖α₁‖² = 1`
(Section 2, `main.tex:134-137`). -/
theorem norm_superposition_oneQubit_iff (α₀ α₁ : ℂ) :
    ‖α₀ • ket0 + α₁ • ket1‖ = 1 ↔ ‖α₀‖ ^ 2 + ‖α₁‖ ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp [ket0, ket1, ket_apply, add_comm]

/-- A 2-qubit superposition `α₀₀|00⟩ + α₀₁|01⟩ + α₁₀|10⟩ + α₁₁|11⟩` is normalized iff
`‖α₀₀‖² + ‖α₀₁‖² + ‖α₁₀‖² + ‖α₁₁‖² = 1` (Section 2, `main.tex:141-143`). -/
theorem norm_superposition_twoQubit_iff (α₀₀ α₀₁ α₁₀ α₁₁ : ℂ) :
    ‖α₀₀ • ket00 + α₀₁ • ket01 + α₁₀ • ket10 + α₁₁ • ket11‖ = 1 ↔
      ‖α₀₀‖ ^ 2 + ‖α₀₁‖ ^ 2 + ‖α₁₀‖ ^ 2 + ‖α₁₁‖ ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket00, ket01, ket10,
    ket11, ket_apply, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false,
    false_and, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
  ring_nf

/-- Tensor product of `|0⟩` and `|1⟩` equals `|01⟩` (Section 3, `main.tex:266-268`). -/
theorem ket0_prodState_ket1 : prodState ket0 ket1 = ket01 :=
  prodState_ket false true

/-! ### Section 3: Quantum Gates -/

/-- An `n`-qubit quantum gate is a `2^n × 2^n` unitary matrix (`locale gate` in Section 3). -/
abbrev QuantumGate (n : ℕ) :=
  Gate n

/-- Every unitary matrix preserves Euclidean vector length (`lem_unitary_is_length_preserving`,
Section 3, `main.tex:193-198`). -/
theorem unitary_is_length_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ = ‖v‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v

/-- Key adjoint identity `(M |ψ⟩)† = ⟨ψ| M†` (`lem_dagger_of_mat_on_ket`,
Section 3, `main.tex:202-221`). -/
theorem dagger_of_mat_on_ket {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (M * ketCol ψ)ᴴ = braRow ψ * Mᴴ := by
  rw [Matrix.conjTranspose_mul, braRow]

/-- Equivalent form of `(M |ψ⟩)† = ⟨ψ| M†` using the action `toEuclideanCLM M ψ`. -/
theorem dagger_of_toEuclideanCLM_ketCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (ketCol (toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ))ᴴ = braRow ψ * Mᴴ := by
  have h : ketCol (toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ) = M * ketCol ψ := by
    ext i j
    simp [ketCol, Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h, dagger_of_mat_on_ket]

/-- Every length-preserving square complex matrix is unitary (`lem_length_preserving_is_unitary`,
Section 3, `main.tex:223-228`). -/
theorem length_preserving_is_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ}
    (hM : ∀ v : EuclideanSpace ℂ ι, ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) M v‖ = ‖v‖) :
    M ∈ unitaryGroup ι ℂ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM M).mpr hM

/-- The single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]` (`def_H`, Section 3). -/
noncomputable abbrev hadamardGate : Matrix Bool Bool ℂ :=
  Gate.hadamardMatrix

/-- The Hadamard gate is unitary (`lem_H_is_gate`, Section 3). -/
theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ unitaryGroup Bool ℂ :=
  Gate.hadamardMatrix_mem_unitaryGroup

/-- The Hadamard gate is self-adjoint, `H† = H` (`lem_dagger_of_H`, Section 3). -/
theorem hadamardGate_isHermitian : hadamardGate.IsHermitian :=
  Gate.star_hadamardMatrix

/-- Action of the Hadamard gate on `|0⟩`: `H |0⟩ = (1/√2)(|0⟩ + |1⟩)` (`main.tex:256`). -/
theorem hadamardGate_ket0 :
    toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardGate ket0 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 + ket1) := by
  ext b
  rw [Matrix.ofLp_toEuclideanCLM, Gate.hadamardMatrix_mulVec]
  cases b <;> simp [ket0, ket1, ket_apply]

/-- Action of the Hadamard gate on `|1⟩`: `H |1⟩ = (1/√2)(|0⟩ - |1⟩)` (`main.tex:257`). -/
theorem hadamardGate_ket1 :
    toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardGate ket1 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 - ket1) := by
  ext b
  rw [Matrix.ofLp_toEuclideanCLM, Gate.hadamardMatrix_mulVec]
  cases b <;> simp [ket0, ket1, ket_apply]

/-- Action of `H` on a general 1-qubit superposition (`main.tex:259`). -/
theorem hadamardGate_superposition (α₀ α₁ : ℂ) :
    toEuclideanCLM (n := Bool) (𝕜 := ℂ) hadamardGate (α₀ • ket0 + α₁ • ket1) =
      ((α₀ + α₁) / (Real.sqrt 2 : ℂ)) • ket0 + ((α₀ - α₁) / (Real.sqrt 2 : ℂ)) • ket1 := by
  ext b
  rw [Matrix.ofLp_toEuclideanCLM, Gate.hadamardMatrix_mulVec]
  cases b <;> simp [ket0, ket1, ket_apply, div_eq_mul_inv] <;> ring

/-- The controlled-NOT gate `cNOT` on two qubits (`def_CNOT`, Section 3). -/
noncomputable abbrev cnotGate : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Gate.cnotMatrix

/-- The controlled-NOT gate is unitary (`lem_CNOT_is_gate`, Section 3). -/
theorem cnotGate_mem_unitaryGroup : cnotGate ∈ unitaryGroup (Bool × Bool) ℂ :=
  Gate.cnotMatrix_mem_unitaryGroup

/-- The controlled-NOT gate is self-adjoint (`main.tex:282`). -/
theorem cnotGate_isHermitian : cnotGate.IsHermitian :=
  Gate.cnotMatrix_isHermitian

/-- Action of `cNOT` on computational basis states: `|x, y⟩ ↦ |x, x ⊕ y⟩` (`main.tex:290-293`). -/
theorem cnotGate_ket (x y : Bool) :
    toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) cnotGate (ket (x, y)) = ket (x, x ^^ y) := by
  ext ⟨a, b⟩
  rw [Matrix.ofLp_toEuclideanCLM, Gate.cnotMatrix_mulVec, ket_apply, ket_apply]
  cases x <;> cases y <;> cases a <;> cases b <;> simp

/-- The Kronecker product of two unitary gates is unitary (`lem_tensor_gate`, Section 3). -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U₁ : Matrix ι ι ℂ} {U₂ : Matrix κ κ ℂ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup κ ℂ) :
    U₁ ⊗ₖ U₂ ∈ unitaryGroup (ι × κ) ℂ :=
  Matrix.kronecker_mem_unitary hU₁ hU₂

/-! ### Bell States and Entanglement -/

/-- The Bell state `|β₀₀⟩ = (1/√2)(|00⟩ + |11⟩)` (`def_Bell_states`, Section 3). -/
noncomputable abbrev bell00 : EuclideanSpace ℂ (Bool × Bool) :=
  bell

/-- The Bell state `|β₀₁⟩ = (1/√2)(|01⟩ + |10⟩)` (`def_Bell_states`, Section 3). -/
noncomputable def bell01 : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket01 + ket10)

/-- The Bell state `|β₁₀⟩ = (1/√2)(|00⟩ - |11⟩)` (`def_Bell_states`, Section 3). -/
noncomputable def bell10 : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket00 - ket11)

/-- The Bell state `|β₁₁⟩ = (1/√2)(|01⟩ - |10⟩)` (`def_Bell_states`, Section 3). -/
noncomputable def bell11 : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket01 - ket10)

/-- Amplitude formula for `|β₀₀⟩`. -/
theorem bell00_apply (a b : Bool) :
    bell00.ofLp (a, b) = if a = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
  bell_apply a b

/-- Amplitude formula for `|β₀₁⟩`. -/
theorem bell01_apply (a b : Bool) :
    bell01.ofLp (a, b) = if a ≠ b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  cases a <;> cases b <;> simp [bell01, ket01, ket10, ket_apply]

/-- Amplitude formula for `|β₁₀⟩`. -/
theorem bell10_apply (a b : Bool) :
    bell10.ofLp (a, b) =
      if a = b then (if a then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  cases a <;> cases b <;> simp [bell10, ket00, ket11, ket_apply]

/-- Amplitude formula for `|β₁₁⟩`. -/
theorem bell11_apply (a b : Bool) :
    bell11.ofLp (a, b) =
      if a ≠ b then (if a then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  cases a <;> cases b <;> simp [bell11, ket01, ket10, ket_apply]

private theorem norm_inv_sqrt_two_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]

/-- `|β₀₀⟩` is a normalized 2-qubit quantum state. -/
theorem norm_bell00 : ‖bell00‖ = 1 :=
  norm_bell

/-- `|β₀₁⟩` is a normalized 2-qubit quantum state. -/
theorem norm_bell01 : ‖bell01‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bell01_apply, ne_eq, not_true_eq_false, ↓reduceIte, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Bool.false_eq_true,
    Bool.true_eq_false, norm_inv_sqrt_two_sq]
  norm_num

/-- `|β₁₀⟩` is a normalized 2-qubit quantum state. -/
theorem norm_bell10 : ‖bell10‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bell10_apply, ↓reduceIte, norm_neg, Bool.false_eq_true,
    Bool.true_eq_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    norm_inv_sqrt_two_sq]
  norm_num

/-- `|β₁₁⟩` is a normalized 2-qubit quantum state. -/
theorem norm_bell11 : ‖bell11‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bell11_apply, ne_eq, not_true_eq_false, ↓reduceIte, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Bool.false_eq_true,
    Bool.true_eq_false, norm_neg, norm_inv_sqrt_two_sq]
  norm_num

/-- Applying `H ⊗ I` followed by `cNOT` to `|00⟩` creates the Bell state `|β₀₀⟩`
(Section 3, `main.tex:295`). -/
theorem cnot_hadamard_ket00 :
    toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) cnotGate
        (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (hadamardGate ⊗ₖ (1 : Matrix Bool Bool ℂ))
          ket00) = bell00 := by
  ext ⟨a, b⟩
  rw [Matrix.ofLp_toEuclideanCLM, Gate.cnotMatrix_mulVec, Matrix.ofLp_toEuclideanCLM,
    Matrix.kronecker_one_mulVec_apply, Gate.hadamardMatrix_mulVec, bell00_apply]
  cases a <;> cases b <;> simp [ket00, ket_apply]

/-- A bipartite state is a product state if it equals `u ⊗ v` for two normalized states `u, v`
(`def_prod_state`, Section 3, `main.tex:318-324`). -/
def IsProductState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) : Prop :=
  ∃ (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ψ = prodState u v

/-- A bipartite quantum state is entangled if it is normalized and not a product state
(`def_entangled`, Section 3, `main.tex:318-324`). -/
def IsEntangled {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) : Prop :=
  ‖ψ‖ = 1 ∧ ¬ IsProductState ψ

/-- Determinant obstruction to factorizability of a 2-qubit state: if `ψ = u ⊗ v`, then
`ψ(0,0) * ψ(1,1) = ψ(0,1) * ψ(1,0)`. -/
private theorem cross_mul_eq_of_eq_prodState {ψ : EuclideanSpace ℂ (Bool × Bool)}
    {u v : EuclideanSpace ℂ Bool} (h : ψ = prodState u v) :
    ψ.ofLp (false, false) * ψ.ofLp (true, true) =
      ψ.ofLp (false, true) * ψ.ofLp (true, false) := by
  subst h
  simp only [prodState_apply]
  ring

private theorem inv_sqrt_two_ne_zero : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- `|β₀₀⟩` cannot be written as `u ⊗ v` for any 1-qubit vectors `u, v`. -/
theorem bell00_not_exists_prodState :
    ¬ ∃ (u v : EuclideanSpace ℂ Bool), bell00 = prodState u v := by
  rintro ⟨u, v, h⟩
  have hcross := cross_mul_eq_of_eq_prodState h
  simp only [bell00_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero] at hcross
  exact mul_ne_zero inv_sqrt_two_ne_zero inv_sqrt_two_ne_zero hcross

/-- The Bell state `|β₀₀⟩` is entangled (`lem_bell00_is_entangled2`, Section 3,
`main.tex:326-331`). -/
theorem bell00_isEntangled : IsEntangled bell00 :=
  ⟨norm_bell00, fun ⟨u, v, _, _, h⟩ => bell00_not_exists_prodState ⟨u, v, h⟩⟩

/-- The Bell state `|β₀₁⟩` is entangled (`main.tex:318`). -/
theorem bell01_isEntangled : IsEntangled bell01 := by
  refine ⟨norm_bell01, fun ⟨u, v, _, _, h⟩ => ?_⟩
  have hcross := cross_mul_eq_of_eq_prodState h
  simp only [bell01_apply, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true,
    not_false_eq_true, Bool.true_eq_false, mul_zero] at hcross
  exact mul_ne_zero inv_sqrt_two_ne_zero inv_sqrt_two_ne_zero hcross.symm

/-- The Bell state `|β₁₀⟩` is entangled (`main.tex:318`). -/
theorem bell10_isEntangled : IsEntangled bell10 := by
  refine ⟨norm_bell10, fun ⟨u, v, _, _, h⟩ => ?_⟩
  have hcross := cross_mul_eq_of_eq_prodState h
  simp only [bell10_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
    mul_neg, neg_eq_zero] at hcross
  exact mul_ne_zero inv_sqrt_two_ne_zero inv_sqrt_two_ne_zero hcross

/-- The Bell state `|β₁₁⟩` is entangled (`main.tex:318`). -/
theorem bell11_isEntangled : IsEntangled bell11 := by
  refine ⟨norm_bell11, fun ⟨u, v, _, _, h⟩ => ?_⟩
  have hcross := cross_mul_eq_of_eq_prodState h
  simp only [bell11_apply, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true,
    not_false_eq_true, Bool.true_eq_false, mul_zero, mul_neg] at hcross
  exact mul_ne_zero inv_sqrt_two_ne_zero inv_sqrt_two_ne_zero (neg_eq_zero.mp hcross.symm)

/-! ### Additional Single-Qubit Gates Mentioned in Section 3 -/

/-- Pauli `X` gate (`main.tex:333`). -/
noncomputable abbrev pauliXGate : Matrix Bool Bool ℂ :=
  pauliX

/-- Pauli `Y` gate (`main.tex:333`). -/
noncomputable abbrev pauliYGate : Matrix Bool Bool ℂ :=
  pauliY

/-- Pauli `Z` gate (`main.tex:333`). -/
noncomputable abbrev pauliZGate : Matrix Bool Bool ℂ :=
  pauliZ

/-- Phase gate `S = diag(1, i)` (`main.tex:333`). -/
noncomputable def phaseSGate : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.I else 1

/-- The phase gate `S` is unitary. -/
theorem phaseSGate_mem_unitaryGroup : phaseSGate ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  cases a <;> cases b <;>
    simp [phaseSGate, Matrix.mul_apply, Matrix.diagonal_apply, star_eq_conjTranspose]

/-- The `T` gate `diag(1, exp(iπ/4))` on `Bool` (`main.tex:333`), matching
`Cslib.Quantum.Gate.phaseT` on `Fin 1 → Bool`. -/
noncomputable def phaseTGate : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1

/-- The `T` gate is unitary. -/
theorem phaseTGate_mem_unitaryGroup : phaseTGate ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  have hmul : Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I,
      show (starRingEnd ℂ) ((Real.pi : ℂ) / 4) = (Real.pi : ℂ) / 4 by
        rw [map_div₀, Complex.conj_ofReal, map_ofNat],
      ← Complex.exp_add]
    ring_nf
    simp
  ext a b
  cases a <;> cases b <;>
    simp [phaseTGate, Matrix.mul_apply, Matrix.diagonal_apply, star_eq_conjTranspose, hmul]

/-- The single-qubit `T` gate coincides with `Cslib.Quantum.Gate.phaseT` under the canonical
identification `Fin 1 → Bool ≃ Bool`. -/
theorem phaseT_eq_submatrix_phaseTGate :
    (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      phaseTGate.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) := by
  ext x y
  rw [Gate.phaseT_apply, Matrix.submatrix_apply, phaseTGate, Matrix.diagonal_apply]
  have hdef : (default : Fin 1) = 0 := rfl
  simp only [Equiv.funUnique_apply, hdef]
  by_cases h : x 0 = y 0 <;> simp [h]

end Papers.arxiv_2012_13925
