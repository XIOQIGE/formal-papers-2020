module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kartik Singhal, "Quantum Hoare Type
   Theory", arXiv:2012.02154v1, https://arxiv.org/abs/2012.02154v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum States, Table 1 Gates, and Subspace Propositions (`arXiv:2012.02154` §2.3–§2.4)

This module formalizes the finite-dimensional quantum computation background (§2.3,
`main.tex:315-432`) and the core subspace-proposition carrier of Unruh's quantum Hoare logic
(§2.4, Definitions 2.1–2.2 and unitary images, `main.tex:433-458`) from Kartik Singhal,
*Quantum Hoare Type Theory* (`arXiv:2012.02154`).

## Main definitions

* `Papers.arxiv_2012_02154.QState`: finite-qubit Hilbert space `ℋ[V] = ℂ^{V → Bool}` over a
  register index type `V`, generalizing `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2012_02154.ket0`, `ket1`, `ketPlus`, `ketMinus`, `bell00`: canonical qubit
  computational-basis, Hadamard-basis, and Bell states (`main.tex:320-358, 429`).
* `Papers.arxiv_2012_02154.czMatrix`, `gateI`, `gateX`, `gateY`, `gateZ`, `gateH`, `gateCX`,
  `gateCZ`: all seven Table 1 (`table:gates`, `main.tex:374-427`) unitary gates.
* `Papers.arxiv_2012_02154.QProp`, `stateSpan`: quantum propositions as `ℂ`-subspaces and spans
  (`Definition 2.1`, `Definition 2.2`, `main.tex:439-449`).
* `Papers.arxiv_2012_02154.unitaryImage`: unitary action `U · P = {U ψ | ψ ∈ P}` on subspaces
  (`main.tex:458`).

## Main results

* `Papers.arxiv_2012_02154.qubit_superposition`, `qubit_norm_eq_one_iff`, `qubit_measure_probs`,
  `ket0_prod_ket1_entries`, `gateX_ket0`, `bell00_measure_probs`, `bell00_not_separable`:
  §2.3 quantum-state and gate identities.
* `Papers.arxiv_2012_02154.isClosed_qProp`, `qProp_trivial_bounds`,
  `stateSpan_is_smallest_closed`, `qProp_sup_eq_span_union`,
  `mem_span_singleton_iff_global_phase`: Definitions 2.1–2.2 and subspace-logic properties.
* `Papers.arxiv_2012_02154.unitaryImage_mul`, `unitaryImage_inf`, `unitaryImage_sup`,
  `unitaryImage_span_singleton`, `unitaryImage_le_iff`: algebraic laws of `U · P`.
-/

public section

namespace Papers.arxiv_2012_02154

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Section 2.3: Quantum State Spaces, Basis States, and Table 1 Gates -/

/-- The finite-dimensional Hilbert state space `ℋ[V] = ℂ^{V → Bool}` of a qubit register indexed
by `V` (`main.tex:318, 459`). For `V = Fin n`, this coincides with `Cslib.Quantum.Qubits n`. -/
abbrev QState (V : Type*) := EuclideanSpace ℂ (V → Bool)

/-- The computational basis state `|0⟩ ∈ ℂ²` (`main.tex:326-329`). -/
noncomputable abbrev ket0 : EuclideanSpace ℂ Bool := ket false

/-- The computational basis state `|1⟩ ∈ ℂ²` (`main.tex:330-333`). -/
noncomputable abbrev ket1 : EuclideanSpace ℂ Bool := ket true

/-- The Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2` (`main.tex:624`). -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 + ket1)

/-- The Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2` (`main.tex:680-700`). -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket0 - ket1)

/-- The first Bell (EPR) state `|β₀₀⟩ = (|00⟩ + |11⟩) / √2` (`main.tex:429, 602`), directly
referencing `Cslib.Quantum.bell`. -/
noncomputable abbrev bell00 : EuclideanSpace ℂ (Bool × Bool) := Cslib.Quantum.bell

/-- Amplitude evaluation of `|0⟩`. -/
theorem ket0_apply (b : Bool) : ket0.ofLp b = if b = false then 1 else 0 := by
  exact ket_apply false b

/-- Amplitude evaluation of `|1⟩`. -/
theorem ket1_apply (b : Bool) : ket1.ofLp b = if b = true then 1 else 0 := by
  exact ket_apply true b

/-- Amplitude evaluation of the Bell state `|β₀₀⟩`. -/
theorem bell00_apply (a b : Bool) :
    bell00.ofLp (a, b) = if a = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  exact bell_apply a b

theorem ketPlus_apply (b : Bool) :
    ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases b <;> simp [ketPlus, ket0, ket1]

theorem ketMinus_apply (b : Bool) :
    ketMinus.ofLp b = (if b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases b <;> simp [ketMinus, ket0, ket1]

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_bool]
  simp only [ketPlus_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_bool]
  simp only [ketMinus_apply, ↓reduceIte, neg_one_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- Every single-qubit state `ψ ∈ ℂ²` is a superposition `α |0⟩ + β |1⟩` (`main.tex:322`). -/
theorem qubit_superposition (ψ : EuclideanSpace ℂ Bool) :
    ψ = ψ.ofLp false • ket0 + ψ.ofLp true • ket1 := by
  ext b
  cases b <;> simp [ket0, ket1]

/-- Normalization constraint `‖ψ‖ = 1 ↔ |α|² + |β|² = 1` for a single qubit (`main.tex:335`). -/
theorem qubit_norm_eq_one_iff (ψ : EuclideanSpace ℂ Bool) :
    ‖ψ‖ = 1 ↔ ‖ψ.ofLp false‖ ^ 2 + ‖ψ.ofLp true‖ ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_bool, add_comm]

/-- Computational-basis measurement probabilities of a unit qubit `α |0⟩ + β |1⟩` are `|α|²` and
`|β|²` (`main.tex:335`). -/
theorem qubit_measure_probs (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) :
    measure ψ hψ false = ENNReal.ofReal (‖ψ.ofLp false‖ ^ 2) ∧
      measure ψ hψ true = ENNReal.ofReal (‖ψ.ofLp true‖ ^ 2) := by
  exact ⟨rfl, rfl⟩

/-- Explicit Kronecker product `|0⟩ ⊗ |1⟩ = |01⟩` (`main.tex:337-357`). -/
theorem ket0_prod_ket1_eq : prodState ket0 ket1 = ket (false, true) :=
  prodState_ket false true

/-- Entrywise verification of `|0⟩ ⊗ |1⟩ = (0, 1, 0, 0)ᵀ` (`main.tex:352-357`). -/
theorem ket0_prod_ket1_entries :
    (prodState ket0 ket1).ofLp (false, false) = 0 ∧
      (prodState ket0 ket1).ofLp (false, true) = 1 ∧
      (prodState ket0 ket1).ofLp (true, false) = 0 ∧
      (prodState ket0 ket1).ofLp (true, true) = 0 := by
  simp [ket0_prod_ket1_eq]

/-- The controlled-`Z` (`CZ`) matrix `diag(1, 1, 1, -1)` on two qubits (`table:gates`,
`main.tex:415-423`). -/
noncomputable def czMatrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 && p.2 then -1 else 1

theorem czMatrix_apply (p q : Bool × Bool) :
    czMatrix p q = if p = q then (if p.1 && p.2 then -1 else 1) else 0 := by
  simp [czMatrix, Matrix.diagonal_apply]

theorem czMatrix_isHermitian : czMatrix.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [conjTranspose_apply, czMatrix_apply]

theorem czMatrix_mul_self : czMatrix * czMatrix = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Matrix.mul_apply, czMatrix_apply]

theorem czMatrix_mem_unitaryGroup : czMatrix ∈ unitaryGroup (Bool × Bool) ℂ :=
  czMatrix_isHermitian.mem_unitaryGroup_of_mul_self czMatrix_mul_self

theorem czMatrix_mulVec (v : Bool × Bool → ℂ) (a b : Bool) :
    (czMatrix *ᵥ v) (a, b) = (if a && b then -1 else 1) * v (a, b) := by
  cases a <;> cases b <;> simp [mulVec, dotProduct, czMatrix_apply]

/-- Reindexing `Cslib.Quantum.Gate.controlled Cslib.Quantum.Gate.pauliZ` equals `czMatrix`. -/
theorem controlled_pauliZ_eq_submatrix_czMatrix :
    (Gate.controlled Gate.pauliZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      czMatrix.submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  ext y x
  rw [Gate.controlled_apply, Matrix.submatrix_apply, czMatrix_apply]
  change (if y 0 = x 0 then
      if x 0 then (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => y 1) (fun _ => x 1)
      else if y 1 = x 1 then 1 else 0
    else 0) = if (y 0, y 1) = (x 0, x 1) then (if y 0 && y 1 then -1 else 1) else 0
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp

/-- Identity gate `I` (`table:gates`, `main.tex:378-381`). -/
noncomputable def gateI : unitaryGroup Bool ℂ := 1

/-- Pauli-`X` gate `X` (`table:gates`, `main.tex:382-387`). -/
noncomputable def gateX : unitaryGroup Bool ℂ := ⟨pauliX, pauliX_mem_unitaryGroup⟩

/-- Pauli-`Y` gate `Y` (`table:gates`, `main.tex:388-393`). -/
noncomputable def gateY : unitaryGroup Bool ℂ := ⟨pauliY, pauliY_mem_unitaryGroup⟩

/-- Pauli-`Z` gate `Z` (`table:gates`, `main.tex:394-399`). -/
noncomputable def gateZ : unitaryGroup Bool ℂ := ⟨pauliZ, pauliZ_mem_unitaryGroup⟩

/-- Hadamard gate `H` (`table:gates`, `main.tex:400-405`). -/
noncomputable def gateH : unitaryGroup Bool ℂ :=
  ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

/-- Controlled-NOT gate `CX` (`table:gates`, `main.tex:406-414`). -/
noncomputable def gateCX : unitaryGroup (Bool × Bool) ℂ :=
  ⟨Gate.cnotMatrix, Gate.cnotMatrix_mem_unitaryGroup⟩

/-- Controlled-`Z` gate `CZ` (`table:gates`, `main.tex:415-423`). -/
noncomputable def gateCZ : unitaryGroup (Bool × Bool) ℂ :=
  ⟨czMatrix, czMatrix_mem_unitaryGroup⟩

theorem gateI_coe : (gateI : Matrix Bool Bool ℂ) = 1 := by rfl
theorem gateX_coe : (gateX : Matrix Bool Bool ℂ) = pauliX := by rfl
theorem gateY_coe : (gateY : Matrix Bool Bool ℂ) = pauliY := by rfl
theorem gateZ_coe : (gateZ : Matrix Bool Bool ℂ) = pauliZ := by rfl
theorem gateH_coe : (gateH : Matrix Bool Bool ℂ) = Gate.hadamardMatrix := by rfl
theorem gateCX_coe : (gateCX : Matrix (Bool × Bool) (Bool × Bool) ℂ) = Gate.cnotMatrix := by rfl
theorem gateCZ_coe : (gateCZ : Matrix (Bool × Bool) (Bool × Bool) ℂ) = czMatrix := by rfl

/-- `X |0⟩ = |1⟩` (`main.tex:361-372`). -/
theorem gateX_ket0 : unitaryEquiv gateX ket0 = ket1 := by
  ext b
  cases b <;> simp [gateX, ket0, ket1]

/-- `X |1⟩ = |0⟩`. -/
theorem gateX_ket1 : unitaryEquiv gateX ket1 = ket0 := by
  ext b
  cases b <;> simp [gateX, ket0, ket1]

/-- `H |0⟩ = |+⟩` (`main.tex:624`). -/
theorem gateH_ket0 : unitaryEquiv gateH ket0 = ketPlus := by
  ext b
  cases b <;> simp [gateH, ket0, ketPlus_apply, Gate.hadamardMatrix_mulVec]

/-- `H |1⟩ = |-⟩` (`main.tex:680-700`). -/
theorem gateH_ket1 : unitaryEquiv gateH ket1 = ketMinus := by
  ext b
  cases b <;> simp [gateH, ket1, ketMinus_apply, Gate.hadamardMatrix_mulVec]

/-- `H |+⟩ = |0⟩`. -/
theorem gateH_ketPlus : unitaryEquiv gateH ketPlus = ket0 := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b
  cases b
  · simp only [gateH, unitaryEquiv_apply, Gate.hadamardMatrix_mulVec, ketPlus_apply,
      ket0, ket_apply, ↓reduceIte, Bool.false_eq_true, one_mul]
    linear_combination 2 * hs
  · simp only [gateH, unitaryEquiv_apply, Gate.hadamardMatrix_mulVec, ketPlus_apply,
      ket0, ket_apply, ↓reduceIte, Bool.true_eq_false]
    ring

/-- `H |-⟩ = |1⟩`. -/
theorem gateH_ketMinus : unitaryEquiv gateH ketMinus = ket1 := by
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b
  cases b
  · simp only [gateH, unitaryEquiv_apply, Gate.hadamardMatrix_mulVec, ketMinus_apply,
      ket1, ket_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [gateH, unitaryEquiv_apply, Gate.hadamardMatrix_mulVec, ketMinus_apply,
      ket1, ket_apply, ↓reduceIte, Bool.false_eq_true]
    linear_combination 2 * hs

/-- `CX (|+⟩ ⊗ |0⟩) = |β₀₀⟩` (`main.tex:602, 624`). -/
theorem gateCX_ketPlus_ket0 : unitaryEquiv gateCX (prodState ketPlus ket0) = bell00 := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [gateCX, ketPlus_apply, ket0, bell00, bell_apply]

/-- Measuring the first Bell state `|β₀₀⟩` yields `00` and `11` each with probability `1/2`, and
`01`, `10` with probability `0` (`main.tex:429`). -/
theorem bell00_measure_probs :
    measure bell00 norm_bell (false, false) = (2 : ENNReal)⁻¹ ∧
      measure bell00 norm_bell (true, true) = (2 : ENNReal)⁻¹ ∧
      measure bell00 norm_bell (false, true) = 0 ∧
      measure bell00 norm_bell (true, false) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [measure_apply, bell00, bell_apply]

/-- The Bell state `|β₀₀⟩` is genuinely entangled: it cannot be written as a product state
`φ ⊗ ψ` (`main.tex:429`). -/
theorem bell00_not_separable :
    ∀ φ ψ : EuclideanSpace ℂ Bool, prodState φ ψ ≠ bell00 := by
  intro φ ψ h
  have h00 : φ.ofLp false * ψ.ofLp false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simpa [bell00, bell_apply] using congrArg (fun v => v.ofLp (false, false)) h
  have h11 : φ.ofLp true * ψ.ofLp true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simpa [bell00, bell_apply] using congrArg (fun v => v.ofLp (true, true)) h
  have h01 : φ.ofLp false * ψ.ofLp true = 0 := by
    simpa [bell00, bell_apply] using congrArg (fun v => v.ofLp (false, true)) h
  have h10 : φ.ofLp true * ψ.ofLp false = 0 := by
    simpa [bell00, bell_apply] using congrArg (fun v => v.ofLp (true, false)) h
  have hprod : (φ.ofLp false * ψ.ofLp false) * (φ.ofLp true * ψ.ofLp true) =
      (φ.ofLp false * ψ.ofLp true) * (φ.ofLp true * ψ.ofLp false) := by ring
  rw [h00, h11, h01, h10, mul_zero] at hprod
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq] at hprod
  norm_num at hprod

/-! ### Section 2.4: Subspaces as Quantum Propositions (Definitions 2.1–2.2) -/

/-- **Definition 2.1 (Vector Subspace, `main.tex:439-441`)**: a quantum proposition on register `V`
is a `ℂ`-linear subspace of `ℋ[V] = QState V` (nonempty, closed under `+` and `•`). -/
abbrev QProp (V : Type*) := Submodule ℂ (QState V)

/-- Every subspace of a finite-dimensional state space `QState V` is topologically closed
(`Definition 2.2`, `main.tex:448`). -/
theorem isClosed_qProp {V : Type*} [Finite V] (P : QProp V) :
    IsClosed (P : Set (QState V)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Submodule.isClosed_of_finiteDimensional P

/-- **Remark (`main.tex:443-445`)**: every state space possesses the trivial subspaces `⊥ = {0}`
and `⊤ = ℋ[V]`, bounding all propositions `⊥ ≤ P ≤ ⊤`. -/
theorem qProp_trivial_bounds {V : Type*} (P : QProp V) :
    ((⊥ : QProp V) : Set (QState V)) = {0} ∧
      ((⊤ : QProp V) : Set (QState V)) = Set.univ ∧
      ⊥ ≤ P ∧ P ≤ ⊤ :=
  ⟨Submodule.bot_coe, Submodule.top_coe, bot_le, le_top⟩

/-- **Definition 2.2 (Span of state vectors, `main.tex:447-449`)**: `span(S)` is the smallest
(closed) subspace containing `S`. -/
noncomputable abbrev stateSpan {V : Type*} (S : Set (QState V)) : QProp V :=
  Submodule.span ℂ S

theorem stateSpan_is_smallest_closed {V : Type*} [Finite V] (S : Set (QState V)) :
    IsClosed (stateSpan S : Set (QState V)) ∧ S ⊆ (stateSpan S : Set (QState V)) ∧
      ∀ P : QProp V, S ⊆ (P : Set (QState V)) → stateSpan S ≤ P :=
  ⟨isClosed_qProp _, Submodule.subset_span, fun _ h => Submodule.span_le.mpr h⟩

/-- Quantum disjunction `P ∨ Q` is the span of the union `span(P ∪ Q)` (`main.tex:457`). -/
theorem qProp_sup_eq_span_union {V : Type*} (P Q : QProp V) :
    P ⊔ Q = stateSpan ((P : Set (QState V)) ∪ (Q : Set (QState V))) := by
  rw [stateSpan, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

/-- Global-phase characterization (`main.tex:465`): two unit vectors lie in the same 1-dimensional
span iff they differ by a unit-modulus global phase `c ∈ ℂ`, `‖c‖ = 1`. -/
theorem mem_span_singleton_iff_global_phase {V : Type*} [Fintype V] [DecidableEq V]
    {ψ φ : QState V} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    φ ∈ Submodule.span ℂ ({ψ} : Set (QState V)) ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    rw [norm_smul, hψ, mul_one] at hφ
    exact hφ
  · rintro ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩

/-! ### Unitary Action on Subspaces (`U · P`, `main.tex:458`) -/

/-- Inverse of `unitaryEquiv U` is `unitaryEquiv U⁻¹`. -/
theorem unitaryEquiv_symm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : (unitaryEquiv U).symm = unitaryEquiv U⁻¹ := by
  ext ψ y
  have h : (unitaryEquiv U).symm ψ = unitaryEquiv U⁻¹ ψ := by
    rw [LinearIsometryEquiv.symm_apply_eq, ← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]
  exact congrArg (fun v => v.ofLp y) h

/-- The unitary image `U · P = {U ψ | ψ ∈ P}` of a quantum proposition `P` under a unitary
operator `U` (`main.tex:458`). -/
noncomputable def unitaryImage {V : Type*} [Fintype V] [DecidableEq V]
    (U : unitaryGroup (V → Bool) ℂ) (P : QProp V) : QProp V :=
  P.map (unitaryEquiv U).toLinearMap

section UnitaryImageAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_unitaryImage_iff (U : unitaryGroup (V → Bool) ℂ) (P : QProp V) (ψ : QState V) :
    ψ ∈ unitaryImage U P ↔ (unitaryEquiv U).symm ψ ∈ P := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    simpa using hφ
  · intro h
    exact ⟨(unitaryEquiv U).symm ψ, h, (unitaryEquiv U).apply_symm_apply ψ⟩

theorem unitaryEquiv_mem_unitaryImage_iff (U : unitaryGroup (V → Bool) ℂ) (P : QProp V)
    (ψ : QState V) :
    unitaryEquiv U ψ ∈ unitaryImage U P ↔ ψ ∈ P := by
  rw [mem_unitaryImage_iff]
  simp

@[simp] theorem unitaryImage_one (P : QProp V) : unitaryImage 1 P = P := by
  ext ψ
  rw [mem_unitaryImage_iff, unitaryEquiv_symm_eq, inv_one, unitaryEquiv_one]

theorem unitaryImage_mul (U W : unitaryGroup (V → Bool) ℂ) (P : QProp V) :
    unitaryImage (U * W) P = unitaryImage U (unitaryImage W P) := by
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨unitaryEquiv W φ, ⟨φ, hφ, rfl⟩, (unitaryEquiv_mul U W φ).symm⟩
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨φ, hφ, unitaryEquiv_mul U W φ⟩

@[gcongr] theorem unitaryImage_mono (U : unitaryGroup (V → Bool) ℂ) {P Q : QProp V} (h : P ≤ Q) :
    unitaryImage U P ≤ unitaryImage U Q :=
  Submodule.map_mono h

@[simp] theorem unitaryImage_top (U : unitaryGroup (V → Bool) ℂ) :
    unitaryImage U ⊤ = ⊤ := by
  ext ψ
  simp [mem_unitaryImage_iff]

@[simp] theorem unitaryImage_bot (U : unitaryGroup (V → Bool) ℂ) :
    unitaryImage U ⊥ = ⊥ :=
  Submodule.map_bot _

theorem unitaryImage_inf (U : unitaryGroup (V → Bool) ℂ) (P Q : QProp V) :
    unitaryImage U (P ⊓ Q) = unitaryImage U P ⊓ unitaryImage U Q := by
  ext ψ
  simp [mem_unitaryImage_iff]

theorem unitaryImage_sup (U : unitaryGroup (V → Bool) ℂ) (P Q : QProp V) :
    unitaryImage U (P ⊔ Q) = unitaryImage U P ⊔ unitaryImage U Q :=
  Submodule.map_sup P Q _

theorem unitaryImage_span_singleton (U : unitaryGroup (V → Bool) ℂ) (ψ : QState V) :
    unitaryImage U (Submodule.span ℂ ({ψ} : Set (QState V))) =
      Submodule.span ℂ ({unitaryEquiv U ψ} : Set (QState V)) := by
  rw [unitaryImage, Submodule.map_span, Set.image_singleton]
  rfl

theorem unitaryImage_le_iff (U : unitaryGroup (V → Bool) ℂ) (P Q : QProp V) :
    unitaryImage U P ≤ Q ↔ P ≤ unitaryImage U⁻¹ Q := by
  constructor
  · intro h ψ hψ
    rw [mem_unitaryImage_iff, unitaryEquiv_symm_eq, inv_inv]
    exact h ⟨ψ, hψ, rfl⟩
  · rintro h _ ⟨ψ, hψ, rfl⟩
    have h1 := h hψ
    rw [mem_unitaryImage_iff, unitaryEquiv_symm_eq, inv_inv] at h1
    exact h1

end UnitaryImageAPI

end Papers.arxiv_2012_02154
