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

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2001_04249.QuantumPrelims
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representing Distributed and Shared Quantum Systems

Formalizes Section 3.2 (Representing Distributed Quantum Systems, `main.tex:355-419`) of Haider &
Kazmi, *An Extended Quantum Process Algebra (eQPAlg) Approach For Distributed Quantum Systems*
(`arXiv:2001.04249`), including Theorem 3 (`main.tex:376-381`), distributed unitary operations
(`main.tex:382-400`), and distributed measurements (`main.tex:401-419`).

## Main definitions

- `DistributedPartition`: disjoint variable ownership `Var_P ∩ Var_Q = ∅` for two distributed
  quantum processes `P` and `Q` (`main.tex:356-381`).

## Main results

- `distributed_unitary_prodState`, `distributed_unitary_comm`,
  `distributed_unitary_density_kronecker`, `distributed_unitary_preserves_density`: local unitary
  operations on distributed subsystems compose by tensor product (`main.tex:382-400`).
- `distributed_povm_prob_prodState`: local measurements on a product state factorize
  (`main.tex:401-419`).
- `bell_postMeasure_eq`, `bell_local_unitary_flips_conditional_partner`: on the shared entangled
  Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`, `P`'s measurement collapses `Q`'s conditional state and
  `P`'s local bit-flip `X ⊗ I` flips `Q`'s conditional post-measurement state (`main.tex:376-378`).
- `distributed_local_unitary_no_signaling`, `distributed_local_measure_no_signaling`: quantum
  no-signaling clarification showing that `Q`'s unconditioned reduced density matrix `Tr_P(ρ)` is
  invariant under all local unitaries and unconditioned measurements by `P`.
- `theorem_distributed_and_shared`: Theorem 3 (`main.tex:376-381`).
-/

public section

namespace Papers.arxiv_2001_04249

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Disjoint Variable Ownership (`main.tex:356-381`) -/

/-- A distributed partition of quantum variables into disjoint local variable sets `varsP` and
`varsQ` owned respectively by processes `P` and `Q` (`main.tex:358-381`). -/
@[ext]
structure DistributedPartition (Var : Type*) [DecidableEq Var] where
  /-- Variables owned exclusively by process `P`. -/
  varsP : Finset Var
  /-- Variables owned exclusively by process `Q`. -/
  varsQ : Finset Var
  /-- `P` and `Q` access disjoint local variable sets (`main.tex:379-380`). -/
  disjoint : Disjoint varsP varsQ

/-- Total variable set `Var_P ∪ Var_Q` of a distributed system. -/
def DistributedPartition.allVars {Var : Type*} [DecidableEq Var]
    (part : DistributedPartition Var) : Finset Var :=
  part.varsP ∪ part.varsQ

/-- A variable owned by `P` is not owned by `Q`. -/
theorem DistributedPartition.not_mem_varsQ_of_mem_varsP {Var : Type*} [DecidableEq Var]
    (part : DistributedPartition Var) {x : Var} (hx : x ∈ part.varsP) : x ∉ part.varsQ :=
  Finset.disjoint_left.mp part.disjoint hx

/-- A variable owned by `Q` is not owned by `P`. -/
theorem DistributedPartition.not_mem_varsP_of_mem_varsQ {Var : Type*} [DecidableEq Var]
    (part : DistributedPartition Var) {x : Var} (hx : x ∈ part.varsQ) : x ∉ part.varsP :=
  Finset.disjoint_right.mp part.disjoint hx

/-! ### Performing Operations on Distributed Quantum Systems (`main.tex:382-400`) -/

section DistributedOperations

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Local unitaries on `P` and `Q` act on a product state `ψ_P ⊗ ψ_Q` as the tensor product
`(U_P ⊗ U_Q)(ψ_P ⊗ ψ_Q) = (U_P ψ_P) ⊗ (U_Q ψ_Q)` (`main.tex:395-399`). -/
theorem distributed_unitary_prodState (UP : Matrix ι ι ℂ) (UQ : Matrix κ κ ℂ)
    (ψP : EuclideanSpace ℂ ι) (ψQ : EuclideanSpace ℂ κ) :
    WithLp.toLp 2 ((UP ⊗ₖ UQ) *ᵥ (prodState ψP ψQ).ofLp) =
      prodState (WithLp.toLp 2 (UP *ᵥ ψP.ofLp)) (WithLp.toLp 2 (UQ *ᵥ ψQ.ofLp)) := by
  ext ⟨i, k⟩
  simpa [prodState_apply] using congrFun (kronecker_mulVec_prodState UP UQ ψP ψQ) (i, k)

/-- On product density matrices, local unitary conjugation factorizes:
`(U_P ⊗ U_Q)(ρ_P ⊗ ρ_Q)(U_P ⊗ U_Q)† = (U_P ρ_P U_P†) ⊗ (U_Q ρ_Q U_Q†)`. -/
theorem distributed_unitary_density_kronecker (UP : Matrix ι ι ℂ) (UQ : Matrix κ κ ℂ)
    (ρP : Matrix ι ι ℂ) (ρQ : Matrix κ κ ℂ) :
    (UP ⊗ₖ UQ) * (ρP ⊗ₖ ρQ) * (UP ⊗ₖ UQ)ᴴ = (UP * ρP * UPᴴ) ⊗ₖ (UQ * ρQ * UQᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- Local operations on disjoint subsystems commute and compose as their tensor product:
`(U_P ⊗ I)(I ⊗ U_Q) = U_P ⊗ U_Q = (I ⊗ U_Q)(U_P ⊗ I)` (`main.tex:395-398`). -/
theorem distributed_unitary_comm [DecidableEq ι] [DecidableEq κ]
    (UP : Matrix ι ι ℂ) (UQ : Matrix κ κ ℂ) :
    (UP ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ UQ) = UP ⊗ₖ UQ ∧
      ((1 : Matrix ι ι ℂ) ⊗ₖ UQ) * (UP ⊗ₖ (1 : Matrix κ κ ℂ)) = UP ⊗ₖ UQ := by
  constructor
  · rw [← mul_kronecker_mul, mul_one, one_mul]
  · rw [← mul_kronecker_mul, one_mul, mul_one]

/-- Tensor products of local unitaries preserve joint density matrices (including entangled
states). -/
theorem distributed_unitary_preserves_density [DecidableEq ι] [DecidableEq κ]
    {UP : Matrix ι ι ℂ} {UQ : Matrix κ κ ℂ}
    (hUP : UP ∈ unitaryGroup ι ℂ) (hUQ : UQ ∈ unitaryGroup κ ℂ)
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix ((UP ⊗ₖ UQ) * ρ * (UP ⊗ₖ UQ)ᴴ) :=
  hρ.conj_unitary (kronecker_mem_unitaryGroup hUP hUQ)

end DistributedOperations

/-! ### Performing Measurement on Distributed Quantum Systems (`main.tex:401-419`) -/

section DistributedMeasurement

variable {A B ι κ : Type*} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Local measurements `M_P` and `M_Q` composed by tensor product (`POVM.kronecker`) yield
factorized joint outcome probabilities on any product state `ψ_P ⊗ ψ_Q` (`main.tex:413`). -/
theorem distributed_povm_prob_prodState (MP : POVM A ι) (MQ : POVM B κ)
    (ψP : EuclideanSpace ℂ ι) (ψQ : EuclideanSpace ℂ κ) (a : A) (b : B) :
    (MP.kronecker MQ).prob (prodState ψP ψQ) (a, b) = MP.prob ψP a * MQ.prob ψQ b := by
  have hC : (((MP.kronecker MQ).prob (prodState ψP ψQ) (a, b) : ℝ) : ℂ) =
      ((MP.prob ψP a * MQ.prob ψQ b : ℝ) : ℂ) := by
    rw [POVM.ofReal_prob, Complex.ofReal_mul, POVM.ofReal_prob, POVM.ofReal_prob]
    change star (prodState ψP ψQ).ofLp ⬝ᵥ ((MP.effect a ⊗ₖ MQ.effect b) *ᵥ (prodState ψP ψQ).ofLp) =
      (star ψP.ofLp ⬝ᵥ (MP.effect a *ᵥ ψP.ofLp)) * (star ψQ.ofLp ⬝ᵥ (MQ.effect b *ᵥ ψQ.ofLp))
    rw [kronecker_mulVec_prodState]
    simp only [dotProduct, Pi.star_apply, prodState_apply, star_mul', Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  exact Complex.ofReal_injective hC

end DistributedMeasurement

/-! ### Shared Entangled Effects and No-Signaling (Theorem 3, `main.tex:365-381`) -/

/-- Conditioning the Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` on `P`'s computational-basis outcome
`b` gives `(1/√2) |b⟩` on `Q`'s qubit. -/
theorem bell_condState_eq (b : Bool) :
    condState b bell = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket b := by
  ext c
  cases b <;> cases c <;> simp [condState_apply, bell_apply, ket_apply]

/-- Norm of `condState b bell` is `(√2)⁻¹`. -/
theorem norm_condState_bell (b : Bool) : ‖condState b bell‖ = (Real.sqrt 2)⁻¹ := by
  rw [bell_condState_eq, norm_smul, norm_ket, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]

/-- Normalized post-measurement state of `Q`'s qubit after `P` measures `b` on `|Φ⁺⟩` is `|b⟩`. -/
theorem bell_postMeasure_eq (b : Bool) : postMeasure b bell = ket b := by
  rw [postMeasure_def, norm_condState_bell, bell_condState_eq, inv_inv, smul_smul]
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hne
  rw [h1, one_smul]

/-- Different measurement outcomes by `P` collapse `Q`'s qubit of `|Φ⁺⟩` to distinct states
`|0⟩ ≠ |1⟩` (`main.tex:377-378`). -/
theorem bell_postMeasure_false_ne_true :
    postMeasure false bell ≠ postMeasure true bell := by
  rw [bell_postMeasure_eq, bell_postMeasure_eq]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp false) h
  simp [ket_apply] at h0

/-- Applying `P`'s local Pauli-`X` unitary (`X ⊗ I`) to the shared Bell state `|Φ⁺⟩` changes `Q`'s
conditional post-measurement state for outcome `b` from `|b⟩` to `|¬b⟩` (`main.tex:377-378`). -/
theorem bell_local_pauliX_postMeasure (b : Bool) :
    postMeasure b (unitaryEquiv (onFirst ⟨pauliX, pauliX_mem_unitaryGroup⟩) bell) = ket (!b) := by
  have hcond : condState b (unitaryEquiv (onFirst ⟨pauliX, pauliX_mem_unitaryGroup⟩) bell) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (!b) := by
    ext c
    rw [condState_apply, unitaryEquiv_apply, coe_onFirst, kronecker_one_mulVec_apply,
      pauliX_mulVec]
    cases b <;> cases c <;> simp [bell_apply, ket_apply]
  have hnorm : ‖condState b (unitaryEquiv (onFirst ⟨pauliX, pauliX_mem_unitaryGroup⟩) bell)‖ =
      (Real.sqrt 2)⁻¹ := by
    rw [hcond, norm_smul, norm_ket, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  rw [postMeasure_def, hnorm, hcond, inv_inv, smul_smul]
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hne
  rw [h1, one_smul]

/-- `P`'s local bit-flip `X ⊗ I` on `|Φ⁺⟩` strictly alters `Q`'s conditional post-measurement state
for every outcome `b`. -/
theorem bell_local_unitary_flips_conditional_partner (b : Bool) :
    postMeasure b (unitaryEquiv (onFirst ⟨pauliX, pauliX_mem_unitaryGroup⟩) bell) ≠
      postMeasure b bell := by
  rw [bell_local_pauliX_postMeasure, bell_postMeasure_eq]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ Bool => v.ofLp b) h
  cases b <;> simp [ket_apply] at h0

/-- Quantum no-signaling clarification (`main.tex:377-378`): any local unitary `U_P ⊗ I_Q` by `P`
leaves `Q`'s unconditioned reduced density matrix `Tr_P(ρ)` strictly invariant. -/
theorem distributed_local_unitary_no_signaling {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {UP : Matrix ι ι ℂ} (hUP : UP ∈ unitaryGroup ι ℂ)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ((UP ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (UP ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      partialTraceLeft ρ :=
  partialTraceLeft_conj_unitary hUP ρ

/-- Quantum no-signaling for unconditioned measurement: a non-selective computational-basis
measurement by `P` leaves `Q`'s marginal reduced density matrix `Tr_P(ρ)` invariant. -/
theorem distributed_local_measure_no_signaling {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft
        (∑ i, (single i i (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
          (single i i (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      partialTraceLeft ρ :=
  partialTraceLeft_measure ρ

/-- Theorem 3 (`main.tex:376-381`): distributed quantum systems exhibit both **shared** entangled
correlations (on `|Φ⁺⟩`, `P`'s local `X ⊗ I` alters `Q`'s conditional post-measurement state while
preserving `Q`'s unconditioned marginal) and **distributed** locality (local unitaries on `P` and
`Q` commute and compose via tensor product on disjoint subsystems). -/
theorem theorem_distributed_and_shared {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (UP : Matrix ι ι ℂ) (UQ : Matrix κ κ ℂ) :
    (∀ b : Bool,
      postMeasure b (unitaryEquiv (onFirst ⟨pauliX, pauliX_mem_unitaryGroup⟩) bell) ≠
        postMeasure b bell) ∧
    (UP ∈ unitaryGroup ι ℂ → ∀ (ρ : Matrix (ι × κ) (ι × κ) ℂ),
      partialTraceLeft ((UP ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (UP ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
        partialTraceLeft ρ) ∧
    ((UP ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ UQ) = UP ⊗ₖ UQ ∧
      ((1 : Matrix ι ι ℂ) ⊗ₖ UQ) * (UP ⊗ₖ (1 : Matrix κ κ ℂ)) = UP ⊗ₖ UQ) :=
  ⟨bell_local_unitary_flips_conditional_partner,
   fun hUP ρ => distributed_local_unitary_no_signaling hUP ρ,
   distributed_unitary_comm UP UQ⟩

end Papers.arxiv_2001_04249
