module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Lvzhou Li, "Query complexity
   of unitary operation discrimination", arXiv:2012.02944, https://arxiv.org/abs/2012.02944,
   DOI: https://doi.org/10.1016/j.physa.2022.127863. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Core Definitions for Unitary Operation Discrimination

Formalizes the core definitions of Xiaowei Huang and Lvzhou Li, *Query complexity of unitary
operation discrimination* (`arXiv:2012.02944`, Sections 2–3):

- `unitaryFidelity`: fidelity `F(U₁, U₂) = min_{‖ψ‖=1} |⟨ψ | U₁† U₂ | ψ⟩|`
  (Eq. (1)), together with the ancilla-assisted form `unitaryFidelityAncilla`
  (Footnote 1).
- `unitCircleArc` and `eigenArcLength`: the smallest arc length `Θ(W)` on the unit circle
  containing all eigenvalues of a unitary matrix `W` (Section 2, Fig. 3).
- `pureStateTraceDist`: the trace-norm distance `‖ |φ⟩⟨φ| - |ψ⟩⟨ψ| ‖_{tr}`
  between two pure states (Section 2, Eq. (7)).
- `QueryProcedure`: a `T`-query adaptive discrimination procedure with initial unit state
  `|φ₀⟩` and auxiliary unitaries `W₀, ..., W_T` acting on system `ℂ^ι`
  and ancilla `ℂ^κ` (Section 3, Fig. 2), with intermediate states `|φ_i^k⟩`
  (`stateAt`), final states `|Φ_i⟩` (`finalState`), and step trace distances `D_k`
  (`traceDistStep`).
- `QueryProcedure.DiscriminatesBoundedError`, `QueryProcedure.DiscriminatesOneSidedError`,
  `DiscriminatedBoundedError`, and `DiscriminatedOneSidedError`: bounded-error and one-sided
  error discrimination (Definition 1).
-/

public section

namespace Papers.arxiv_2012_02944

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder

section UnitaryInvariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fidelity of two unitary operations `U₁` and `U₂` on `ℂ^ι`, defined by
`F(U₁, U₂) = inf_{‖ψ‖ = 1} |⟨ψ | U₁† U₂ | ψ⟩|` (Eq. (1)). -/
noncomputable def unitaryFidelity (U₁ U₂ : Matrix ι ι ℂ) : ℝ :=
  sInf { r : ℝ | ∃ ψ : EuclideanSpace ℂ ι,
    ‖ψ‖ = 1 ∧ r = ‖inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ)‖ }

/-- `unitaryFidelity U₁ U₂` is bounded above by `|⟨ψ | U₁† U₂ | ψ⟩|` for every unit state `ψ`. -/
theorem unitaryFidelity_le_norm_inner (U₁ U₂ : Matrix ι ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    unitaryFidelity U₁ U₂ ≤ ‖inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ)‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨ψ, hψ, rfl⟩

/-- Lower-bound characterization for `unitaryFidelity`: any lower bound on `|⟨ψ | U₁† U₂ | ψ⟩|`
over all unit states `ψ` bounds `unitaryFidelity U₁ U₂` from below. -/
theorem le_unitaryFidelity [Nonempty ι] (U₁ U₂ : Matrix ι ι ℂ) {c : ℝ}
    (hc : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → c ≤ ‖inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ)‖) :
    c ≤ unitaryFidelity U₁ U₂ := by
  let i₀ : ι := Classical.arbitrary ι
  let ψ₀ : EuclideanSpace ℂ ι := ket i₀
  have hψ₀ : ‖ψ₀‖ = 1 := norm_ket i₀
  refine le_csInf ⟨_, ψ₀, hψ₀, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hc ψ hψ

/-- The ancilla-assisted fidelity of `U₁` and `U₂` with ancilla space `ℂ^κ`, defined by
`inf_{‖Φ‖ = 1} |⟨Φ | (U₁† U₂ ⊗ I_κ) | Φ⟩|` (Footnote 1 of Section 2). -/
noncomputable def unitaryFidelityAncilla (κ : Type*) [Fintype κ] [DecidableEq κ]
    (U₁ U₂ : Matrix ι ι ℂ) : ℝ :=
  sInf { r : ℝ | ∃ Φ : EuclideanSpace ℂ (ι × κ),
    ‖Φ‖ = 1 ∧ r = ‖inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ)‖ }

/-- `unitaryFidelityAncilla` is bounded above by `|⟨Φ | (U₁† U₂ ⊗ I_κ) | Φ⟩|` for every unit
state `Φ`. -/
theorem unitaryFidelityAncilla_le_norm_inner {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U₁ U₂ : Matrix ι ι ℂ) {Φ : EuclideanSpace ℂ (ι × κ)} (hΦ : ‖Φ‖ = 1) :
    unitaryFidelityAncilla κ U₁ U₂ ≤
      ‖inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ)‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨Φ, hΦ, rfl⟩

/-- Lower-bound characterization for `unitaryFidelityAncilla`. -/
theorem le_unitaryFidelityAncilla {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    [Nonempty ι] (U₁ U₂ : Matrix ι ι ℂ) {c : ℝ}
    (hc : ∀ Φ : EuclideanSpace ℂ (ι × κ), ‖Φ‖ = 1 →
      c ≤ ‖inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ)‖) :
    c ≤ unitaryFidelityAncilla κ U₁ U₂ := by
  let p₀ : ι × κ := (Classical.arbitrary ι, Classical.arbitrary κ)
  refine le_csInf ⟨_, ket p₀, norm_ket p₀, rfl⟩ ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact hc Φ hΦ

/-- Closed counterclockwise arc of length `L` starting at angle `α` on the complex unit circle:
`{ exp (i θ) | θ ∈ [α, α + L] }`. -/
def unitCircleArc (α L : ℝ) : Set ℂ :=
  { z : ℂ | ∃ θ ∈ Set.Icc α (α + L), z = Complex.exp (Complex.I * (θ : ℂ)) }

/-- Characterization of membership in `unitCircleArc`. -/
theorem mem_unitCircleArc_iff {α L : ℝ} {z : ℂ} :
    z ∈ unitCircleArc α L ↔
      ∃ θ ∈ Set.Icc α (α + L), z = Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- `unitCircleArc α L` is monotone in the arc length `L`. -/
theorem unitCircleArc_mono {α L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) :
    unitCircleArc α L₁ ⊆ unitCircleArc α L₂ := by
  rintro z ⟨θ, ⟨h₁, h₂⟩, rfl⟩
  exact ⟨θ, ⟨h₁, h₂.trans (by linarith)⟩, rfl⟩

/-- The length `Θ(W)` of the smallest closed arc on the unit circle containing all eigenvalues
(the complex spectrum) of a matrix `W` (Section 2, Fig. 3). -/
noncomputable def eigenArcLength (W : Matrix ι ι ℂ) : ℝ :=
  sInf { L : ℝ | 0 ≤ L ∧ ∃ α : ℝ, spectrum ℂ W ⊆ unitCircleArc α L }

/-- Upper bound for `eigenArcLength`: any nonnegative arc covering `spectrum ℂ W` bounds
`eigenArcLength W` from above. -/
theorem eigenArcLength_le (W : Matrix ι ι ℂ) {α L : ℝ} (hL : 0 ≤ L)
    (hcov : spectrum ℂ W ⊆ unitCircleArc α L) :
    eigenArcLength W ≤ L :=
  csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩ ⟨hL, α, hcov⟩

/-- Lower bound for `eigenArcLength`: if at least one covering arc exists and every covering arc
has length at least `c`, then `c ≤ eigenArcLength W`. -/
theorem le_eigenArcLength (W : Matrix ι ι ℂ) {c : ℝ}
    (hex : ∃ L : ℝ, 0 ≤ L ∧ ∃ α : ℝ, spectrum ℂ W ⊆ unitCircleArc α L)
    (hc : ∀ L : ℝ, 0 ≤ L → ∀ α : ℝ, spectrum ℂ W ⊆ unitCircleArc α L → c ≤ L) :
    c ≤ eigenArcLength W := by
  refine le_csInf hex ?_
  rintro L ⟨hL, α, hcov⟩
  exact hc L hL α hcov

/-- The trace-norm distance `‖ |φ⟩⟨φ| - |ψ⟩⟨ψ| ‖_{tr}` between two pure states `φ` and `ψ`
(without the factor `1/2`, matching the paper's convention in Section 2, Eq. (7)). -/
noncomputable def pureStateTraceDist (φ ψ : EuclideanSpace ℂ ι) : ℝ :=
  (pureState φ - pureState ψ).traceNorm

/-- `pureStateTraceDist` equals the matrix trace norm `(pureState φ - pureState ψ).traceNorm`. -/
theorem pureStateTraceDist_eq_traceNorm (φ ψ : EuclideanSpace ℂ ι) :
    pureStateTraceDist φ ψ = (pureState φ - pureState ψ).traceNorm := by
  rfl

/-- Relation between `pureStateTraceDist` and `Cslib.Quantum.traceDistance` (factor of `2`). -/
theorem pureStateTraceDist_eq_two_mul_traceDistance (φ ψ : EuclideanSpace ℂ ι) :
    pureStateTraceDist φ ψ = 2 * traceDistance (pureState φ) (pureState ψ) := by
  simp only [pureStateTraceDist, traceDistance]
  ring

/-- `pureStateTraceDist` is nonnegative. -/
theorem pureStateTraceDist_nonneg (φ ψ : EuclideanSpace ℂ ι) :
    0 ≤ pureStateTraceDist φ ψ :=
  Matrix.traceNorm_nonneg _

/-- `pureStateTraceDist` of a state with itself is zero. -/
@[simp]
theorem pureStateTraceDist_self (φ : EuclideanSpace ℂ ι) :
    pureStateTraceDist φ φ = 0 := by
  rw [pureStateTraceDist_eq_two_mul_traceDistance, traceDistance_self, mul_zero]

/-- Symmetry of `pureStateTraceDist`. -/
theorem pureStateTraceDist_comm (φ ψ : EuclideanSpace ℂ ι) :
    pureStateTraceDist φ ψ = pureStateTraceDist ψ φ := by
  rw [pureStateTraceDist_eq_two_mul_traceDistance, pureStateTraceDist_eq_two_mul_traceDistance,
    traceDistance_comm]

/-- Triangle inequality for `pureStateTraceDist`. -/
theorem pureStateTraceDist_triangle (φ χ ψ : EuclideanSpace ℂ ι) :
    pureStateTraceDist φ ψ ≤ pureStateTraceDist φ χ + pureStateTraceDist χ ψ := by
  simp only [pureStateTraceDist_eq_two_mul_traceDistance]
  linarith [traceDistance_triangle (pureState φ) (pureState χ) (pureState ψ)]

/-- Unitary invariance of `pureStateTraceDist`. -/
theorem pureStateTraceDist_unitary_mul {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (φ ψ : EuclideanSpace ℂ ι) :
    pureStateTraceDist (U.toEuclideanLin φ) (U.toEuclideanLin ψ) = pureStateTraceDist φ ψ := by
  rw [pureStateTraceDist_eq_two_mul_traceDistance, pureStateTraceDist_eq_two_mul_traceDistance,
    ← densityConj_pureState, ← densityConj_pureState,
    traceDistance_densityConj (mem_unitaryGroup_iff'.mp hU)]

end UnitaryInvariants

section QueryProcedures

/-- A `T`-query adaptive unitary discrimination procedure on system space `ℂ^ι` with ancilla space
`ℂ^κ` (Section 3, Fig. 2): an initial unit state `|φ₀⟩` and `T + 1` fixed auxiliary unitaries
`W₀, W₁, ..., W_T` acting on `ℂ^(ι × κ)`. -/
@[ext]
structure QueryProcedure (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (T : ℕ) where
  /-- Initial unit state `|φ₀⟩` on `ℂ^(ι × κ)`. -/
  initState : EuclideanSpace ℂ (ι × κ)
  /-- Normalization `‖|φ₀⟩‖ = 1`. -/
  norm_initState : ‖initState‖ = 1
  /-- Fixed auxiliary unitaries `W₀, W₁, ..., W_T`. -/
  auxUnitary : Fin (T + 1) → Matrix (ι × κ) (ι × κ) ℂ
  /-- Every auxiliary operator `W_k` is unitary. -/
  unitary_auxUnitary : ∀ k : Fin (T + 1), auxUnitary k ∈ unitaryGroup (ι × κ) ℂ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A unitary matrix tensored with the identity on an ancilla space is unitary. -/
theorem kronecker_one_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    (U ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ unitaryGroup (ι × κ) ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
    mem_unitaryGroup_iff.mp hU, Matrix.mul_one, one_kronecker_one]

/-- Applying a unitary matrix via `toEuclideanLin` preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (v : EuclideanSpace ℂ α) :
    ‖U.toEuclideanLin v‖ = ‖v‖ := by
  have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v
  exact h

/-- Applying a unitary matrix via `toEuclideanLin` preserves inner products. -/
theorem inner_toEuclideanLin_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (v w : EuclideanSpace ℂ α) :
    inner ℂ (U.toEuclideanLin v) (U.toEuclideanLin w) = inner ℂ v w := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hcomp : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = (Uᴴ * U).toEuclideanLin v := by
    change Matrix.toLpLin 2 2 Uᴴ (Matrix.toLpLin 2 2 U v) = Matrix.toLpLin 2 2 (Uᴴ * U) v
    rw [Matrix.toLpLin_mul_same]
    rfl
  rw [hcomp, ← Matrix.star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU]
  change inner ℂ (Matrix.toLpLin 2 2 1 v) w = inner ℂ v w
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private noncomputable def stateAtAux {T : ℕ} (P : QueryProcedure ι κ T) (U : Matrix ι ι ℂ) :
    (m : ℕ) → m ≤ T → EuclideanSpace ℂ (ι × κ)
  | 0, _ => (P.auxUnitary 0).toEuclideanLin P.initState
  | m + 1, hm =>
      (P.auxUnitary ⟨m + 1, Nat.lt_succ_of_le hm⟩).toEuclideanLin
        ((U ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin (stateAtAux P U m (Nat.le_of_succ_le hm)))

/-- The intermediate state `|φ^k⟩ = W_k (U ⊗ I) ⋯ W₀ |φ₀⟩` after `k` queries to `U`
(Eq. (15)–(16), `main.tex:275-278`). -/
noncomputable def QueryProcedure.stateAt {T : ℕ} (P : QueryProcedure ι κ T) (U : Matrix ι ι ℂ)
    (k : Fin (T + 1)) : EuclideanSpace ℂ (ι × κ) :=
  stateAtAux P U k.val (Nat.le_of_lt_succ k.isLt)

/-- Base case `|φ^0⟩ = W₀ |φ₀⟩`. -/
@[simp]
theorem QueryProcedure.stateAt_zero {T : ℕ} (P : QueryProcedure ι κ T) (U : Matrix ι ι ℂ) :
    P.stateAt U 0 = (P.auxUnitary 0).toEuclideanLin P.initState := by
  rfl

/-- Recurrence `|φ^{k+1}⟩ = W_{k+1} (U ⊗ I) |φ^k⟩` (Eq. (16)). -/
@[simp]
theorem QueryProcedure.stateAt_succ {T : ℕ} (P : QueryProcedure ι κ T) (U : Matrix ι ι ℂ)
    (k : Fin T) :
    P.stateAt U k.succ =
      (P.auxUnitary k.succ).toEuclideanLin
        ((U ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin (P.stateAt U k.castSucc)) := by
  rfl

/-- The final output state `|Φ⟩ = |φ^T⟩ = W_T (U ⊗ I) ⋯ W₀ |φ₀⟩` (Eq. (8)). -/
noncomputable def QueryProcedure.finalState {T : ℕ} (P : QueryProcedure ι κ T)
    (U : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × κ) :=
  P.stateAt U (Fin.last T)

/-- `finalState` is the `T`-th intermediate state `stateAt U (Fin.last T)`. -/
theorem QueryProcedure.finalState_eq_stateAt {T : ℕ} (P : QueryProcedure ι κ T)
    (U : Matrix ι ι ℂ) :
    P.finalState U = P.stateAt U (Fin.last T) := by
  rfl

/-- Every intermediate state `|φ^k⟩` has unit norm when `U` is unitary. -/
theorem QueryProcedure.norm_stateAt {T : ℕ} (P : QueryProcedure ι κ T) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (k : Fin (T + 1)) :
    ‖P.stateAt U k‖ = 1 := by
  refine Fin.induction ?_ ?_ k
  · rw [stateAt_zero, norm_toEuclideanLin_of_mem_unitaryGroup (P.unitary_auxUnitary 0),
      P.norm_initState]
  · intro j ih
    rw [stateAt_succ, norm_toEuclideanLin_of_mem_unitaryGroup (P.unitary_auxUnitary j.succ),
      norm_toEuclideanLin_of_mem_unitaryGroup (kronecker_one_mem_unitaryGroup hU), ih]

/-- The final state `|Φ⟩` has unit norm when `U` is unitary. -/
theorem QueryProcedure.norm_finalState {T : ℕ} (P : QueryProcedure ι κ T) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    ‖P.finalState U‖ = 1 :=
  P.norm_stateAt hU (Fin.last T)

/-- Stepwise trace-norm distance `D_k = ‖ |φ₁^k⟩ - |φ₂^k⟩ ‖_{tr}` at query step `k`
(Eq. (17), `main.tex:281`). -/
noncomputable def QueryProcedure.traceDistStep {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) (k : Fin (T + 1)) : ℝ :=
  pureStateTraceDist (P.stateAt U₁ k) (P.stateAt U₂ k)

/-- `D_k` equals `pureStateTraceDist` of the `k`-th intermediate states. -/
theorem QueryProcedure.traceDistStep_eq_pureStateTraceDist {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) (k : Fin (T + 1)) :
    P.traceDistStep U₁ U₂ k = pureStateTraceDist (P.stateAt U₁ k) (P.stateAt U₂ k) := by
  rfl

/-- At `k = T`, `D_T` is the trace-norm distance between the final states `|Φ₁⟩` and `|Φ₂⟩`. -/
theorem QueryProcedure.traceDistStep_last {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) :
    P.traceDistStep U₁ U₂ (Fin.last T) =
      pureStateTraceDist (P.finalState U₁) (P.finalState U₂) := by
  rfl

/-- Procedure `P` discriminates `U₁` and `U₂` with bounded error `ε` (Definition 1(i)): there
exists a 2-outcome POVM `{Π₁, Π₂}` (indexed by `false, true : Bool`)
such that `⟨Φ₁ | Π₁ | Φ₁⟩ ≥ 1 - ε` and `⟨Φ₂ | Π₂ | Φ₂⟩ ≥ 1 - ε`. -/
def QueryProcedure.DiscriminatesBoundedError {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  ∃ M : POVM Bool (ι × κ),
    1 - ε ≤ M.prob (P.finalState U₁) false ∧ 1 - ε ≤ M.prob (P.finalState U₂) true

/-- Characterization of `QueryProcedure.DiscriminatesBoundedError`. -/
theorem QueryProcedure.discriminatesBoundedError_iff {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) (ε : ℝ) :
    P.DiscriminatesBoundedError U₁ U₂ ε ↔
      ∃ M : POVM Bool (ι × κ),
        1 - ε ≤ M.prob (P.finalState U₁) false ∧ 1 - ε ≤ M.prob (P.finalState U₂) true := by
  rfl

/-- Procedure `P` discriminates `U₁` and `U₂` with one-sided error `ε` (Definition 1(ii)): there
exists a 3-outcome POVM `{Π₀, Π₁, Π₂}` (indexed by `Fin 3`, where `0` is
the inconclusive outcome and `1, 2` identify `U₁, U₂`) such that
`⟨Φ₂ | Π₁ | Φ₂⟩ = 0`, `⟨Φ₁ | Π₂ | Φ₁⟩ = 0`, and `⟨Φ_i | Π₀ | Φ_i⟩ ≤ ε` for `i = 1, 2`. -/
def QueryProcedure.DiscriminatesOneSidedError {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) (ε : ℝ) : Prop :=
  ∃ M : POVM (Fin 3) (ι × κ),
    M.prob (P.finalState U₂) 1 = 0 ∧
    M.prob (P.finalState U₁) 2 = 0 ∧
    M.prob (P.finalState U₁) 0 ≤ ε ∧
    M.prob (P.finalState U₂) 0 ≤ ε

/-- Characterization of `QueryProcedure.DiscriminatesOneSidedError`. -/
theorem QueryProcedure.discriminatesOneSidedError_iff {T : ℕ} (P : QueryProcedure ι κ T)
    (U₁ U₂ : Matrix ι ι ℂ) (ε : ℝ) :
    P.DiscriminatesOneSidedError U₁ U₂ ε ↔
      ∃ M : POVM (Fin 3) (ι × κ),
        M.prob (P.finalState U₂) 1 = 0 ∧
        M.prob (P.finalState U₁) 2 = 0 ∧
        M.prob (P.finalState U₁) 0 ≤ ε ∧
        M.prob (P.finalState U₂) 0 ≤ ε := by
  rfl

/-- Reindex the ancilla register of a `QueryProcedure` along an equivalence `e : κ ≃ κ'`. -/
noncomputable def QueryProcedure.reindexAncilla {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {T : ℕ} (P : QueryProcedure ι κ T) (e : κ ≃ κ') : QueryProcedure ι κ' T where
  initState := WithLp.toLp 2 (P.initState.ofLp ∘ (Equiv.prodCongr (Equiv.refl ι) e).symm)
  norm_initState := by
    let eqv := Equiv.prodCongr (Equiv.refl ι) e
    have hsq : ‖(WithLp.toLp 2 (P.initState.ofLp ∘ eqv.symm) : EuclideanSpace ℂ (ι × κ'))‖ ^ 2 =
        ‖P.initState‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply]
      exact Fintype.sum_equiv eqv.symm _ _ fun _ => rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 (P.initState.ofLp ∘ eqv.symm) :
      EuclideanSpace ℂ (ι × κ')), P.norm_initState]
  auxUnitary k :=
    (P.auxUnitary k).submatrix (Equiv.prodCongr (Equiv.refl ι) e).symm
      (Equiv.prodCongr (Equiv.refl ι) e).symm
  unitary_auxUnitary k := by
    let eqv := Equiv.prodCongr (Equiv.refl ι) e
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
    change (P.auxUnitary k).submatrix eqv.symm eqv.symm *
      (P.auxUnitary k)ᴴ.submatrix eqv.symm eqv.symm = 1
    rw [Matrix.submatrix_mul_equiv _ _ _ eqv.symm, ← Matrix.star_eq_conjTranspose,
      mem_unitaryGroup_iff.mp (P.unitary_auxUnitary k), Matrix.submatrix_one_equiv]

/-- Reindexing the ancilla commutes with `stateAt`. -/
theorem QueryProcedure.stateAt_reindexAncilla {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {T : ℕ} (P : QueryProcedure ι κ T) (e : κ ≃ κ') (U : Matrix ι ι ℂ) (k : Fin (T + 1)) :
    (P.reindexAncilla e).stateAt U k =
      WithLp.toLp 2 ((P.stateAt U k).ofLp ∘ (Equiv.prodCongr (Equiv.refl ι) e).symm) := by
  let eqv := Equiv.prodCongr (Equiv.refl ι) e
  have hmul : ∀ (A : Matrix (ι × κ) (ι × κ) ℂ) (v : EuclideanSpace ℂ (ι × κ)),
      (A.submatrix eqv.symm eqv.symm).toEuclideanLin (WithLp.toLp 2 (v.ofLp ∘ eqv.symm)) =
        WithLp.toLp 2 ((A.toEuclideanLin v).ofLp ∘ eqv.symm) := by
    intro A v
    ext p
    change (A.submatrix eqv.symm eqv.symm *ᵥ (v.ofLp ∘ eqv.symm)) p = (A *ᵥ v.ofLp) (eqv.symm p)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv eqv.symm _ _ fun _ => rfl
  have hkron : (U ⊗ₖ (1 : Matrix κ' κ' ℂ)) =
      (U ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix eqv.symm eqv.symm := by
    ext ⟨i, k₁⟩ ⟨j, k₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, eqv,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  refine Fin.induction ?_ ?_ k
  · simp only [stateAt_zero, QueryProcedure.reindexAncilla]
    exact hmul (P.auxUnitary 0) P.initState
  · intro j ih
    rw [stateAt_succ, stateAt_succ, ih, hkron]
    change ((P.auxUnitary j.succ).submatrix eqv.symm eqv.symm).toEuclideanLin
      (((U ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix eqv.symm eqv.symm).toEuclideanLin
        (WithLp.toLp 2 ((P.stateAt U j.castSucc).ofLp ∘ eqv.symm))) = _
    rw [hmul (U ⊗ₖ (1 : Matrix κ κ ℂ)) (P.stateAt U j.castSucc),
      hmul (P.auxUnitary j.succ)]

/-- Existential Definition 1(i): `U₁` and `U₂` can be discriminated with
bounded error `ε` using `T` queries (for some finite-dimensional ancilla register). -/
def DiscriminatedBoundedError (U₁ U₂ : Matrix ι ι ℂ) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (d : ℕ) (P : QueryProcedure ι (Fin d) T), P.DiscriminatesBoundedError U₁ U₂ ε

/-- Characterization of `DiscriminatedBoundedError`. -/
theorem discriminatedBoundedError_iff (U₁ U₂ : Matrix ι ι ℂ) (T : ℕ) (ε : ℝ) :
    DiscriminatedBoundedError U₁ U₂ T ε ↔
      ∃ (d : ℕ) (P : QueryProcedure ι (Fin d) T), P.DiscriminatesBoundedError U₁ U₂ ε := by
  rfl

/-- Existential Definition 1(ii): `U₁` and `U₂` can be discriminated with
one-sided error `ε` using `T` queries (for some finite-dimensional ancilla register). -/
def DiscriminatedOneSidedError (U₁ U₂ : Matrix ι ι ℂ) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ (d : ℕ) (P : QueryProcedure ι (Fin d) T), P.DiscriminatesOneSidedError U₁ U₂ ε

/-- Characterization of `DiscriminatedOneSidedError`. -/
theorem discriminatedOneSidedError_iff (U₁ U₂ : Matrix ι ι ℂ) (T : ℕ) (ε : ℝ) :
    DiscriminatedOneSidedError U₁ U₂ T ε ↔
      ∃ (d : ℕ) (P : QueryProcedure ι (Fin d) T), P.DiscriminatesOneSidedError U₁ U₂ ε := by
  rfl

private lemma prob_reindex_finalState {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {A : Type*}
    [Fintype A] {T : ℕ} (P : QueryProcedure ι κ T) (e : κ ≃ κ') (M : POVM A (ι × κ))
    (U : Matrix ι ι ℂ) (a : A) :
    (M.reindex (Equiv.prodCongr (Equiv.refl ι) e)).prob ((P.reindexAncilla e).finalState U) a =
      M.prob (P.finalState U) a := by
  let eqv := Equiv.prodCongr (Equiv.refl ι) e
  change ((M.reindex eqv).prob ((P.reindexAncilla e).stateAt U (Fin.last T)) a) =
    M.prob (P.stateAt U (Fin.last T)) a
  rw [P.stateAt_reindexAncilla e U (Fin.last T)]
  simp only [POVM.prob, POVM.reindex]
  rw [star_dotProduct_submatrix_mulVec eqv (M.effect a) (P.stateAt U (Fin.last T)).ofLp]

/-- Any procedure on an arbitrary finite ancilla type `κ` witnessing bounded-error discrimination
implies `DiscriminatedBoundedError`. -/
theorem discriminatedBoundedError_of_procedure {T : ℕ} {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (P : QueryProcedure ι κ T) (hP : P.DiscriminatesBoundedError U₁ U₂ ε) :
    DiscriminatedBoundedError U₁ U₂ T ε := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨M, h₁, h₂⟩ := hP
  refine ⟨Fintype.card κ, P.reindexAncilla e, M.reindex (Equiv.prodCongr (Equiv.refl ι) e),
    ?_, ?_⟩
  · rw [prob_reindex_finalState]; exact h₁
  · rw [prob_reindex_finalState]; exact h₂

/-- Any procedure on an arbitrary finite ancilla type `κ` witnessing one-sided error discrimination
implies `DiscriminatedOneSidedError`. -/
theorem discriminatedOneSidedError_of_procedure {T : ℕ} {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (P : QueryProcedure ι κ T) (hP : P.DiscriminatesOneSidedError U₁ U₂ ε) :
    DiscriminatedOneSidedError U₁ U₂ T ε := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨M, h₂₁, h₁₂, h₁₀, h₂₀⟩ := hP
  refine ⟨Fintype.card κ, P.reindexAncilla e, M.reindex (Equiv.prodCongr (Equiv.refl ι) e),
    ?_, ?_, ?_, ?_⟩
  · rw [prob_reindex_finalState]; exact h₂₁
  · rw [prob_reindex_finalState]; exact h₁₂
  · rw [prob_reindex_finalState]; exact h₁₀
  · rw [prob_reindex_finalState]; exact h₂₀

end QueryProcedures

end Papers.arxiv_2012_02944
