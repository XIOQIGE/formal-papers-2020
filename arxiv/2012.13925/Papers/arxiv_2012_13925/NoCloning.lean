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

public import CslibFrontier.Foundations.Quantum.NoCloning
public import Papers.arxiv_2012_13925.StatesGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The No-Cloning Theorem

Formalization of Section 5.1 (*The No-Cloning Theorem*) of Anthony Bordg, Hanna Lachnitt, and
Yijun He, *"Certified Quantum Computation in Isabelle/HOL"* (`arXiv:2012.13925`,
`main.tex`, lines 408–450), reusing
`CslibFrontier.Foundations.Quantum.NoCloning` under standard Lean axioms.

## Main definitions

- `QuantumMachine`: a copying device (`locale quantum_machine`) consisting of a normalized
  `n`-qubit blank state `blank` and a `2^{2n} × 2^{2n}` unitary operator `unitaryOp`.

## Main results

- `norm_sq_eq_inner_self`, `norm_sq_eq_inner_self_re`: `‖v‖² = ⟨v | v⟩`
  (`lem_cpx_vec_length_inner_prod`).
- `cauchy_schwarz_ineq`: `‖⟨v | w⟩‖² ≤ Re(⟨v | v⟩ ⟨w | w⟩)` (`lem_cauchy_schwarz_ineq`).
- `no_cloning`: if a `QuantumMachine` clones two normalized states `φ, ψ`, then `φ` and `ψ` are
  orthogonal or identical (`thm_no_cloning`).
- `not_exists_universal_cloner`: for `n ≥ 1`, no `QuantumMachine n` clones every unit state.
- `cnot_clones_computational_basis`: non-vacuity witness showing that a concrete 1-qubit
  `QuantumMachine` (`CNOT` with blank state `|0⟩`) clones the orthogonal basis states `|0⟩`, `|1⟩`.
-/

public section

namespace Papers.arxiv_2012_13925

open Matrix Cslib.Quantum
open scoped InnerProductSpace

/-- A quantum copying machine on `n` qubits (`locale quantum_machine`, `main.tex:410-415`):
a normalized `n`-qubit blank state `blank` and a `2^{2n} × 2^{2n}` unitary matrix `unitaryOp`. -/
@[ext]
structure QuantumMachine (n : ℕ) where
  /-- Initial `n`-qubit blank state `s`. -/
  blank : Qubits n
  /-- Normalization of the blank state (`‖s‖ = 1`). -/
  norm_blank : ‖blank‖ = 1
  /-- Unitary `2^{2n} × 2^{2n}` evolution operator `U`. -/
  unitaryOp : unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ

/-- The squared Euclidean norm of a complex vector equals its inner product with itself
(`lem_cpx_vec_length_inner_prod`, `main.tex:424-429`). -/
theorem norm_sq_eq_inner_self {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm

/-- Real-part form of `‖v‖² = ⟨v | v⟩`. -/
theorem norm_sq_eq_inner_self_re {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := by
  rw [← norm_sq_eq_inner_self, Complex.ofReal_re]

/-- The Cauchy–Schwarz inequality for complex vectors: `‖⟨v | w⟩‖² ≤ Re(⟨v | v⟩ ⟨w | w⟩)`
(`lem_cauchy_schwarz_ineq`, `main.tex:439-449`). -/
theorem cauchy_schwarz_ineq {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    ‖⟪v, w⟫_ℂ‖ ^ 2 ≤ (⟪v, v⟫_ℂ * ⟪w, w⟫_ℂ).re := by
  have hrhs : (⟪v, v⟫_ℂ * ⟪w, w⟫_ℂ).re = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← norm_sq_eq_inner_self v, ← norm_sq_eq_inner_self w, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hrhs, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v w) 2

/-- **The No-Cloning Theorem** (`thm_no_cloning`, `main.tex:433-438`): if a `QuantumMachine n`
copies two normalized `n`-qubit states `φ` and `ψ` onto its blank state `M.blank`, then `φ` and
`ψ` are either orthogonal (`⟪φ, ψ⟫_ℂ = 0`) or identical (`φ = ψ`). -/
theorem no_cloning {n : ℕ} (M : QuantumMachine n) {φ ψ : Qubits n}
    (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hcloneφ : (M.unitaryOp : Matrix _ _ ℂ) *ᵥ (prodState φ M.blank).ofLp =
      (prodState φ φ).ofLp)
    (hcloneψ : (M.unitaryOp : Matrix _ _ ℂ) *ᵥ (prodState ψ M.blank).ofLp =
      (prodState ψ ψ).ofLp) :
    ⟪φ, ψ⟫_ℂ = 0 ∨ φ = ψ :=
  inner_eq_zero_or_eq_of_unitary_clone M.unitaryOp.2 hφ hψ M.norm_blank hcloneφ hcloneψ

/-- No `QuantumMachine n` with `n ≥ 1` can clone every normalized `n`-qubit state
(`main.tex:410`). -/
theorem not_exists_universal_cloner {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ M : QuantumMachine n, ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      (M.unitaryOp : Matrix _ _ ℂ) *ᵥ (prodState ψ M.blank).ofLp = (prodState ψ ψ).ofLp := by
  have : Nontrivial (Fin n → Bool) := by
    refine ⟨⟨fun _ => false, fun _ => true, ?_⟩⟩
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  rintro ⟨M, hM⟩
  exact not_exists_matrix_clone M.blank ⟨M.unitaryOp, hM⟩

/-- Concrete 1-qubit CNOT copying machine on `Fin 1 → Bool`, witnessing joint satisfiability of
`no_cloning`'s hypotheses on the orthogonal computational basis states `|0⟩` and `|1⟩`. -/
theorem cnot_clones_computational_basis :
    ∃ (M : QuantumMachine 1) (φ ψ : Qubits 1),
      φ ≠ ψ ∧ ‖φ‖ = 1 ∧ ‖ψ‖ = 1 ∧
      (M.unitaryOp : Matrix _ _ ℂ) *ᵥ (prodState φ M.blank).ofLp = (prodState φ φ).ofLp ∧
      (M.unitaryOp : Matrix _ _ ℂ) *ᵥ (prodState ψ M.blank).ofLp = (prodState ψ ψ).ofLp := by
  let e : (Fin 1 → Bool) × (Fin 1 → Bool) ≃ Bool × Bool :=
    Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  let U : unitaryGroup ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
    ⟨cnotGate.submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr cnotGate_mem_unitaryGroup⟩
  let k0 : Qubits 1 := ket (fun _ => false)
  let k1 : Qubits 1 := ket (fun _ => true)
  have hmul : ∀ (v : (Fin 1 → Bool) × (Fin 1 → Bool) → ℂ) (x y : Fin 1 → Bool),
      ((U : Matrix _ _ ℂ) *ᵥ v) (x, y) = v (x, fun _ => y 0 ^^ x 0) := by
    intro v x y
    have h1 : ((U : Matrix _ _ ℂ) *ᵥ v) (x, y) =
        (cnotGate *ᵥ (fun q => v (e.symm q))) (e (x, y)) := by
      simp only [U, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      have hs := e.sum_comp fun q => cnotGate (e (x, y)) q * v (e.symm q)
      simpa only [Equiv.symm_apply_apply] using hs
    rw [h1]
    have he : e (x, y) = (x 0, y 0) := rfl
    rw [he, Gate.cnotMatrix_mulVec]
    congr 1
    ext i
    · fin_cases i; rfl
    · fin_cases i; rfl
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro heq
    have := congrFun heq 0
    simp at this
  refine ⟨⟨k0, norm_ket _, U⟩, k0, k1, ?_, norm_ket _, norm_ket _, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : Qubits 1 => v.ofLp (fun _ => false)) h
    simp [k0, k1, ket_apply, hne] at h0
  · funext ⟨x, y⟩
    rw [hmul]
    cases hx0 : x 0 <;> cases hy0 : y 0
    · have hx : x = (fun _ => false) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => false) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, prodState_apply, ket_apply]
    · have hx : x = (fun _ => false) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => true) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, prodState_apply, ket_apply]
    · have hx : x = (fun _ => true) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => false) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, prodState_apply, ket_apply]
    · have hx : x = (fun _ => true) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => true) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, prodState_apply, ket_apply]
  · funext ⟨x, y⟩
    rw [hmul]
    cases hx0 : x 0 <;> cases hy0 : y 0
    · have hx : x = (fun _ => false) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => false) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, k1, prodState_apply, ket_apply]
    · have hx : x = (fun _ => false) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => true) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, k1, prodState_apply, ket_apply, hne, hne.symm]
    · have hx : x = (fun _ => true) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => false) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, k1, prodState_apply, ket_apply, hne, hne.symm]
    · have hx : x = (fun _ => true) := by funext i; fin_cases i; exact hx0
      have hy : y = (fun _ => true) := by funext i; fin_cases i; exact hy0
      subst hx; subst hy
      simp [k0, k1, prodState_apply, ket_apply]

end Papers.arxiv_2012_13925
