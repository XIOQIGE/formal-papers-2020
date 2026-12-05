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

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2012_13925.StatesGates
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Quantum Prisoner's Dilemma

Formalization of Section 5.4 (`ssec:qPD`, *The Quantum Prisoner's Dilemma*) of Anthony Bordg,
Hanna Lachnitt, and Yijun He, *"Certified Quantum Computation in Isabelle/HOL"*
(`arXiv:2012.13925`, `main.tex`, lines 570–655), modeling the
Eisert–Wilkens–Lewenstein quantization scheme under standard Lean axioms.

## Main definitions

- `IsValidStrategy`: the restricted strategic domain `0 ≤ θ ≤ π` and `0 ≤ φ ≤ π / 2`
  (`locale prisoner`, `locale strategic_space_2p`).
- `strategyMatrix`: the 2-parameter `SU(2)` strategy matrix `Û(θ, φ)`.
- `cooperateMat`, `defectMat`, `quantumMoveMat`: the strategies `Ĉ = Û(0, 0)`, `D̂ = Û(π, 0)`,
  and `Q̂ = Û(0, π/2)`.
- `entanglingOp`: the entangling operator `Ĵ(γ) = cos(γ/2) I + i sin(γ/2) (D̂ ⊗ D̂)`
  (`abbreviation_J`).
- `finalState`: the final 2-qubit state `|ψ_f⟩ = Ĵ(γ)† (Û_A ⊗ Û_B) Ĵ(γ) |00⟩`.
- `alicePayoff`, `bobPayoff`: expected payoffs `$_A` and `$_B` (`def_alice_payoff_bob_payoff`).
- `IsNashEq`, `IsParetoOpt`: Nash equilibrium and Pareto optimality on the strategy space
  (`def_is_nash_eq`, `def_is_pareto_opt`).

## Main results

- `strategyMatrix_mem_unitaryGroup`, `strategyMatrix_det`: `Û(θ, φ) ∈ SU(2)`.
- `entanglingOp_mem_unitaryGroup`, `entanglingOp_eq_exp`: `Ĵ(γ)` is unitary and equals the
  matrix exponential `exp(i γ (D̂ ⊗ D̂) / 2)`.
- `finalState_apply_ff`, `finalState_apply_ft`, `finalState_apply_tf`, `finalState_apply_tt`:
  closed-form amplitudes of the final state (`lem_equation_one`).
- `alicePayoff_add_bobPayoff_le_six`: sum of payoffs never exceeds `6`.
- `separable_case_DD_is_nash_eq`: for `γ = 0`, `(D̂, D̂)` is a Nash equilibrium.
- `max_entangled_DD_is_not_nash_eq`: for `γ = π / 2`, `(D̂, D̂)` is not a Nash equilibrium.
- `max_entangled_QQ_payoffs`, `max_entangled_QQ_is_nash_eq`, `max_entangled_QQ_is_pareto_optimal`:
  for `γ = π / 2`, `(Q̂, Q̂)` yields payoffs `(3, 3)` and is both a Nash equilibrium and Pareto
  optimal.
-/

public section

namespace Papers.arxiv_2012_13925

open Matrix Cslib.Quantum
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Strategic Space and Strategy Matrices -/

/-- Valid Eisert–Wilkens–Lewenstein strategy parameters: `θ ∈ [0, π]` and `φ ∈ [0, π / 2]`
(`locale prisoner`, `main.tex:583`). -/
def IsValidStrategy (θ φ : ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ Real.pi ∧ 0 ≤ φ ∧ φ ≤ Real.pi / 2

/-- The 2-parameter unitary strategy matrix
`Û(θ, φ) = [[e^{iφ} cos(θ/2), sin(θ/2)], [-sin(θ/2), e^{-iφ} cos(θ/2)]]`
(`main.tex:577-582`). -/
noncomputable def strategyMatrix (θ φ : ℝ) : Matrix Bool Bool ℂ :=
  fun a b =>
    match a, b with
    | false, false => Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos (θ / 2) : ℂ)
    | false, true => (Real.sin (θ / 2) : ℂ)
    | true, false => -(Real.sin (θ / 2) : ℂ)
    | true, true => Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.cos (θ / 2) : ℂ)

/-- Entry formulas for the 2-parameter strategy matrix `Û(θ, φ)`. -/
theorem strategyMatrix_apply (θ φ : ℝ) (a b : Bool) :
    strategyMatrix θ φ a b =
      match a, b with
      | false, false => Complex.exp (Complex.I * (φ : ℂ)) * (Real.cos (θ / 2) : ℂ)
      | false, true => (Real.sin (θ / 2) : ℂ)
      | true, false => -(Real.sin (θ / 2) : ℂ)
      | true, true => Complex.exp (-(Complex.I * (φ : ℂ))) * (Real.cos (θ / 2) : ℂ) := by
  rfl

private theorem star_exp_I_ofReal (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (φ : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private theorem star_exp_neg_I_ofReal (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

private theorem exp_I_mul_exp_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem cos_sq_add_sin_sq_complex (x : ℝ) :
    (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq x

/-- Every strategy matrix `Û(θ, φ)` is unitary (`main.tex:574-582`). -/
theorem strategyMatrix_mem_unitaryGroup (θ φ : ℝ) :
    strategyMatrix θ φ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  have hexp := exp_I_mul_exp_neg_I φ
  have htrig := cos_sq_add_sin_sq_complex (θ / 2)
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose, conjTranspose_apply,
      strategyMatrix, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, star_exp_I_ofReal,
      star_exp_neg_I_ofReal]
  · linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * hexp + htrig
  · ring
  · ring
  · linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * hexp + htrig

/-- Every strategy matrix `Û(θ, φ)` has determinant `1`, so `Û(θ, φ) ∈ SU(2)` (`main.tex:584`). -/
theorem strategyMatrix_det (θ φ : ℝ) : (strategyMatrix θ φ).det = 1 := by
  have hexp := exp_I_mul_exp_neg_I φ
  have htrig := cos_sq_add_sin_sq_complex (θ / 2)
  rw [Matrix.det_apply]
  have hperm : ∀ σ : Equiv.Perm Bool, σ = 1 ∨ σ = Equiv.swap false true := by
    intro σ
    by_cases h : σ false = false
    · left
      ext b
      cases b
      · exact h
      · cases h1 : σ true with
        | true => rfl
        | false =>
          have := σ.injective (h1.trans h.symm)
          simp at this
    · right
      have h0 : σ false = true := by cases h' : σ false <;> simp_all
      ext b
      cases b
      · simpa using h0
      · cases h1 : σ true with
        | false => simp
        | true =>
          have := σ.injective (h1.trans h0.symm)
          simp at this
  have hcard : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap false true} := by
    ext σ
    simp [hperm σ]
  have hne : (1 : Equiv.Perm Bool) ≠ Equiv.swap false true := by
    intro h
    have := Equiv.congr_fun h false
    simp at this
  rw [hcard, Finset.sum_pair hne]
  simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : false ≠ true),
    Fintype.prod_bool, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    strategyMatrix, Units.smul_def, Units.val_one, Units.val_neg, zsmul_eq_mul, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul]
  linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * hexp + htrig

/-- Cooperation strategy `Ĉ = Û(0, 0)` (`main.tex:594`). -/
noncomputable abbrev cooperateMat : Matrix Bool Bool ℂ :=
  strategyMatrix 0 0

/-- Defection strategy `D̂ = Û(π, 0)` (`main.tex:594`). -/
noncomputable abbrev defectMat : Matrix Bool Bool ℂ :=
  strategyMatrix Real.pi 0

/-- Quantum move `Q̂ = Û(0, π / 2)` (`main.tex:645`). -/
noncomputable abbrev quantumMoveMat : Matrix Bool Bool ℂ :=
  strategyMatrix 0 (Real.pi / 2)

/-- `Ĉ = I`. -/
theorem cooperateMat_eq_one : cooperateMat = 1 := by
  ext a b
  cases a <;> cases b <;> simp [cooperateMat, strategyMatrix]

/-- Explicit entries of `D̂ = [[0, 1], [-1, 0]]`. -/
theorem defectMat_apply (a b : Bool) :
    defectMat a b = match a, b with
      | false, false => 0
      | false, true => 1
      | true, false => -1
      | true, true => 0 := by
  cases a <;> cases b <;> simp [defectMat, strategyMatrix]

/-- Explicit entries of `Q̂ = [[i, 0], [0, -i]]`. -/
theorem quantumMoveMat_apply (a b : Bool) :
    quantumMoveMat a b = match a, b with
      | false, false => Complex.I
      | false, true => 0
      | true, false => 0
      | true, true => -Complex.I := by
  have h1 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have h2 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi : ℂ) / 2)) = (-((Real.pi : ℂ) / 2)) * Complex.I by ring,
      Complex.exp_mul_I]
    simp
  cases a <;> cases b <;> simp [quantumMoveMat, strategyMatrix, h1, h2]

/-! ### The Entangling Operator `Ĵ(γ) = exp(i γ D̂ ⊗ D̂ / 2)` -/

/-- The entangling operator `Ĵ(γ) = cos(γ/2) I + i sin(γ/2) (D̂ ⊗ D̂)`
(`abbreviation_J`, `main.tex:594-598`). -/
noncomputable def entanglingOp (γ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (Real.cos (γ / 2) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
    (Complex.I * (Real.sin (γ / 2) : ℂ)) • (defectMat ⊗ₖ defectMat)

/-- `D̂ ⊗ D̂` is Hermitian. -/
theorem defect_kron_defect_isHermitian : (defectMat ⊗ₖ defectMat).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [conjTranspose_apply, kroneckerMap_apply, defectMat_apply]

/-- `(D̂ ⊗ D̂)² = I₄`. -/
theorem defect_kron_defect_mul_self :
    (defectMat ⊗ₖ defectMat) * (defectMat ⊗ₖ defectMat) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, defectMat_apply]

/-- The entangling operator `Ĵ(γ)` is unitary (`main.tex:594`). -/
theorem entanglingOp_mem_unitaryGroup (γ : ℝ) :
    entanglingOp γ ∈ unitaryGroup (Bool × Bool) ℂ := by
  rw [mem_unitaryGroup_iff]
  have hH : (defectMat ⊗ₖ defectMat)ᴴ = defectMat ⊗ₖ defectMat := defect_kron_defect_isHermitian
  have hsq : (defectMat ⊗ₖ defectMat) * (defectMat ⊗ₖ defectMat) = 1 := defect_kron_defect_mul_self
  have hstar : star (entanglingOp γ) =
      (Real.cos (γ / 2) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) -
        (Complex.I * (Real.sin (γ / 2) : ℂ)) • (defectMat ⊗ₖ defectMat) := by
    rw [star_eq_conjTranspose, entanglingOp, conjTranspose_add, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_one, hH]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      neg_smul, sub_eq_add_neg]
  rw [hstar, entanglingOp]
  have htrig : ((Real.cos (γ / 2) : ℂ) * (Real.cos (γ / 2) : ℂ) -
      (Complex.I * (Real.sin (γ / 2) : ℂ)) * (Complex.I * (Real.sin (γ / 2) : ℂ))) = 1 := by
    have hcs := cos_sq_add_sin_sq_complex (γ / 2)
    linear_combination hcs - (Real.sin (γ / 2) : ℂ) ^ 2 * Complex.I_sq
  have hmul : ((Real.cos (γ / 2) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
      (Complex.I * (Real.sin (γ / 2) : ℂ)) • (defectMat ⊗ₖ defectMat)) *
      ((Real.cos (γ / 2) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) -
        (Complex.I * (Real.sin (γ / 2) : ℂ)) • (defectMat ⊗ₖ defectMat)) =
      ((Real.cos (γ / 2) : ℂ) * (Real.cos (γ / 2) : ℂ) -
        (Complex.I * (Real.sin (γ / 2) : ℂ)) * (Complex.I * (Real.sin (γ / 2) : ℂ))) •
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
    rw [add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hsq]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, htrig, one_smul]

/-- `Ĵ(γ)` equals the matrix exponential `exp(i γ (D̂ ⊗ D̂) / 2)` (`main.tex:594`). -/
theorem entanglingOp_eq_exp (γ : ℝ) :
    NormedSpace.exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • (defectMat ⊗ₖ defectMat)) =
      entanglingOp γ := by
  set M : Matrix (Bool × Bool) (Bool × Bool) ℂ := defectMat ⊗ₖ defectMat
  set c : ℂ := Complex.I * ((γ / 2 : ℝ) : ℂ)
  set P : Matrix (Bool × Bool) (Bool × Bool) ℂ := (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) + M)
  set Q : Matrix (Bool × Bool) (Bool × Bool) ℂ := (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) - M)
  have hM2 : M * M = 1 := defect_kron_defect_mul_self
  have hPQ_add : P + Q = 1 := by
    ext p q; simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPQ_sub : P - Q = M := by
    ext p q; simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPP : P * P = P := by
    simp only [P, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hM2]
    ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQQ : Q * Q = Q := by
    simp only [Q, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hM2]
    ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPQ : P * Q = 0 := by
    simp only [P, Q, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hM2]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hQP : Q * P = 0 := by
    simp only [P, Q, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hM2]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hpow : ∀ n : ℕ, (c • M) ^ n = c ^ n • P + (-c) ^ n • Q := by
    intro n
    induction n with
    | zero => simp [hPQ_add]
    | succ n ih =>
      rw [pow_succ, ih, ← hPQ_sub, smul_sub]
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPP, hQQ, hPQ, hQP, smul_zero,
        pow_succ]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
  have hsumP : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * c ^ n) • P) (Complex.exp c • P) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const P
    simpa [← Complex.exp_eq_exp_ℂ, smul_eq_mul] using hs
  have hsumQ : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * (-c) ^ n) • Q)
      (Complex.exp (-c) • Q) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-c)).smul_const Q
    simpa [← Complex.exp_eq_exp_ℂ, smul_eq_mul] using hs
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (c • M) ^ n)
      (Complex.exp c • P + Complex.exp (-c) • Q) := by
    have hfun : (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (c • M) ^ n) =
        fun n : ℕ => ((n.factorial : ℂ)⁻¹ * c ^ n) • P +
          ((n.factorial : ℂ)⁻¹ * (-c) ^ n) • Q := by
      funext n
      rw [hpow n, smul_add]
      congr 1 <;> rw [smul_smul]
    rw [hfun]
    exact hsumP.add hsumQ
  have hexp_eq : NormedSpace.exp (c • M) = Complex.exp c • P + Complex.exp (-c) • Q :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • M)).unique hsum
  rw [hexp_eq]
  have hc1 : c = ((γ / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [c]; ring
  have hc2 : -c = -((γ / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [c]; ring
  have hcos : (Complex.exp c + Complex.exp (-c)) * (2⁻¹ : ℂ) = (Real.cos (γ / 2) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, hc2, hc1]
    ring
  have hsin : (Complex.exp c - Complex.exp (-c)) * (2⁻¹ : ℂ) =
      Complex.I * (Real.sin (γ / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, hc2, hc1]
    linear_combination (Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((γ / 2 : ℝ) : ℂ) * Complex.I)) * (2⁻¹ : ℂ) * Complex.I_sq
  ext p q
  simp only [entanglingOp, P, Q, M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) p q * hcos +
    (defectMat ⊗ₖ defectMat) p q * hsin

/-! ### Final State of the Quantum Prisoner's Dilemma -/

/-- The final 2-qubit state `|ψ_f⟩ = Ĵ(γ)† (Û(θ_A, φ_A) ⊗ Û(θ_B, φ_B)) Ĵ(γ) |00⟩`
(`main.tex:600-608`). -/
noncomputable def finalState (γ θA φA θB φB : ℝ) : EuclideanSpace ℂ (Bool × Bool) :=
  toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ)ᴴ
    (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB)
      (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00))

/-- The final state `|ψ_f⟩` is a normalized 2-qubit state. -/
theorem norm_finalState (γ θA φA θB φB : ℝ) :
    ‖finalState γ θA φA θB φB‖ = 1 := by
  have hJ : entanglingOp γ ∈ unitaryGroup (Bool × Bool) ℂ := entanglingOp_mem_unitaryGroup γ
  have hJH : (entanglingOp γ)ᴴ ∈ unitaryGroup (Bool × Bool) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hJ
  have hU : strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB ∈ unitaryGroup (Bool × Bool) ℂ :=
    kronecker_mem_unitaryGroup (strategyMatrix_mem_unitaryGroup θA φA)
      (strategyMatrix_mem_unitaryGroup θB φB)
  rw [finalState, unitary_is_length_preserving hJH, unitary_is_length_preserving hU,
    unitary_is_length_preserving hJ, norm_ket]

private theorem entanglingOp_mulVec_ket00 (γ : ℝ) :
    (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00).ofLp =
      fun p => match p with
        | (false, false) => (Real.cos (γ / 2) : ℂ)
        | (false, true) => 0
        | (true, false) => 0
        | (true, true) => Complex.I * (Real.sin (γ / 2) : ℂ) := by
  funext ⟨a, b⟩
  rw [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type]
  cases a <;> cases b <;>
    simp [entanglingOp, kroneckerMap_apply, defectMat_apply]

private theorem entanglingOp_conjTranspose_mulVec (γ : ℝ) (v : Bool × Bool → ℂ) :
    ((entanglingOp γ)ᴴ *ᵥ v) (false, false) =
      (Real.cos (γ / 2) : ℂ) * v (false, false) -
        Complex.I * (Real.sin (γ / 2) : ℂ) * v (true, true) ∧
    ((entanglingOp γ)ᴴ *ᵥ v) (false, true) =
      (Real.cos (γ / 2) : ℂ) * v (false, true) +
        Complex.I * (Real.sin (γ / 2) : ℂ) * v (true, false) ∧
    ((entanglingOp γ)ᴴ *ᵥ v) (true, false) =
      (Real.cos (γ / 2) : ℂ) * v (true, false) +
        Complex.I * (Real.sin (γ / 2) : ℂ) * v (false, true) ∧
    ((entanglingOp γ)ᴴ *ᵥ v) (true, true) =
      (Real.cos (γ / 2) : ℂ) * v (true, true) -
        Complex.I * (Real.sin (γ / 2) : ℂ) * v (false, false) := by
  have hstar : (entanglingOp γ)ᴴ =
      (Real.cos (γ / 2) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) -
        (Complex.I * (Real.sin (γ / 2) : ℂ)) • (defectMat ⊗ₖ defectMat) := by
    rw [entanglingOp, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, defect_kron_defect_isHermitian]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      neg_smul, sub_eq_add_neg]
  rw [hstar]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, defectMat_apply]; ring
  · rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, defectMat_apply]; ring
  · rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, defectMat_apply]
  · rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp [kroneckerMap_apply, defectMat_apply]; ring

private theorem exp_I_eq_cos_add_I_sin (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem exp_neg_I_eq_cos_sub_I_sin (φ : ℝ) :
    Complex.exp (-(Complex.I * (φ : ℂ))) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
  rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem cos_half_sq_add_sin_half_sq_real (γ : ℝ) :
    Real.cos (γ / 2) ^ 2 + Real.sin (γ / 2) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (γ / 2)

private theorem cos_half_sq_sub_sin_half_sq_real (γ : ℝ) :
    Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2 = Real.cos γ := by
  have := Real.cos_two_mul (γ / 2)
  have h2 : 2 * (γ / 2) = γ := by ring
  rw [h2] at this
  have hcs := Real.cos_sq_add_sin_sq (γ / 2)
  linarith

private theorem two_mul_sin_half_cos_half_real (γ : ℝ) :
    2 * Real.sin (γ / 2) * Real.cos (γ / 2) = Real.sin γ := by
  have := Real.sin_two_mul (γ / 2)
  have h2 : 2 * (γ / 2) = γ := by ring
  rw [h2] at this
  linarith

private theorem intermediate_state_apply (γ θA φA θB φB : ℝ) :
    let w := (strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB) *ᵥ
      (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00).ofLp
    w (false, false) =
      Complex.exp (Complex.I * ((φA + φB : ℝ) : ℂ)) * (Real.cos (θA / 2) : ℂ) *
          (Real.cos (θB / 2) : ℂ) * (Real.cos (γ / 2) : ℂ) +
        Complex.I * (Real.sin (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) * (Real.sin (γ / 2) : ℂ) ∧
    w (false, true) =
      -Complex.exp (Complex.I * (φA : ℂ)) * (Real.cos (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) *
          (Real.cos (γ / 2) : ℂ) +
        Complex.I * Complex.exp (-(Complex.I * (φB : ℂ))) * (Real.sin (θA / 2) : ℂ) *
          (Real.cos (θB / 2) : ℂ) * (Real.sin (γ / 2) : ℂ) ∧
    w (true, false) =
      -Complex.exp (Complex.I * (φB : ℂ)) * (Real.sin (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) *
          (Real.cos (γ / 2) : ℂ) +
        Complex.I * Complex.exp (-(Complex.I * (φA : ℂ))) * (Real.cos (θA / 2) : ℂ) *
          (Real.sin (θB / 2) : ℂ) * (Real.sin (γ / 2) : ℂ) ∧
    w (true, true) =
      (Real.sin (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) * (Real.cos (γ / 2) : ℂ) +
        Complex.I * Complex.exp (-(Complex.I * ((φA + φB : ℝ) : ℂ))) * (Real.cos (θA / 2) : ℂ) *
          (Real.cos (θB / 2) : ℂ) * (Real.sin (γ / 2) : ℂ) := by
  intro w
  have hexp_add : Complex.exp (Complex.I * ((φA + φB : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φA : ℂ)) * Complex.exp (Complex.I * (φB : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hexp_neg_add : Complex.exp (-(Complex.I * ((φA + φB : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (φA : ℂ))) * Complex.exp (-(Complex.I * (φB : ℂ))) := by
    rw [Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [w, entanglingOp_mulVec_ket00, mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_bool, kroneckerMap_apply, strategyMatrix, hexp_add, hexp_neg_add]; ring)

/-- Amplitude `⟨00 | ψ_f⟩` of the final state (`lem_equation_one`, `main.tex:605-608`). -/
theorem finalState_apply_ff (γ θA φA θB φB : ℝ) :
    (finalState γ θA φA θB φB).ofLp (false, false) =
      (Real.cos (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) *
        ((Real.cos (φA + φB) : ℂ) + Complex.I * (Real.cos γ : ℂ) * (Real.sin (φA + φB) : ℂ)) := by
  rw [finalState, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  have hJ := (entanglingOp_conjTranspose_mulVec γ
    ((strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB) *ᵥ
      (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00).ofLp)).1
  have hw := intermediate_state_apply γ θA φA θB φB
  dsimp only at hw
  rw [hJ, hw.1, hw.2.2.2, exp_I_eq_cos_add_I_sin, exp_neg_I_eq_cos_sub_I_sin]
  have h1 := cos_half_sq_add_sin_half_sq_real γ
  have h2 := cos_half_sq_sub_sin_half_sq_real γ
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, one_mul]
    linear_combination
      Real.cos (θA / 2) * Real.cos (θB / 2) * Real.cos (φA + φB) * h1
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_re,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, one_mul]
    linear_combination
      Real.cos (θA / 2) * Real.cos (θB / 2) * Real.sin (φA + φB) * h2

/-- Amplitude `⟨01 | ψ_f⟩` of the final state (`lem_equation_one`, `main.tex:605-608`). -/
theorem finalState_apply_ft (γ θA φA θB φB : ℝ) :
    (finalState γ θA φA θB φB).ofLp (false, true) =
      -((Real.cos (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) *
          ((Real.cos φA : ℂ) + Complex.I * (Real.cos γ : ℂ) * (Real.sin φA : ℂ))) +
        (Real.sin (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) *
          (Real.sin γ : ℂ) * (Real.sin φB : ℂ) := by
  rw [finalState, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  have hJ := (entanglingOp_conjTranspose_mulVec γ
    ((strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB) *ᵥ
      (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00).ofLp)).2.1
  have hw := intermediate_state_apply γ θA φA θB φB
  dsimp only at hw
  rw [hJ, hw.2.1, hw.2.2.1, exp_I_eq_cos_add_I_sin φA, exp_neg_I_eq_cos_sub_I_sin φA,
    exp_I_eq_cos_add_I_sin φB, exp_neg_I_eq_cos_sub_I_sin φB]
  have h1 := cos_half_sq_add_sin_half_sq_real γ
  have h2 := cos_half_sq_sub_sin_half_sq_real γ
  have h3 := two_mul_sin_half_cos_half_real γ
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one,
      one_mul]
    linear_combination
      -(Real.cos (θA / 2) * Real.sin (θB / 2) * Real.cos φA * h1) +
      Real.sin (θA / 2) * Real.cos (θB / 2) * Real.sin φB * h3
  · simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one,
      one_mul]
    linear_combination
      -(Real.cos (θA / 2) * Real.sin (θB / 2) * Real.sin φA * h2)

/-- Amplitude `⟨10 | ψ_f⟩` of the final state (`lem_equation_one`, `main.tex:605-608`). -/
theorem finalState_apply_tf (γ θA φA θB φB : ℝ) :
    (finalState γ θA φA θB φB).ofLp (true, false) =
      -((Real.sin (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) *
          ((Real.cos φB : ℂ) + Complex.I * (Real.cos γ : ℂ) * (Real.sin φB : ℂ))) +
        (Real.cos (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) *
          (Real.sin γ : ℂ) * (Real.sin φA : ℂ) := by
  rw [finalState, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  have hJ := (entanglingOp_conjTranspose_mulVec γ
    ((strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB) *ᵥ
      (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00).ofLp)).2.2.1
  have hw := intermediate_state_apply γ θA φA θB φB
  dsimp only at hw
  rw [hJ, hw.2.1, hw.2.2.1, exp_I_eq_cos_add_I_sin φA, exp_neg_I_eq_cos_sub_I_sin φA,
    exp_I_eq_cos_add_I_sin φB, exp_neg_I_eq_cos_sub_I_sin φB]
  have h1 := cos_half_sq_add_sin_half_sq_real γ
  have h2 := cos_half_sq_sub_sin_half_sq_real γ
  have h3 := two_mul_sin_half_cos_half_real γ
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one,
      one_mul]
    linear_combination
      -(Real.sin (θA / 2) * Real.cos (θB / 2) * Real.cos φB * h1) +
      Real.cos (θA / 2) * Real.sin (θB / 2) * Real.sin φA * h3
  · simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one,
      one_mul]
    linear_combination
      -(Real.sin (θA / 2) * Real.cos (θB / 2) * Real.sin φB * h2)

/-- Amplitude `⟨11 | ψ_f⟩` of the final state (`lem_equation_one`, `main.tex:605-608`). -/
theorem finalState_apply_tt (γ θA φA θB φB : ℝ) :
    (finalState γ θA φA θB φB).ofLp (true, true) =
      (Real.sin (θA / 2) : ℂ) * (Real.sin (θB / 2) : ℂ) +
        (Real.cos (θA / 2) : ℂ) * (Real.cos (θB / 2) : ℂ) *
          (Real.sin γ : ℂ) * (Real.sin (φA + φB) : ℂ) := by
  rw [finalState, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  have hJ := (entanglingOp_conjTranspose_mulVec γ
    ((strategyMatrix θA φA ⊗ₖ strategyMatrix θB φB) *ᵥ
      (toEuclideanCLM (n := Bool × Bool) (𝕜 := ℂ) (entanglingOp γ) ket00).ofLp)).2.2.2
  have hw := intermediate_state_apply γ θA φA θB φB
  dsimp only at hw
  rw [hJ, hw.1, hw.2.2.2, exp_I_eq_cos_add_I_sin, exp_neg_I_eq_cos_sub_I_sin]
  have h1 := cos_half_sq_add_sin_half_sq_real γ
  have h3 := two_mul_sin_half_cos_half_real γ
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, one_mul]
    linear_combination
      Real.sin (θA / 2) * Real.sin (θB / 2) * h1 +
      Real.cos (θA / 2) * Real.cos (θB / 2) * Real.sin (φA + φB) * h3
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, one_mul]
    ring

/-! ### Expected Payoffs, Nash Equilibrium, and Pareto Optimality -/

/-- Alice's expected payoff `$_A = 3 P_{00} + P_{11} + 5 P_{10}`
(`def_alice_payoff_bob_payoff`, `main.tex:610-623`). -/
noncomputable def alicePayoff (γ θA φA θB φB : ℝ) : ℝ :=
  3 * ‖(finalState γ θA φA θB φB).ofLp (false, false)‖ ^ 2 +
    ‖(finalState γ θA φA θB φB).ofLp (true, true)‖ ^ 2 +
    5 * ‖(finalState γ θA φA θB φB).ofLp (true, false)‖ ^ 2

/-- Bob's expected payoff `$_B = 3 P_{00} + P_{11} + 5 P_{01}`
(`def_alice_payoff_bob_payoff`, `main.tex:610-623`). -/
noncomputable def bobPayoff (γ θA φA θB φB : ℝ) : ℝ :=
  3 * ‖(finalState γ θA φA θB φB).ofLp (false, false)‖ ^ 2 +
    ‖(finalState γ θA φA θB φB).ofLp (true, true)‖ ^ 2 +
    5 * ‖(finalState γ θA φA θB φB).ofLp (false, true)‖ ^ 2

/-- Payoff formula for Alice in terms of the squared amplitudes of `finalState`. -/
theorem alicePayoff_eq (γ θA φA θB φB : ℝ) :
    alicePayoff γ θA φA θB φB =
      3 * ‖(finalState γ θA φA θB φB).ofLp (false, false)‖ ^ 2 +
        ‖(finalState γ θA φA θB φB).ofLp (true, true)‖ ^ 2 +
        5 * ‖(finalState γ θA φA θB φB).ofLp (true, false)‖ ^ 2 := by
  rfl

/-- Payoff formula for Bob in terms of the squared amplitudes of `finalState`. -/
theorem bobPayoff_eq (γ θA φA θB φB : ℝ) :
    bobPayoff γ θA φA θB φB =
      3 * ‖(finalState γ θA φA θB φB).ofLp (false, false)‖ ^ 2 +
        ‖(finalState γ θA φA θB φB).ofLp (true, true)‖ ^ 2 +
        5 * ‖(finalState γ θA φA θB φB).ofLp (false, true)‖ ^ 2 := by
  rfl

/-- The sum of Alice's and Bob's expected payoffs never exceeds `6`. -/
theorem alicePayoff_add_bobPayoff_le_six (γ θA φA θB φB : ℝ) :
    alicePayoff γ θA φA θB φB + bobPayoff γ θA φA θB φB ≤ 6 := by
  have hnorm : ‖(finalState γ θA φA θB φB).ofLp (false, false)‖ ^ 2 +
      ‖(finalState γ θA φA θB φB).ofLp (false, true)‖ ^ 2 +
      ‖(finalState γ θA φA θB φB).ofLp (true, false)‖ ^ 2 +
      ‖(finalState γ θA φA θB φB).ofLp (true, true)‖ ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) (norm_finalState γ θA φA θB φB)
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool] at h
    linarith
  have h01 : 0 ≤ ‖(finalState γ θA φA θB φB).ofLp (false, true)‖ ^ 2 := sq_nonneg _
  have h10 : 0 ≤ ‖(finalState γ θA φA θB φB).ofLp (true, false)‖ ^ 2 := sq_nonneg _
  have h11 : 0 ≤ ‖(finalState γ θA φA θB φB).ofLp (true, true)‖ ^ 2 := sq_nonneg _
  rw [alicePayoff, bobPayoff]
  linarith

/-- Nash equilibrium predicate on the restricted strategic space
(`def_is_nash_eq`, `main.tex:627-631`). -/
def IsNashEq (γ θA φA θB φB : ℝ) : Prop :=
  IsValidStrategy θA φA ∧ IsValidStrategy θB φB ∧
    (∀ θA' φA', IsValidStrategy θA' φA' →
      alicePayoff γ θA' φA' θB φB ≤ alicePayoff γ θA φA θB φB) ∧
    (∀ θB' φB', IsValidStrategy θB' φB' →
      bobPayoff γ θA φA θB' φB' ≤ bobPayoff γ θA φA θB φB)

/-- Pareto optimality predicate on the restricted strategic space
(`def_is_pareto_opt`, `main.tex:627-631`): no valid strategy profile weakly improves both players
with strict improvement for at least one. -/
def IsParetoOpt (γ θA φA θB φB : ℝ) : Prop :=
  IsValidStrategy θA φA ∧ IsValidStrategy θB φB ∧
    ∀ θA' φA' θB' φB', IsValidStrategy θA' φA' → IsValidStrategy θB' φB' →
      ¬ ((alicePayoff γ θA φA θB φB ≤ alicePayoff γ θA' φA' θB' φB' ∧
          bobPayoff γ θA φA θB φB < bobPayoff γ θA' φA' θB' φB') ∨
        (alicePayoff γ θA φA θB φB < alicePayoff γ θA' φA' θB' φB' ∧
          bobPayoff γ θA φA θB φB ≤ bobPayoff γ θA' φA' θB' φB'))

private theorem norm_sq_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-! ### Classical and Maximally Entangled Equilibria (Section 5.4) -/

/-- In the classical / separable game (`γ = 0`), mutual defection `(D̂, D̂)` is a Nash equilibrium
(`lem_separable_case_DD_is_nash_eq`, `main.tex:633-637`). -/
theorem separable_case_DD_is_nash_eq : IsNashEq 0 Real.pi 0 Real.pi 0 := by
  have hD : IsValidStrategy Real.pi 0 :=
    ⟨Real.pi_pos.le, le_rfl, le_rfl, div_nonneg Real.pi_pos.le (by norm_num)⟩
  have hpay_A : ∀ θA φA, alicePayoff 0 θA φA Real.pi 0 = Real.sin (θA / 2) ^ 2 := by
    intro θA φA
    rw [alicePayoff, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, zero_mul, mul_one, add_zero, neg_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hpay_B : ∀ θB φB, bobPayoff 0 Real.pi 0 θB φB = Real.sin (θB / 2) ^ 2 := by
    intro θB φB
    rw [bobPayoff, finalState_apply_ff, finalState_apply_ft, finalState_apply_tt]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_zero, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, zero_mul, one_mul, add_zero, neg_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  refine ⟨hD, hD, ?_, ?_⟩
  · intro θA' φA' _
    rw [hpay_A, hpay_A, Real.sin_pi_div_two, one_pow]
    exact Real.sin_sq_le_one (θA' / 2)
  · intro θB' φB' _
    rw [hpay_B, hpay_B, Real.sin_pi_div_two, one_pow]
    exact Real.sin_sq_le_one (θB' / 2)

/-- In the maximally entangled game (`γ = π / 2`), mutual defection `(D̂, D̂)` is no longer a Nash
equilibrium (`lem_max_entangled_DD_is_not_nash_eq`, `main.tex:639-643`): deviating to `Q̂` raises
Alice's payoff from `1` to `5`. -/
theorem max_entangled_DD_is_not_nash_eq : ¬ IsNashEq (Real.pi / 2) Real.pi 0 Real.pi 0 := by
  intro h
  have hQ : IsValidStrategy 0 (Real.pi / 2) :=
    ⟨le_rfl, Real.pi_pos.le, div_nonneg Real.pi_pos.le (by norm_num), le_rfl⟩
  have hle := h.2.2.1 0 (Real.pi / 2) hQ
  have hDD : alicePayoff (Real.pi / 2) Real.pi 0 Real.pi 0 = 1 := by
    rw [alicePayoff, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hQD : alicePayoff (Real.pi / 2) 0 (Real.pi / 2) Real.pi 0 = 5 := by
    rw [alicePayoff, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  linarith

/-- In the maximally entangled game (`γ = π / 2`), both players playing the quantum move `Q̂`
achieves payoffs `(3, 3)` (`main.tex:645`). -/
theorem max_entangled_QQ_payoffs :
    alicePayoff (Real.pi / 2) 0 (Real.pi / 2) 0 (Real.pi / 2) = 3 ∧
      bobPayoff (Real.pi / 2) 0 (Real.pi / 2) 0 (Real.pi / 2) = 3 := by
  have hpi : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
  constructor
  · rw [alicePayoff, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt, hpi]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
  · rw [bobPayoff, finalState_apply_ff, finalState_apply_ft, finalState_apply_tt, hpi]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]

/-- In the maximally entangled game (`γ = π / 2`), `(Q̂, Q̂)` is a Nash equilibrium
(`lem_max_entangled_QQ_is_nash_eq`, `main.tex:645-651`). -/
theorem max_entangled_QQ_is_nash_eq :
    IsNashEq (Real.pi / 2) 0 (Real.pi / 2) 0 (Real.pi / 2) := by
  have hQ : IsValidStrategy 0 (Real.pi / 2) :=
    ⟨le_rfl, Real.pi_pos.le, div_nonneg Real.pi_pos.le (by norm_num), le_rfl⟩
  have hpay := max_entangled_QQ_payoffs
  refine ⟨hQ, hQ, ?_, ?_⟩
  · intro θA φA _
    rw [hpay.1, alicePayoff, finalState_apply_ff, finalState_apply_tf, finalState_apply_tt]
    simp only [zero_div, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg, mul_zero, zero_mul, mul_one, add_zero, zero_add, neg_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_neg, norm_neg,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcs1 := Real.cos_sq_add_sin_sq φA
    have hcs2 := Real.cos_sq_le_one (θA / 2)
    have hsq1 : 0 ≤ Real.cos (θA / 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ Real.cos φA ^ 2 := sq_nonneg _
    nlinarith
  · intro θB φB _
    rw [hpay.2, bobPayoff, finalState_apply_ff, finalState_apply_ft, finalState_apply_tt]
    have hcomm : Real.pi / 2 + φB = φB + Real.pi / 2 := add_comm _ _
    rw [hcomm]
    simp only [zero_div, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_neg, norm_neg,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcs1 := Real.cos_sq_add_sin_sq φB
    have hcs2 := Real.cos_sq_le_one (θB / 2)
    have hsq1 : 0 ≤ Real.cos (θB / 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ Real.cos φB ^ 2 := sq_nonneg _
    nlinarith

/-- In the maximally entangled game (`γ = π / 2`), `(Q̂, Q̂)` is Pareto optimal
(`lem_max_entangled_QQ_is_pareto_optimal`, `main.tex:645-651`). -/
theorem max_entangled_QQ_is_pareto_optimal :
    IsParetoOpt (Real.pi / 2) 0 (Real.pi / 2) 0 (Real.pi / 2) := by
  have hQ : IsValidStrategy 0 (Real.pi / 2) :=
    ⟨le_rfl, Real.pi_pos.le, div_nonneg Real.pi_pos.le (by norm_num), le_rfl⟩
  have hpay := max_entangled_QQ_payoffs
  refine ⟨hQ, hQ, fun θA' φA' θB' φB' _ _ hdom => ?_⟩
  have hsum := alicePayoff_add_bobPayoff_le_six (Real.pi / 2) θA' φA' θB' φB'
  rw [hpay.1, hpay.2] at hdom
  rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

end Papers.arxiv_2012_13925
