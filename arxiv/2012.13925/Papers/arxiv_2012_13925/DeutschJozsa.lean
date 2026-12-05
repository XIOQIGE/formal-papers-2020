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

public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2012_13925.Measurements
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deutsch's Algorithm and the Deutsch–Jozsa Algorithm

Formalization of Section 5.3 (*The Deutsch–Jozsa Algorithm*) of Anthony Bordg, Hanna Lachnitt,
and Yijun He, *"Certified Quantum Computation in Isabelle/HOL"* (`arXiv:2012.13925`,
`main.tex`, lines 491–569), built on
`CslibFrontier.Foundations.Quantum.HadamardTransform`,
`CslibFrontier.Foundations.Data.BitString.Balanced`, and
`CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa` under standard Lean axioms.

## Main definitions

- `IsConstant`: predicate stating that a Boolean function is constant.
- `xorOracle`: the coherent XOR oracle `U_f |x, y⟩ = |x, y ⊕ f(x)⟩` on `n + 1` qubits.
- `deutschOracle`, `deutschAlgo`, `deutschProb0`, `deutschProb1`: Deutsch's 2-qubit circuit
  `(H ⊗ I) U_f (H ⊗ H) |01⟩` and first-qubit measurement probabilities (`def_deutsch_algo`).
- `deutschJozsaAlgo`, `deutschJozsaProbZero`: the `(n + 1)`-qubit Deutsch–Jozsa circuit
  `(H^{⊗ n} ⊗ I) U_f (H^{⊗ n} ⊗ H) (|0⟩^{⊗ n} ⊗ |1⟩)` and the probability of measuring `0^n`
  on the first `n` qubits (`def_jozsa_algo`).

## Main results

- `xorOracle_ket`: `U_f |x, y⟩ = |x, y ⊕ f(x)⟩`.
- `deutschProb1_eq_xor`, `deutschProb0_eq_const`: Deutsch's algorithm evaluates `f(0) ⊕ f(1)`
  (`lem_deutsch_algo_eval_is_sum_mod_2`).
- `deutsch_algo_is_correct`: Deutsch's algorithm outputs `0` iff `f` is constant and `1` iff `f`
  is balanced (`thm_deutsch_algo_is_correct`).
- `deutschJozsaProbZero_eq`, `deutschJozsaProbZero_of_const`, `deutschJozsaProbZero_of_balanced`,
  `deutschJozsa_is_correct`: the Deutsch–Jozsa algorithm measures `0^n` with probability `1` iff
  `f` is constant and `0` iff `f` is balanced (`thm_jozsa_algo_is_correct`).
- `deutschJozsa_n_one_eq_deutsch`: for `n = 1`, the Deutsch–Jozsa algorithm recovers Deutsch's
  algorithm (`main.tex:535`).
- `deutschJozsa_classical_lower_bound`: classical worst-case deterministic query complexity is at
  least `2^{n - 1} + 1` (`main.tex:555`), recalled from `Cslib.Quantum.deutschJozsa_separation`.
-/

public section

namespace Papers.arxiv_2012_13925

open Matrix Cslib.Quantum Cslib.BitString Finset
open scoped Kronecker

/-- A Boolean function is constant if all inputs map to the same bit (`main.tex:494, 535`). -/
def IsConstant {ι : Type*} (f : ι → Bool) : Prop :=
  ∃ c : Bool, ∀ x, f x = c

/-! ### Coherent XOR Oracle `U_f |x, y⟩ = |x, y ⊕ f(x)⟩` -/

/-- Matrix of the coherent XOR oracle `U_f |x, y⟩ = |x, y ⊕ f(x)⟩` on an arbitrary finite input
register `ι` and single-qubit target register `Bool`. -/
noncomputable def xorOracleMatrix {ι : Type*} [DecidableEq ι] (f : ι → Bool) :
    Matrix (ι × Bool) (ι × Bool) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2 = (q.2 ^^ f q.1) then 1 else 0

/-- The XOR oracle matrix is Hermitian. -/
theorem xorOracleMatrix_isHermitian {ι : Type*} [DecidableEq ι] (f : ι → Bool) :
    (xorOracleMatrix f).IsHermitian := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [conjTranspose_apply, xorOracleMatrix]
  by_cases hx : x = x'
  · subst hx
    cases y <;> cases y' <;> cases f x <;> simp
  · simp [hx, Ne.symm hx]

/-- The XOR oracle matrix is involutive: `U_f * U_f = I`. -/
theorem xorOracleMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool) :
    xorOracleMatrix f * xorOracleMatrix f = 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_eq_single x (fun a _ ha => sum_eq_zero fun b _ => by
    simp [xorOracleMatrix, ha.symm]) (by simp)]
  rw [sum_eq_single (y ^^ f x) (fun b _ hb => by
    have hne : y ≠ (b ^^ f x) := by
      intro h
      apply hb
      rw [h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    simp [xorOracleMatrix, hne]) (by simp)]
  by_cases hx : x = x'
  · subst hx
    cases y <;> cases y' <;> cases hf : f x <;> simp [xorOracleMatrix, hf]
  · simp [xorOracleMatrix, hx]

/-- The XOR oracle matrix is unitary. -/
theorem xorOracleMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool) : xorOracleMatrix f ∈ unitaryGroup (ι × Bool) ℂ :=
  (xorOracleMatrix_isHermitian f).mem_unitaryGroup_of_mul_self (xorOracleMatrix_mul_self f)

/-- Action of `xorOracleMatrix f` on vectors: `(U_f v)(x, y) = v(x, y ⊕ f(x))`. -/
theorem xorOracleMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool) (v : ι × Bool → ℂ) (x : ι) (y : Bool) :
    (xorOracleMatrix f *ᵥ v) (x, y) = v (x, y ^^ f x) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_eq_single x (fun a _ ha => sum_eq_zero fun b _ => by
    simp [xorOracleMatrix, ha.symm]) (by simp)]
  rw [sum_eq_single (y ^^ f x) (fun b _ hb => by
    have hne : y ≠ (b ^^ f x) := by
      intro h
      apply hb
      rw [h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    simp [xorOracleMatrix, hne]) (by simp)]
  simp [xorOracleMatrix]

/-- The unitary coherent XOR oracle `U_f` on `(ι × Bool)`. -/
noncomputable def xorOracle {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool) :
    unitaryGroup (ι × Bool) ℂ :=
  ⟨xorOracleMatrix f, xorOracleMatrix_mem_unitaryGroup f⟩

/-- On computational basis states, `U_f |x, y⟩ = |x, y ⊕ f(x)⟩` (`main.tex:499-500, 539-540`). -/
theorem xorOracle_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool) (x : ι) (y : Bool) :
    unitaryEquiv (xorOracle f) (ket (x, y)) = ket (x, y ^^ f x) := by
  ext ⟨a, b⟩
  rw [unitaryEquiv_apply, xorOracle, xorOracleMatrix_mulVec, ket_apply, ket_apply]
  by_cases ha : a = x
  · subst ha
    cases b <;> cases y <;> cases f a <;> simp
  · simp [ha]

/-! ### Deutsch's Algorithm (`n = 1`) -/

/-- Deutsch's oracle `U_f` for `f : Bool → Bool` (`locale_deutsch`, `main.tex:510-512`). -/
noncomputable abbrev deutschOracle (f : Bool → Bool) : unitaryGroup (Bool × Bool) ℂ :=
  xorOracle f

/-- The final 2-qubit state `(H ⊗ I) U_f (H ⊗ H) |01⟩` of Deutsch's algorithm
(`def_deutsch_algo`, `main.tex:506-519`). -/
noncomputable def deutschAlgo (f : Bool → Bool) : EuclideanSpace ℂ (Bool × Bool) :=
  let H1 : unitaryGroup Bool ℂ := ⟨hadamardGate, hadamardGate_mem_unitaryGroup⟩
  unitaryEquiv (onFirst H1)
    (unitaryEquiv (deutschOracle f)
      (unitaryEquiv (onFirst H1)
        (unitaryEquiv (onSecond H1) ket01)))

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Amplitude formula for the final state of Deutsch's algorithm. -/
theorem deutschAlgo_apply (f : Bool → Bool) (x y : Bool) :
    (deutschAlgo f).ofLp (x, y) =
      (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y then -1 else 1) *
        (((signVal (f false) : ℝ) : ℂ) +
          (if x then -1 else 1) * ((signVal (f true) : ℝ) : ℂ)) := by
  rw [← inv_sqrt_two_mul_self]
  simp only [deutschAlgo, unitaryEquiv_apply, coe_onFirst, coe_onSecond,
    Matrix.kronecker_one_mulVec_apply, Matrix.one_kronecker_mulVec_apply,
    Gate.hadamardMatrix_mulVec, xorOracle, xorOracleMatrix_mulVec, ket01_apply]
  cases x <;> cases y <;> cases hf0 : f false <;> cases hf1 : f true <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq, and_true, and_false,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, signVal_false, signVal_true,
      Complex.ofReal_one, Complex.ofReal_neg] <;>
    ring

/-- Probability that measuring the first qubit of `deutschAlgo f` yields `0`. -/
noncomputable def deutschProb0 (f : Bool → Bool) : ℝ :=
  prob0 0 (toQubits2 (deutschAlgo f))

/-- Probability that measuring the first qubit of `deutschAlgo f` yields `1`
(`deutsch_algo_eval`, `main.tex:528-532`). -/
noncomputable def deutschProb1 (f : Bool → Bool) : ℝ :=
  prob1 0 (toQubits2 (deutschAlgo f))

private theorem deutsch_norm_half_sq :
    ‖(1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2‖ ^ 2 = (2 : ℝ)⁻¹ := by
  have h : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]

/-- Measuring the first qubit in Deutsch's algorithm yields `1` with probability `f(0) ⊕ f(1)`
(`lem_deutsch_algo_eval_is_sum_mod_2`, `main.tex:528-532`). -/
theorem deutschProb1_eq_xor (f : Bool → Bool) :
    deutschProb1 f = if (f false ^^ f true) then 1 else 0 := by
  rw [deutschProb1, prob1_twoQubit_fst, deutschAlgo_apply, deutschAlgo_apply]
  cases hf0 : f false <;> cases hf1 : f true
  · simp
  · have h1 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * (1 + -1 * -1) =
        (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 := by ring
    have h2 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -1 * (1 + -1 * -1) =
        -((1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, signVal_false, signVal_true, Complex.ofReal_one,
      Complex.ofReal_neg, Bool.false_xor, h1, h2, norm_neg, deutsch_norm_half_sq]
    norm_num
  · have h1 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * (-1 + -1 * 1) =
        -((1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) := by ring
    have h2 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -1 * (-1 + -1 * 1) =
        (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, signVal_false, signVal_true, Complex.ofReal_one,
      Complex.ofReal_neg, Bool.true_xor, Bool.not_false, h1, h2, norm_neg, deutsch_norm_half_sq]
    norm_num
  · simp

/-- Measuring the first qubit in Deutsch's algorithm yields `0` with probability `1` iff
`f(0) = f(1)`. -/
theorem deutschProb0_eq_const (f : Bool → Bool) :
    deutschProb0 f = if f false = f true then 1 else 0 := by
  rw [deutschProb0, prob0_twoQubit_fst, deutschAlgo_apply, deutschAlgo_apply]
  cases hf0 : f false <;> cases hf1 : f true
  · have h1 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * (1 + 1 * 1) =
        (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 := by ring
    have h2 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -1 * (1 + 1 * 1) =
        -((1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, signVal_false, Complex.ofReal_one, h1, h2,
      norm_neg, deutsch_norm_half_sq]
    norm_num
  · simp
  · simp
  · have h1 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * (-1 + 1 * -1) =
        -((1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) := by ring
    have h2 : (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -1 * (-1 + 1 * -1) =
        (1 / 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, h1, h2, norm_neg, deutsch_norm_half_sq]
    norm_num

/-- **Correctness of Deutsch's algorithm** (`thm_deutsch_algo_is_correct`, `main.tex:521-526`):
the algorithm outputs `0` with certainty iff `f` is constant, and `1` with certainty iff `f`
is balanced. -/
theorem deutsch_algo_is_correct (f : Bool → Bool) :
    (deutschProb0 f = 1 ↔ IsConstant f) ∧ (deutschProb1 f = 1 ↔ IsBalanced f) := by
  have hconst : f false = f true ↔ IsConstant f := by
    constructor
    · intro h
      refine ⟨f false, fun b => ?_⟩
      cases b
      · rfl
      · exact h.symm
    · rintro ⟨c, hc⟩
      rw [hc false, hc true]
  have hbal : (f false ^^ f true) = true ↔ IsBalanced f := by
    rw [← sum_signVal_eq_zero_iff, Fintype.sum_bool]
    cases f false <;> cases f true <;> norm_num
  rw [deutschProb0_eq_const, deutschProb1_eq_xor]
  constructor
  · rw [← hconst]
    by_cases h : f false = f true <;> simp [h]
  · rw [← hbal]
    cases f false ^^ f true <;> simp

/-! ### The Deutsch–Jozsa Algorithm (general `n ≥ 1`) -/

/-- The final `(n + 1)`-qubit state `(H^{⊗ n} ⊗ I) U_f (H^{⊗ n} ⊗ H) (|0⟩^{⊗ n} ⊗ |1⟩)` of
the Deutsch–Jozsa algorithm (`def_jozsa_algo`, `main.tex:537-561`). -/
noncomputable def deutschJozsaAlgo {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ ((Fin n → Bool) × Bool) :=
  let Hn := hadamardTransform (Equiv.refl ((Fin n → Bool) × Bool))
  let H1 : unitaryGroup Bool ℂ := ⟨hadamardGate, hadamardGate_mem_unitaryGroup⟩
  Hn (unitaryEquiv (xorOracle f) (Hn (unitaryEquiv (onSecond H1) (ket (fun _ => false, true)))))

/-- The Deutsch–Jozsa output state is a unit vector. -/
theorem norm_deutschJozsaAlgo {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖deutschJozsaAlgo f‖ = 1 := by
  simp [deutschJozsaAlgo, norm_ket]

/-- Exact amplitudes of the final state of the Deutsch–Jozsa algorithm. -/
theorem deutschJozsaAlgo_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (z : Fin n → Bool) (b : Bool) :
    (deutschJozsaAlgo f).ofLp (z, b) =
      (if b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) *
        ∑ x : Fin n → Bool,
          ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) * ((signVal (f x) : ℝ) : ℂ) := by
  have h2n : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hstep : ∀ (x : Fin n → Bool) (b : Bool),
      (hadamardTransform (Equiv.refl ((Fin n → Bool) × Bool))
        (unitaryEquiv (onSecond (⟨hadamardGate, hadamardGate_mem_unitaryGroup⟩ :
          unitaryGroup Bool ℂ)) (ket (fun _ => false, true)))).ofLp (x, b) =
        (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ((if b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
    intro x b
    rw [hadamardTransform_apply]
    simp only [Equiv.refl_apply, Equiv.refl_symm, Fintype.card_fin, unitaryEquiv_apply,
      coe_onSecond, Matrix.one_kronecker_mulVec_apply, Gate.hadamardMatrix_mulVec, ket_apply,
      Prod.mk.injEq, and_true]
    rw [sum_eq_single (fun _ : Fin n => false)
      (fun a _ ha => by simp [ha]) (by simp)]
    have hdot : (fun _ : Fin n => false) ⬝ᵥ x = false := by
      change (0 : Fin n → Bool) ⬝ᵥ x = false
      simp [Bool.zero_eq_false]
    rw [hdot]
    cases b <;> simp
  rw [deutschJozsaAlgo, hadamardTransform_apply]
  simp only [Equiv.refl_apply, Equiv.refl_symm, Fintype.card_fin, unitaryEquiv_apply, xorOracle,
    xorOracleMatrix_mulVec, hstep]
  have hkick : ∀ (x : Fin n → Bool),
      (if b ^^ f x then (-1 : ℂ) else 1) =
        (if b then (-1 : ℂ) else 1) * ((signVal (f x) : ℝ) : ℂ) := by
    intro x
    cases b <;> cases f x <;> simp
  simp_rw [hkick]
  rw [← h2n, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- Probability of measuring `0^n` on the first `n` qubits of the Deutsch–Jozsa circuit. -/
noncomputable def deutschJozsaProbZero {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  measureProb (deutschJozsaAlgo f) (univ.filter fun p => p.1 = fun _ => false)

/-- Closed-form probability of measuring `0^n` on the first `n` qubits:
`(2^{-n} ∑_x (-1)^{f(x)})²`. -/
theorem deutschJozsaProbZero_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    deutschJozsaProbZero f =
      (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, signVal (f x)) ^ 2 := by
  rw [deutschJozsaProbZero, measureProb, sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single (fun _ : Fin n => false)
    (fun a _ ha => sum_eq_zero fun b _ => by simp [ha]) (by simp)]
  simp only [↓reduceIte, Fintype.sum_bool, deutschJozsaAlgo_apply]
  have hdot : ∀ x : Fin n → Bool, x ⬝ᵥ (fun _ : Fin n => false) = false := by
    intro x
    change x ⬝ᵥ (0 : Fin n → Bool) = false
    simp [Bool.zero_eq_false]
  simp only [hdot, signVal_false, Complex.ofReal_one, one_mul, ← Complex.ofReal_sum]
  have hhalf : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [↓reduceIte, Bool.false_eq_true, norm_mul, norm_neg, norm_one, one_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, hhalf]
  ring

/-- On any constant function `f`, the Deutsch–Jozsa algorithm measures `0^n` with
probability `1`. -/
theorem deutschJozsaProbZero_of_const {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsConstant f) :
    deutschJozsaProbZero f = 1 := by
  rcases hf with ⟨c, hc⟩
  rw [deutschJozsaProbZero_eq]
  have hsum : ∑ x : Fin n → Bool, signVal (f x) = (2 : ℝ) ^ n * signVal c := by
    simp [hc]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  cases c <;> simp

/-- On any balanced function `f`, the Deutsch–Jozsa algorithm measures `0^n` with
probability `0`. -/
theorem deutschJozsaProbZero_of_balanced {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsBalanced f) :
    deutschJozsaProbZero f = 0 := by
  rw [deutschJozsaProbZero_eq, hf.sum_signVal_eq_zero, mul_zero, zero_pow (by norm_num)]

/-- **Correctness of the Deutsch–Jozsa algorithm** (`thm_jozsa_algo_is_correct`,
`main.tex:563-568`): for every `n` and every function `f : (Fin n → Bool) → Bool` promised
to be constant or balanced, measuring `0^n` occurs with probability `1` iff `f` is constant, and
with probability `0` iff `f` is balanced. -/
theorem deutschJozsa_is_correct {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hprom : IsConstant f ∨ IsBalanced f) :
    (deutschJozsaProbZero f = 1 ↔ IsConstant f) ∧
      (deutschJozsaProbZero f = 0 ↔ IsBalanced f) := by
  have hdisj : ¬ (IsConstant f ∧ IsBalanced f) := by
    rintro ⟨hc, hb⟩
    have h1 := deutschJozsaProbZero_of_const hc
    have h0 := deutschJozsaProbZero_of_balanced hb
    linarith
  rcases hprom with hc | hb
  · have h1 := deutschJozsaProbZero_of_const hc
    have hnb : ¬ IsBalanced f := fun hb => hdisj ⟨hc, hb⟩
    simp [h1, hc, hnb]
  · have h0 := deutschJozsaProbZero_of_balanced hb
    have hnc : ¬ IsConstant f := fun hc => hdisj ⟨hc, hb⟩
    simp [h0, hb, hnc]

/-- For `n = 1`, the Deutsch–Jozsa algorithm recovers Deutsch's algorithm (`main.tex:535`). -/
theorem deutschJozsa_n_one_eq_deutsch (f : Bool → Bool) :
    deutschJozsaProbZero (fun x : Fin 1 → Bool => f (x 0)) = deutschProb0 f := by
  rw [deutschJozsaProbZero_eq, deutschProb0_eq_const]
  have hsum : ∑ x : Fin 1 → Bool, signVal (f (x 0)) =
      signVal (f false) + signVal (f true) := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  rw [hsum]
  cases hf0 : f false <;> cases hf1 : f true <;> norm_num

/-- Classical worst-case deterministic query complexity of the Deutsch–Jozsa problem on `2^n`
inputs (`n ≥ 1`) is at least `2^{n - 1} + 1` (`main.tex:555`), recalled from
`Cslib.Quantum.deutschJozsa_separation`. -/
theorem deutschJozsa_classical_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin (2 ^ n) → Bool) → Bool}
    (hF : Cslib.QueryComplexity.SolvesDeutschJozsa F) :
    2 ^ (n - 1) + 1 ≤ Cslib.DecisionTree.complexity F := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm
  have hK : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  simpa using (Cslib.Quantum.deutschJozsa_separation e hK).2.2 F hF

end Papers.arxiv_2012_13925
