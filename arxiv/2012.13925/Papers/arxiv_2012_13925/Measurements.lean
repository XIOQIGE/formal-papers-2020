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

public import Papers.arxiv_2012_13925.StatesGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurements and Bell-State Correlations

Formalization of Section 4 (`sec:meas`) of Anthony Bordg, Hanna Lachnitt, and Yijun He,
*"Certified Quantum Computation in Isabelle/HOL"* (`arXiv:2012.13925`,
`main.tex`, lines 335–402), on top of
`CslibFrontier.Foundations.Quantum.Measurement` under standard Lean axioms.

## Main definitions

- `selectIndex`, `selectIndexNat`: predicate selecting basis indices with bit `1` in position `i`
  (`def_select_index`).
- `prob0`, `prob1`: probabilities of measuring `0` and `1` on qubit `i` of an `n`-qubit state
  (`def_prob0`, `def_prob1`).
- `postMeas0`, `postMeas1`: post-measurement `n`-qubit states after outcome `0` and `1` on qubit `i`
  (`def_post_meas0`, `def_post_meas1`).
- `toQubits1`, `toQubits2`: canonical isometries identifying 1- and 2-qubit spaces with
  `Qubits 1` and `Qubits 2`.

## Main results

- `prob0_nonneg`, `prob1_nonneg`, `prob0_add_prob1`, `prob0_add_prob1_of_norm`: outcome
  probabilities are nonnegative and sum to `‖ψ‖²` (`1` for normalized states).
- `norm_postMeas0`, `norm_postMeas1`: post-measurement states are normalized whenever the outcome
  has nonzero probability.
- `prob0_oneQubit`, `prob1_oneQubit`, `prob0_twoQubit_fst`, `prob1_twoQubit_fst`,
  `postMeas0_twoQubit_fst`, `postMeas1_twoQubit_fst`: partial measurement formulas for 1- and
  2-qubit states (`main.tex:339-375`).
- `bell00_single_meas_probs`, `bell01_single_meas_probs`, `bell10_single_meas_probs`,
  `bell11_single_meas_probs`, `bell00_correlated`, `bell10_correlated`, `bell01_anticorrelated`,
  `bell11_anticorrelated`: exact marginal probabilities (`1/2`) and perfect (anti-)correlations
  under successive measurements of all four Bell states (`main.tex:400-401`).
-/

public section

namespace Papers.arxiv_2012_13925

open Cslib.Quantum Finset

/-! ### Index Selection, Outcome Probabilities, and Post-Measurement States -/

/-- Basis-index selector on `n`-qubit bit strings: true iff the `i`-th qubit has value `1`
(`def_select_index`, Section 4, `main.tex:377-382`). -/
def selectIndex (n : ℕ) (i : Fin n) (x : Fin n → Bool) : Bool :=
  x i

/-- Integer-index counterpart of `selectIndex`: true iff the `i`-th most-significant bit in the
`n`-bit binary expansion of `j` is `1` (`def_select_index`, `main.tex:377-382`). -/
def selectIndexNat (n i j : ℕ) : Bool :=
  Nat.testBit j (n - 1 - i)

/-- For `i : Fin n`, `selectIndexNat n i.val j` agrees with `selectIndex n i` on the big-endian
`n`-bit decomposition of `j`. -/
theorem selectIndexNat_eq_selectIndex (n : ℕ) (i : Fin n) (j : ℕ) :
    selectIndexNat n i.val j =
      selectIndex n i (fun k : Fin n => Nat.testBit j (n - 1 - k.val)) := by
  rfl

/-- Probability of measuring outcome `0` on qubit `i` of an `n`-qubit state
(`def_prob0`, Section 4, `main.tex:384-390`). -/
noncomputable def prob0 {n : ℕ} (i : Fin n) (ψ : Qubits n) : ℝ :=
  measureProb ψ (univ.filter fun x => selectIndex n i x = false)

/-- Probability of measuring outcome `1` on qubit `i` of an `n`-qubit state
(`def_prob1`, Section 4, `main.tex:384-390`). -/
noncomputable def prob1 {n : ℕ} (i : Fin n) (ψ : Qubits n) : ℝ :=
  measureProb ψ (univ.filter fun x => selectIndex n i x = true)

/-- Outcome `0` probability is nonnegative. -/
theorem prob0_nonneg {n : ℕ} (i : Fin n) (ψ : Qubits n) : 0 ≤ prob0 i ψ :=
  measureProb_nonneg ψ _

/-- Outcome `1` probability is nonnegative. -/
theorem prob1_nonneg {n : ℕ} (i : Fin n) (ψ : Qubits n) : 0 ≤ prob1 i ψ :=
  measureProb_nonneg ψ _

/-- The probabilities of outcomes `0` and `1` sum to `‖ψ‖²`. -/
theorem prob0_add_prob1 {n : ℕ} (i : Fin n) (ψ : Qubits n) :
    prob0 i ψ + prob1 i ψ = ‖ψ‖ ^ 2 := by
  have hcompl : (univ.filter fun x : Fin n → Bool => selectIndex n i x = true) =
      (univ.filter fun x : Fin n → Bool => selectIndex n i x = false)ᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    cases selectIndex n i x <;> simp
  rw [prob0, prob1, hcompl, measureProb_compl]
  ring

/-- For a normalized `n`-qubit quantum state, `prob0` and `prob1` sum to `1` (`main.tex:339`). -/
theorem prob0_add_prob1_of_norm {n : ℕ} (i : Fin n) {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    prob0 i ψ + prob1 i ψ = 1 := by
  rw [prob0_add_prob1, hψ, one_pow]

/-- Post-measurement state after measuring `0` on qubit `i`
(`def_post_meas0`, Section 4, `main.tex:392-398`). -/
noncomputable def postMeas0 {n : ℕ} (i : Fin n) (ψ : Qubits n) : Qubits n :=
  (((Real.sqrt (prob0 i ψ))⁻¹ : ℝ) : ℂ) •
    WithLp.toLp 2 (fun x : Fin n → Bool => if selectIndex n i x = false then ψ.ofLp x else 0)

/-- Post-measurement state after measuring `1` on qubit `i`
(`def_post_meas1`, Section 4, `main.tex:392-398`). -/
noncomputable def postMeas1 {n : ℕ} (i : Fin n) (ψ : Qubits n) : Qubits n :=
  (((Real.sqrt (prob1 i ψ))⁻¹ : ℝ) : ℂ) •
    WithLp.toLp 2 (fun x : Fin n → Bool => if selectIndex n i x = true then ψ.ofLp x else 0)

/-- Amplitude formula for `postMeas0`. -/
theorem postMeas0_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (x : Fin n → Bool) :
    (postMeas0 i ψ).ofLp x =
      if selectIndex n i x = false then (((Real.sqrt (prob0 i ψ))⁻¹ : ℝ) : ℂ) * ψ.ofLp x
      else 0 := by
  simp only [postMeas0, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Amplitude formula for `postMeas1`. -/
theorem postMeas1_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (x : Fin n → Bool) :
    (postMeas1 i ψ).ofLp x =
      if selectIndex n i x = true then (((Real.sqrt (prob1 i ψ))⁻¹ : ℝ) : ℂ) * ψ.ofLp x
      else 0 := by
  simp only [postMeas1, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Whenever outcome `0` has nonzero probability, `postMeas0 i ψ` is a normalized state. -/
theorem norm_postMeas0 {n : ℕ} (i : Fin n) (ψ : Qubits n) (h : prob0 i ψ ≠ 0) :
    ‖postMeas0 i ψ‖ = 1 := by
  have hpos : 0 < prob0 i ψ := lt_of_le_of_ne (prob0_nonneg i ψ) (Ne.symm h)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ x : Fin n → Bool, ‖(postMeas0 i ψ).ofLp x‖ ^ 2 =
      (prob0 i ψ)⁻¹ * prob0 i ψ := by
    nth_rw 2 [prob0]
    rw [measureProb, mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [postMeas0_apply]
    split_ifs with hx
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hpos.le]
    · simp
  rw [hsum, inv_mul_cancel₀ h]

/-- Whenever outcome `1` has nonzero probability, `postMeas1 i ψ` is a normalized state. -/
theorem norm_postMeas1 {n : ℕ} (i : Fin n) (ψ : Qubits n) (h : prob1 i ψ ≠ 0) :
    ‖postMeas1 i ψ‖ = 1 := by
  have hpos : 0 < prob1 i ψ := lt_of_le_of_ne (prob1_nonneg i ψ) (Ne.symm h)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ x : Fin n → Bool, ‖(postMeas1 i ψ).ofLp x‖ ^ 2 =
      (prob1 i ψ)⁻¹ * prob1 i ψ := by
    nth_rw 2 [prob1]
    rw [measureProb, mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [postMeas1_apply]
    split_ifs with hx
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hpos.le]
    · simp
  rw [hsum, inv_mul_cancel₀ h]

/-! ### Partial Measurement Formulas on 1- and 2-Qubit Systems -/

/-- Canonical linear isometry identifying `EuclideanSpace ℂ Bool` with `Qubits 1`. -/
noncomputable def toQubits1 : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] Qubits 1 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique (Fin 1) Bool).symm

/-- Canonical linear isometry identifying `EuclideanSpace ℂ (Bool × Bool)` with `Qubits 2`. -/
noncomputable def toQubits2 : EuclideanSpace ℂ (Bool × Bool) ≃ₗᵢ[ℂ] Qubits 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finTwoArrowEquiv Bool).symm

/-- Amplitude formula for `toQubits1`. -/
theorem toQubits1_apply (ψ : EuclideanSpace ℂ Bool) (x : Fin 1 → Bool) :
    (toQubits1 ψ).ofLp x = ψ.ofLp (x 0) := by
  rfl

/-- Amplitude formula for `toQubits2`. -/
theorem toQubits2_apply (ψ : EuclideanSpace ℂ (Bool × Bool)) (x : Fin 2 → Bool) :
    (toQubits2 ψ).ofLp x = ψ.ofLp (x 0, x 1) := by
  rfl

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hff : (finTwoArrowEquiv Bool).symm (false, false) = ![false, false] := by
    funext i; fin_cases i <;> rfl
  have hft : (finTwoArrowEquiv Bool).symm (false, true) = ![false, true] := by
    funext i; fin_cases i <;> rfl
  have htf : (finTwoArrowEquiv Bool).symm (true, false) = ![true, false] := by
    funext i; fin_cases i <;> rfl
  have htt : (finTwoArrowEquiv Bool).symm (true, true) = ![true, true] := by
    funext i; fin_cases i <;> rfl
  rw [hff, hft, htf, htt]
  ring

/-- Measuring a 1-qubit state `α₀ |0⟩ + α₁ |1⟩` gives outcome `0` with probability `‖α₀‖²`
(Section 4, `main.tex:339`). -/
theorem prob0_oneQubit (α₀ α₁ : ℂ) :
    prob0 0 (toQubits1 (α₀ • ket0 + α₁ • ket1)) = ‖α₀‖ ^ 2 := by
  rw [prob0, measureProb, sum_filter, sum_fin1_bool]
  simp [selectIndex, toQubits1_apply]

/-- Measuring a 1-qubit state `α₀ |0⟩ + α₁ |1⟩` gives outcome `1` with probability `‖α₁‖²`
(Section 4, `main.tex:339`). -/
theorem prob1_oneQubit (α₀ α₁ : ℂ) :
    prob1 0 (toQubits1 (α₀ • ket0 + α₁ • ket1)) = ‖α₁‖ ^ 2 := by
  rw [prob1, measureProb, sum_filter, sum_fin1_bool]
  simp [selectIndex, toQubits1_apply]

private theorem prob0_fin2_zero (ψ : Qubits 2) :
    prob0 0 ψ = ‖ψ.ofLp ![false, false]‖ ^ 2 + ‖ψ.ofLp ![false, true]‖ ^ 2 := by
  rw [prob0, measureProb, sum_filter, sum_fin2_bool]
  simp [selectIndex]

private theorem prob1_fin2_zero (ψ : Qubits 2) :
    prob1 0 ψ = ‖ψ.ofLp ![true, false]‖ ^ 2 + ‖ψ.ofLp ![true, true]‖ ^ 2 := by
  rw [prob1, measureProb, sum_filter, sum_fin2_bool]
  simp [selectIndex]

private theorem prob0_fin2_one (ψ : Qubits 2) :
    prob0 1 ψ = ‖ψ.ofLp ![false, false]‖ ^ 2 + ‖ψ.ofLp ![true, false]‖ ^ 2 := by
  rw [prob0, measureProb, sum_filter, sum_fin2_bool]
  simp [selectIndex]

private theorem prob1_fin2_one (ψ : Qubits 2) :
    prob1 1 ψ = ‖ψ.ofLp ![false, true]‖ ^ 2 + ‖ψ.ofLp ![true, true]‖ ^ 2 := by
  rw [prob1, measureProb, sum_filter, sum_fin2_bool]
  simp [selectIndex]

/-- Measuring the first qubit of a 2-qubit state gives outcome `0` with probability
`‖α₀₀‖² + ‖α₀₁‖²` (Section 4, `main.tex:355`). -/
theorem prob0_twoQubit_fst (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    prob0 0 (toQubits2 ψ) = ‖ψ.ofLp (false, false)‖ ^ 2 + ‖ψ.ofLp (false, true)‖ ^ 2 := by
  rw [prob0_fin2_zero, toQubits2_apply, toQubits2_apply]
  rfl

/-- Measuring the first qubit of a 2-qubit state gives outcome `1` with probability
`‖α₁₀‖² + ‖α₁₁‖²` (Section 4, `main.tex:356`). -/
theorem prob1_twoQubit_fst (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    prob1 0 (toQubits2 ψ) = ‖ψ.ofLp (true, false)‖ ^ 2 + ‖ψ.ofLp (true, true)‖ ^ 2 := by
  rw [prob1_fin2_zero, toQubits2_apply, toQubits2_apply]
  rfl

/-- Post-measurement state after measuring `0` on the first qubit of a 2-qubit superposition
(Section 4, `main.tex:366-375`). -/
theorem postMeas0_twoQubit_fst (α₀₀ α₀₁ α₁₀ α₁₁ : ℂ) :
    let ψ := α₀₀ • ket00 + α₀₁ • ket01 + α₁₀ • ket10 + α₁₁ • ket11
    postMeas0 0 (toQubits2 ψ) =
      toQubits2 (prodState ket0
        ((((Real.sqrt (‖α₀₀‖ ^ 2 + ‖α₀₁‖ ^ 2))⁻¹ : ℝ) : ℂ) • (α₀₀ • ket0 + α₀₁ • ket1))) := by
  intro ψ
  have hp : prob0 0 (toQubits2 ψ) = ‖α₀₀‖ ^ 2 + ‖α₀₁‖ ^ 2 := by
    rw [prob0_twoQubit_fst]
    simp [ψ]
  ext x
  rw [postMeas0_apply, hp, toQubits2_apply, toQubits2_apply, prodState_apply]
  cases h0 : x 0
  · cases x 1 <;> simp [selectIndex, h0, ψ]
  · simp [selectIndex, h0]

/-- Post-measurement state after measuring `1` on the first qubit of a 2-qubit superposition
(Section 4, `main.tex:366-375`). -/
theorem postMeas1_twoQubit_fst (α₀₀ α₀₁ α₁₀ α₁₁ : ℂ) :
    let ψ := α₀₀ • ket00 + α₀₁ • ket01 + α₁₀ • ket10 + α₁₁ • ket11
    postMeas1 0 (toQubits2 ψ) =
      toQubits2 (prodState ket1
        ((((Real.sqrt (‖α₁₀‖ ^ 2 + ‖α₁₁‖ ^ 2))⁻¹ : ℝ) : ℂ) • (α₁₀ • ket0 + α₁₁ • ket1))) := by
  intro ψ
  have hp : prob1 0 (toQubits2 ψ) = ‖α₁₀‖ ^ 2 + ‖α₁₁‖ ^ 2 := by
    rw [prob1_twoQubit_fst]
    simp [ψ]
  ext x
  rw [postMeas1_apply, hp, toQubits2_apply, toQubits2_apply, prodState_apply]
  cases h0 : x 0
  · simp [selectIndex, h0]
  · cases x 1 <;> simp [selectIndex, h0, ψ]

/-! ### Measurement Statistics and Correlations of Bell States -/

/-- Measuring either qubit of `|β₀₀⟩` yields `0` and `1` each with probability `1/2`
(Section 4, `main.tex:400`). -/
theorem bell00_single_meas_probs (i : Fin 2) :
    prob0 i (toQubits2 bell00) = 1 / 2 ∧ prob1 i (toQubits2 bell00) = 1 / 2 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · constructor
    · rw [prob0_fin2_zero]; simp [toQubits2_apply, bell00_apply]
    · rw [prob1_fin2_zero]; simp [toQubits2_apply, bell00_apply]
  · constructor
    · rw [prob0_fin2_one]; simp [toQubits2_apply, bell00_apply]
    · rw [prob1_fin2_one]; simp [toQubits2_apply, bell00_apply]

/-- Measuring either qubit of `|β₀₁⟩` yields `0` and `1` each with probability `1/2`
(Section 4, `main.tex:400`). -/
theorem bell01_single_meas_probs (i : Fin 2) :
    prob0 i (toQubits2 bell01) = 1 / 2 ∧ prob1 i (toQubits2 bell01) = 1 / 2 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · constructor
    · rw [prob0_fin2_zero]; simp [toQubits2_apply, bell01_apply]
    · rw [prob1_fin2_zero]; simp [toQubits2_apply, bell01_apply]
  · constructor
    · rw [prob0_fin2_one]; simp [toQubits2_apply, bell01_apply]
    · rw [prob1_fin2_one]; simp [toQubits2_apply, bell01_apply]

/-- Measuring either qubit of `|β₁₀⟩` yields `0` and `1` each with probability `1/2`
(Section 4, `main.tex:400`). -/
theorem bell10_single_meas_probs (i : Fin 2) :
    prob0 i (toQubits2 bell10) = 1 / 2 ∧ prob1 i (toQubits2 bell10) = 1 / 2 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · constructor
    · rw [prob0_fin2_zero]; simp [toQubits2_apply, bell10_apply]
    · rw [prob1_fin2_zero]; simp [toQubits2_apply, bell10_apply]
  · constructor
    · rw [prob0_fin2_one]; simp [toQubits2_apply, bell10_apply]
    · rw [prob1_fin2_one]; simp [toQubits2_apply, bell10_apply]

/-- Measuring either qubit of `|β₁₁⟩` yields `0` and `1` each with probability `1/2`
(Section 4, `main.tex:400`). -/
theorem bell11_single_meas_probs (i : Fin 2) :
    prob0 i (toQubits2 bell11) = 1 / 2 ∧ prob1 i (toQubits2 bell11) = 1 / 2 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · constructor
    · rw [prob0_fin2_zero]; simp [toQubits2_apply, bell11_apply]
    · rw [prob1_fin2_zero]; simp [toQubits2_apply, bell11_apply]
  · constructor
    · rw [prob0_fin2_one]; simp [toQubits2_apply, bell11_apply]
    · rw [prob1_fin2_one]; simp [toQubits2_apply, bell11_apply]

/-- Successive measurements of `|β₀₀⟩` are perfectly correlated: measuring `0` (resp. `1`) on the
first qubit makes the second qubit yield `0` (resp. `1`) with probability `1`
(Section 4, `main.tex:401`). -/
theorem bell00_correlated :
    prob0 1 (postMeas0 0 (toQubits2 bell00)) = 1 ∧
      prob1 1 (postMeas1 0 (toQubits2 bell00)) = 1 ∧
      prob0 0 (postMeas0 1 (toQubits2 bell00)) = 1 ∧
      prob1 0 (postMeas1 1 (toQubits2 bell00)) = 1 := by
  have h0 := bell00_single_meas_probs 0
  have h1 := bell00_single_meas_probs 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prob0_fin2_one]
    simp [postMeas0_apply, selectIndex, h0.1, toQubits2_apply, bell00_apply]
  · rw [prob1_fin2_one]
    simp [postMeas1_apply, selectIndex, h0.2, toQubits2_apply, bell00_apply]
  · rw [prob0_fin2_zero]
    simp [postMeas0_apply, selectIndex, h1.1, toQubits2_apply, bell00_apply]
  · rw [prob1_fin2_zero]
    simp [postMeas1_apply, selectIndex, h1.2, toQubits2_apply, bell00_apply]

/-- Successive measurements of `|β₁₀⟩` are perfectly correlated (`main.tex:401`). -/
theorem bell10_correlated :
    prob0 1 (postMeas0 0 (toQubits2 bell10)) = 1 ∧
      prob1 1 (postMeas1 0 (toQubits2 bell10)) = 1 ∧
      prob0 0 (postMeas0 1 (toQubits2 bell10)) = 1 ∧
      prob1 0 (postMeas1 1 (toQubits2 bell10)) = 1 := by
  have h0 := bell10_single_meas_probs 0
  have h1 := bell10_single_meas_probs 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prob0_fin2_one]
    simp [postMeas0_apply, selectIndex, h0.1, toQubits2_apply, bell10_apply]
  · rw [prob1_fin2_one]
    simp [postMeas1_apply, selectIndex, h0.2, toQubits2_apply, bell10_apply]
  · rw [prob0_fin2_zero]
    simp [postMeas0_apply, selectIndex, h1.1, toQubits2_apply, bell10_apply]
  · rw [prob1_fin2_zero]
    simp [postMeas1_apply, selectIndex, h1.2, toQubits2_apply, bell10_apply]

/-- Successive measurements of `|β₀₁⟩` are perfectly anti-correlated: measuring `0` on either
qubit makes the other yield `0` with probability `0` and `1` with probability `1`, and measuring
`1` on either qubit makes the other yield `0` with probability `1` (Section 4, `main.tex:401`). -/
theorem bell01_anticorrelated :
    prob0 1 (postMeas0 0 (toQubits2 bell01)) = 0 ∧
      prob1 1 (postMeas0 0 (toQubits2 bell01)) = 1 ∧
      prob0 1 (postMeas1 0 (toQubits2 bell01)) = 1 ∧
      prob0 0 (postMeas0 1 (toQubits2 bell01)) = 0 ∧
      prob1 0 (postMeas0 1 (toQubits2 bell01)) = 1 ∧
      prob0 0 (postMeas1 1 (toQubits2 bell01)) = 1 := by
  have h0 := bell01_single_meas_probs 0
  have h1 := bell01_single_meas_probs 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prob0_fin2_one]
    simp [postMeas0_apply, selectIndex, toQubits2_apply, bell01_apply]
  · rw [prob1_fin2_one]
    simp [postMeas0_apply, selectIndex, h0.1, toQubits2_apply, bell01_apply]
  · rw [prob0_fin2_one]
    simp [postMeas1_apply, selectIndex, h0.2, toQubits2_apply, bell01_apply]
  · rw [prob0_fin2_zero]
    simp [postMeas0_apply, selectIndex, toQubits2_apply, bell01_apply]
  · rw [prob1_fin2_zero]
    simp [postMeas0_apply, selectIndex, h1.1, toQubits2_apply, bell01_apply]
  · rw [prob0_fin2_zero]
    simp [postMeas1_apply, selectIndex, h1.2, toQubits2_apply, bell01_apply]

/-- Successive measurements of `|β₁₁⟩` are perfectly anti-correlated (`main.tex:401`). -/
theorem bell11_anticorrelated :
    prob0 1 (postMeas0 0 (toQubits2 bell11)) = 0 ∧
      prob1 1 (postMeas0 0 (toQubits2 bell11)) = 1 ∧
      prob0 1 (postMeas1 0 (toQubits2 bell11)) = 1 ∧
      prob0 0 (postMeas0 1 (toQubits2 bell11)) = 0 ∧
      prob1 0 (postMeas0 1 (toQubits2 bell11)) = 1 ∧
      prob0 0 (postMeas1 1 (toQubits2 bell11)) = 1 := by
  have h0 := bell11_single_meas_probs 0
  have h1 := bell11_single_meas_probs 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prob0_fin2_one]
    simp [postMeas0_apply, selectIndex, toQubits2_apply, bell11_apply]
  · rw [prob1_fin2_one]
    simp [postMeas0_apply, selectIndex, h0.1, toQubits2_apply, bell11_apply]
  · rw [prob0_fin2_one]
    simp [postMeas1_apply, selectIndex, h0.2, toQubits2_apply, bell11_apply]
  · rw [prob0_fin2_zero]
    simp [postMeas0_apply, selectIndex, toQubits2_apply, bell11_apply]
  · rw [prob1_fin2_zero]
    simp [postMeas0_apply, selectIndex, h1.1, toQubits2_apply, bell11_apply]
  · rw [prob0_fin2_zero]
    simp [postMeas1_apply, selectIndex, h1.2, toQubits2_apply, bell11_apply]

end Papers.arxiv_2012_13925
