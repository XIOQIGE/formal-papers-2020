module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_2011_12173.DepolarizingChannel
public import Papers.arxiv_2011_12173.DistinguishingUniform
public import Papers.arxiv_2011_12173.NoisyDevices
public import Papers.arxiv_2011_12173.Preliminaries
public import Papers.arxiv_2011_12173.UnitaryDesigns
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_12173.MatrixLogResolvent

/-!
# Distinguishing Stabilizer States from Uniform (Appendix C) and Non-Vacuity Witnesses

This module formalizes Appendix C (`app:stabilizerstates`, `main.tex` L1095–1140) of
Daniel Stilck França and Raul Garcia-Patron, *A game of quantum advantage: linking verification
and simulation* (`arXiv:2011.12173`), together with unconditional non-degenerate joint-hypothesis
witnesses for the paper's headline theorems.

## Main definitions

* `Papers.arxiv_2011_12173.hermitianPauliString`: canonical Hermitian Pauli string
  `i^{|supp(a) ∩ supp(b)|} X^a Z^b`.
* `Papers.arxiv_2011_12173.IsCliffordUnitary`: predicate that a unitary `C ∈ U(2^n)` conjugates
  every Hermitian Pauli string to `±` a Hermitian Pauli string.
* `Papers.arxiv_2011_12173.hadamardTensor`: the `n`-qubit tensor Hadamard gate `H^{⊗ n}`.
* `Papers.arxiv_2011_12173.pauliVec`: binary symplectic representation `(x, z) ∈ 𝔽_2^n × 𝔽_2^n`.
* `Papers.arxiv_2011_12173.StabilizerGenerators`: `n` commuting stabilizer generators of an
  `n`-qubit stabilizer state `|ψ⟩`.

## Main results

* `clifford_pauli_expect_mem`: `tr(P C |0^n⟩⟨0^n| Cᴴ) ∈ {-1, 0, 1}` for any Clifford `C` and
  Hermitian Pauli string `P` (`main.tex` L1100).
* `zString_distinguisher_gap`: any non-identity `Z`-string with nonzero expectation gives a binary
  distinguisher `f = (P + I) / 2` with `|𝔼_ν(f) - 𝔼_𝒰(f)| = 1/2` (`main.tex` L1103–1109).
* `circuitOutputDist_hadamardTensor`, `hadamardTensor_no_nonidentity_zString`: `H^{⊗ n}` outputs
  the uniform distribution and has no non-identity `Z`-string with nonzero expectation
  (`main.tex` L1110).
* `pauli_expect_pm_one_iff_mem_stabilizer`: `tr(P |ψ⟩⟨ψ|) ∈ {-1, 1}` iff `P` or `-P` stabilizes
  `|ψ⟩` (`main.tex` L1115–1117).
* `exists_nonidentity_zString_stabilizer_iff`: Proposition C.1 (`equ:intersectionstab`,
  `main.tex` L1122–1135) over `𝔽_2^{2n}` (`ZMod 2`).
* `not_prop_stabilizer_literal_int_span`: counterexample on `n = 3` qubits refuting the literal
  `ℤ^{2n}` / `ℤ^n` span typo in `main.tex` L1123, L1125.
* `witness_distinguishing_simulation`, `witness_distinguishing_uniform_xhog`,
  `witness_noisy_localDepolarizing_maxCut`: unconditional non-degenerate joint-hypothesis
  non-vacuity witnesses for the main theorems.
-/

public section

namespace Papers.arxiv_2011_12173

open Matrix Cslib.BitString Cslib.Quantum Cslib.Probability
open scoped BigOperators

/-! ### Hermitian Pauli strings and Clifford unitaries -/

/-- Sign multiplicativity under `Bool` addition (`XOR`). -/
private theorem signVal_add (a b : Bool) : signVal (a + b) = signVal a * signVal b := by
  cases a <;> cases b <;>
    simp [signVal_false, signVal_true, show (false + false : Bool) = false from rfl,
      show (false + true : Bool) = true from rfl, show (true + false : Bool) = true from rfl,
      show (true + true : Bool) = false from rfl]

/-- Dot product with the zero bitstring vanishes. -/
private theorem dotProduct_zero_right {n : ℕ} (b : BitString n) :
    b ⬝ᵥ (0 : BitString n) = false := by
  have hm : ∀ a : Bool, a * false = false := fun a ↦ by cases a <;> rfl
  simp [dotProduct, show (0 : Bool) = false from rfl, hm]

/-- Number of qubits where both `a` and `b` are `true` (counting `Y` factors). -/
@[expose] def pauliOverlapCount {n : ℕ} (a b : BitString n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ a j && b j).card

/-- Sign identity `(signVal (a ⬝ᵥ b) : ℂ) = (-1 : ℂ) ^ pauliOverlapCount a b`. -/
theorem signVal_dotProduct_eq_neg_one_pow {n : ℕ} (a b : BitString n) :
    (signVal (a ⬝ᵥ b) : ℂ) = (-1 : ℂ) ^ pauliOverlapCount a b := by
  suffices h : ∀ s : Finset (Fin n),
      (signVal (∑ j ∈ s, a j * b j) : ℂ) = (-1 : ℂ) ^ (s.filter fun j ↦ a j && b j).card from
    h Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    simp [show (0 : Bool) = false from rfl, signVal_false]
  | cons j s hj ih =>
    rw [Finset.sum_cons, Finset.filter_cons]
    cases haj : a j <;> cases hbj : b j
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h0 : false * false + ∑ x ∈ s, a x * b x = ∑ x ∈ s, a x * b x := by
        cases ∑ x ∈ s, a x * b x <;> rfl
      rw [h0, ih]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h0 : false * true + ∑ x ∈ s, a x * b x = ∑ x ∈ s, a x * b x := by
        cases ∑ x ∈ s, a x * b x <;> rfl
      rw [h0, ih]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : true * false + ∑ x ∈ s, a x * b x = ∑ x ∈ s, a x * b x := by
        cases ∑ x ∈ s, a x * b x <;> rfl
      rw [h0, ih]
    · simp only [Bool.and_self, ↓reduceIte, Finset.card_cons, pow_succ]
      rw [show (true * true : Bool) = true from rfl, signVal_add, signVal_true,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, ih]
      ring

/-- Canonical Hermitian Pauli string `P(a, b) = i^{|supp(a) ∩ supp(b)|} X^a Z^b`. -/
@[expose] noncomputable def hermitianPauliString {n : ℕ} (a b : BitString n) :
    Matrix (BitString n) (BitString n) ℂ :=
  (Complex.I ^ pauliOverlapCount a b) • pauliString a b

/-- A `Z`-only Hermitian Pauli string (`a = 0`) equals `pauliZPow b`. -/
theorem hermitianPauliString_zero_left {n : ℕ} (b : BitString n) :
    hermitianPauliString (0 : BitString n) b = pauliZPow b := by
  have hcnt : pauliOverlapCount (0 : BitString n) b = 0 := by
    simp [pauliOverlapCount, show (0 : Bool) = false from rfl]
  simp [hermitianPauliString, hcnt, pauliString, pauliXPow_zero]

/-- Every `hermitianPauliString a b` is Hermitian. -/
theorem hermitianPauliString_isHermitian {n : ℕ} (a b : BitString n) :
    (hermitianPauliString a b).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPauliString, Matrix.conjTranspose_smul, pauliString,
    Matrix.conjTranspose_mul, (pauliXPow_isHermitian a).eq, (pauliZPow_isHermitian b).eq,
    pauliZPow_mul_pauliXPow, smul_smul, star_pow, Complex.star_def, Complex.conj_I,
    signVal_dotProduct_eq_neg_one_pow, ← mul_pow]
  simp

/-- Every `hermitianPauliString a b` squares to the identity. -/
theorem hermitianPauliString_mul_self {n : ℕ} (a b : BitString n) :
    hermitianPauliString a b * hermitianPauliString a b = 1 := by
  rw [hermitianPauliString, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString,
    Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow b) (pauliXPow a), pauliZPow_mul_pauliXPow,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc (pauliXPow a),
    ← Matrix.mul_assoc (pauliXPow a) (pauliXPow a), pauliXPow_mul_self, Matrix.one_mul,
    pauliZPow_mul_self, signVal_dotProduct_eq_neg_one_pow]
  have h1 : Complex.I ^ pauliOverlapCount a b * Complex.I ^ pauliOverlapCount a b *
      (-1 : ℂ) ^ pauliOverlapCount a b = 1 := by
    rw [← mul_pow, ← mul_pow]
    simp
  rw [h1, one_smul]

/-- Every `hermitianPauliString a b` is unitary. -/
theorem hermitianPauliString_mem_unitaryGroup {n : ℕ} (a b : BitString n) :
    hermitianPauliString a b ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (hermitianPauliString_isHermitian a b).eq, hermitianPauliString_mul_self]

/-- Product of two Hermitian Pauli strings equals a unit-modulus scalar multiple of
`hermitianPauliString (a₁ + a₂) (b₁ + b₂)`. -/
theorem hermitianPauliString_mul_exists_phase {n : ℕ} (a₁ b₁ a₂ b₂ : BitString n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      hermitianPauliString a₁ b₁ * hermitianPauliString a₂ b₂ =
        c • hermitianPauliString (a₁ + a₂) (b₁ + b₂) := by
  let k₁ := pauliOverlapCount a₁ b₁
  let k₂ := pauliOverlapCount a₂ b₂
  let k₃ := pauliOverlapCount (a₁ + a₂) (b₁ + b₂)
  let c : ℂ := Complex.I ^ k₁ * Complex.I ^ k₂ * (signVal (a₂ ⬝ᵥ b₁) : ℂ) * (-Complex.I) ^ k₃
  refine ⟨c, ?_, ?_⟩
  · simp only [c, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_signVal, norm_neg]
  · rw [hermitianPauliString, hermitianPauliString, hermitianPauliString, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, pauliString, pauliString, pauliString,
      Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow b₁) (pauliXPow a₂), pauliZPow_mul_pauliXPow,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc (pauliXPow a₁),
      ← Matrix.mul_assoc (pauliXPow a₁) (pauliXPow a₂), pauliXPow_mul, Matrix.mul_assoc,
      pauliZPow_mul]
    congr 1
    have hinv : (-Complex.I) ^ k₃ * Complex.I ^ k₃ = 1 := by
      rw [← mul_pow]; simp
    calc Complex.I ^ k₁ * Complex.I ^ k₂ * (signVal (a₂ ⬝ᵥ b₁) : ℂ)
        = Complex.I ^ k₁ * Complex.I ^ k₂ * (signVal (a₂ ⬝ᵥ b₁) : ℂ) *
            ((-Complex.I) ^ k₃ * Complex.I ^ k₃) := by rw [hinv, mul_one]
      _ = c * Complex.I ^ k₃ := by simp only [c]; ring

/-- Product of two **commuting** Hermitian Pauli strings is a `±1` signed Hermitian Pauli string. -/
theorem hermitianPauliString_mul_of_commute {n : ℕ} {a₁ b₁ a₂ b₂ : BitString n}
    (hcomm : hermitianPauliString a₁ b₁ * hermitianPauliString a₂ b₂ =
      hermitianPauliString a₂ b₂ * hermitianPauliString a₁ b₁) :
    ∃ s : Bool, hermitianPauliString a₁ b₁ * hermitianPauliString a₂ b₂ =
      (signVal s : ℂ) • hermitianPauliString (a₁ + a₂) (b₁ + b₂) := by
  obtain ⟨c, hc_norm, hmul⟩ := hermitianPauliString_mul_exists_phase a₁ b₁ a₂ b₂
  have hH : (hermitianPauliString a₁ b₁ * hermitianPauliString a₂ b₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (hermitianPauliString_isHermitian a₁ b₁).eq, (hermitianPauliString_isHermitian a₂ b₂).eq,
      hcomm]
  have hstar : star c = c := by
    have h1 : star c • hermitianPauliString (a₁ + a₂) (b₁ + b₂) =
        c • hermitianPauliString (a₁ + a₂) (b₁ + b₂) := by
      have h2 := hH.eq
      rw [hmul, Matrix.conjTranspose_smul, (hermitianPauliString_isHermitian _ _).eq] at h2
      exact h2
    have h3 : (star c - c) • hermitianPauliString (a₁ + a₂) (b₁ + b₂) = 0 := by
      rw [sub_smul, h1, sub_self]
    have h4 := congrArg (· * hermitianPauliString (a₁ + a₂) (b₁ + b₂)) h3
    rw [Matrix.smul_mul, hermitianPauliString_mul_self, Matrix.zero_mul] at h4
    have hentry := congrFun (congrFun h4 (zeroBitString n)) (zeroBitString n)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at hentry
    exact sub_eq_zero.mp hentry
  have him : c.im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hre_abs : |c.re| = 1 := by
    have h1 : c = (c.re : ℂ) := Complex.ext rfl him
    rw [h1, Complex.norm_real, Real.norm_eq_abs] at hc_norm
    exact hc_norm
  rcases eq_or_eq_neg_of_abs_eq hre_abs with hre | hre
  · refine ⟨false, ?_⟩
    have hc1 : c = (signVal false : ℂ) := Complex.ext (by simp [hre, signVal_false]) him
    rwa [← hc1]
  · refine ⟨true, ?_⟩
    have hc1 : c = (signVal true : ℂ) := Complex.ext (by simp [hre, signVal_true]) him
    rwa [← hc1]

/-- Expectation of a Hermitian Pauli string in `|0^n⟩⟨0^n|`: `1` if `a = 0`, else `0`
(`main.tex` L1102). -/
theorem trace_hermitianPauliString_mul_zeroState {n : ℕ} (a b : BitString n) :
    (hermitianPauliString a b * zeroState n).trace = if a = 0 then 1 else 0 := by
  rw [zeroState_eq_diagonal, Matrix.trace]
  have hsum : ∑ x : BitString n, (hermitianPauliString a b *
      Matrix.diagonal (fun y : BitString n ↦
        ((if y = zeroBitString n then (1 : ℝ) else 0) : ℂ))) x x =
      hermitianPauliString a b (zeroBitString n) (zeroBitString n) := by
    rw [Finset.sum_eq_single (zeroBitString n)]
    · simp [Matrix.mul_diagonal]
    · intro x _ hx; simp [Matrix.mul_diagonal, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ x : BitString n, (hermitianPauliString a b *
      Matrix.diagonal (fun y : BitString n ↦
        ((if y = zeroBitString n then (1 : ℝ) else 0) : ℂ))) x x) = _
  rw [hsum]
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl, hermitianPauliString_zero_left, pauliZPow_apply, ite_eq_left rfl]
    have hdot : b ⬝ᵥ zeroBitString n = false := dotProduct_zero_right b
    rw [hdot, signVal_false, Complex.ofReal_one]
  · rw [ite_eq_right ha, hermitianPauliString, Matrix.smul_apply, pauliString_apply]
    have hne : zeroBitString n ≠ zeroBitString n + a := by
      intro h
      apply ha
      ext j
      have hj := congrFun h j
      simp only [Pi.add_apply, zeroBitString_apply] at hj
      cases haj : a j
      · rfl
      · rw [haj] at hj; cases hj
    rw [ite_eq_right hne, smul_zero]

/-- A unitary `C ∈ U(2^n)` is a Clifford unitary if it conjugates every Hermitian Pauli string
into `±` a Hermitian Pauli string (`main.tex` L1102). -/
@[expose] def IsCliffordUnitary {n : ℕ} (C : Matrix.unitaryGroup (BitString n) ℂ) : Prop :=
  ∀ a b : BitString n, ∃ (s : Bool) (a' b' : BitString n),
    (C : Matrix (BitString n) (BitString n) ℂ)ᴴ * hermitianPauliString a b *
      (C : Matrix (BitString n) (BitString n) ℂ) =
      (signVal s : ℂ) • hermitianPauliString a' b'

/-- **Appendix C (`main.tex` L1100)**: for any Clifford unitary `C` and Hermitian Pauli string `P`,
`tr(P C |0^n⟩⟨0^n| Cᴴ) ∈ {-1, 0, 1}`. -/
theorem clifford_pauli_expect_mem {n : ℕ} {C : Matrix.unitaryGroup (BitString n) ℂ}
    (hC : IsCliffordUnitary C) (a b : BitString n) :
    (hermitianPauliString a b * ((C : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
      (C : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) := by
  obtain ⟨s, a', b', hconj⟩ := hC a b
  have htr : (hermitianPauliString a b * ((C : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
        (C : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace =
      (signVal s : ℂ) * (hermitianPauliString a' b' * zeroState n).trace := by
    calc (hermitianPauliString a b * ((C : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
            (C : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace
        = ((hermitianPauliString a b * (C : Matrix (BitString n) (BitString n) ℂ) * zeroState n) *
            (C : Matrix (BitString n) (BitString n) ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((C : Matrix (BitString n) (BitString n) ℂ)ᴴ *
            (hermitianPauliString a b * (C : Matrix (BitString n) (BitString n) ℂ) *
              zeroState n)).trace := Matrix.trace_mul_comm _ _
      _ = (((C : Matrix (BitString n) (BitString n) ℂ)ᴴ * hermitianPauliString a b *
            (C : Matrix (BitString n) (BitString n) ℂ)) * zeroState n).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((signVal s : ℂ) • (hermitianPauliString a' b' * zeroState n)).trace := by
          rw [hconj, Matrix.smul_mul]
      _ = (signVal s : ℂ) * (hermitianPauliString a' b' * zeroState n).trace := by
          rw [Matrix.trace_smul, smul_eq_mul]
  rw [htr, trace_hermitianPauliString_mul_zeroState]
  by_cases ha' : a' = 0
  · rw [ite_eq_left ha', mul_one]
    cases s <;> simp [signVal_false, signVal_true]
  · rw [ite_eq_right ha', mul_zero]
    simp

/-- Walsh character cancellation: `∑ x, signVal (b ⬝ᵥ x) = 0` for any nonzero `b : BitString n`. -/
theorem sum_signVal_dotProduct_eq_zero {n : ℕ} {b : BitString n} (hb : b ≠ 0) :
    ∑ x : BitString n, signVal (b ⬝ᵥ x) = 0 := by
  have hex : ∃ j : Fin n, b j = true := by
    by_contra h
    push Not at h
    apply hb
    ext j
    cases hbj : b j
    · rfl
    · exact absurd hbj (h j)
  obtain ⟨j, hj⟩ := hex
  have hshift : ∑ x : BitString n, signVal (b ⬝ᵥ x) =
      ∑ x : BitString n, signVal (b ⬝ᵥ (x + basisBit j)) :=
    (Fintype.sum_equiv (Equiv.addRight (basisBit j))
      (fun x ↦ signVal (b ⬝ᵥ (x + basisBit j))) (fun x ↦ signVal (b ⬝ᵥ x)) fun _ ↦ rfl).symm
  have hneg : ∀ x : BitString n, signVal (b ⬝ᵥ (x + basisBit j)) = -signVal (b ⬝ᵥ x) := by
    intro x
    rw [dotProduct_add, dotProduct_comm b (basisBit j), basisBit_dotProduct, hj, signVal_add,
      signVal_true]
    ring
  simp_rw [hneg, Finset.sum_neg_distrib] at hshift
  linarith

/-- **Appendix C (`main.tex` L1103–1109)**: if `C` is a Clifford unitary and `b ≠ 0` is a
non-identity `Z`-string with `tr(Z^b C |0^n⟩⟨0^n| Cᴴ) ≠ 0`, then `f(x) = (signVal(b · x) + 1) / 2`
(corresponding to `(Z^b + I) / 2`) is binary `{0, 1}`-valued and distinguishes the circuit output
`ν_C` from the uniform distribution `𝒰` with exact bias `|𝔼_{ν_C}(f) - 𝔼_𝒰(f)| = 1/2`. -/
theorem zString_distinguisher_gap {n : ℕ} {C : Matrix.unitaryGroup (BitString n) ℂ}
    (hC : IsCliffordUnitary C) {b : BitString n} (hb : b ≠ 0)
    (hne : (pauliZPow b * ((C : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
      (C : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace ≠ 0) :
    let f : BitString n → ℝ := fun x ↦ (signVal (b ⬝ᵥ x) + 1) / 2
    (∀ x : BitString n, f x = 0 ∨ f x = 1) ∧
    |expectVal (circuitOutputDist C) f - expectVal (uniformBitString n) f| = 1 / 2 := by
  intro f
  have hbin : ∀ x : BitString n, f x = 0 ∨ f x = 1 := by
    intro x
    cases h : b ⬝ᵥ x
    · right; simp [f, h, signVal_false]
    · left; simp [f, h, signVal_true]
  have hunif : expectVal (uniformBitString n) f = 1 / 2 := by
    rw [expectVal_uniformBitString]
    simp only [f, ← Finset.sum_div, Finset.sum_add_distrib, sum_signVal_dotProduct_eq_zero hb,
      zero_add, Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul, mul_one]
    push_cast
    field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
  have htr_eq : (pauliZPow b * ((C : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
        (C : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace =
      ((∑ x : BitString n, (circuitOutputDist C x).toReal * signVal (b ⬝ᵥ x) : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [pauliZPow_apply, ite_eq_left rfl, circuitOutputDist_toReal, Complex.ofReal_mul]
      have hdiag : ((C : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
            (C : Matrix (BitString n) (BitString n) ℂ)ᴴ) x x =
          ((‖(C : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 : ℝ) : ℂ) := by
        rw [zeroState_eq_diagonal, Matrix.mul_apply, Finset.sum_eq_single (zeroBitString n)]
        · rw [Matrix.mul_diagonal, ite_eq_left rfl, Complex.ofReal_one, mul_one,
            Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        · intro k _ hk
          rw [Matrix.mul_diagonal, ite_eq_right hk, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag, mul_comm]
    · intro k _ hk; rw [pauliZPow_apply, ite_eq_right (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hmem := clifford_pauli_expect_mem hC 0 b
  rw [hermitianPauliString_zero_left] at hmem
  have hpm : (∑ x : BitString n, (circuitOutputDist C x).toReal * signVal (b ⬝ᵥ x)) = -1 ∨
      (∑ x : BitString n, (circuitOutputDist C x).toReal * signVal (b ⬝ᵥ x)) = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h0 | h1
    · left
      rw [htr_eq] at h1
      exact_mod_cast h1
    · exact absurd h0 hne
    · right
      rw [htr_eq] at h1
      exact_mod_cast h1
  have hν : expectVal (circuitOutputDist C) f =
      ((∑ x : BitString n, (circuitOutputDist C x).toReal * signVal (b ⬝ᵥ x)) + 1) / 2 := by
    simp only [expectVal_eq_sum, f, mul_div_assoc', ← Finset.sum_div, mul_add, mul_one,
      Finset.sum_add_distrib, PMF.sum_toReal]
  refine ⟨hbin, ?_⟩
  rw [hν, hunif]
  rcases hpm with h1 | h1 <;> rw [h1] <;> norm_num

/-! ### Tensor Hadamard gate `H^{⊗ n}` (`main.tex` L1110) -/

/-- Matrix of the `n`-qubit tensor Hadamard gate `H^{⊗ n}` with entries
`2^{-n/2} (-1)^{x · y}`. -/
@[expose] noncomputable def hadamardTensorMat (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun x y ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * signVal (x ⬝ᵥ y) : ℝ) : ℂ)

/-- `H^{⊗ n}` is Hermitian. -/
theorem hadamardTensorMat_isHermitian (n : ℕ) : (hadamardTensorMat n).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hadamardTensorMat, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, dotProduct_comm x y]

/-- `H^{⊗ n}` is unitary (`(H^{⊗ n})² = I`). -/
theorem hadamardTensorMat_mem_unitaryGroup (n : ℕ) :
    hadamardTensorMat n ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (hadamardTensorMat_isHermitian n).eq]
  ext x y
  simp only [Matrix.mul_apply, hadamardTensorMat, Matrix.of_apply, Matrix.one_apply]
  have hterm (k : BitString n) :
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * signVal (x ⬝ᵥ k) : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * signVal (k ⬝ᵥ y) : ℝ) : ℂ) =
      ((((2 : ℝ) ^ n)⁻¹ * signVal ((x + y) ⬝ᵥ k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hdot : signVal (x ⬝ᵥ k) * signVal (k ⬝ᵥ y) = signVal ((x + y) ⬝ᵥ k) := by
      rw [dotProduct_comm k y, add_dotProduct, signVal_add]
    calc (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * signVal (x ⬝ᵥ k) *
            ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * signVal (k ⬝ᵥ y))
        = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
            (signVal (x ⬝ᵥ k) * signVal (k ⬝ᵥ y)) := by ring
      _ = ((2 : ℝ) ^ n)⁻¹ * signVal ((x + y) ⬝ᵥ k) := by rw [hsq, hdot]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Cslib.BitString.add_self]
    have hdot0 (k : BitString n) : (0 : BitString n) ⬝ᵥ k = false := by
      rw [dotProduct_comm]; exact dotProduct_zero_right k
    simp only [hdot0, signVal_false, Finset.sum_const, Finset.card_univ, card_bitString,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), Complex.ofReal_one]
  · rw [ite_eq_right hxy]
    have hne : x + y ≠ 0 := by
      intro h
      apply hxy
      have h1 := congrArg (· + y) h
      simpa only [Cslib.BitString.add_cancel_right, zero_add] using h1
    rw [sum_signVal_dotProduct_eq_zero hne, mul_zero, Complex.ofReal_zero]

/-- The `n`-qubit tensor Hadamard gate `H^{⊗ n}` as an element of `U(2^n)`. -/
noncomputable def hadamardTensor (n : ℕ) : Matrix.unitaryGroup (BitString n) ℂ :=
  ⟨hadamardTensorMat n, hadamardTensorMat_mem_unitaryGroup n⟩

/-- `H^{⊗ n}` is a Clifford unitary (swapping `X^a` and `Z^a`). -/
theorem hadamardTensor_isClifford (n : ℕ) : IsCliffordUnitary (hadamardTensor n) := by
  have hH_mul_X (a : BitString n) :
      hadamardTensorMat n * pauliXPow a = pauliZPow a * hadamardTensorMat n := by
    ext x y
    simp only [Matrix.mul_apply, pauliXPow_apply, pauliZPow_apply]
    rw [Finset.sum_eq_single (y + a), Finset.sum_eq_single x]
    · simp only [Cslib.BitString.add_cancel_right, ↓reduceIte, mul_one, hadamardTensorMat,
        Matrix.of_apply, ← Complex.ofReal_mul]
      congr 1
      rw [dotProduct_add, dotProduct_comm a x, signVal_add]
      ring
    · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ x) h
    · intro k _ hk
      have hne : y ≠ k + a := by
        intro h; apply hk
        have h1 := congrArg (· + a) h
        simpa only [Cslib.BitString.add_cancel_right] using h1.symm
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_sq : hadamardTensorMat n * hadamardTensorMat n = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (hadamardTensorMat_mem_unitaryGroup n)
    rwa [Matrix.star_eq_conjTranspose, (hadamardTensorMat_isHermitian n).eq] at h
  have hH_conj_X (a : BitString n) :
      hadamardTensorMat n * pauliXPow a * hadamardTensorMat n = pauliZPow a := by
    rw [hH_mul_X, Matrix.mul_assoc, hH_sq, Matrix.mul_one]
  have hH_conj_Z (b : BitString n) :
      hadamardTensorMat n * pauliZPow b * hadamardTensorMat n = pauliXPow b := by
    rw [← hH_conj_X b]
    calc hadamardTensorMat n * (hadamardTensorMat n * pauliXPow b * hadamardTensorMat n) *
            hadamardTensorMat n
        = (hadamardTensorMat n * hadamardTensorMat n) * pauliXPow b *
            (hadamardTensorMat n * hadamardTensorMat n) := by simp only [Matrix.mul_assoc]
      _ = pauliXPow b := by rw [hH_sq, Matrix.one_mul, Matrix.mul_one]
  intro a b
  refine ⟨a ⬝ᵥ b, b, a, ?_⟩
  change (hadamardTensorMat n)ᴴ * hermitianPauliString a b * hadamardTensorMat n = _
  rw [(hadamardTensorMat_isHermitian n).eq, hermitianPauliString, hermitianPauliString,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, pauliString, pauliString]
  have hcnt : pauliOverlapCount a b = pauliOverlapCount b a := by
    simp only [pauliOverlapCount]
    congr 1; ext j; simp [Bool.and_comm]
  have hprod : hadamardTensorMat n * (pauliXPow a * pauliZPow b) * hadamardTensorMat n =
      (signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow b * pauliZPow a) := by
    calc hadamardTensorMat n * (pauliXPow a * pauliZPow b) * hadamardTensorMat n
        = (hadamardTensorMat n * pauliXPow a * hadamardTensorMat n) *
            (hadamardTensorMat n * pauliZPow b * hadamardTensorMat n) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (hadamardTensorMat n) (hadamardTensorMat n), hH_sq,
            Matrix.one_mul]
      _ = pauliZPow a * pauliXPow b := by rw [hH_conj_X, hH_conj_Z]
      _ = (signVal (b ⬝ᵥ a) : ℂ) • (pauliXPow b * pauliZPow a) := pauliZPow_mul_pauliXPow b a
      _ = (signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow b * pauliZPow a) := by rw [dotProduct_comm]
  rw [hprod, smul_smul, hcnt, mul_comm]

/-- `H^{⊗ n} |0^n⟩` yields the exact uniform distribution `𝒰` on `{0, 1}^n` (`main.tex` L1110). -/
theorem circuitOutputDist_hadamardTensor (n : ℕ) :
    circuitOutputDist (hadamardTensor n) = uniformBitString n := by
  ext x
  have hre : (circuitOutputDist (hadamardTensor n) x).toReal = (uniformBitString n x).toReal := by
    rw [circuitOutputDist_toReal, uniformBitString_toReal]
    change ‖hadamardTensorMat n x (zeroBitString n)‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹
    simp only [hadamardTensorMat, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_signVal, mul_one, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hre

/-- `H^{⊗ n} |0^n⟩` has zero expectation on every non-identity `Z`-string (`main.tex` L1110). -/
theorem hadamardTensor_no_nonidentity_zString (n : ℕ) {b : BitString n} (hb : b ≠ 0) :
    (pauliZPow b * ((hadamardTensor n : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
      (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace = 0 := by
  have hconj : (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)ᴴ * pauliZPow b *
      (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ) = pauliXPow b := by
    have hH_mul_X : hadamardTensorMat n * pauliXPow b = pauliZPow b * hadamardTensorMat n := by
      ext x y
      simp only [Matrix.mul_apply, pauliXPow_apply, pauliZPow_apply]
      rw [Finset.sum_eq_single (y + b), Finset.sum_eq_single x]
      · simp only [Cslib.BitString.add_cancel_right, ↓reduceIte, mul_one, hadamardTensorMat,
          Matrix.of_apply, ← Complex.ofReal_mul]
        congr 1
        rw [dotProduct_add, dotProduct_comm b x, signVal_add]
        ring
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
      · intro h0; exact absurd (Finset.mem_univ x) h0
      · intro k _ hk
        have hne : y ≠ k + b := by
          intro h0; apply hk
          have h1 := congrArg (· + b) h0
          simpa only [Cslib.BitString.add_cancel_right] using h1.symm
        rw [ite_eq_right hne, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hH_sq : hadamardTensorMat n * hadamardTensorMat n = 1 := by
      have h1 := Matrix.mem_unitaryGroup_iff.mp (hadamardTensorMat_mem_unitaryGroup n)
      rwa [Matrix.star_eq_conjTranspose, (hadamardTensorMat_isHermitian n).eq] at h1
    change (hadamardTensorMat n)ᴴ * pauliZPow b * hadamardTensorMat n = pauliXPow b
    rw [(hadamardTensorMat_isHermitian n).eq, Matrix.mul_assoc, ← hH_mul_X, ← Matrix.mul_assoc,
      hH_sq, Matrix.one_mul]
  calc (pauliZPow b * ((hadamardTensor n : Matrix (BitString n) (BitString n) ℂ) * zeroState n *
          (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)ᴴ)).trace
      = ((pauliZPow b * (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ) * zeroState n) *
          (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)ᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)ᴴ *
          (pauliZPow b * (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ) *
            zeroState n)).trace := Matrix.trace_mul_comm _ _
    _ = (((hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)ᴴ * pauliZPow b *
          (hadamardTensor n : Matrix (BitString n) (BitString n) ℂ)) * zeroState n).trace := by
        simp only [Matrix.mul_assoc]
    _ = (hermitianPauliString b 0 * zeroState n).trace := by
        rw [hconj, hermitianPauliString]
        have hcnt : pauliOverlapCount b (0 : BitString n) = 0 := by
          simp [pauliOverlapCount, show (0 : Bool) = false from rfl]
        simp [hcnt, pauliString, pauliZPow_zero]
    _ = 0 := by rw [trace_hermitianPauliString_mul_zeroState, ite_eq_right hb]

/-! ### Stabilizer group characterization and Proposition C.1 (`equ:intersectionstab`) -/

/-- For a Hermitian involution `P` (`Pᴴ = P`, `P² = I`) and unit vector `ψ`, `tr(P |ψ⟩⟨ψ|) = 1`
if and only if `P |ψ⟩ = |ψ⟩`. -/
theorem trace_mul_pureState_eq_one_iff {n : ℕ} {P : Matrix (BitString n) (BitString n) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) {ψ : EuclideanSpace ℂ (BitString n)} (hψ : ‖ψ‖ = 1) :
    (P * pureState ψ).trace = 1 ↔ P *ᵥ ψ.ofLp = ψ.ofLp := by
  have htr : (P * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (P *ᵥ ψ.ofLp) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnorm_ψ : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    have h1 := trace_pureState ψ
    rw [hψ, one_pow, Complex.ofReal_one] at h1
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag_apply, pureState_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnorm_Pψ : star (P *ᵥ ψ.ofLp) ⬝ᵥ (P *ᵥ ψ.ofLp) = 1 := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hsq,
      Matrix.vecMul_one, hnorm_ψ]
  constructor
  · intro h1
    rw [htr] at h1
    have hdiff_zero : star (P *ᵥ ψ.ofLp - ψ.ofLp) ⬝ᵥ (P *ᵥ ψ.ofLp - ψ.ofLp) = 0 := by
      have hconj : star (P *ᵥ ψ.ofLp) ⬝ᵥ ψ.ofLp = 1 := by
        have h := congrArg star h1
        rw [star_one, star_dotProduct, star_star] at h
        exact h
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hnorm_Pψ, hnorm_ψ, h1, hconj]
      ring
    have hsum0 : ∑ i : BitString n, ‖(P *ᵥ ψ.ofLp - ψ.ofLp) i‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdiff_zero
      rw [Complex.zero_re] at hre
      rw [← hre, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hall : ∀ i : BitString n, ‖(P *ᵥ ψ.ofLp - ψ.ofLp) i‖ ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    ext i
    have hi : (P *ᵥ ψ.ofLp - ψ.ofLp) i = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i))
    exact sub_eq_zero.mp hi
  · intro hfix
    rw [htr, hfix, hnorm_ψ]

/-- **Appendix C (`main.tex` L1115–1117)**: for any Hermitian Pauli string `P` and unit vector `ψ`,
`tr(P |ψ⟩⟨ψ|) ∈ {-1, 1}` if and only if `P |ψ⟩ = |ψ⟩` or `(-P) |ψ⟩ = |ψ⟩`. -/
theorem pauli_expect_pm_one_iff_mem_stabilizer {n : ℕ} (a b : BitString n)
    {ψ : EuclideanSpace ℂ (BitString n)} (hψ : ‖ψ‖ = 1) :
    (hermitianPauliString a b * pureState ψ).trace ∈ ({(-1 : ℂ), 1} : Set ℂ) ↔
      hermitianPauliString a b *ᵥ ψ.ofLp = ψ.ofLp ∨
        (-hermitianPauliString a b) *ᵥ ψ.ofLp = ψ.ofLp := by
  have h1 := trace_mul_pureState_eq_one_iff (hermitianPauliString_isHermitian a b)
    (hermitianPauliString_mul_self a b) hψ
  have hnegH : (-hermitianPauliString a b).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, (hermitianPauliString_isHermitian a b).eq]
  have hnegSq : (-hermitianPauliString a b) * (-hermitianPauliString a b) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hermitianPauliString_mul_self]
  have h2 := trace_mul_pureState_eq_one_iff hnegH hnegSq hψ
  rw [Matrix.neg_mul, Matrix.trace_neg, neg_eq_iff_eq_neg] at h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [h1, h2, or_comm]

/-- Convert a Boolean bit to `ZMod 2`. -/
@[expose] def bitToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert a `BitString n` to a vector in `(Fin n → ZMod 2)`. -/
@[expose] def bitStringToVec {n : ℕ} (x : BitString n) : Fin n → ZMod 2 :=
  fun i ↦ bitToZMod2 (x i)

/-- `bitStringToVec` is additive (`Bool` XOR corresponds to addition in `ZMod 2`). -/
theorem bitStringToVec_add {n : ℕ} (x y : BitString n) :
    bitStringToVec (x + y) = bitStringToVec x + bitStringToVec y := by
  ext i
  simp only [bitStringToVec, Pi.add_apply]
  cases x i <;> cases y i <;> decide

/-- `bitStringToVec x = 0 ↔ x = 0`. -/
theorem bitStringToVec_eq_zero_iff {n : ℕ} (x : BitString n) :
    bitStringToVec x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [bitStringToVec, Pi.zero_apply, bitToZMod2] at hi
    cases hxi : x i
    · rfl
    · rw [hxi] at hi; exact absurd hi (by decide)
  · intro h; subst h; ext i; rfl

/-- Binary symplectic vector `(x, z) ∈ 𝔽_2^n × 𝔽_2^n` representing a Pauli string up to phase
(`main.tex` L1119). -/
@[expose] def pauliVec {n : ℕ} (a b : BitString n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (bitStringToVec a, bitStringToVec b)

/-- `pauliVec` is additive in `(a, b)`. -/
theorem pauliVec_add {n : ℕ} (a₁ b₁ a₂ b₂ : BitString n) :
    pauliVec (a₁ + a₂) (b₁ + b₂) = pauliVec a₁ b₁ + pauliVec a₂ b₂ := by
  simp only [pauliVec, bitStringToVec_add, Prod.mk_add_mk]

/-- `pauliVec 0 0 = 0`. -/
theorem pauliVec_zero (n : ℕ) : pauliVec (0 : BitString n) (0 : BitString n) = 0 := by
  ext i <;> rfl

/-- A generating set of `n` commuting signed Hermitian Pauli operators for an `n`-qubit stabilizer
state `|ψ⟩` (`main.tex` L1113, L1122). -/
structure StabilizerGenerators (n : ℕ) (ψ : EuclideanSpace ℂ (BitString n)) where
  /-- `X`-support vectors `x_i ∈ {0, 1}^n` of the `n` generators. -/
  xGen : Fin n → BitString n
  /-- `Z`-support vectors `z_i ∈ {0, 1}^n` of the `n` generators. -/
  zGen : Fin n → BitString n
  /-- Sign bits `s_i ∈ Bool` (`(-1)^{s_i}`) of the `n` generators. -/
  signGen : Fin n → Bool
  /-- Each generator stabilizes `|ψ⟩`. -/
  stabilizes : ∀ i : Fin n,
    ((signVal (signGen i) : ℂ) • hermitianPauliString (xGen i) (zGen i)) *ᵥ ψ.ofLp = ψ.ofLp
  /-- The generators pairwise commute. -/
  commute : ∀ i j : Fin n,
    hermitianPauliString (xGen i) (zGen i) * hermitianPauliString (xGen j) (zGen j) =
      hermitianPauliString (xGen j) (zGen j) * hermitianPauliString (xGen i) (zGen i)
  /-- Completeness: every signed Hermitian Pauli stabilizing `|ψ⟩` has binary symplectic vector
  in `span_{𝔽_2} { (x_i, z_i) }`. -/
  complete : ∀ (s : Bool) (a b : BitString n),
    ((signVal s : ℂ) • hermitianPauliString a b) *ᵥ ψ.ofLp = ψ.ofLp →
      pauliVec a b ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin n ↦ pauliVec (xGen i) (zGen i))

/-- Every subset product of commuting stabilizer generators stabilizes `|ψ⟩` and has binary label
equal to the `𝔽_2`-sum of the selected generators' labels. -/
private theorem finset_prod_stabilizes {n : ℕ} {ψ : EuclideanSpace ℂ (BitString n)}
    (G : StabilizerGenerators n ψ) (S : Finset (Fin n)) :
    ∃ s : Bool,
      ((signVal s : ℂ) • hermitianPauliString (∑ i ∈ S, G.xGen i) (∑ i ∈ S, G.zGen i)) *ᵥ
        ψ.ofLp = ψ.ofLp ∧
      ∀ j : Fin n,
        hermitianPauliString (∑ i ∈ S, G.xGen i) (∑ i ∈ S, G.zGen i) *
          hermitianPauliString (G.xGen j) (G.zGen j) =
        hermitianPauliString (G.xGen j) (G.zGen j) *
          hermitianPauliString (∑ i ∈ S, G.xGen i) (∑ i ∈ S, G.zGen i) := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨false, ?_, fun j ↦ ?_⟩
    · simp [signVal_false, hermitianPauliString_zero_left, pauliZPow_zero]
    · simp [hermitianPauliString_zero_left, pauliZPow_zero]
  | cons i S hi ih =>
    obtain ⟨sS, hstabS, hcommS⟩ := ih
    obtain ⟨smul, hmul⟩ := hermitianPauliString_mul_of_commute (hcommS i).symm
    let sNew : Bool := G.signGen i + sS + smul
    have hsign : (signVal (G.signGen i) : ℂ) * (signVal sS : ℂ) * (signVal smul : ℂ) =
        (signVal sNew : ℂ) := by
      simp only [sNew, signVal_add, Complex.ofReal_mul]
    have hprod_eq :
        ((signVal (G.signGen i) : ℂ) • hermitianPauliString (G.xGen i) (G.zGen i)) *
          ((signVal sS : ℂ) • hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k)) =
        (signVal sNew : ℂ) •
          hermitianPauliString (G.xGen i + ∑ k ∈ S, G.xGen k) (G.zGen i + ∑ k ∈ S, G.zGen k) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, smul_smul, hsign]
    refine ⟨sNew, ?_, fun j ↦ ?_⟩
    · rw [Finset.sum_cons, Finset.sum_cons, ← hprod_eq, ← Matrix.mulVec_mulVec, hstabS,
        G.stabilizes i]
    · rw [Finset.sum_cons, Finset.sum_cons]
      have hinv : hermitianPauliString (G.xGen i + ∑ k ∈ S, G.xGen k)
            (G.zGen i + ∑ k ∈ S, G.zGen k) =
          (signVal smul : ℂ) • (hermitianPauliString (G.xGen i) (G.zGen i) *
            hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k)) := by
        rw [hmul, smul_smul, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul]
      rw [hinv, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      calc hermitianPauliString (G.xGen i) (G.zGen i) *
              hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k) *
              hermitianPauliString (G.xGen j) (G.zGen j)
          = hermitianPauliString (G.xGen i) (G.zGen i) *
              (hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k) *
                hermitianPauliString (G.xGen j) (G.zGen j)) := by simp only [Matrix.mul_assoc]
        _ = hermitianPauliString (G.xGen i) (G.zGen i) *
              (hermitianPauliString (G.xGen j) (G.zGen j) *
                hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k)) := by rw [hcommS j]
        _ = (hermitianPauliString (G.xGen i) (G.zGen i) *
              hermitianPauliString (G.xGen j) (G.zGen j)) *
              hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k) := by
            simp only [Matrix.mul_assoc]
        _ = (hermitianPauliString (G.xGen j) (G.zGen j) *
              hermitianPauliString (G.xGen i) (G.zGen i)) *
              hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k) := by rw [G.commute i j]
        _ = hermitianPauliString (G.xGen j) (G.zGen j) *
              (hermitianPauliString (G.xGen i) (G.zGen i) *
                hermitianPauliString (∑ k ∈ S, G.xGen k) (∑ k ∈ S, G.zGen k)) := by
            simp only [Matrix.mul_assoc]

/-- **Proposition C.1** (`equ:intersectionstab`, `main.tex` L1122–1135, stated over `𝔽_2^{2n}` =
`ZMod 2`): a stabilizer state `|ψ⟩` with generators `G` admits a non-identity `Z`-string
`± Z^b` (`b ≠ 0`) in its stabilizer group if and only if
`span_{𝔽_2}{(x_1, z_1), …, (x_n, z_n)} ∩ ({0} × 𝔽_2^n) ≠ {0}`. -/
theorem exists_nonidentity_zString_stabilizer_iff {n : ℕ} {ψ : EuclideanSpace ℂ (BitString n)}
    (G : StabilizerGenerators n ψ) :
    (∃ (s : Bool) (b : BitString n), b ≠ 0 ∧ ((signVal s : ℂ) • pauliZPow b) *ᵥ ψ.ofLp = ψ.ofLp) ↔
      ∃ v ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin n ↦ pauliVec (G.xGen i) (G.zGen i)),
        v ≠ 0 ∧ v.1 = 0 := by
  constructor
  · rintro ⟨s, b, hb, hstab⟩
    rw [← hermitianPauliString_zero_left] at hstab
    refine ⟨pauliVec 0 b, G.complete s 0 b hstab, ?_, ?_⟩
    · intro hv0
      have hb0 : bitStringToVec b = 0 := congrArg Prod.snd hv0
      exact hb ((bitStringToVec_eq_zero_iff b).mp hb0)
    · ext i; rfl
  · rintro ⟨v, hv_mem, hv_ne, hv1⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    obtain ⟨c, hc⟩ := hv_mem
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ c i = 1
    have hv_sum : v = pauliVec (∑ i ∈ S, G.xGen i) (∑ i ∈ S, G.zGen i) := by
      have hvec : ∀ T : Finset (Fin n),
          pauliVec (∑ i ∈ T, G.xGen i) (∑ i ∈ T, G.zGen i) =
            ∑ i ∈ T, pauliVec (G.xGen i) (G.zGen i) := fun T ↦ by
        induction T using Finset.cons_induction with
        | empty => simp [pauliVec_zero]
        | cons i T hi ih => rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, pauliVec_add, ih]
      rw [hvec S, ← hc]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ c i = 1)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i = 1),
            c i • pauliVec (G.xGen i) (G.zGen i) =
          ∑ i ∈ S, pauliVec (G.xGen i) (G.zGen i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hci : c i = 1 := (Finset.mem_filter.mp hi).2
        rw [hci, one_smul]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬c i = 1),
            c i • pauliVec (G.xGen i) (G.zGen i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hci : c i = 0 := by
          have hne1 : c i ≠ 1 := (Finset.mem_filter.mp hi).2
          have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
          exact hz (c i) hne1
        rw [hci, zero_smul]
      rw [h1, h0, add_zero]
    have hx0 : ∑ i ∈ S, G.xGen i = 0 := by
      rw [hv_sum] at hv1
      exact (bitStringToVec_eq_zero_iff _).mp hv1
    have hb_ne : ∑ i ∈ S, G.zGen i ≠ 0 := by
      intro hb0
      apply hv_ne
      rw [hv_sum, hx0, hb0, pauliVec_zero]
    obtain ⟨s, hstab, _⟩ := finset_prod_stabilizes G S
    rw [hx0, hermitianPauliString_zero_left] at hstab
    exact ⟨s, ∑ i ∈ S, G.zGen i, hb_ne, hstab⟩

/-- Counterexample to the literal `ℤ^{2n}` / `ℤ^n` span typo in Proposition C.1 (`main.tex`
L1123, L1125): on `n = 3` qubits, the 3 commuting generators
`g_0 = -Y_0 Y_1 Z_2 = X_0 X_1 Z_0 Z_1 Z_2`, `g_1 = X_1 X_2 Z_0 Z_1 Z_2`,
`g_2 = X_0 X_2 Z_0 Z_1 Z_2` stabilize the genuine unit stabilizer state
`|ψ⟩ = (1/2)(|000⟩ + |110⟩ + |011⟩ + |101⟩)` whose stabilizer group contains the non-identity
`Z`-string `Z_0 Z_1 Z_2 = g_0 g_1 g_2`, and whose `𝔽_2`-span meets `{0} × 𝔽_2^3` nontrivially,
yet the `ℤ`-span of the `{0, 1}` integer lifts `(x_i, z_i) ∈ ℤ^3 × ℤ^3` meets `{0} × ℤ^3` only
at `0` (because `det([x_0; x_1; x_2]) = 2 ≠ 0` over `ℤ`). -/
theorem not_prop_stabilizer_literal_int_span :
    ∃ (ψ : EuclideanSpace ℂ (BitString 3)) (xGen zGen : Fin 3 → BitString 3)
      (signGen : Fin 3 → Bool),
      ‖ψ‖ = 1 ∧
      (∀ i : Fin 3,
        ((signVal (signGen i) : ℂ) • hermitianPauliString (xGen i) (zGen i)) *ᵥ ψ.ofLp = ψ.ofLp) ∧
      (∃ b : BitString 3, b ≠ 0 ∧ pauliZPow b *ᵥ ψ.ofLp = ψ.ofLp) ∧
      (∀ c : Fin 3 → ℤ,
        (∑ i : Fin 3, c i • (fun j : Fin 3 ↦ if xGen i j then (1 : ℤ) else 0)) = 0 →
        (∑ i : Fin 3, c i • (fun j : Fin 3 ↦ if zGen i j then (1 : ℤ) else 0)) = 0) := by
  let xGen : Fin 3 → BitString 3
    | 0 => ![true, true, false]
    | 1 => ![false, true, true]
    | 2 => ![true, false, true]
  let zGen : Fin 3 → BitString 3 := fun _ ↦ ![true, true, true]
  let signGen : Fin 3 → Bool := fun _ ↦ true
  -- Unit vector `|ψ⟩ = (1/2) (|000⟩ + |110⟩ + |011⟩ + |101⟩)` (even-parity computational strings)
  let evenParity (x : BitString 3) : Bool := !(x 0 + x 1 + x 2)
  let ψ : EuclideanSpace ℂ (BitString 3) :=
    WithLp.toLp 2 (fun x : BitString 3 ↦ if evenParity x then (1 / 2 : ℂ) else 0)
  have hnorm : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ x : BitString 3, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      have hterm (x : BitString 3) :
          ‖ψ.ofLp x‖ ^ 2 = if evenParity x then (1 / 4 : ℝ) else 0 := by
        simp only [ψ]
        by_cases hx : evenParity x
        · rw [ite_eq_left hx, ite_eq_left hx]; norm_num
        · rw [ite_eq_right hx, ite_eq_right hx]; norm_num
      simp_rw [hterm]
      have hcnt : (Finset.univ.filter fun x : BitString 3 ↦ evenParity x = true).card = 4 := by
        decide
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hZ_stab : pauliZPow ![true, true, true] *ᵥ ψ.ofLp = ψ.ofLp := by
    ext x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · rw [pauliZPow_apply, ite_eq_left rfl]
      by_cases hx : evenParity x
      · have hdot : ![true, true, true] ⬝ᵥ x = false := by
          revert x hx; decide
        rw [hdot, signVal_false, Complex.ofReal_one, one_mul]
      · simp [ψ, hx]
    · intro k _ hk; rw [pauliZPow_apply, ite_eq_right (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hgen_stab (i : Fin 3) :
      ((signVal (signGen i) : ℂ) • hermitianPauliString (xGen i) (zGen i)) *ᵥ ψ.ofLp = ψ.ofLp := by
    have hcnt : pauliOverlapCount (xGen i) (zGen i) = 2 := by
      fin_cases i <;> decide
    have hphase : (signVal (signGen i) : ℂ) * Complex.I ^ pauliOverlapCount (xGen i) (zGen i) =
      1 := by
      rw [hcnt]; simp [signGen, signVal_true]
    have hmat : (signVal (signGen i) : ℂ) • hermitianPauliString (xGen i) (zGen i) =
        pauliXPow (xGen i) * pauliZPow (zGen i) := by
      rw [hermitianPauliString, smul_smul, hphase, one_smul, pauliString]
    rw [hmat, ← Matrix.mulVec_mulVec]
    have hz : pauliZPow (zGen i) *ᵥ ψ.ofLp = ψ.ofLp := hZ_stab
    rw [hz]
    ext x
    simp only [Matrix.mulVec, dotProduct, pauliXPow_apply]
    rw [Finset.sum_eq_single (x + xGen i)]
    · rw [ite_eq_left rfl, one_mul]
      have hpar : evenParity (x + xGen i) = evenParity x := by
        fin_cases i <;> revert x <;> decide
      simp [ψ, hpar]
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨ψ, xGen, zGen, signGen, hnorm, hgen_stab,
    ⟨![true, true, true], by decide, hZ_stab⟩, ?_⟩
  intro c hcx
  have h0 := congrFun hcx 0
  have h1 := congrFun hcx 1
  have h2 := congrFun hcx 2
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    xGen] at h0 h1 h2
  norm_num at h0 h1 h2
  have hc0 : c 0 = 0 := by omega
  have hc1 : c 1 = 0 := by omega
  have hc2 : c 2 = 0 := by omega
  ext j
  simp [Fin.sum_univ_three, hc0, hc1, hc2]

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate joint-hypothesis witness for Theorems 2.1 & 4.1 (`UnitaryDesigns.lean`):
on `n = 2` qubits with the exact Haar measure `unitaryHaarMeasure 2` (`0`-approximate 2-design),
`ε = 1/4`, `δ = 1/4`, the hypotheses of `distinguishing_implies_classical_simulation` are jointly
inhabited and non-vacuous. -/
theorem witness_distinguishing_simulation :
    ∃ (τ : MeasureTheory.Measure (Matrix.unitaryGroup (BitString 2) ℂ)),
      MeasureTheory.IsProbabilityMeasure τ ∧
      IsApproxUnitaryDesign 2 2 0 τ ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (2 : ℤ)) - 1) ∧
      (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 := by
  refine ⟨unitaryHaarMeasure 2, isProbabilityMeasure_unitaryHaarMeasure 2,
    isApproxUnitaryDesign_haar 2 2 le_rfl, le_rfl, ?_, by norm_num, by norm_num, by norm_num⟩
  positivity

/-- Non-degenerate joint-hypothesis witness for Theorems 2.2 & 5.1 (`DistinguishingUniform.lean`):
on `n = 2` qubits with the `C = I` Clifford unitary (output `δ_{00}`), the binary distinguisher
`f(x) = 1_{x = 00}` has exact distinguishing bias `3/4 > 0` from uniform `𝒰`, satisfying all
hypotheses of `from_distinguishing_to_hog`. -/
theorem witness_distinguishing_uniform_xhog :
    ∃ (U : Matrix.unitaryGroup (BitString 2) ℂ) (f : BitString 2 → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ x : BitString 2, f x = 0 ∨ f x = 1) ∧
      expectVal (circuitOutputDist U) f - expectVal (uniformBitString 2) f ≥ ε := by
  let f : BitString 2 → ℝ := fun x ↦ if x = zeroBitString 2 then 1 else 0
  refine ⟨1, f, 3 / 4, by norm_num, fun x ↦ by by_cases hx : x = zeroBitString 2 <;> simp [f, hx],
    ?_⟩
  have h1 : expectVal (circuitOutputDist (1 : Matrix.unitaryGroup (BitString 2) ℂ)) f = 1 := by
    rw [expectVal_eq_sum, Finset.sum_eq_single (zeroBitString 2)]
    · rw [circuitOutputDist_toReal]
      simp [f]
    · intro x _ hx; simp [f, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : expectVal (uniformBitString 2) f = 1 / 4 := by
    rw [expectVal_uniformBitString, Finset.sum_eq_single (zeroBitString 2)]
    · simp [f]; norm_num
    · intro x _ hx; simp [f, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]; norm_num

/-- Non-degenerate joint-hypothesis witness for Theorems 2.3 & 6.1 and Example 2.3
(`NoisyDevices.lean`): on `n = 2` qubits with the complete graph `K_2` (`Δ = 1`), local
depolarizing noise `p = 1/2`, circuit depth `D = 1` with `U_0 = H^{⊗ 2}`, and `ε = 1/4`,
all hypotheses of `noisy_circuit_localDepolarizing_complexity` and
`noisy_maxCut_gibbs_approximation` hold simultaneously. -/
theorem witness_noisy_localDepolarizing_maxCut :
    ∃ (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
      (U : Fin 1 → Matrix.unitaryGroup (BitString 2) ℂ),
      0 < p ∧ p < 1 ∧ 0 < ε ∧
      SatisfiesSDPI (localDepolarizingChannel 2 p hp0 hp1) (2 * p - p ^ 2) ∧
      (∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1) ∧
      0 < 2 * 1 ∧
      IsCliffordUnitary (U 0) := by
  refine ⟨1 / 2, 1 / 4, by norm_num, by norm_num, fun _ ↦ hadamardTensor 2,
    by norm_num, by norm_num, by norm_num,
    localDepolarizingChannel_satisfiesSDPI (by norm_num) (by norm_num),
    fun v ↦ by fin_cases v <;> decide, by norm_num, hadamardTensor_isClifford 2⟩

end Papers.arxiv_2011_12173
