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
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2011_12173.MatrixLogResolvent
public import Papers.arxiv_2011_12173.Preliminaries
import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The n-Qubit Local Depolarizing Channel and Conditional Expectations

This module defines the `n`-qubit maximally mixed state `I / 2^n`, single-qubit conditional
expectations `E_j` (Pauli twirls on qubit `j`), the canonical `n`-qubit local depolarizing
channel `Φ_p^{⊗ n}`, its prefix-composition representation, and the depolarizing Dirichlet form
`ℰ_n(X, Y)` used in `DepolarizingSDPI.lean` and `NoisyDevices.lean`.

## Main definitions

* `Papers.arxiv_2011_12173.maxMixed`: maximally mixed `n`-qubit state `I / 2^n`.
* `Papers.arxiv_2011_12173.basisBit`, `Papers.arxiv_2011_12173.singleQubitPauli`:
  single-qubit Pauli operators on qubit `j`.
* `Papers.arxiv_2011_12173.condExpQubit`, `Papers.arxiv_2011_12173.singleQubitDepol`:
  single-qubit conditional expectation `E_j` and depolarizing channel `Φ_{p, j}`.
* `Papers.arxiv_2011_12173.pauliWeight`, `Papers.arxiv_2011_12173.localDepolarizingWeight`,
  `Papers.arxiv_2011_12173.localDepolarizing`, `Papers.arxiv_2011_12173.depolPrefix`:
  `n`-qubit local depolarizing channel `Φ_p^{⊗ n}` in Pauli-string and prefix-composition forms.
* `Papers.arxiv_2011_12173.dirichletForm`: depolarizing Dirichlet form
  `ℰ_n(X, Y) = ∑_j τ(Xᴴ (Y - E_j Y))`.

## Main results

* `relativeEntropyReal_maxMixed_eq_normTrace`: spectral trace formula connecting
  `Cslib.Quantum.relativeEntropyReal ρ (maxMixed n)` with `normTrace ((2^n • ρ) log (2^n • ρ))`.
* `depolPrefix_eq_localDepolarizing`: equivalence of sequential single-qubit depolarizing
  composition with the `4^n`-term Pauli-string expansion of `Φ_p^{⊗ n}`.
* `isDensityMatrix_localDepolarizing`, `posDef_localDepolarizing`, `localDepolarizing_maxMixed`,
  `localDepolarizing_one_param`, `relativeEntropyReal_localDepolarizing_le`: CPTP, doubly
  stochastic, `PosDef`-preservation, and data processing properties of `Φ_p^{⊗ n}`.
* `dirichletForm_self_eq_sum_l2NormSq`: `ℰ_n(X, X) = ∑_j ‖X - E_j X‖₂²`.
-/

public section

namespace Papers.arxiv_2011_12173

open Matrix Set Cslib.BitString Cslib.Quantum
open scoped BigOperators ComplexOrder

/-! ### Maximally mixed state and relative entropy bridge -/

/-- The `n`-qubit maximally mixed state `I / 2^n`. -/
@[expose] noncomputable def maxMixed (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  ((2 : ℝ) ^ n)⁻¹ • (1 : Matrix (BitString n) (BitString n) ℂ)

/-- Scalar-multiple identity `maxMixed n = (2^n)⁻¹ • 1`. -/
theorem maxMixed_eq_smul_one (n : ℕ) :
    maxMixed n = ((2 : ℝ) ^ n)⁻¹ • (1 : Matrix (BitString n) (BitString n) ℂ) :=
  rfl

/-- Entrywise formula for `maxMixed n`. -/
theorem maxMixed_apply (n : ℕ) (x y : BitString n) :
    maxMixed n x y = if x = y then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0 := by
  simp only [maxMixed, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  split_ifs <;> simp

/-- `maxMixed n` is positive definite. -/
theorem maxMixed_posDef (n : ℕ) : (maxMixed n).PosDef :=
  Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹)

/-- `maxMixed n` is a valid density matrix. -/
theorem isDensityMatrix_maxMixed (n : ℕ) : IsDensityMatrix (maxMixed n) := by
  refine ⟨(maxMixed_posDef n).posSemidef, ?_⟩
  simp only [maxMixed, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Complex.real_smul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), Complex.ofReal_one]

/-- Every matrix has support contained in the full-rank maximally mixed state `maxMixed n`. -/
theorem supportLE_maxMixed {n : ℕ} (ρ : Matrix (BitString n) (BitString n) ℂ) :
    SupportLE ρ (maxMixed n) := by
  intro v hv
  have h1 : (maxMixed n) *ᵥ v = 0 := hv
  have h2 : (((2 : ℝ) ^ n)⁻¹ : ℝ) • v = 0 := by
    simpa only [maxMixed, Matrix.smul_mulVec, Matrix.one_mulVec] using h1
  have hv0 : v = 0 :=
    (smul_eq_zero.mp h2).resolve_left (inv_ne_zero (by positivity : (2 : ℝ) ^ n ≠ 0))
  simp [hv0]

/-- Spectral trace formula relating `Cslib.Quantum.relativeEntropyReal ρ (maxMixed n)` to
`normTrace (Z * cfc Real.log Z)` where `Z = (2^n) • ρ`. -/
theorem relativeEntropyReal_maxMixed_eq_normTrace {n : ℕ}
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyReal ρ (maxMixed n) =
      normTrace (((2 : ℝ) ^ n • ρ) * cfc Real.log ((2 : ℝ) ^ n • ρ)) := by
  have hρH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hMH : (maxMixed n).IsHermitian := (maxMixed_posDef n).isHermitian
  have hM_ev (j : BitString n) : hMH.eigenvalues j = ((2 : ℝ) ^ n)⁻¹ := by
    let U := hMH.eigenvectorUnitary
    have hdiag : Matrix.diagonal (fun k ↦ (hMH.eigenvalues k : ℂ)) =
        (U : Matrix _ _ ℂ)ᴴ * maxMixed n * (U : Matrix _ _ ℂ) := by
      have hs : maxMixed n = (U : Matrix _ _ ℂ) *
          Matrix.diagonal (fun k ↦ (hMH.eigenvalues k : ℂ)) * (U : Matrix _ _ ℂ)ᴴ :=
        hMH.spectral_theorem
      conv_rhs => rw [hs]
      simp only [Matrix.mul_assoc]
      rw [unitary_conjTranspose_mul U, Matrix.mul_one,
        ← Matrix.mul_assoc (U : Matrix (BitString n) (BitString n) ℂ)ᴴ
          (U : Matrix (BitString n) (BitString n) ℂ),
        unitary_conjTranspose_mul U, Matrix.one_mul]
    have hval := congrFun (congrFun hdiag j) j
    have hconj : (U : Matrix _ _ ℂ)ᴴ * maxMixed n * (U : Matrix _ _ ℂ) = maxMixed n := by
      simp only [maxMixed, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        unitary_conjTranspose_mul U]
    rw [hconj, maxMixed_apply, Matrix.diagonal_apply] at hval
    simp only [↓reduceIte] at hval
    exact_mod_cast hval
  have hLHS : relativeEntropyReal ρ (maxMixed n) =
      ∑ i : BitString n, hρH.eigenvalues i * Real.log ((2 : ℝ) ^ n * hρH.eigenvalues i) := by
    rw [relativeEntropyReal_eq_sum_eigenbasis hρH hMH]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hM_ev]
    rw [← Finset.mul_sum, sum_eigenbasis_overlap_row hρH hMH i, mul_one]
    by_cases hi : hρH.eigenvalues i = 0
    · simp [hi]
    · rw [Real.log_inv, Real.log_mul (by positivity : (2 : ℝ) ^ n ≠ 0) hi]; ring
  let U := hρH.eigenvectorUnitary
  let d := hρH.eigenvalues
  have hZ_spec : (2 : ℝ) ^ n • ρ = (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * d k : ℝ) : ℂ)) * (U : Matrix _ _ ℂ)ᴴ := by
    have hs : ρ = (U : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (d k : ℂ)) *
        (U : Matrix _ _ ℂ)ᴴ := hρH.spectral_theorem
    conv_lhs => rw [hs]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
    by_cases hij : i = j <;> simp [hij]
  have hDh : (Matrix.diagonal fun k ↦ (((2 : ℝ) ^ n * d k : ℝ) : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)
  rw [hLHS, normTrace_eq_card_inv_mul_trace_re, hZ_spec, cfc_conj_unitary hDh U Real.log,
    cfc_diagonal_ofReal _ Real.log]
  have hmul : (U : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * d k : ℝ) : ℂ)) *
      (U : Matrix _ _ ℂ)ᴴ *
      ((U : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (Real.log ((2 : ℝ) ^ n * d k) : ℂ)) *
        (U : Matrix _ _ ℂ)ᴴ) =
      (U : Matrix _ _ ℂ) *
        Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * d k : ℝ) : ℂ) *
          (Real.log ((2 : ℝ) ^ n * d k) : ℂ)) *
        (U : Matrix _ _ ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (BitString n) (BitString n) ℂ)ᴴ
        (U : Matrix (BitString n) (BitString n) ℂ),
      unitary_conjTranspose_mul U, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have htr : ((U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun k ↦ (((2 : ℝ) ^ n * d k : ℝ) : ℂ) *
        (Real.log ((2 : ℝ) ^ n * d k) : ℂ)) *
      (U : Matrix _ _ ℂ)ᴴ).trace =
      (Matrix.diagonal fun k ↦ (((2 : ℝ) ^ n * d k : ℝ) : ℂ) *
        (Real.log ((2 : ℝ) ^ n * d k) : ℂ)).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]
  rw [hmul, htr, Matrix.trace_diagonal, Complex.re_sum]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  change d k * Real.log (2 ^ n * d k) = _
  field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]

/-! ### Single-qubit conditional expectations and local depolarizing channel -/

/-- The `j`-th standard basis bitstring (`true` at `j`, `false` elsewhere). -/
def basisBit {n : ℕ} (j : Fin n) : BitString n := fun k ↦ decide (k = j)

/-- Dot product with `basisBit j` extracts the `j`-th bit. -/
theorem basisBit_dotProduct {n : ℕ} (j : Fin n) (x : BitString n) :
    basisBit j ⬝ᵥ x = x j := by
  simp only [dotProduct, basisBit]
  rw [Finset.sum_eq_single j]
  · simp only [decide_true]; cases x j <;> rfl
  · intro k _ hkj
    have hfalse : decide (k = j) = false := decide_eq_false hkj
    rw [hfalse]
    cases x k <;> rfl
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Adding `basisBit j` flips only coordinate `j`. -/
theorem add_basisBit_apply {n : ℕ} (j k : Fin n) (x : BitString n) :
    (x + basisBit j) k = if k = j then !x j else x k := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, Pi.add_apply, basisBit, decide_true]
    cases x k <;> rfl
  · have hfalse : basisBit j k = false := decide_eq_false hkj
    have : (x + basisBit j) k = x k + false := by rw [Pi.add_apply, hfalse]
    rw [this, ite_eq_right hkj]
    cases x k <;> rfl

/-- Single-qubit Pauli operator on qubit `j` indexed by `(a, b) : Bool × Bool`:
`I`, `Z_j`, `X_j`, or `X_j Z_j`. -/
noncomputable def singleQubitPauli {n : ℕ} (j : Fin n) (a b : Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  pauliString (if a then basisBit j else 0) (if b then basisBit j else 0)

/-- Single-qubit Pauli operators are unitary. -/
theorem singleQubitPauli_mem_unitaryGroup {n : ℕ} (j : Fin n) (a b : Bool) :
    singleQubitPauli j a b ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  pauliString_mem_unitaryGroup _ _

/-- Every single-qubit Pauli satisfies `Pᴴ = ±P` (specifically `signVal (a && b) • P`). -/
theorem singleQubitPauli_conjTranspose {n : ℕ} (j : Fin n) (a b : Bool) :
    (singleQubitPauli j a b)ᴴ = (signVal (a && b) : ℂ) • singleQubitPauli j a b := by
  simp only [singleQubitPauli, pauliString, Matrix.conjTranspose_mul,
    (pauliXPow_isHermitian _).eq, (pauliZPow_isHermitian _).eq, pauliZPow_mul_pauliXPow]
  congr 2
  cases a <;> cases b <;>
    simp [basisBit_dotProduct, basisBit, show (0 : Bool) = false from rfl]

/-- Single-qubit conditional expectation (Pauli twirl) on qubit `j`:
`E_j(M) = (1/4) ∑_{a, b ∈ Bool} P_{j, a, b} M P_{j, a, b}ᴴ`. -/
@[expose] noncomputable def condExpQubit {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool,
    singleQubitPauli j a b * M * (singleQubitPauli j a b)ᴴ

/-- Pauli-twirl expansion of `condExpQubit j`. -/
theorem condExpQubit_eq_sum_pauli {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    condExpQubit j M = (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool,
      singleQubitPauli j a b * M * (singleQubitPauli j a b)ᴴ :=
  rfl

/-- `condExpQubit j 0 = 0`. -/
theorem condExpQubit_zero {n : ℕ} (j : Fin n) :
    condExpQubit j (0 : Matrix (BitString n) (BitString n) ℂ) = 0 := by
  simp [condExpQubit]

/-- Explicit entrywise formula for `condExpQubit j M`. -/
theorem condExpQubit_apply {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) (x y : BitString n) :
    condExpQubit j M x y =
      if x j = y j then (M x y + M (x + basisBit j) (y + basisBit j)) / 2 else 0 := by
  simp only [condExpQubit, singleQubitPauli, Matrix.smul_apply,
    Fintype.sum_bool, Matrix.add_apply, pauliString_mul_mul_conjTranspose_apply,
    ↓reduceIte, Bool.false_eq_true, add_zero, zero_dotProduct,
    show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one, one_mul, mul_one,
    basisBit_dotProduct, add_basisBit_apply, Complex.real_smul]
  cases hxj : x j <;> cases hyj : y j <;>
    simp [signVal_false, signVal_true] <;> ring

/-- Additivity of `condExpQubit j`. -/
theorem condExpQubit_add {n : ℕ} (j : Fin n)
    (A B : Matrix (BitString n) (BitString n) ℂ) :
    condExpQubit j (A + B) = condExpQubit j A + condExpQubit j B := by
  ext x y; simp only [condExpQubit_apply, Matrix.add_apply]; split_ifs <;> ring

/-- Subtractivity of `condExpQubit j`. -/
theorem condExpQubit_sub {n : ℕ} (j : Fin n)
    (A B : Matrix (BitString n) (BitString n) ℂ) :
    condExpQubit j (A - B) = condExpQubit j A - condExpQubit j B := by
  ext x y; simp only [condExpQubit_apply, Matrix.sub_apply]; split_ifs <;> ring

/-- Real homogeneity of `condExpQubit j`. -/
theorem condExpQubit_smul {n : ℕ} (j : Fin n) (c : ℝ)
    (A : Matrix (BitString n) (BitString n) ℂ) :
    condExpQubit j (c • A) = c • condExpQubit j A := by
  ext x y
  simp only [condExpQubit_apply, Matrix.smul_apply, Complex.real_smul]
  split_ifs <;> ring

/-- Unitality of `condExpQubit j`. -/
theorem condExpQubit_one {n : ℕ} (j : Fin n) :
    condExpQubit j (1 : Matrix (BitString n) (BitString n) ℂ) = 1 := by
  ext x y
  simp only [condExpQubit_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x + basisBit j ≠ y + basisBit j := by
      intro h; apply hxy
      have h1 := congrArg (· + basisBit j) h
      simpa only [Cslib.BitString.add_cancel_right] using h1
    by_cases hj : x j = y j <;> simp [hxy, hne, hj]

/-- Adjoint preservation of `condExpQubit j`. -/
theorem condExpQubit_conjTranspose {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    (condExpQubit j M)ᴴ = condExpQubit j Mᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, condExpQubit_apply, condExpQubit_apply]
  by_cases hxy : y j = x j
  · have hxy' : x j = y j := hxy.symm
    rw [ite_eq_left hxy, ite_eq_left hxy', star_div₀, star_add, show star (2 : ℂ) = 2 by norm_num]
    rfl
  · have hxy' : ¬x j = y j := fun h ↦ hxy h.symm
    rw [ite_eq_right hxy, ite_eq_right hxy', star_zero]

/-- Idempotence of `condExpQubit j`. -/
theorem condExpQubit_idem {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    condExpQubit j (condExpQubit j M) = condExpQubit j M := by
  ext x y
  simp only [condExpQubit_apply, add_basisBit_apply, ↓reduceIte,
    Cslib.BitString.add_cancel_right]
  by_cases hxy : x j = y j
  · simp [hxy]; ring
  · simp [hxy]

/-- Commutativity of `condExpQubit i` and `condExpQubit j` on distinct or equal qubits. -/
theorem condExpQubit_comm {n : ℕ} (i j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    condExpQubit i (condExpQubit j M) = condExpQubit j (condExpQubit i M) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext x y
    simp only [condExpQubit_apply, add_basisBit_apply, hij, Ne.symm hij, ↓reduceIte]
    have hcomm : ∀ z : BitString n, z + basisBit i + basisBit j = z + basisBit j + basisBit i :=
      fun z ↦ by rw [add_assoc, add_comm (basisBit i), ← add_assoc]
    by_cases hi : x i = y i <;> by_cases hj : x j = y j
    · simp only [hi, hj, ↓reduceIte, hcomm]; ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- Self-adjointness of `condExpQubit j` with respect to the Hilbert–Schmidt trace pairing. -/
theorem trace_mul_condExpQubit {n : ℕ} (j : Fin n)
    (A B : Matrix (BitString n) (BitString n) ℂ) :
    (A * condExpQubit j B).trace = (condExpQubit j A * B).trace := by
  simp only [condExpQubit, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hP := singleQubitPauli_conjTranspose j a b
  calc (A * (singleQubitPauli j a b * B * (singleQubitPauli j a b)ᴴ)).trace
      = ((A * (singleQubitPauli j a b * B)) * (singleQubitPauli j a b)ᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((singleQubitPauli j a b)ᴴ * (A * (singleQubitPauli j a b * B))).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((singleQubitPauli j a b)ᴴ * A * singleQubitPauli j a b * B).trace := by
        simp only [Matrix.mul_assoc]
    _ = (singleQubitPauli j a b * A * (singleQubitPauli j a b)ᴴ * B).trace := by
        have hswap : (singleQubitPauli j a b)ᴴ * A * singleQubitPauli j a b =
            singleQubitPauli j a b * A * (singleQubitPauli j a b)ᴴ := by
          conv_lhs => rw [hP]
          conv_rhs => rw [hP]
          simp only [Matrix.smul_mul, Matrix.mul_smul]
        rw [hswap]

/-- `condExpQubit j` preserves the trace. -/
theorem trace_condExpQubit {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    (condExpQubit j M).trace = M.trace := by
  have h := trace_mul_condExpQubit j 1 M
  simpa only [Matrix.one_mul, condExpQubit_one] using h

/-- Single-qubit depolarizing channel with noise rate `p` on qubit `j`:
`Φ_{p, j}(M) = (1 - p) M + p E_j(M)`. -/
@[expose] noncomputable def singleQubitDepol {n : ℕ} (j : Fin n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  (1 - p) • M + p • condExpQubit j M

/-- Convex-combination formula for `singleQubitDepol j p`. -/
theorem singleQubitDepol_eq_add {n : ℕ} (j : Fin n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    singleQubitDepol j p M = (1 - p) • M + p • condExpQubit j M :=
  rfl

/-- `singleQubitDepol j p 0 = 0`. -/
theorem singleQubitDepol_zero {n : ℕ} (j : Fin n) (p : ℝ) :
    singleQubitDepol j p (0 : Matrix (BitString n) (BitString n) ℂ) = 0 := by
  simp [singleQubitDepol, condExpQubit_zero]

/-- `singleQubitDepol j 0 M = M`. -/
theorem singleQubitDepol_zero_param {n : ℕ} (j : Fin n)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    singleQubitDepol j 0 M = M := by
  simp [singleQubitDepol]

/-- Additivity of `singleQubitDepol j p`. -/
theorem singleQubitDepol_add {n : ℕ} (j : Fin n) (p : ℝ)
    (A B : Matrix (BitString n) (BitString n) ℂ) :
    singleQubitDepol j p (A + B) = singleQubitDepol j p A + singleQubitDepol j p B := by
  simp only [singleQubitDepol, condExpQubit_add, smul_add]; abel

/-- Real homogeneity of `singleQubitDepol j p`. -/
theorem singleQubitDepol_smul {n : ℕ} (j : Fin n) (p c : ℝ)
    (A : Matrix (BitString n) (BitString n) ℂ) :
    singleQubitDepol j p (c • A) = c • singleQubitDepol j p A := by
  simp only [singleQubitDepol, condExpQubit_smul, smul_add, smul_comm p c, smul_comm (1 - p) c]

/-- Unitality of `singleQubitDepol j p`. -/
theorem singleQubitDepol_one {n : ℕ} (j : Fin n) (p : ℝ) :
    singleQubitDepol j p (1 : Matrix (BitString n) (BitString n) ℂ) = 1 := by
  simp only [singleQubitDepol, condExpQubit_one, ← add_smul, sub_add_cancel, one_smul]

/-- Commutativity of `singleQubitDepol i p` with `condExpQubit j`. -/
theorem singleQubitDepol_comp_condExpQubit {n : ℕ} (i j : Fin n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    singleQubitDepol i p (condExpQubit j M) = condExpQubit j (singleQubitDepol i p M) := by
  simp only [singleQubitDepol, condExpQubit_add, condExpQubit_smul, condExpQubit_comm i j]

private theorem singleQubitDepol_pauli_expansion {n : ℕ} (j : Fin n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    singleQubitDepol j p M =
      ∑ a : Bool, ∑ b : Bool,
        ((if a || b then p / 4 else 1 - 3 * p / 4) : ℝ) •
          (singleQubitPauli j a b * M * (singleQubitPauli j a b)ᴴ) := by
  simp only [singleQubitDepol, condExpQubit, Fintype.sum_bool, Bool.true_or, Bool.false_or,
    ↓reduceIte, Bool.false_eq_true, smul_add, smul_smul]
  have hI : singleQubitPauli j false false = 1 := by
    simp [singleQubitPauli, pauliString, pauliXPow_zero, pauliZPow_zero]
  rw [hI, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have h1 : (1 - p) + p * (1 / 4) = 1 - 3 * p / 4 := by ring
  have h2 : p * (1 / 4) = p / 4 := by ring
  rw [← h1, add_smul, h2]
  abel

/-- Hamming weight (number of non-identity tensor factors) of a Pauli string `X^a Z^b`. -/
def pauliWeight {n : ℕ} (a b : BitString n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ a j || b j).card

/-- Pauli probability weight `(1 - 3p/4)^{n - w(a, b)} (p/4)^{w(a, b)}` of `Φ_p^{⊗ n}`. -/
noncomputable def localDepolarizingWeight {n : ℕ} (p : ℝ) (a b : BitString n) : ℝ :=
  (1 - 3 * p / 4) ^ (n - pauliWeight a b) * (p / 4) ^ (pauliWeight a b)

/-- The `n`-qubit local depolarizing channel `Φ_p^{⊗ n}` in canonical Pauli-string Kraus form. -/
@[expose] noncomputable def localDepolarizing (n : ℕ) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ a : BitString n, ∑ b : BitString n,
    localDepolarizingWeight p a b • (pauliString a b * M * (pauliString a b)ᴴ)

/-- Pauli-string Kraus expansion of `localDepolarizing`. -/
theorem localDepolarizing_eq_sum_pauli (n : ℕ) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    localDepolarizing n p M =
      ∑ a : BitString n, ∑ b : BitString n,
        localDepolarizingWeight p a b • (pauliString a b * M * (pauliString a b)ᴴ) := rfl

/-- Additivity of `localDepolarizing`. -/
theorem localDepolarizing_add (n : ℕ) (p : ℝ)
    (A B : Matrix (BitString n) (BitString n) ℂ) :
    localDepolarizing n p (A + B) = localDepolarizing n p A + localDepolarizing n p B := by
  simp only [localDepolarizing, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `localDepolarizing`. -/
theorem localDepolarizing_smul (n : ℕ) (p c : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    localDepolarizing n p (c • M) = c • localDepolarizing n p M := by
  simp only [localDepolarizing, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm _ c]

/-- Prefix composition `Φ_{p, 0} ∘ ⋯ ∘ Φ_{p, k - 1}` of single-qubit depolarizing channels. -/
@[expose] noncomputable def depolPrefix {n : ℕ} : (k : ℕ) → k ≤ n → ℝ →
    Matrix (BitString n) (BitString n) ℂ → Matrix (BitString n) (BitString n) ℂ
  | 0, _, _, M => M
  | k + 1, hk, p, M =>
      singleQubitDepol ⟨k, hk⟩ p (depolPrefix k (Nat.le_of_succ_le hk) p M)

/-- Base case of `depolPrefix`: applying `0` depolarizing channels is the identity. -/
theorem depolPrefix_zero {n : ℕ} (hk : 0 ≤ n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    depolPrefix 0 hk p M = M := rfl

/-- Inductive step of `depolPrefix`: apply `singleQubitDepol` on qubit `k`. -/
theorem depolPrefix_succ {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    depolPrefix (k + 1) hk p M =
      singleQubitDepol ⟨k, hk⟩ p (depolPrefix k (Nat.le_of_succ_le hk) p M) := rfl

/-- Product-of-single-qubit weights formula matching `depolPrefix k` to `localDepolarizing`. -/
private theorem depolPrefix_eq_pauliSum {n : ℕ} (k : ℕ) (hk : k ≤ n) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    depolPrefix k hk p M =
      ∑ a : BitString n, ∑ b : BitString n,
        (if ∀ j : Fin n, k ≤ j.1 → a j = false ∧ b j = false then
          ∏ j : Fin k, (if a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            then p / 4 else 1 - 3 * p / 4)
        else 0) • (pauliString a b * M * (pauliString a b)ᴴ) := by
  induction k with
  | zero =>
    simp only [depolPrefix, Nat.zero_le, forall_const, Finset.univ_eq_empty, Finset.prod_empty]
    rw [Finset.sum_eq_single (0 : BitString n)]
    · rw [Finset.sum_eq_single (0 : BitString n)]
      · simp [pauliString, pauliXPow_zero, pauliZPow_zero]
      · intro b _ hb
        have hnot : ¬∀ j : Fin n, (0 : Bool) = false ∧ b j = false := by
          intro h; apply hb; ext j; exact (h j).2
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬∀ j : Fin n, a j = false ∧ b j = false := by
        intro h; apply ha; ext j; exact (h j).1
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [depolPrefix, ih hk', singleQubitDepol_pauli_expansion]
    let e_k : BitString n := basisBit ⟨k, hk⟩
    have hconj_mul (a0 b0 : Bool) (a b : BitString n) :
        singleQubitPauli ⟨k, hk⟩ a0 b0 * (pauliString a b * M * (pauliString a b)ᴴ) *
          (singleQubitPauli ⟨k, hk⟩ a0 b0)ᴴ =
        pauliString (a + if a0 then e_k else 0) (b + if b0 then e_k else 0) * M *
          (pauliString (a + if a0 then e_k else 0) (b + if b0 then e_k else 0))ᴴ := by
      let a' : BitString n := if a0 then e_k else 0
      let b' : BitString n := if b0 then e_k else 0
      have hmul : singleQubitPauli ⟨k, hk⟩ a0 b0 * pauliString a b =
          (signVal (a ⬝ᵥ b') : ℂ) • pauliString (a + a') (b + b') := by
        change pauliXPow a' * pauliZPow b' * (pauliXPow a * pauliZPow b) =
          (signVal (a ⬝ᵥ b') : ℂ) • (pauliXPow (a + a') * pauliZPow (b + b'))
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow b') (pauliXPow a),
          pauliZPow_mul_pauliXPow, Matrix.smul_mul, Matrix.mul_smul,
          ← Matrix.mul_assoc (pauliXPow a'), ← Matrix.mul_assoc (pauliXPow a') (pauliXPow a),
          pauliXPow_mul, Matrix.mul_assoc, pauliZPow_mul, add_comm a' a, add_comm b' b]
      have hsq : (signVal (a ⬝ᵥ b') : ℂ) * star (signVal (a ⬝ᵥ b') : ℂ) = 1 := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, signVal_mul_self,
          Complex.ofReal_one]
      calc singleQubitPauli ⟨k, hk⟩ a0 b0 * (pauliString a b * M * (pauliString a b)ᴴ) *
              (singleQubitPauli ⟨k, hk⟩ a0 b0)ᴴ
          = (singleQubitPauli ⟨k, hk⟩ a0 b0 * pauliString a b) * M *
              (singleQubitPauli ⟨k, hk⟩ a0 b0 * pauliString a b)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((signVal (a ⬝ᵥ b') : ℂ) * star (signVal (a ⬝ᵥ b') : ℂ)) •
              (pauliString (a + a') (b + b') * M * (pauliString (a + a') (b + b'))ᴴ) := by
            rw [hmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
        _ = pauliString (a + a') (b + b') * M * (pauliString (a + a') (b + b'))ᴴ := by
            rw [hsq, one_smul]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hconj_mul]
    have hshift (a0 b0 : Bool) :
        ∑ a : BitString n, ∑ b : BitString n,
          ((if a0 || b0 then p / 4 else 1 - 3 * p / 4) *
            if ∀ j : Fin n, k ≤ j.1 → a j = false ∧ b j = false then
              ∏ j : Fin k, (if a ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
                then p / 4 else 1 - 3 * p / 4)
            else 0) •
            (pauliString (a + if a0 then e_k else 0) (b + if b0 then e_k else 0) * M *
              (pauliString (a + if a0 then e_k else 0) (b + if b0 then e_k else 0))ᴴ) =
        ∑ a : BitString n, ∑ b : BitString n,
          (if a ⟨k, hk⟩ = a0 ∧ b ⟨k, hk⟩ = b0 ∧
              ∀ j : Fin n, k + 1 ≤ j.1 → a j = false ∧ b j = false then
            ∏ j : Fin (k + 1),
              (if a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                then p / 4 else 1 - 3 * p / 4)
          else 0) • (pauliString a b * M * (pauliString a b)ᴴ) := by
      let da : BitString n := if a0 then e_k else 0
      let db : BitString n := if b0 then e_k else 0
      refine Fintype.sum_equiv (Equiv.addRight da) _ _ fun a ↦ ?_
      refine Fintype.sum_equiv (Equiv.addRight db) _ _ fun b ↦ ?_
      change _ • (pauliString (a + da) (b + db) * M * (pauliString (a + da) (b + db))ᴴ) =
        (if (a + da) ⟨k, hk⟩ = a0 ∧ (b + db) ⟨k, hk⟩ = b0 ∧
            ∀ j : Fin n, k + 1 ≤ j.1 → (a + da) j = false ∧ (b + db) j = false then
          ∏ j : Fin (k + 1),
            (if (a + da) ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || (b + db) ⟨j.1, lt_of_lt_of_le j.2 hk⟩
              then p / 4 else 1 - 3 * p / 4)
        else 0) • (pauliString (a + da) (b + db) * M * (pauliString (a + da) (b + db))ᴴ)
      congr 1
      have hda_k : da ⟨k, hk⟩ = a0 := by
        cases a0 <;> simp [da, e_k, basisBit, show (0 : Bool) = false from rfl]
      have hdb_k : db ⟨k, hk⟩ = b0 := by
        cases b0 <;> simp [db, e_k, basisBit, show (0 : Bool) = false from rfl]
      have hda_ne (j : Fin n) (hj : j.1 ≠ k) : da j = false := by
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj (congrArg Fin.val h)
        cases a0 <;> simp [da, e_k, basisBit, hne, show (0 : Bool) = false from rfl]
      have hdb_ne (j : Fin n) (hj : j.1 ≠ k) : db j = false := by
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj (congrArg Fin.val h)
        cases b0 <;> simp [db, e_k, basisBit, hne, show (0 : Bool) = false from rfl]
      by_cases hcond : ∀ j : Fin n, k ≤ j.1 → a j = false ∧ b j = false
      · have hcond' : (a + da) ⟨k, hk⟩ = a0 ∧ (b + db) ⟨k, hk⟩ = b0 ∧
            ∀ j : Fin n, k + 1 ≤ j.1 → (a + da) j = false ∧ (b + db) j = false := by
          refine ⟨?_, ?_, fun j hj ↦ ?_⟩
          · rw [Pi.add_apply, (hcond ⟨k, hk⟩ le_rfl).1, hda_k]
            cases a0 <;> rfl
          · rw [Pi.add_apply, (hcond ⟨k, hk⟩ le_rfl).2, hdb_k]
            cases b0 <;> rfl
          · have hj1 : k ≤ j.1 := by omega
            have hne : j.1 ≠ k := by omega
            rw [Pi.add_apply, Pi.add_apply, (hcond j hj1).1, (hcond j hj1).2,
              hda_ne j hne, hdb_ne j hne]
            exact ⟨rfl, rfl⟩
        rw [ite_eq_left hcond, ite_eq_left hcond', Fin.prod_univ_castSucc, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hne : j.1 ≠ k := ne_of_lt j.2
          have ha' : (a + da) ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ = a ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ := by
            rw [Pi.add_apply, hda_ne _ hne]; cases a ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ <;> rfl
          have hb' : (b + db) ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ = b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ := by
            rw [Pi.add_apply, hdb_ne _ hne]; cases b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ <;> rfl
          simp [ha', hb']
        · simp [hcond'.1, hcond'.2.1]
      · have hnot' : ¬((a + da) ⟨k, hk⟩ = a0 ∧ (b + db) ⟨k, hk⟩ = b0 ∧
            ∀ j : Fin n, k + 1 ≤ j.1 → (a + da) j = false ∧ (b + db) j = false) := by
          intro ⟨ha_k, hb_k, hrest⟩
          apply hcond
          intro j hj
          rcases eq_or_lt_of_le hj with hjk | hjk
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk.symm
            subst hjeq
            rw [Pi.add_apply, hda_k] at ha_k
            rw [Pi.add_apply, hdb_k] at hb_k
            refine ⟨?_, ?_⟩
            · cases h1 : a ⟨k, hk⟩
              · rfl
              · rw [h1] at ha_k; cases a0 <;> cases ha_k
            · cases h2 : b ⟨k, hk⟩
              · rfl
              · rw [h2] at hb_k; cases b0 <;> cases hb_k
          · have hne : j.1 ≠ k := ne_of_gt hjk
            have ⟨ha1, hb1⟩ := hrest j hjk
            rw [Pi.add_apply, hda_ne j hne] at ha1
            rw [Pi.add_apply, hdb_ne j hne] at hb1
            refine ⟨?_, ?_⟩
            · cases h1 : a j
              · rfl
              · rw [h1] at ha1; cases ha1
            · cases h2 : b j
              · rfl
              · rw [h2] at hb1; cases hb1
        rw [ite_eq_right hcond, ite_eq_right hnot', mul_zero]
    simp_rw [hshift]
    have hswap1 : ∑ a0 : Bool, ∑ b0 : Bool, ∑ a : BitString n, ∑ b : BitString n,
        (if a ⟨k, hk⟩ = a0 ∧ b ⟨k, hk⟩ = b0 ∧
            ∀ j : Fin n, k + 1 ≤ j.1 → a j = false ∧ b j = false then
          ∏ j : Fin (k + 1),
            (if a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
              then p / 4 else 1 - 3 * p / 4)
        else 0) • (pauliString a b * M * (pauliString a b)ᴴ) =
      ∑ a : BitString n, ∑ b : BitString n,
        (∑ a0 : Bool, ∑ b0 : Bool,
          if a ⟨k, hk⟩ = a0 ∧ b ⟨k, hk⟩ = b0 ∧
              ∀ j : Fin n, k + 1 ≤ j.1 → a j = false ∧ b j = false then
            ∏ j : Fin (k + 1),
              (if a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                then p / 4 else 1 - 3 * p / 4)
          else 0) • (pauliString a b * M * (pauliString a b)ᴴ) := by
      simp_rw [Finset.sum_smul]
      trans ∑ a0 : Bool, ∑ a : BitString n, ∑ b0 : Bool, ∑ b : BitString n,
        (if a ⟨k, hk⟩ = a0 ∧ b ⟨k, hk⟩ = b0 ∧
            ∀ j : Fin n, k + 1 ≤ j.1 → a j = false ∧ b j = false then
          ∏ j : Fin (k + 1),
            (if a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
              then p / 4 else 1 - 3 * p / 4)
        else 0) • (pauliString a b * M * (pauliString a b)ᴴ)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        trans ∑ a0 : Bool, ∑ b : BitString n, ∑ b0 : Bool,
          (if a ⟨k, hk⟩ = a0 ∧ b ⟨k, hk⟩ = b0 ∧
              ∀ j : Fin n, k + 1 ≤ j.1 → a j = false ∧ b j = false then
            ∏ j : Fin (k + 1),
              (if a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ || b ⟨j.1, lt_of_lt_of_le j.2 hk⟩
                then p / 4 else 1 - 3 * p / 4)
          else 0) • (pauliString a b * M * (pauliString a b)ᴴ)
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single (a ⟨k, hk⟩)]
    · rw [Finset.sum_eq_single (b ⟨k, hk⟩)]
      · simp
      · intro b0 _ hb0; simp [Ne.symm hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a0 _ ha0
      refine Finset.sum_eq_zero fun b0 _ ↦ by simp [Ne.symm ha0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `depolPrefix n le_rfl p` coincides with `localDepolarizing n p`. -/
theorem depolPrefix_eq_localDepolarizing (n : ℕ) (p : ℝ)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    depolPrefix n le_rfl p M = localDepolarizing n p M := by
  rw [depolPrefix_eq_pauliSum n le_rfl p M, localDepolarizing]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  have hvac : ∀ j : Fin n, n ≤ j.1 → a j = false ∧ b j = false :=
    fun j hj ↦ absurd hj (not_le.mpr j.2)
  rw [ite_eq_left hvac]
  simp only [localDepolarizingWeight, pauliWeight]
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ a j || b j
  have hprod : ∏ j : Fin n, (if a j || b j then p / 4 else 1 - 3 * p / 4) =
      (∏ _j ∈ S, (p / 4)) * (∏ _j ∈ Sᶜ, (1 - 3 * p / 4)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ a j || b j)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
    · refine Finset.prod_congr ?_ fun j hj ↦ ?_
      · ext j; simp [S]
      · have hnot : (a j || b j) = false := by
          have hmem : j ∉ S := Finset.mem_compl.mp hj
          simpa [S] using hmem
        simp [hnot]
  have hSc : Sᶜ.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [hprod, Finset.prod_const, Finset.prod_const, hSc, mul_comm]

/-- Sum of all Pauli weights of `localDepolarizing n p` equals `1`. -/
theorem sum_localDepolarizingWeight (n : ℕ) (p : ℝ) :
    ∑ a : BitString n, ∑ b : BitString n, localDepolarizingWeight p a b = 1 := by
  have h1 : localDepolarizing n p 1 = 1 := by
    rw [← depolPrefix_eq_localDepolarizing]
    suffices ∀ (k : ℕ) (hk : k ≤ n), depolPrefix k hk p 1 = 1 from this n le_rfl
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [depolPrefix, ih (Nat.le_of_succ_le hk), singleQubitDepol_one]
  have h2 : localDepolarizing n p 1 =
      (∑ a : BitString n, ∑ b : BitString n, localDepolarizingWeight p a b) •
        (1 : Matrix (BitString n) (BitString n) ℂ) := by
    simp only [localDepolarizing, Matrix.mul_one, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hU := pauliString_mem_unitaryGroup a b
    have hmul : pauliString a b * (pauliString a b)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    rw [hmul]
  rw [h2] at h1
  have h00 := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one] at h00
  exact_mod_cast h00

/-- Nonnegativity of `localDepolarizingWeight p a b` for `p ∈ [0, 1]`. -/
theorem localDepolarizingWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : BitString n) : 0 ≤ localDepolarizingWeight p a b := by
  unfold localDepolarizingWeight
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

/-- `localDepolarizing n p` is unital (`Φ_p^{⊗ n}(I) = I`). -/
theorem localDepolarizing_one (n : ℕ) (p : ℝ) :
    localDepolarizing n p 1 = 1 := by
  rw [← depolPrefix_eq_localDepolarizing]
  suffices ∀ (k : ℕ) (hk : k ≤ n), depolPrefix k hk p 1 = 1 from this n le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [depolPrefix, ih (Nat.le_of_succ_le hk), singleQubitDepol_one]

/-- `localDepolarizing n p` fixes `maxMixed n`. -/
theorem localDepolarizing_maxMixed (n : ℕ) (p : ℝ) :
    localDepolarizing n p (maxMixed n) = maxMixed n := by
  simp only [maxMixed, localDepolarizing, Matrix.mul_smul, Matrix.smul_mul,
    smul_comm _ (((2 : ℝ) ^ n)⁻¹)]
  simp_rw [← Finset.smul_sum]
  rw [show (∑ a : BitString n, ∑ b : BitString n,
      localDepolarizingWeight p a b • (pauliString a b * 1 * (pauliString a b)ᴴ)) = 1 from
    localDepolarizing_one n p]

/-- `localDepolarizing n p` preserves `IsDensityMatrix` for `p ∈ [0, 1]`. -/
theorem isDensityMatrix_localDepolarizing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (localDepolarizing n p ρ) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.posSemidef_sum _ fun a _ ↦ Matrix.posSemidef_sum _ fun b _ ↦ ?_
    exact (hρ.posSemidef.mul_mul_conjTranspose_same _).smul
      (localDepolarizingWeight_nonneg hp0 hp1 a b)
  · simp only [localDepolarizing, Matrix.trace_sum, Matrix.trace_smul]
    have htr (a b : BitString n) :
        (pauliString a b * ρ * (pauliString a b)ᴴ).trace = 1 := by
      have hU := pauliString_mem_unitaryGroup a b
      have hUU : (pauliString a b)ᴴ * pauliString a b = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hρ.trace_eq_one]
    simp_rw [htr, Complex.real_smul, mul_one, ← Complex.ofReal_sum, sum_localDepolarizingWeight,
      Complex.ofReal_one]

/-- `localDepolarizing n p` preserves `PosDef` for `p ∈ [0, 1]`. -/
theorem posDef_localDepolarizing {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : Matrix (BitString n) (BitString n) ℂ} (hM : M.PosDef) :
    (localDepolarizing n p M).PosDef := by
  have h1 : (localDepolarizingWeight (n := n) p 0 0 • M).PosDef := by
    have hw : 0 < localDepolarizingWeight (n := n) p 0 0 := by
      unfold localDepolarizingWeight pauliWeight
      have h0 : (Finset.univ.filter fun j : Fin n ↦
          (0 : BitString n) j || (0 : BitString n) j).card = 0 := by simp
      rw [h0, Nat.sub_zero, pow_zero, mul_one]
      exact pow_pos (by linarith) n
    exact hM.smul hw
  have hrest :
      (localDepolarizing n p M - localDepolarizingWeight (n := n) p 0 0 • M).PosSemidef := by
    have heq : localDepolarizing n p M - localDepolarizingWeight (n := n) p 0 0 • M =
        ∑ a : BitString n, ∑ b : BitString n,
          (if a = 0 ∧ b = 0 then (0 : ℝ) else localDepolarizingWeight p a b) •
            (pauliString a b * M * (pauliString a b)ᴴ) := by
      have hsplit : localDepolarizingWeight (n := n) p 0 0 • M =
          ∑ a : BitString n, ∑ b : BitString n,
            (if a = 0 ∧ b = 0 then localDepolarizingWeight p a b else 0) •
              (pauliString a b * M * (pauliString a b)ᴴ) := by
        rw [Finset.sum_eq_single (0 : BitString n)]
        · rw [Finset.sum_eq_single (0 : BitString n)]
          · simp [pauliString, pauliXPow_zero, pauliZPow_zero]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [localDepolarizing, hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a = 0 ∧ b = 0 <;> simp [hab]
    rw [heq]
    refine Matrix.posSemidef_sum _ fun a _ ↦ Matrix.posSemidef_sum _ fun b _ ↦ ?_
    by_cases hab : a = 0 ∧ b = 0
    · simp [hab, Matrix.PosSemidef.zero]
    · simp only [hab, ↓reduceIte]
      exact (hM.posSemidef.mul_mul_conjTranspose_same _).smul
        (localDepolarizingWeight_nonneg hp0 hp1 a b)
  have hdecomp : localDepolarizing n p M =
      localDepolarizingWeight (n := n) p 0 0 • M +
        (localDepolarizing n p M - localDepolarizingWeight (n := n) p 0 0 • M) := by abel
  rw [hdecomp]
  exact h1.add_posSemidef hrest

/-- At `p = 1`, `localDepolarizing n 1` maps every density matrix to `maxMixed n`. -/
theorem localDepolarizing_one_param {n : ℕ}
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    localDepolarizing n 1 ρ = maxMixed n := by
  have hw (a b : BitString n) : localDepolarizingWeight 1 a b = ((4 : ℝ) ^ n)⁻¹ := by
    unfold localDepolarizingWeight
    have hle : pauliWeight a b ≤ n := by
      calc pauliWeight a b ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := Fintype.card_fin n
    have h14 : (1 - 3 * (1 : ℝ) / 4) = 1 / 4 := by norm_num
    rw [h14, ← pow_add, Nat.sub_add_cancel hle, one_div, inv_pow]
  simp only [localDepolarizing, hw, ← Finset.smul_sum, sum_pauliTwirl, Fintype.card_fin,
    hρ.trace_eq_one, mul_one, maxMixed]
  ext x y
  simp only [Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
    congr 1
    rw [h4, mul_inv]
    field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
  · simp [hxy]

/-- Data processing inequality for `localDepolarizing n p` against `maxMixed n` (from
`Cslib.Quantum.relativeEntropy_kraus_le`). -/
theorem relativeEntropyReal_localDepolarizing_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyReal (localDepolarizing n p ρ) (maxMixed n) ≤
      relativeEntropyReal ρ (maxMixed n) := by
  let K : BitString n × BitString n → Matrix (BitString n) (BitString n) ℂ :=
    fun ab ↦ (Real.sqrt (localDepolarizingWeight p ab.1 ab.2) : ℂ) • pauliString ab.1 ab.2
  have hK : ∑ ab : BitString n × BitString n, (K ab)ᴴ * K ab = 1 := by
    simp only [K, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (localDepolarizingWeight_nonneg hp0 hp1 _ _)]
    have hUU (ab : BitString n × BitString n) :
        (pauliString ab.1 ab.2)ᴴ * pauliString ab.1 ab.2 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup ab.1 ab.2)
    simp_rw [hUU, ← Finset.sum_smul, Fintype.sum_prod_type, ← Complex.ofReal_sum,
      sum_localDepolarizingWeight, Complex.ofReal_one, one_smul]
  have hchan (M : Matrix (BitString n) (BitString n) ℂ) :
      ∑ ab : BitString n × BitString n, K ab * M * (K ab)ᴴ = localDepolarizing n p M := by
    rw [Fintype.sum_prod_type, localDepolarizing]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [K, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (localDepolarizingWeight_nonneg hp0 hp1 a b)]
    rfl
  have hdpi :=
    relativeEntropy_kraus_le Finset.univ K hK hρ.posSemidef (maxMixed_posDef n).posSemidef
  rw [hchan ρ, hchan (maxMixed n), localDepolarizing_maxMixed,
    relativeEntropy_of_supportLE (supportLE_maxMixed _),
    relativeEntropy_of_supportLE (supportLE_maxMixed _)] at hdpi
  exact_mod_cast hdpi

/-! ### Depolarizing Dirichlet form -/

/-- Depolarizing Dirichlet form `ℰ_n(X, Y) = ∑_{j : Fin n} τ(Xᴴ (Y - E_j Y))`. -/
@[expose] noncomputable def dirichletForm (n : ℕ)
    (X Y : Matrix (BitString n) (BitString n) ℂ) : ℝ :=
  ∑ j : Fin n, normTrace (Xᴴ * (Y - condExpQubit j Y))

/-- Sum expansion of the depolarizing Dirichlet form across qubits. -/
theorem dirichletForm_eq_sum (n : ℕ)
    (X Y : Matrix (BitString n) (BitString n) ℂ) :
    dirichletForm n X Y = ∑ j : Fin n, normTrace (Xᴴ * (Y - condExpQubit j Y)) := rfl

/-- On `0` qubits, the depolarizing Dirichlet form vanishes identically. -/
theorem dirichletForm_zero_qubits
    (X Y : Matrix (BitString 0) (BitString 0) ℂ) :
    dirichletForm 0 X Y = 0 := by
  simp [dirichletForm]

/-- Diagonal Dirichlet form as a sum of `l2NormSq` norms:
`ℰ_n(X, X) = ∑_j ‖X - E_j X‖₂²`. -/
theorem dirichletForm_self_eq_sum_l2NormSq (n : ℕ)
    (X : Matrix (BitString n) (BitString n) ℂ) :
    dirichletForm n X X = ∑ j : Fin n, l2NormSq (X - condExpQubit j X) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [l2NormSq_eq_normTrace, normTrace_eq_card_inv_mul_trace_re]
  congr 2
  have htr : ((X - condExpQubit j X)ᴴ * (X - condExpQubit j X)).trace =
      (Xᴴ * (X - condExpQubit j X)).trace := by
    rw [Matrix.conjTranspose_sub, condExpQubit_conjTranspose, Matrix.sub_mul, Matrix.trace_sub,
      ← trace_mul_condExpQubit j Xᴴ (X - condExpQubit j X), condExpQubit_sub, condExpQubit_idem,
      sub_self, Matrix.mul_zero, Matrix.trace_zero, sub_zero]
  exact htr.symm

end Papers.arxiv_2011_12173
