module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kianna Wan, "Exponentially faster
   implementations of Select(H) for fermionic Hamiltonians", arXiv:2004.04170,
   https://arxiv.org/abs/2004.04170, DOI: https://doi.org/10.22331/q-2021-01-12-380. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04170.Ladder
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Fermionic Operators, CAR, and Pauli String Orthogonality

This module formalizes `n`-qubit Pauli operators, Jordan–Wigner `Z`-strings, creation/annihilation
and number operators, the Canonical Anticommutation Relations (CAR), Eqs. (2), (3), and (14) of
`arXiv:2004.04170`, and general `n`-qubit Pauli strings with trace orthogonality.

## Main definitions

* `Papers.arxiv_2004_04170.pauliXMat`, `pauliYMat`, `pauliZMat`, `zPrefixMat`, `zStringMat`:
  `n`-qubit Pauli matrices and Jordan–Wigner `Z`-strings.
* `Papers.arxiv_2004_04170.jwAnnihilate`, `jwCreate`, `jwNumber`: Jordan–Wigner operators.
* `Papers.arxiv_2004_04170.Pauli1`, `pauliStringMat`: single-qubit Paulis and `n`-qubit strings.

## Main results

* `Papers.arxiv_2004_04170.jw_car_aa`, `jw_car_cc`, `jw_car_ac`: Jordan–Wigner CAR.
* `Papers.arxiv_2004_04170.jwNumber_eq`, `jw_hopping_eq`, `jw_pairing_eq`: Eqs. (14), (2), (3).
* `Papers.arxiv_2004_04170.pauliString_coeff_real_of_hermitian`: Hermitian Pauli expansions have
  real coefficients.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### `n`-qubit Pauli matrices and Jordan–Wigner `Z`-strings -/

/-- Embedding of a single wire `p : Fin n` into `Fin n`. -/
def singleWireEmb {n : ℕ} (p : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ p, fun i j _ ↦ Fin.ext (by omega)⟩

/-- `n`-qubit Pauli-`X` unitary acting on qubit `p`. -/
noncomputable def pauliXGate (n : ℕ) (p : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  place (singleWireEmb p) Gate.not

/-- `n`-qubit Pauli-`Y` unitary acting on qubit `p`. -/
noncomputable def pauliYGate (n : ℕ) (p : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  place (singleWireEmb p) pauliY

/-- `n`-qubit Pauli-`Z` unitary acting on qubit `p`. -/
noncomputable def pauliZGate (n : ℕ) (p : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  place (singleWireEmb p) Gate.pauliZ

/-- `n`-qubit Pauli-`X` matrix acting on qubit `p`. -/
noncomputable def pauliXMat (n : ℕ) (p : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (pauliXGate n p).1

/-- `n`-qubit Pauli-`Y` matrix acting on qubit `p`. -/
noncomputable def pauliYMat (n : ℕ) (p : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (pauliYGate n p).1

/-- `n`-qubit Pauli-`Z` matrix acting on qubit `p`. -/
noncomputable def pauliZMat (n : ℕ) (p : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (pauliZGate n p).1

/-- Underlying matrix of `pauliXGate n p`. -/
@[simp]
theorem pauliXGate_val {n : ℕ} (p : Fin n) : (pauliXGate n p).1 = pauliXMat n p := by rfl

/-- Underlying matrix of `pauliYGate n p`. -/
@[simp]
theorem pauliYGate_val {n : ℕ} (p : Fin n) : (pauliYGate n p).1 = pauliYMat n p := by rfl

/-- Underlying matrix of `pauliZGate n p`. -/
@[simp]
theorem pauliZGate_val {n : ℕ} (p : Fin n) : (pauliZGate n p).1 = pauliZMat n p := by rfl

/-- Entry formula for `pauliXMat n p`. -/
theorem pauliXMat_apply {n : ℕ} (p : Fin n) (y x : Fin n → Bool) :
    pauliXMat n p y x = if y = Function.update x p (!x p) then 1 else 0 := by
  have h := congrArg (fun ψ : Qubits n ↦ ψ.ofLp y) (eval_single1_pauliX p x)
  rw [LayeredCircuit.eval_ket_apply, ket_apply] at h
  have hm : (LayeredCircuit.single1 .gX rfl p).matrix = pauliXGate n p := by
    apply Subtype.ext; ext a b
    rw [matrix_single1 .gX rfl p, pauliXGate, place_apply, ElemGate.toGate_gX]
    have hiff : (∀ j, j ≠ p → a j = b j) ↔ (∀ j, (¬∃ i : Fin 1, singleWireEmb p i = j) → a j = b j)
        := by
      constructor
      · intro h j hj; exact h j fun heq ↦ hj ⟨0, heq.symm⟩
      · intro h j hj; exact h j fun ⟨_, hi⟩ ↦ hj hi.symm
    rw [if_congr hiff rfl rfl]; rfl
  rw [hm] at h; exact h

/-- Entry formula for `pauliYMat n p`. -/
theorem pauliYMat_apply {n : ℕ} (p : Fin n) (y x : Fin n → Bool) :
    pauliYMat n p y x =
      if y = Function.update x p (!x p) then (if x p then -Complex.I else Complex.I) else 0 := by
  have h := congrArg (fun ψ : Qubits n ↦ ψ.ofLp y) (eval_single1_pauliY p x)
  rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply] at h
  have hm : (LayeredCircuit.single1 .gY rfl p).matrix = pauliYGate n p := by
    apply Subtype.ext; ext a b
    rw [matrix_single1 .gY rfl p, pauliYGate, place_apply, ElemGate.toGate_gY]
    have hiff : (∀ j, j ≠ p → a j = b j) ↔ (∀ j, (¬∃ i : Fin 1, singleWireEmb p i = j) → a j = b j)
        := by
      constructor
      · intro h j hj; exact h j fun heq ↦ hj ⟨0, heq.symm⟩
      · intro h j hj; exact h j fun ⟨_, hi⟩ ↦ hj hi.symm
    rw [if_congr hiff rfl rfl]; rfl
  rw [hm] at h
  rw [pauliYMat, h]; split_ifs <;> simp

/-- Entry formula for `pauliZMat n p`. -/
theorem pauliZMat_apply {n : ℕ} (p : Fin n) (y x : Fin n → Bool) :
    pauliZMat n p y x = if y = x then (if x p then -1 else 1) else 0 := by
  have h := congrArg (fun ψ : Qubits n ↦ ψ.ofLp y) (eval_single1_pauliZ p x)
  rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply] at h
  have hm : (LayeredCircuit.single1 .gZ rfl p).matrix = pauliZGate n p := by
    apply Subtype.ext; ext a b
    rw [matrix_single1 .gZ rfl p, pauliZGate, place_apply, ElemGate.toGate_gZ]
    have hiff : (∀ j, j ≠ p → a j = b j) ↔ (∀ j, (¬∃ i : Fin 1, singleWireEmb p i = j) → a j = b j)
        := by
      constructor
      · intro h j hj; exact h j fun heq ↦ hj ⟨0, heq.symm⟩
      · intro h j hj; exact h j fun ⟨_, hi⟩ ↦ hj hi.symm
    rw [if_congr hiff rfl rfl]; rfl
  rw [hm] at h
  rw [pauliZMat, h]; split_ifs <;> simp

/-- `pauliXMat n p` is Hermitian. -/
theorem star_pauliXMat {n : ℕ} (p : Fin n) : star (pauliXMat n p) = pauliXMat n p := by
  ext y x
  rw [Matrix.star_apply, pauliXMat_apply, pauliXMat_apply]
  have hiff : x = Function.update y p (!y p) ↔ y = Function.update x p (!x p) := by
    constructor <;> (intro h; subst h; funext j; by_cases hj : j = p <;> simp [hj])
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- `pauliYMat n p` is Hermitian. -/
theorem star_pauliYMat {n : ℕ} (p : Fin n) : star (pauliYMat n p) = pauliYMat n p := by
  ext y x
  rw [Matrix.star_apply, pauliYMat_apply, pauliYMat_apply]
  have hiff : x = Function.update y p (!y p) ↔ y = Function.update x p (!x p) := by
    constructor <;> (intro h; subst h; funext j; by_cases hj : j = p <;> simp [hj])
  by_cases h : y = Function.update x p (!x p)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    have hyp : y p = !x p := by simp [h]
    rw [hyp]
    cases x p <;> simp
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h, star_zero]

/-- `pauliZMat n p` is Hermitian. -/
theorem star_pauliZMat {n : ℕ} (p : Fin n) : star (pauliZMat n p) = pauliZMat n p := by
  ext y x
  rw [Matrix.star_apply, pauliZMat_apply, pauliZMat_apply]
  by_cases h : y = x
  · subst h; cases y p <;> simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

private lemma mul_pauliX_right {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : Fin n) (y x : Fin n → Bool) :
    (M * pauliXMat n p) y x = M y (Function.update x p (!x p)) := by
  rw [Matrix.mul_apply]
  simp only [pauliXMat_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma mul_pauliY_right {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : Fin n) (y x : Fin n → Bool) :
    (M * pauliYMat n p) y x =
      (if x p then -Complex.I else Complex.I) * M y (Function.update x p (!x p)) := by
  rw [Matrix.mul_apply]
  simp only [pauliYMat_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_comm]
  cases x p <;> simp

private lemma mul_pauliZ_right {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : Fin n) (y x : Fin n → Bool) :
    (M * pauliZMat n p) y x = (if x p then -1 else 1) * M y x := by
  rw [Matrix.mul_apply]
  simp only [pauliZMat_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_comm]

/-- `X_p · X_p = I`. -/
theorem pauliXMat_mul_self {n : ℕ} (p : Fin n) : pauliXMat n p * pauliXMat n p = 1 := by
  ext y x; rw [mul_pauliX_right, pauliXMat_apply, Matrix.one_apply]
  have h : Function.update (Function.update x p (!x p)) p (!(Function.update x p (!x p) p)) =
    x := by
    funext j; by_cases hj : j = p <;> simp [hj]
  rw [h]

/-- `Y_p · Y_p = I`. -/
theorem pauliYMat_mul_self {n : ℕ} (p : Fin n) : pauliYMat n p * pauliYMat n p = 1 := by
  ext y x; rw [mul_pauliY_right, pauliYMat_apply, Matrix.one_apply]
  have h : Function.update (Function.update x p (!x p)) p (!(Function.update x p (!x p) p)) =
    x := by
    funext j; by_cases hj : j = p <;> simp [hj]
  rw [h]; by_cases hyx : y = x
  · subst hyx; cases y p <;> simp
  · simp [hyx]

/-- `Z_p · Z_p = I`. -/
theorem pauliZMat_mul_self {n : ℕ} (p : Fin n) : pauliZMat n p * pauliZMat n p = 1 := by
  ext y x; rw [mul_pauliZ_right, pauliZMat_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; cases y p <;> simp
  · simp [hyx]

/-- `X_p · Y_p = i Z_p`. -/
theorem pauliXMat_mul_pauliYMat {n : ℕ} (p : Fin n) :
    pauliXMat n p * pauliYMat n p = Complex.I • pauliZMat n p := by
  ext y x; rw [mul_pauliY_right, pauliXMat_apply, Matrix.smul_apply, pauliZMat_apply, smul_eq_mul]
  have h : Function.update (Function.update x p (!x p)) p (!(Function.update x p (!x p) p)) =
    x := by
    funext j; by_cases hj : j = p <;> simp [hj]
  rw [h]; by_cases hyx : y = x
  · subst hyx; cases y p <;> simp
  · simp [hyx]

/-- `Y_p · X_p = -i Z_p`. -/
theorem pauliYMat_mul_pauliXMat {n : ℕ} (p : Fin n) :
    pauliYMat n p * pauliXMat n p = (-Complex.I) • pauliZMat n p := by
  ext y x; rw [mul_pauliX_right, pauliYMat_apply, Matrix.smul_apply, pauliZMat_apply, smul_eq_mul]
  have h : Function.update (Function.update x p (!x p)) p (!(Function.update x p (!x p) p)) =
    x := by
    funext j; by_cases hj : j = p <;> simp [hj]
  rw [h]; by_cases hyx : y = x
  · subst hyx; cases y p <;> simp
  · simp [hyx]

/-- `X_p · Z_p = -i Y_p`. -/
theorem pauliXMat_mul_pauliZMat {n : ℕ} (p : Fin n) :
    pauliXMat n p * pauliZMat n p = (-Complex.I) • pauliYMat n p := by
  ext y x; rw [mul_pauliZ_right, pauliXMat_apply, Matrix.smul_apply, pauliYMat_apply, smul_eq_mul]
  by_cases h : y = Function.update x p (!x p)
  · rw [ite_eq_left h, ite_eq_left h]; cases x p <;> simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

/-- `Y_p · Z_p = i X_p`. -/
theorem pauliYMat_mul_pauliZMat {n : ℕ} (p : Fin n) :
    pauliYMat n p * pauliZMat n p = Complex.I • pauliXMat n p := by
  ext y x; rw [mul_pauliZ_right, pauliYMat_apply, Matrix.smul_apply, pauliXMat_apply, smul_eq_mul]
  by_cases h : y = Function.update x p (!x p)
  · rw [ite_eq_left h, ite_eq_left h]; cases x p <;> simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

/-- Prefix `Z`-string `∏_{j < p} Z_j` used in the Jordan–Wigner transformation. -/
def zPrefixMat (n p : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if rangeXor x 0 p then (-1 : ℂ) else 1

/-- Open-interval `Z`-string `Z⃗_{p,q} = ∏_{p < j < q} Z_j` (Section 2.1). -/
def zStringMat (n : ℕ) (p q : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦
    if p < q then (if rangeXor x (p.val + 1) q.val then (-1 : ℂ) else 1) else 1

/-- Entry formula for `zPrefixMat n p`. -/
theorem zPrefixMat_apply (n p : ℕ) (y x : Fin n → Bool) :
    zPrefixMat n p y x = if y = x then (if rangeXor x 0 p then (-1 : ℂ) else 1) else 0 := by
  rw [zPrefixMat, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- Entry formula for `zStringMat n p q`. -/
theorem zStringMat_apply {n : ℕ} (p q : Fin n) (y x : Fin n → Bool) :
    zStringMat n p q y x =
      if y = x then (if p < q then (if rangeXor x (p.val + 1) q.val then (-1 : ℂ) else 1) else 1)
      else 0 := by
  rw [zStringMat, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- `zStringMat n p q` is involutive (`zStringMat n p q * zStringMat n p q = 1`). -/
theorem zStringMat_mul_self {n : ℕ} (p q : Fin n) :
    zStringMat n p q * zStringMat n p q = 1 := by
  ext y x
  rw [zStringMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; split_ifs <;> simp
  · simp [h]

/-- `zPrefixMat n p` is Hermitian. -/
theorem star_zPrefixMat (n p : ℕ) : star (zPrefixMat n p) = zPrefixMat n p := by
  ext y x; rw [Matrix.star_apply, zPrefixMat, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; cases rangeXor y 0 p <;> simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

/-- `zPrefixMat n p` is involutive (`zPrefixMat n p * zPrefixMat n p = 1`). -/
theorem zPrefixMat_mul_self (n p : ℕ) : zPrefixMat n p * zPrefixMat n p = 1 := by
  ext y x; rw [zPrefixMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; cases rangeXor y 0 p <;> simp
  · simp [h]

private lemma rangeXor_update_bit {n : ℕ} (x : Fin n → Bool) {a b : ℕ} (hab : a ≤ b) (q : Fin n) :
    rangeXor (Function.update x q (!x q)) a b =
      if a ≤ q.val ∧ q.val < b then !rangeXor x a b else rangeXor x a b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k with
  | zero =>
    have hnot : ¬(a ≤ q.val ∧ q.val < a + 0) := by omega
    rw [ite_eq_right hnot, Nat.add_zero, rangeXor_self, rangeXor_self]
  | succ k ih =>
    have hsplit1 := rangeXor_split (Function.update x q (!x q))
      (Nat.le_add_right a k) (Nat.le_succ _)
    have hsplit2 := rangeXor_split x (Nat.le_add_right a k) (Nat.le_succ _)
    rw [show a + (k + 1) = (a + k).succ by omega]
    rw [hsplit1, hsplit2, ih, rangeXor_succ, rangeXor_succ]
    by_cases hlt : a + k < n
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hqk : q.val = a + k
      · have hqeq : (⟨a + k, hlt⟩ : Fin n) = q := Fin.ext hqk.symm
        rw [hqeq, Function.update_self,
          ite_eq_left (by omega : a ≤ q.val ∧ q.val < (a + k).succ),
          ite_eq_right (by omega : ¬(a ≤ q.val ∧ q.val < a + k))]
        cases rangeXor x a (a + k) <;> cases x q <;> rfl
      · have hqne : (⟨a + k, hlt⟩ : Fin n) ≠ q := fun h ↦ hqk (congrArg Fin.val h).symm
        rw [Function.update_of_ne hqne]
        have hiff : (a ≤ q.val ∧ q.val < (a + k).succ) ↔ (a ≤ q.val ∧ q.val < a + k) := by omega
        rw [if_congr hiff rfl rfl]
        by_cases h : a ≤ q.val ∧ q.val < a + k
        · rw [ite_eq_left h, ite_eq_left h]
          cases rangeXor x a (a + k) <;> cases x ⟨a + k, hlt⟩ <;> rfl
        · rw [ite_eq_right h, ite_eq_right h]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      have hqlt : q.val < n := q.isLt
      have hiff : (a ≤ q.val ∧ q.val < (a + k).succ) ↔ (a ≤ q.val ∧ q.val < a + k) := by omega
      rw [if_congr hiff rfl rfl]
      simp

/-- Commutation / anticommutation of `zPrefixMat n p` with `pauliXMat n q`. -/
theorem zPrefixMat_mul_pauliXMat {n : ℕ} (p : ℕ) (q : Fin n) :
    zPrefixMat n p * pauliXMat n q =
      (if q.val < p then (-1 : ℂ) else 1) • (pauliXMat n q * zPrefixMat n p) := by
  ext y x
  rw [mul_pauliX_right, Matrix.smul_apply, smul_eq_mul, zPrefixMat, Matrix.mul_diagonal,
    Matrix.diagonal_apply, pauliXMat_apply]
  by_cases hy : y = Function.update x q (!x q)
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl, rangeXor_update_bit _ (Nat.zero_le p)]
    have h0 : 0 ≤ q.val := Nat.zero_le _
    by_cases hqp : q.val < p
    · simp only [h0, hqp, true_and, ↓reduceIte]; cases rangeXor x 0 p <;> simp
    · simp only [hqp, and_false, ↓reduceIte]; simp
  · rw [ite_eq_right hy, ite_eq_right hy]; simp

/-- Commutation / anticommutation of `zPrefixMat n p` with `pauliYMat n q`. -/
theorem zPrefixMat_mul_pauliYMat {n : ℕ} (p : ℕ) (q : Fin n) :
    zPrefixMat n p * pauliYMat n q =
      (if q.val < p then (-1 : ℂ) else 1) • (pauliYMat n q * zPrefixMat n p) := by
  ext y x
  rw [mul_pauliY_right, Matrix.smul_apply, smul_eq_mul, zPrefixMat, Matrix.mul_diagonal,
    Matrix.diagonal_apply, pauliYMat_apply]
  by_cases hy : y = Function.update x q (!x q)
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl, rangeXor_update_bit _ (Nat.zero_le p)]
    have h0 : 0 ≤ q.val := Nat.zero_le _
    by_cases hqp : q.val < p
    · simp only [h0, hqp, true_and, ↓reduceIte]
      cases rangeXor x 0 p <;> cases x q <;> simp
    · simp only [hqp, and_false, ↓reduceIte]
      cases rangeXor x 0 p <;> cases x q <;> simp [mul_comm]
  · rw [ite_eq_right hy, ite_eq_right hy]; simp

/-- Product `zPrefixMat n p * zPrefixMat n q = pauliZMat n p * zStringMat n p q` for `p < q`. -/
theorem zPrefixMat_mul_zPrefixMat_of_lt {n : ℕ} {p q : Fin n} (hpq : p < q) :
    zPrefixMat n p.val * zPrefixMat n q.val = pauliZMat n p * zStringMat n p q := by
  ext y x
  rw [zPrefixMat, zPrefixMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, zStringMat,
    Matrix.mul_diagonal, pauliZMat_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hpq]
    have h1 := rangeXor_split y (Nat.zero_le p.val) (le_of_lt hpq)
    have h2 := rangeXor_split y (Nat.le_succ p.val) (Nat.succ_le_of_lt hpq)
    rw [h1, h2, rangeXor_succ, dite_eq_left p.isLt, Fin.eta]
    cases rangeXor y 0 p.val <;> cases y p <;> cases rangeXor y (p.val + 1) q.val <;> norm_num
  · rw [ite_eq_right hyx, ite_eq_right hyx, zero_mul]

/-- Commutativity of distinct-site Pauli operators. -/
theorem pauliXMat_comm_pauliXMat {n : ℕ} {p q : Fin n} (hne : p ≠ q) :
    pauliXMat n p * pauliXMat n q = pauliXMat n q * pauliXMat n p := by
  ext y x; rw [mul_pauliX_right, mul_pauliX_right, pauliXMat_apply, pauliXMat_apply]
  have h : Function.update (Function.update x q (!x q)) p (!(Function.update x q (!x q) p)) =
      Function.update (Function.update x p (!x p)) q (!(Function.update x p (!x p) q)) := by
    funext j; by_cases hjp : j = p
    · subst hjp; simp [hne]
    · by_cases hjq : j = q
      · subst hjq; simp [hne.symm]
      · simp [hjp, hjq]
  rw [h]

/-- Commutativity of `X_p` and `Y_q` for `p ≠ q`. -/
theorem pauliXMat_comm_pauliYMat {n : ℕ} {p q : Fin n} (hne : p ≠ q) :
    pauliXMat n p * pauliYMat n q = pauliYMat n q * pauliXMat n p := by
  ext y x; rw [mul_pauliY_right, mul_pauliX_right, pauliXMat_apply, pauliYMat_apply]
  have h : Function.update (Function.update x q (!x q)) p (!(Function.update x q (!x q) p)) =
      Function.update (Function.update x p (!x p)) q (!(Function.update x p (!x p) q)) := by
    funext j; by_cases hjp : j = p
    · subst hjp; simp [hne]
    · by_cases hjq : j = q
      · subst hjq; simp [hne.symm]
      · simp [hjp, hjq]
  rw [h, Function.update_of_ne hne.symm]
  split_ifs <;> simp

/-- Commutativity of `Y_p` and `Y_q` for `p ≠ q`. -/
theorem pauliYMat_comm_pauliYMat {n : ℕ} {p q : Fin n} (hne : p ≠ q) :
    pauliYMat n p * pauliYMat n q = pauliYMat n q * pauliYMat n p := by
  ext y x; rw [mul_pauliY_right, mul_pauliY_right, pauliYMat_apply, pauliYMat_apply]
  have h : Function.update (Function.update x q (!x q)) p (!(Function.update x q (!x q) p)) =
      Function.update (Function.update x p (!x p)) q (!(Function.update x p (!x p) q)) := by
    funext j; by_cases hjp : j = p
    · subst hjp; simp [hne]
    · by_cases hjq : j = q
      · subst hjq; simp [hne.symm]
      · simp [hjp, hjq]
  rw [h, Function.update_of_ne hne, Function.update_of_ne hne.symm]
  by_cases hy : y = Function.update (Function.update x p (!x p)) q (!x q)
  · rw [ite_eq_left hy, ite_eq_left hy]; ring
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero]

/-- `zStringMat n p q` commutes with `pauliXMat n p` and `pauliYMat n p`. -/
theorem zStringMat_comm_pauliXMat_left {n : ℕ} (p q : Fin n) :
    zStringMat n p q * pauliXMat n p = pauliXMat n p * zStringMat n p q := by
  ext y x
  rw [mul_pauliX_right, zStringMat, Matrix.mul_diagonal, Matrix.diagonal_apply, pauliXMat_apply]
  by_cases hy : y = Function.update x p (!x p)
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hpq : p < q
    · rw [ite_eq_left hpq, ite_eq_left hpq, rangeXor_update_bit _ (Nat.succ_le_of_lt hpq)]
      have hnot : ¬(p.val + 1 ≤ p.val ∧ p.val < q.val) := by omega
      rw [ite_eq_right hnot, one_mul]
    · rw [ite_eq_right hpq, ite_eq_right hpq, one_mul]
  · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]

/-- `zStringMat n p q` commutes with `pauliYMat n p`. -/
theorem zStringMat_comm_pauliYMat_left {n : ℕ} (p q : Fin n) :
    zStringMat n p q * pauliYMat n p = pauliYMat n p * zStringMat n p q := by
  ext y x
  rw [mul_pauliY_right, zStringMat, Matrix.mul_diagonal, Matrix.diagonal_apply, pauliYMat_apply]
  by_cases hy : y = Function.update x p (!x p)
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hpq : p < q
    · rw [ite_eq_left hpq, ite_eq_left hpq, rangeXor_update_bit _ (Nat.succ_le_of_lt hpq)]
      have hnot : ¬(p.val + 1 ≤ p.val ∧ p.val < q.val) := by omega
      rw [ite_eq_right hnot, mul_comm]
    · rw [ite_eq_right hpq, ite_eq_right hpq, mul_comm]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, zero_mul]

/-! ### Jordan–Wigner creation, annihilation, and number operators (Eqs. (2), (3), (14)) -/

/-- Jordan–Wigner annihilation operator `a_p = (∏_{j<p} Z_j)(X_p + i Y_p) / 2` (Section 2.1). -/
noncomputable def jwAnnihilate (n : ℕ) (p : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p + Complex.I • pauliYMat n p))

/-- Jordan–Wigner creation operator `a_p† = (∏_{j<p} Z_j)(X_p - i Y_p) / 2` (Section 2.1). -/
noncomputable def jwCreate (n : ℕ) (p : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p - Complex.I • pauliYMat n p))

/-- Expansion of `jwAnnihilate n p` in terms of `zPrefixMat`, `pauliXMat`, and `pauliYMat`. -/
theorem jwAnnihilate_eq_pauli (n : ℕ) (p : Fin n) :
    jwAnnihilate n p =
      zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p + Complex.I • pauliYMat n p)) := by rfl

/-- Expansion of `jwCreate n p` in terms of `zPrefixMat`, `pauliXMat`, and `pauliYMat`. -/
theorem jwCreate_eq_pauli (n : ℕ) (p : Fin n) :
    jwCreate n p =
      zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p - Complex.I • pauliYMat n p)) := by rfl

/-- Jordan–Wigner number operator `n_p = a_p† a_p` (Section 2.3). -/
noncomputable def jwNumber (n : ℕ) (p : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  jwCreate n p * jwAnnihilate n p

/-- `a_p†` is the Hermitian adjoint of `a_p`. -/
theorem star_jwAnnihilate (n : ℕ) (p : Fin n) : star (jwAnnihilate n p) = jwCreate n p := by
  have hcX : zPrefixMat n p.val * pauliXMat n p = pauliXMat n p * zPrefixMat n p.val := by
    rw [zPrefixMat_mul_pauliXMat]; simp
  have hcY : zPrefixMat n p.val * pauliYMat n p = pauliYMat n p * zPrefixMat n p.val := by
    rw [zPrefixMat_mul_pauliYMat]; simp
  rw [jwAnnihilate, jwCreate, star_mul, star_smul, star_add, star_smul, star_zPrefixMat,
    star_pauliXMat, star_pauliYMat]
  simp only [Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I, neg_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, hcX, hcY, sub_eq_add_neg]

/-- `(a_p†)† = a_p`. -/
theorem star_jwCreate (n : ℕ) (p : Fin n) : star (jwCreate n p) = jwAnnihilate n p := by
  rw [← star_jwAnnihilate, star_star]

/-- Eq. (14): Under Jordan–Wigner, `n_p = a_p† a_p = (I - Z_p) / 2`. -/
theorem jwNumber_eq (n : ℕ) (p : Fin n) :
    jwNumber n p = (1 / 2 : ℂ) • (1 - pauliZMat n p) := by
  have hcX : zPrefixMat n p.val * pauliXMat n p = pauliXMat n p * zPrefixMat n p.val := by
    rw [zPrefixMat_mul_pauliXMat]; simp
  have hcY : zPrefixMat n p.val * pauliYMat n p = pauliYMat n p * zPrefixMat n p.val := by
    rw [zPrefixMat_mul_pauliYMat]; simp
  have hcomm :
      (pauliXMat n p - Complex.I • pauliYMat n p) * zPrefixMat n p.val =
      zPrefixMat n p.val * (pauliXMat n p - Complex.I • pauliYMat n p) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hcX, hcY]
  rw [jwNumber, jwCreate, jwAnnihilate]
  calc
    zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p - Complex.I • pauliYMat n p)) *
        (zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p + Complex.I • pauliYMat n p)))
      = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          ((zPrefixMat n p.val * zPrefixMat n p.val) *
            ((pauliXMat n p - Complex.I • pauliYMat n p) *
             (pauliXMat n p + Complex.I • pauliYMat n p))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          congr 1
          calc
            zPrefixMat n p.val * (pauliXMat n p - Complex.I • pauliYMat n p) *
                (zPrefixMat n p.val * (pauliXMat n p + Complex.I • pauliYMat n p))
              = zPrefixMat n p.val *
                  ((pauliXMat n p - Complex.I • pauliYMat n p) * zPrefixMat n p.val) *
                  (pauliXMat n p + Complex.I • pauliYMat n p) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
          (pauliXMat n p * pauliXMat n p + Complex.I • (pauliXMat n p * pauliYMat n p) -
            Complex.I • (pauliYMat n p * pauliXMat n p) -
            (Complex.I * Complex.I) • (pauliYMat n p * pauliYMat n p)) := by
          rw [zPrefixMat_mul_self, Matrix.one_mul]
          congr 1
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
            smul_sub, smul_smul]
          abel
    _ = (1 / 2 : ℂ) • (1 - pauliZMat n p) := by
          rw [pauliXMat_mul_self, pauliYMat_mul_self, pauliXMat_mul_pauliYMat,
            pauliYMat_mul_pauliXMat, smul_smul, smul_smul]
          ext y x
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring

/-- Jordan–Wigner CAR: `{a_p, a_q} = 0`. -/
theorem jw_car_aa (n : ℕ) (p q : Fin n) :
    jwAnnihilate n p * jwAnnihilate n q + jwAnnihilate n q * jwAnnihilate n p = 0 := by
  wlog hpq : p ≤ q generalizing p q
  · rw [add_comm]; exact this q p (le_of_not_ge hpq)
  by_cases heq : p = q
  · subst heq
    have hcX : zPrefixMat n p.val * pauliXMat n p = pauliXMat n p * zPrefixMat n p.val := by
      rw [zPrefixMat_mul_pauliXMat]; simp
    have hcY : zPrefixMat n p.val * pauliYMat n p = pauliYMat n p * zPrefixMat n p.val := by
      rw [zPrefixMat_mul_pauliYMat]; simp
    have hsq : jwAnnihilate n p * jwAnnihilate n p = 0 := by
      rw [jwAnnihilate]
      have hcomm :
          (pauliXMat n p + Complex.I • pauliYMat n p) * zPrefixMat n p.val =
          zPrefixMat n p.val * (pauliXMat n p + Complex.I • pauliYMat n p) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hcX, hcY]
      calc
        zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p + Complex.I • pauliYMat n p)) *
            (zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p + Complex.I • pauliYMat n p)))
          = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              ((zPrefixMat n p.val * zPrefixMat n p.val) *
                ((pauliXMat n p + Complex.I • pauliYMat n p) *
                 (pauliXMat n p + Complex.I • pauliYMat n p))) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              congr 1
              calc
                zPrefixMat n p.val * (pauliXMat n p + Complex.I • pauliYMat n p) *
                    (zPrefixMat n p.val * (pauliXMat n p + Complex.I • pauliYMat n p))
                  = zPrefixMat n p.val *
                      ((pauliXMat n p + Complex.I • pauliYMat n p) * zPrefixMat n p.val) *
                      (pauliXMat n p + Complex.I • pauliYMat n p) := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = 0 := by
              rw [zPrefixMat_mul_self, Matrix.one_mul]
              simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
                smul_smul, pauliXMat_mul_self, pauliYMat_mul_self, pauliXMat_mul_pauliYMat,
                pauliYMat_mul_pauliXMat]
              ext y x
              simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
              ring_nf; rw [Complex.I_sq]; ring
    rw [hsq, add_zero]
  · have hlt : p < q := lt_of_le_of_ne hpq heq
    let A_p := pauliXMat n p + Complex.I • pauliYMat n p
    let A_q := pauliXMat n q + Complex.I • pauliYMat n q
    have h1 : zPrefixMat n q.val * A_p = (-1 : ℂ) • (A_p * zPrefixMat n q.val) := by
      simp only [A_p, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
        ite_eq_left (show p.val < q.val from hlt), smul_add]
      rw [smul_comm (-1 : ℂ) Complex.I]
    have h2 : zPrefixMat n p.val * A_q = A_q * zPrefixMat n p.val := by
      simp only [A_q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
        ite_eq_right (show ¬q.val < p.val by omega), one_smul]
    have h3 : A_p * A_q = A_q * A_p := by
      simp only [A_p, A_q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_smul, pauliXMat_comm_pauliXMat heq, pauliXMat_comm_pauliYMat heq,
        pauliXMat_comm_pauliYMat (Ne.symm heq), pauliYMat_comm_pauliYMat heq]
      abel
    have hzz : zPrefixMat n p.val * zPrefixMat n q.val =
        zPrefixMat n q.val * zPrefixMat n p.val := by
      rw [zPrefixMat, zPrefixMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; exact mul_comm _ _
    have hterm : jwAnnihilate n p * jwAnnihilate n q = -(jwAnnihilate n q * jwAnnihilate n p) := by
      rw [jwAnnihilate, jwAnnihilate]
      change zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p) *
          (zPrefixMat n q.val * ((1 / 2 : ℂ) • A_q)) =
        -(zPrefixMat n q.val * ((1 / 2 : ℂ) • A_q) *
          (zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p)))
      have hL : A_p * zPrefixMat n q.val = -(zPrefixMat n q.val * A_p) := by
        rw [h1]; simp
      calc
        zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p) * (zPrefixMat n q.val * ((1 / 2 : ℂ) • A_q))
          = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              (zPrefixMat n p.val * (A_p * zPrefixMat n q.val) * A_q) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        _ = -(((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              ((zPrefixMat n p.val * zPrefixMat n q.val) * (A_p * A_q))) := by
              rw [hL]; simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
        _ = -(((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              (zPrefixMat n q.val * (zPrefixMat n p.val * A_q) * A_p)) := by
              rw [hzz, h3]; simp only [Matrix.mul_assoc]
        _ = -(zPrefixMat n q.val * ((1 / 2 : ℂ) • A_q) *
              (zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p))) := by
              rw [h2]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [hterm, neg_add_cancel]

/-- Jordan–Wigner CAR: `{a_p†, a_q†} = 0`. -/
theorem jw_car_cc (n : ℕ) (p q : Fin n) :
    jwCreate n p * jwCreate n q + jwCreate n q * jwCreate n p = 0 := by
  have h := congrArg star (jw_car_aa n q p)
  simp only [star_add, star_mul, star_jwAnnihilate, star_zero] at h
  exact h

/-- Jordan–Wigner CAR: `{a_p, a_q†} = δ_{p,q} I`. -/
theorem jw_car_ac (n : ℕ) (p q : Fin n) :
    jwAnnihilate n p * jwCreate n q + jwCreate n q * jwAnnihilate n p =
      if p = q then 1 else 0 := by
  by_cases heq : p = q
  · subst heq
    rw [ite_eq_left rfl]
    have hnum := jwNumber_eq n p
    rw [jwNumber] at hnum
    have hhc : jwAnnihilate n p * jwCreate n p = (1 / 2 : ℂ) • (1 + pauliZMat n p) := by
      have hcX : zPrefixMat n p.val * pauliXMat n p = pauliXMat n p * zPrefixMat n p.val := by
        rw [zPrefixMat_mul_pauliXMat]; simp
      have hcY : zPrefixMat n p.val * pauliYMat n p = pauliYMat n p * zPrefixMat n p.val := by
        rw [zPrefixMat_mul_pauliYMat]; simp
      rw [jwAnnihilate, jwCreate]
      have hcomm :
          (pauliXMat n p + Complex.I • pauliYMat n p) * zPrefixMat n p.val =
          zPrefixMat n p.val * (pauliXMat n p + Complex.I • pauliYMat n p) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hcX, hcY]
      calc
        zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p + Complex.I • pauliYMat n p)) *
            (zPrefixMat n p.val * ((1 / 2 : ℂ) • (pauliXMat n p - Complex.I • pauliYMat n p)))
          = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              ((zPrefixMat n p.val * zPrefixMat n p.val) *
                ((pauliXMat n p + Complex.I • pauliYMat n p) *
                 (pauliXMat n p - Complex.I • pauliYMat n p))) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              congr 1
              calc
                zPrefixMat n p.val * (pauliXMat n p + Complex.I • pauliYMat n p) *
                    (zPrefixMat n p.val * (pauliXMat n p - Complex.I • pauliYMat n p))
                  = zPrefixMat n p.val *
                      ((pauliXMat n p + Complex.I • pauliYMat n p) * zPrefixMat n p.val) *
                      (pauliXMat n p - Complex.I • pauliYMat n p) := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = (1 / 2 : ℂ) • (1 + pauliZMat n p) := by
              rw [zPrefixMat_mul_self, Matrix.one_mul]
              simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
                smul_smul, pauliXMat_mul_self, pauliYMat_mul_self, pauliXMat_mul_pauliYMat,
                pauliYMat_mul_pauliXMat]
              ext y x
              simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
              ring_nf; rw [Complex.I_sq]; ring
    rw [hnum, hhc]
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · rw [ite_eq_right heq]
    let A_p := pauliXMat n p + Complex.I • pauliYMat n p
    let C_q := pauliXMat n q - Complex.I • pauliYMat n q
    have hcommAC : A_p * C_q = C_q * A_p := by
      simp only [A_p, C_q, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul,
        pauliXMat_comm_pauliXMat heq, pauliXMat_comm_pauliYMat heq,
        pauliXMat_comm_pauliYMat (Ne.symm heq), pauliYMat_comm_pauliYMat heq]
      abel
    have hzz : zPrefixMat n p.val * zPrefixMat n q.val =
        zPrefixMat n q.val * zPrefixMat n p.val := by
      rw [zPrefixMat, zPrefixMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; exact mul_comm _ _
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have h1 : zPrefixMat n q.val * A_p = -(A_p * zPrefixMat n q.val) := by
        simp only [A_p, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
          ite_eq_left (show p.val < q.val from hlt), neg_one_smul, smul_neg]
        abel
      have h2 : zPrefixMat n p.val * C_q = C_q * zPrefixMat n p.val := by
        simp only [C_q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
          ite_eq_right (show ¬q.val < p.val by omega), one_smul]
      have hterm : jwAnnihilate n p * jwCreate n q = -(jwCreate n q * jwAnnihilate n p) := by
        rw [jwAnnihilate, jwCreate]
        change zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p) *
            (zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q)) =
          -(zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q) *
            (zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p)))
        have hL : A_p * zPrefixMat n q.val = -(zPrefixMat n q.val * A_p) := by rw [h1, neg_neg]
        calc
          zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p) * (zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q))
            = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
                (zPrefixMat n p.val * (A_p * zPrefixMat n q.val) * C_q) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = -(((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
                ((zPrefixMat n p.val * zPrefixMat n q.val) * (A_p * C_q))) := by
                rw [hL]; simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
          _ = -(((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
                (zPrefixMat n q.val * (zPrefixMat n p.val * C_q) * A_p)) := by
                rw [hzz, hcommAC]; simp only [Matrix.mul_assoc]
          _ = -(zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q) *
                (zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p))) := by
                rw [h2]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [hterm, neg_add_cancel]
    · have h1 : zPrefixMat n p.val * C_q = -(C_q * zPrefixMat n p.val) := by
        simp only [C_q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
          ite_eq_left (show q.val < p.val from hgt), neg_one_smul, smul_neg]
        abel
      have h2 : zPrefixMat n q.val * A_p = A_p * zPrefixMat n q.val := by
        simp only [A_p, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
          ite_eq_right (show ¬p.val < q.val by omega), one_smul]
      have hterm : jwCreate n q * jwAnnihilate n p = -(jwAnnihilate n p * jwCreate n q) := by
        rw [jwAnnihilate, jwCreate]
        change zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q) *
            (zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p)) =
          -(zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p) *
            (zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q)))
        have hL : C_q * zPrefixMat n p.val = -(zPrefixMat n p.val * C_q) := by rw [h1, neg_neg]
        calc
          zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q) * (zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p))
            = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
                (zPrefixMat n q.val * (C_q * zPrefixMat n p.val) * A_p) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = -(((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
                ((zPrefixMat n q.val * zPrefixMat n p.val) * (C_q * A_p))) := by
                rw [hL]; simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
          _ = -(((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
                (zPrefixMat n p.val * (zPrefixMat n q.val * A_p) * C_q)) := by
                rw [← hzz, ← hcommAC]; simp only [Matrix.mul_assoc]
          _ = -(zPrefixMat n p.val * ((1 / 2 : ℂ) • A_p) *
                (zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q))) := by
                rw [h2]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [hterm, add_neg_cancel]

private lemma jw_create_mul_annihilate_of_lt {n : ℕ} {p q : Fin n} (hpq : p < q) :
    jwCreate n p * jwAnnihilate n q =
      (1 / 4 : ℂ) • (zStringMat n p q *
        ((pauliXMat n p * pauliXMat n q + pauliYMat n p * pauliYMat n q) +
         Complex.I • (pauliXMat n p * pauliYMat n q - pauliYMat n p * pauliXMat n q))) := by
  let C_p := pauliXMat n p - Complex.I • pauliYMat n p
  let A_q := pauliXMat n q + Complex.I • pauliYMat n q
  have hCZ : C_p * pauliZMat n p = C_p := by
    simp only [C_p, Matrix.sub_mul, Matrix.smul_mul, pauliXMat_mul_pauliZMat,
      pauliYMat_mul_pauliZMat, smul_smul]
    ext y x; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hZpC : zPrefixMat n p.val * C_p = C_p * zPrefixMat n p.val := by
    simp only [C_p, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
      ite_eq_right (show ¬p.val < p.val by omega), one_smul]
  have hZsC : zStringMat n p q * C_p = C_p * zStringMat n p q := by
    simp only [C_p, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      zStringMat_comm_pauliXMat_left, zStringMat_comm_pauliYMat_left]
  rw [jwCreate, jwAnnihilate]
  change zPrefixMat n p.val * ((1 / 2 : ℂ) • C_p) *
      (zPrefixMat n q.val * ((1 / 2 : ℂ) • A_q)) = _
  calc
    zPrefixMat n p.val * ((1 / 2 : ℂ) • C_p) * (zPrefixMat n q.val * ((1 / 2 : ℂ) • A_q))
      = (1 / 4 : ℂ) • (C_p * (zPrefixMat n p.val * zPrefixMat n q.val) * A_q) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          rw [show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num, hZpC]
          simp only [Matrix.mul_assoc]
    _ = (1 / 4 : ℂ) • (zStringMat n p q * (C_p * A_q)) := by
          rw [zPrefixMat_mul_zPrefixMat_of_lt hpq]
          congr 1
          calc
            C_p * (pauliZMat n p * zStringMat n p q) * A_q
              = (C_p * pauliZMat n p) * zStringMat n p q * A_q := by simp only [Matrix.mul_assoc]
            _ = (C_p * zStringMat n p q) * A_q := by rw [hCZ]
            _ = zStringMat n p q * (C_p * A_q) := by rw [← hZsC, Matrix.mul_assoc]
    _ = _ := by
          congr 2
          simp only [C_p, A_q, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul]
          ext y x
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring

private lemma jw_create_mul_create_of_lt {n : ℕ} {p q : Fin n} (hpq : p < q) :
    jwCreate n p * jwCreate n q =
      (1 / 4 : ℂ) • (zStringMat n p q *
        ((pauliXMat n p * pauliXMat n q - pauliYMat n p * pauliYMat n q) -
         Complex.I • (pauliXMat n p * pauliYMat n q + pauliYMat n p * pauliXMat n q))) := by
  let C_p := pauliXMat n p - Complex.I • pauliYMat n p
  let C_q := pauliXMat n q - Complex.I • pauliYMat n q
  have hCZ : C_p * pauliZMat n p = C_p := by
    simp only [C_p, Matrix.sub_mul, Matrix.smul_mul, pauliXMat_mul_pauliZMat,
      pauliYMat_mul_pauliZMat, smul_smul]
    ext y x; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hZpC : zPrefixMat n p.val * C_p = C_p * zPrefixMat n p.val := by
    simp only [C_p, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      zPrefixMat_mul_pauliXMat, zPrefixMat_mul_pauliYMat,
      ite_eq_right (show ¬p.val < p.val by omega), one_smul]
  have hZsC : zStringMat n p q * C_p = C_p * zStringMat n p q := by
    simp only [C_p, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      zStringMat_comm_pauliXMat_left, zStringMat_comm_pauliYMat_left]
  rw [jwCreate, jwCreate]
  change zPrefixMat n p.val * ((1 / 2 : ℂ) • C_p) *
      (zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q)) = _
  calc
    zPrefixMat n p.val * ((1 / 2 : ℂ) • C_p) * (zPrefixMat n q.val * ((1 / 2 : ℂ) • C_q))
      = (1 / 4 : ℂ) • (C_p * (zPrefixMat n p.val * zPrefixMat n q.val) * C_q) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          rw [show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num, hZpC]
          simp only [Matrix.mul_assoc]
    _ = (1 / 4 : ℂ) • (zStringMat n p q * (C_p * C_q)) := by
          rw [zPrefixMat_mul_zPrefixMat_of_lt hpq]
          congr 1
          calc
            C_p * (pauliZMat n p * zStringMat n p q) * C_q
              = (C_p * pauliZMat n p) * zStringMat n p q * C_q := by simp only [Matrix.mul_assoc]
            _ = (C_p * zStringMat n p q) * C_q := by rw [hCZ]
            _ = zStringMat n p q * (C_p * C_q) := by rw [← hZsC, Matrix.mul_assoc]
    _ = _ := by
          congr 2
          simp only [C_p, C_q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul]
          ext y x
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring

/-- `zStringMat n p q` is Hermitian. -/
theorem star_zStringMat {n : ℕ} (p q : Fin n) :
    star (zStringMat n p q) = zStringMat n p q := by
  ext y x; rw [Matrix.star_apply, zStringMat, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; split_ifs <;> simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

private lemma zStringMat_comm_pauliXMat_right {n : ℕ} (p q : Fin n) :
    zStringMat n p q * pauliXMat n q = pauliXMat n q * zStringMat n p q := by
  ext y x
  rw [mul_pauliX_right, zStringMat, Matrix.mul_diagonal, Matrix.diagonal_apply, pauliXMat_apply]
  by_cases hy : y = Function.update x q (!x q)
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hpq : p < q
    · rw [ite_eq_left hpq, ite_eq_left hpq, rangeXor_update_bit _ (Nat.succ_le_of_lt hpq)]
      have hnot : ¬(p.val + 1 ≤ q.val ∧ q.val < q.val) := by omega
      rw [ite_eq_right hnot, one_mul]
    · rw [ite_eq_right hpq, ite_eq_right hpq, one_mul]
  · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]

private lemma zStringMat_comm_pauliYMat_right {n : ℕ} (p q : Fin n) :
    zStringMat n p q * pauliYMat n q = pauliYMat n q * zStringMat n p q := by
  ext y x
  rw [mul_pauliY_right, zStringMat, Matrix.mul_diagonal, Matrix.diagonal_apply, pauliYMat_apply]
  by_cases hy : y = Function.update x q (!x q)
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hpq : p < q
    · rw [ite_eq_left hpq, ite_eq_left hpq, rangeXor_update_bit _ (Nat.succ_le_of_lt hpq)]
      have hnot : ¬(p.val + 1 ≤ q.val ∧ q.val < q.val) := by omega
      rw [ite_eq_right hnot, mul_comm]
    · rw [ite_eq_right hpq, ite_eq_right hpq, mul_comm]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, zero_mul]

/-- Eq. (2): Jordan–Wigner hopping term identity for `p < q` and arbitrary `t : ℂ`. -/
theorem jw_hopping_eq {n : ℕ} {p q : Fin n} (hpq : p < q) (t : ℂ) :
    t • (jwCreate n p * jwAnnihilate n q) + star t • (jwCreate n q * jwAnnihilate n p) =
      (1 / 2 : ℂ) • (zStringMat n p q *
        ((t.re : ℂ) • (pauliXMat n p * pauliXMat n q + pauliYMat n p * pauliYMat n q) +
         (t.im : ℂ) • (-(pauliXMat n p * pauliYMat n q) + pauliYMat n p * pauliXMat n q))) := by
  have hne : p ≠ q := ne_of_lt hpq
  have h1 := jw_create_mul_annihilate_of_lt hpq
  have h2 : jwCreate n q * jwAnnihilate n p = star (jwCreate n p * jwAnnihilate n q) := by
    rw [star_mul, star_jwAnnihilate, star_jwCreate]
  have h2' : jwCreate n q * jwAnnihilate n p =
      (1 / 4 : ℂ) • (zStringMat n p q *
        ((pauliXMat n p * pauliXMat n q + pauliYMat n p * pauliYMat n q) -
         Complex.I • (pauliXMat n p * pauliYMat n q - pauliYMat n p * pauliXMat n q))) := by
    rw [h2, h1]
    simp only [star_smul, star_mul, star_zStringMat, star_add, star_sub,
      star_pauliXMat, star_pauliYMat,
      pauliXMat_comm_pauliXMat hne.symm, pauliYMat_comm_pauliYMat hne.symm,
      pauliXMat_comm_pauliYMat hne.symm, pauliXMat_comm_pauliYMat hne]
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I, neg_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc]
    have hcomm : ∀ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        zStringMat n p q * A = A * zStringMat n p q →
        zStringMat n p q * B = B * zStringMat n p q →
        A * B * zStringMat n p q = zStringMat n p q * (A * B) := by
      intro A B hA hB
      rw [Matrix.mul_assoc, ← hB, ← Matrix.mul_assoc, ← hA, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pauliXMat n p), hcomm _ _ (zStringMat_comm_pauliXMat_left p q)
        (zStringMat_comm_pauliXMat_right p q),
      ← Matrix.mul_assoc (pauliYMat n p), hcomm _ _ (zStringMat_comm_pauliYMat_left p q)
        (zStringMat_comm_pauliYMat_right p q),
      ← Matrix.mul_assoc (pauliYMat n q), hcomm _ _ (zStringMat_comm_pauliYMat_right p q)
        (zStringMat_comm_pauliXMat_left p q),
      ← Matrix.mul_assoc (pauliYMat n p), hcomm _ _ (zStringMat_comm_pauliYMat_left p q)
        (zStringMat_comm_pauliXMat_right p q)]
    simp only [sub_eq_add_neg]
  rw [h1, h2']
  have ht : t = (t.re : ℂ) + (t.im : ℂ) * Complex.I := (Complex.re_add_im t).symm
  have hts : star t = (t.re : ℂ) - (t.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  ext y x
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, smul_eq_mul]
  generalize hr : (t.re : ℂ) = a at ht hts ⊢
  generalize hi : (t.im : ℂ) = b at ht hts ⊢
  rw [hts, ht]
  ring_nf; rw [Complex.I_sq]; ring

/-- Eq. (3): Jordan–Wigner pairing term identity for `p < q` and arbitrary `Δ : ℂ`. -/
theorem jw_pairing_eq {n : ℕ} {p q : Fin n} (hpq : p < q) (Δ : ℂ) :
    Δ • (jwCreate n p * jwCreate n q) + star Δ • (jwAnnihilate n q * jwAnnihilate n p) =
      (1 / 2 : ℂ) • (zStringMat n p q *
        ((Δ.re : ℂ) • (pauliXMat n p * pauliXMat n q - pauliYMat n p * pauliYMat n q) +
         (Δ.im : ℂ) • (pauliXMat n p * pauliYMat n q + pauliYMat n p * pauliXMat n q))) := by
  have hne : p ≠ q := ne_of_lt hpq
  have h1 := jw_create_mul_create_of_lt hpq
  have h2 : jwAnnihilate n q * jwAnnihilate n p = star (jwCreate n p * jwCreate n q) := by
    rw [star_mul, star_jwCreate, star_jwCreate]
  have h2' : jwAnnihilate n q * jwAnnihilate n p =
      (1 / 4 : ℂ) • (zStringMat n p q *
        ((pauliXMat n p * pauliXMat n q - pauliYMat n p * pauliYMat n q) +
         Complex.I • (pauliXMat n p * pauliYMat n q + pauliYMat n p * pauliXMat n q))) := by
    rw [h2, h1]
    simp only [star_smul, star_mul, star_zStringMat, star_sub, star_add,
      star_pauliXMat, star_pauliYMat,
      pauliXMat_comm_pauliXMat hne.symm, pauliYMat_comm_pauliYMat hne.symm,
      pauliXMat_comm_pauliYMat hne.symm, pauliXMat_comm_pauliYMat hne]
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I, neg_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc]
    have hcomm : ∀ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        zStringMat n p q * A = A * zStringMat n p q →
        zStringMat n p q * B = B * zStringMat n p q →
        A * B * zStringMat n p q = zStringMat n p q * (A * B) := by
      intro A B hA hB
      rw [Matrix.mul_assoc, ← hB, ← Matrix.mul_assoc, ← hA, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pauliXMat n p), hcomm _ _ (zStringMat_comm_pauliXMat_left p q)
        (zStringMat_comm_pauliXMat_right p q),
      ← Matrix.mul_assoc (pauliYMat n p), hcomm _ _ (zStringMat_comm_pauliYMat_left p q)
        (zStringMat_comm_pauliYMat_right p q),
      ← Matrix.mul_assoc (pauliYMat n q), hcomm _ _ (zStringMat_comm_pauliYMat_right p q)
        (zStringMat_comm_pauliXMat_left p q),
      ← Matrix.mul_assoc (pauliYMat n p), hcomm _ _ (zStringMat_comm_pauliYMat_left p q)
        (zStringMat_comm_pauliXMat_right p q)]
    simp only [sub_eq_add_neg, neg_neg, add_comm]
  rw [h1, h2']
  have hΔ : Δ = (Δ.re : ℂ) + (Δ.im : ℂ) * Complex.I := (Complex.re_add_im Δ).symm
  have hΔs : star Δ = (Δ.re : ℂ) - (Δ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  ext y x
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, smul_eq_mul]
  generalize hr : (Δ.re : ℂ) = a at hΔ hΔs ⊢
  generalize hi : (Δ.im : ℂ) = b at hΔ hΔs ⊢
  rw [hΔs, hΔ]
  ring_nf; rw [Complex.I_sq]; ring

/-! ### General `n`-qubit Pauli strings and Section 2.3 `k`-spin-orbital LCU reduction -/

/-- Single-qubit Pauli label `{I, X, Y, Z}`. -/
inductive Pauli1 : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := fun p ↦ by cases p <;> simp

/-- Unitary `2 × 2` matrix of a single-qubit Pauli label. -/
@[expose] noncomputable def Pauli1.toGate : Pauli1 → Gate 1
  | .I => 1
  | .X => Gate.not
  | .Y => pauliY
  | .Z => Gate.pauliZ

/-- `Pauli1.toGate` on `I`. -/
@[simp] theorem Pauli1.toGate_I : Pauli1.I.toGate = 1 := by rfl

/-- `Pauli1.toGate` on `X`. -/
@[simp] theorem Pauli1.toGate_X : Pauli1.X.toGate = Gate.not := by rfl

/-- `Pauli1.toGate` on `Y`. -/
@[simp] theorem Pauli1.toGate_Y : Pauli1.Y.toGate = pauliY := by rfl

/-- `Pauli1.toGate` on `Z`. -/
@[simp] theorem Pauli1.toGate_Z : Pauli1.Z.toGate = Gate.pauliZ := by rfl

/-- Whether a single-qubit Pauli label belongs to `{X, Y}` (`true`) or `{I, Z}` (`false`). -/
@[expose] def Pauli1.isXY : Pauli1 → Bool
  | .I => false
  | .X => true
  | .Y => true
  | .Z => false

/-- `Pauli1.isXY` on `I`. -/
@[simp] theorem Pauli1.isXY_I : Pauli1.I.isXY = false := by rfl

/-- `Pauli1.isXY` on `X`. -/
@[simp] theorem Pauli1.isXY_X : Pauli1.X.isXY = true := by rfl

/-- `Pauli1.isXY` on `Y`. -/
@[simp] theorem Pauli1.isXY_Y : Pauli1.Y.isXY = true := by rfl

/-- `Pauli1.isXY` on `Z`. -/
@[simp] theorem Pauli1.isXY_Z : Pauli1.Z.isXY = false := by rfl

/-- Group multiplication (modulo phase) on single-qubit Pauli labels. -/
@[expose] def Pauli1.mul : Pauli1 → Pauli1 → Pauli1
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Left identity for `Pauli1.mul`. -/
@[simp] theorem Pauli1.mul_I_left (q : Pauli1) : Pauli1.I.mul q = q := by
  cases q <;> rfl

/-- Right identity for `Pauli1.mul`. -/
@[simp] theorem Pauli1.mul_I_right (p : Pauli1) : p.mul .I = p := by
  cases p <;> rfl

/-- `Z * Z = I` in `Pauli1.mul`. -/
@[simp] theorem Pauli1.mul_Z_Z : Pauli1.Z.mul .Z = .I := by rfl

/-- Phase scalar `c ∈ {±1, ±i}` such that `p.toGate * q.toGate = c • (p.mul q).toGate`. -/
@[expose] noncomputable def Pauli1.mulPhase : Pauli1 → Pauli1 → ℂ
  | .I, _ => 1
  | _, .I => 1
  | .X, .X => 1
  | .Y, .Y => 1
  | .Z, .Z => 1
  | .X, .Y => Complex.I
  | .Y, .X => -Complex.I
  | .Y, .Z => Complex.I
  | .Z, .Y => -Complex.I
  | .Z, .X => Complex.I
  | .X, .Z => -Complex.I

/-- `isXY` is a group homomorphism modulo phase on `Pauli1`. -/
theorem pauli1_isXY_mul (p q : Pauli1) : (p.mul q).isXY = (p.isXY ^^ q.isXY) := by
  cases p <;> cases q <;> rfl

private lemma pauli1_star_toGate (p : Pauli1) : star p.toGate.1 = p.toGate.1 := by
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx, Matrix.star_apply]
  cases p <;> cases y 0 <;> cases x 0 <;>
    simp [Pauli1.toGate, Gate.not_apply, pauliY_apply, Gate.pauliZ_apply, funext_iff]

private lemma pauli1_mul_eq (p q : Pauli1) :
    p.toGate.1 * q.toGate.1 = p.mulPhase q • (p.mul q).toGate.1 := by
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Fintype.sum_equiv eqv1.symm
    (fun b ↦ p.toGate.1 (fun _ ↦ y 0) (fun _ ↦ b) * q.toGate.1 (fun _ ↦ b) (fun _ ↦ x 0))
    _ (fun _ ↦ rfl), Fintype.sum_bool]
  cases p <;> cases q <;> cases y 0 <;> cases x 0 <;>
    simp [Pauli1.toGate, Pauli1.mul, Pauli1.mulPhase, Gate.not_apply, pauliY_apply,
      Gate.pauliZ_apply, funext_iff]

private lemma pauli1_trace (p : Pauli1) :
    (∑ b : Bool, p.toGate.1 (fun _ ↦ b) (fun _ ↦ b)) = if p = .I then 2 else 0 := by
  rw [Fintype.sum_bool]
  cases p <;> simp [Pauli1.toGate, Gate.not_apply, pauliY_apply, Gate.pauliZ_apply,
    funext_iff]
  norm_num

/-- `n`-qubit Pauli string matrix `⨂_{j : Fin n} (P j)`. -/
noncomputable def pauliStringMat {n : ℕ} (P : Fin n → Pauli1) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ j : Fin n, (P j).toGate.1 (fun _ ↦ y j) (fun _ ↦ x j)

/-- Entry formula for `pauliStringMat P`. -/
theorem pauliStringMat_apply {n : ℕ} (P : Fin n → Pauli1) (y x : Fin n → Bool) :
    pauliStringMat P y x = ∏ j : Fin n, (P j).toGate.1 (fun _ ↦ y j) (fun _ ↦ x j) := by rfl

/-- Every `pauliStringMat P` is Hermitian. -/
theorem star_pauliStringMat {n : ℕ} (P : Fin n → Pauli1) :
    star (pauliStringMat P) = pauliStringMat P := by
  ext y x
  simp only [Matrix.star_apply, pauliStringMat, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := congrFun (congrFun (pauli1_star_toGate (P j)) (fun _ ↦ y j)) (fun _ ↦ x j)
  simpa [Matrix.star_apply] using h

/-- Product of two `n`-qubit Pauli strings. -/
theorem pauliStringMat_mul {n : ℕ} (P Q : Fin n → Pauli1) :
    pauliStringMat P * pauliStringMat Q =
      (∏ j : Fin n, (P j).mulPhase (Q j)) • pauliStringMat (fun j ↦ (P j).mul (Q j)) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliStringMat, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) ↦
      (P j).toGate.1 (fun _ ↦ y j) (fun _ ↦ b) * (Q j).toGate.1 (fun _ ↦ b) (fun _ ↦ x j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := congrFun (congrFun (pauli1_mul_eq (P j) (Q j)) (fun _ ↦ y j)) (fun _ ↦ x j)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Fintype.sum_equiv eqv1.symm
    (fun b ↦ (P j).toGate.1 (fun _ ↦ y j) (fun _ ↦ b) *
      (Q j).toGate.1 (fun _ ↦ b) (fun _ ↦ x j)) _ (fun _ ↦ rfl)] at h
  exact h

/-- `pauliStringMat P` is involutive and unitary. -/
theorem pauliStringMat_mul_self {n : ℕ} (P : Fin n → Pauli1) :
    pauliStringMat P * pauliStringMat P = 1 := by
  rw [pauliStringMat_mul]
  have hph : (∏ j : Fin n, (P j).mulPhase (P j)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_; cases P j <;> rfl
  have hid : (fun j : Fin n ↦ (P j).mul (P j)) = fun _ ↦ .I := by
    funext j; cases P j <;> rfl
  rw [hph, one_smul, hid]
  ext y x
  rw [pauliStringMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun j _ ↦ by simp [Pauli1.toGate]
  · rw [ite_eq_right hyx]
    have hex : ∃ j, y j ≠ x j := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hne : (fun _ : Fin 1 ↦ y j) ≠ (fun _ : Fin 1 ↦ x j) := fun h ↦ hj (congrFun h 0)
    simp [Pauli1.toGate, hne]

/-- Every `pauliStringMat P` is a unitary matrix. -/
noncomputable def pauliStringUnitary {n : ℕ} (P : Fin n → Pauli1) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliStringMat P, by
    rw [Matrix.mem_unitaryGroup_iff, star_pauliStringMat, pauliStringMat_mul_self]⟩

/-- Trace of `pauliStringMat P` is `2^n` if `P = I^⊗n` and `0` otherwise. -/
theorem pauliStringMat_trace {n : ℕ} (P : Fin n → Pauli1) :
    (pauliStringMat P).trace = if P = fun _ ↦ .I then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliStringMat, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) ↦
      (P j).toGate.1 (fun _ ↦ b) (fun _ ↦ b))]
  by_cases hI : P = fun _ ↦ .I
  · subst hI
    rw [ite_eq_left rfl]
    have h2 : ∀ j : Fin n, (∑ b : Bool, Pauli1.I.toGate.1 (fun _ ↦ b) (fun _ ↦ b)) = 2 := by
      intro _; simp
    rw [Finset.prod_congr rfl fun j _ ↦ h2 j]; simp
  · rw [ite_eq_right hI]
    have hex : ∃ j, P j ≠ .I := by
      by_contra hall; push Not at hall; exact hI (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [pauli1_trace, ite_eq_right hj]

/-- If a linear combination of Pauli strings is Hermitian, every coefficient is real. -/
theorem pauliString_coeff_real_of_hermitian {n : ℕ} (c : (Fin n → Pauli1) → ℂ)
    (hH : star (∑ P : Fin n → Pauli1, c P • pauliStringMat P) =
      ∑ P : Fin n → Pauli1, c P • pauliStringMat P) (Q : Fin n → Pauli1) :
    star (c Q) = c Q := by
  have htr : (pauliStringMat Q * (∑ P : Fin n → Pauli1, c P • pauliStringMat P)).trace =
      c Q * (2 : ℂ) ^ n := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single Q]
    · rw [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [smul_eq_mul]
    · intro P _ hPQ
      rw [Matrix.mul_smul, pauliStringMat_mul, smul_smul, Matrix.trace_smul,
        pauliStringMat_trace]
      have hne : (fun j : Fin n ↦ (Q j).mul (P j)) ≠ fun _ ↦ .I := by
        intro heq; apply hPQ; funext j
        have hj := congrFun heq j
        cases hQ : Q j <;> cases hP : P j <;> simp [Pauli1.mul, hQ, hP] at hj ⊢
      rw [ite_eq_right hne, smul_zero]
    · intro h; exact absurd (Finset.mem_univ Q) h
  have htr_star :
      (pauliStringMat Q * star (∑ P : Fin n → Pauli1, c P • pauliStringMat P)).trace =
      star (c Q) * (2 : ℂ) ^ n := by
    have hrew : star (∑ P : Fin n → Pauli1, c P • pauliStringMat P) =
        ∑ P : Fin n → Pauli1, star (c P) • pauliStringMat P := by
      rw [star_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [star_smul, star_pauliStringMat]
    rw [hrew, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single Q]
    · rw [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [smul_eq_mul]
    · intro P _ hPQ
      rw [Matrix.mul_smul, pauliStringMat_mul, smul_smul, Matrix.trace_smul,
        pauliStringMat_trace]
      have hne : (fun j : Fin n ↦ (Q j).mul (P j)) ≠ fun _ ↦ .I := by
        intro heq; apply hPQ; funext j
        have hj := congrFun heq j
        cases hQ : Q j <;> cases hP : P j <;> simp [Pauli1.mul, hQ, hP] at hj ⊢
      rw [ite_eq_right hne, smul_zero]
    · intro h; exact absurd (Finset.mem_univ Q) h
  have heq : star (c Q) * (2 : ℂ) ^ n = c Q * (2 : ℂ) ^ n := by
    rw [← htr_star, hH, htr]
  exact mul_right_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)) heq


end Papers.arxiv_2004_04170
