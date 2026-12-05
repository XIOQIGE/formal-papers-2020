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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Layered Clifford+T Quantum Circuits and Elementary Gadgets

This module establishes the layered Clifford+`T` quantum circuit model on top of
`Cslib.Quantum.Circuit` (`CslibFrontier.Computability.Circuit.Quantum.Basic`) for the
formalization of Kianna Wan, *"Exponentially faster implementations of Select(H) for fermionic
Hamiltonians"* (`arXiv:2004.04170`, DOI `10.22331/q-2021-01-12-380`).

## Main definitions

* `Papers.arxiv_2004_04170.phaseS`, `phaseSdg`, `phaseTdg`, `pauliY`, `swapGate`, `cswapGate`,
  `cczGate`, `cswapStarGate`: unitary gate matrices extending `Cslib.Quantum.Gate`.
* `Papers.arxiv_2004_04170.ElemGate`: elementary 1- and 2-qubit Clifford+`T` gates
  (`H, S, S†, X, Y, Z, CNOT, CZ, T, T†`).
* `Papers.arxiv_2004_04170.Layer`, `LayeredCircuit`: parallel layers of pairwise wire-disjoint
  elementary Clifford or `T`/`T†` gates, together with `toCircuit`, `matrix`, `eval`,
  `cliffordCount`, `tCount`, `cliffordDepth`, `tDepth`, `dagger`, `mapWires`, and `parCopies`.
* `Papers.arxiv_2004_04170.cczCircuit`, `toffoliCircuit`, `cswapCircuit`, `gateACircuit`,
  `cswapStarCircuit`, `c3zDirtyCircuit`: ancilla-free Clifford+`T` circuit decompositions used in
  Sections 2.1–2.3 and Appendices A.1–A.2 of `arXiv:2004.04170`.

## Main results

* `Papers.arxiv_2004_04170.PlacedGate.comm_of_disjoint`: gates on disjoint wires commute.
* `Papers.arxiv_2004_04170.LayeredCircuit.matrix_dagger`: circuit inversion implements `U⁻¹`
  preserving Clifford/`T` gate counts and depths.
* `Papers.arxiv_2004_04170.LayeredCircuit.matrix_parCopies`: parallel execution of wire-disjoint
  copies matches sequential execution without increasing depth.
* `Papers.arxiv_2004_04170.toffoliCircuit_matrix`, `cswapCircuit_matrix`: exact 0-ancilla
  Clifford+`T` decompositions of Toffoli and Fredkin (controlled-SWAP) with `T`-count `7` and
  `T`-depth `4` (Appendix A.1).
* `Papers.arxiv_2004_04170.cswapStarCircuit_matrix`: exact 0-ancilla Clifford+`T` circuit for
  phase-incorrect controlled-SWAP (`T`-count `4`, `T`-depth `4`), differing from controlled-SWAP
  solely by `|100⟩ ↦ -|100⟩` (Appendix A.2).
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset Real

/-! ### Elementary single-qubit and multi-qubit unitary gates -/

private lemma fin1_eq_iff (y x : Fin 1 → Bool) : (y = x) ↔ y 0 = x 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩

private lemma fin2_eq_iff (y x : Fin 2 → Bool) : (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 := by
  simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]

/-- Helper constructing a diagonal gate on `k` qubits from a unit-modulus phase function. -/
noncomputable def diagGate {k : ℕ} (φ : (Fin k → Bool) → ℂ)
    (hφ : ∀ x, φ x * star (φ x) = 1) : Gate k :=
  ⟨Matrix.diagonal φ, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        simpa [Complex.star_def] using hφ y
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hy; exact absurd (mem_univ y) hy⟩

/-- Matrix entry characterization of `diagGate`. -/
@[simp]
theorem diagGate_apply {k : ℕ} (φ : (Fin k → Bool) → ℂ) (hφ : ∀ x, φ x * star (φ x) = 1)
    (y x : Fin k → Bool) :
    (diagGate φ hφ).1 y x = if y = x then φ x else 0 := by
  change Matrix.diagonal φ y x = _
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def phaseS : Gate 1 :=
  diagGate (fun x ↦ if x 0 then Complex.I else 1) fun x ↦ by
    cases x 0 <;> simp

/-- Matrix entry formula for `phaseS`. -/
@[simp]
theorem phaseS_apply (y x : Fin 1 → Bool) :
    phaseS.1 y x = if y = x then (if x 0 then Complex.I else 1) else 0 :=
  diagGate_apply _ _ y x

/-- Single-qubit inverse phase gate `S† = diag(1, -i)`. -/
noncomputable def phaseSdg : Gate 1 :=
  diagGate (fun x ↦ if x 0 then -Complex.I else 1) fun x ↦ by
    cases x 0 <;> simp

/-- Matrix entry formula for `phaseSdg`. -/
@[simp]
theorem phaseSdg_apply (y x : Fin 1 → Bool) :
    phaseSdg.1 y x = if y = x then (if x 0 then -Complex.I else 1) else 0 :=
  diagGate_apply _ _ y x

private lemma exp_neg_I_pi_div_four_mul_star :
    Complex.exp (-(Complex.I * (π / 4))) * star (Complex.exp (-(Complex.I * (π / 4)))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : -(Complex.I * ((π : ℂ) / 4)) + (starRingEnd ℂ) (-(Complex.I * ((π : ℂ) / 4))) = 0 := by
    simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [h0, Complex.exp_zero]

/-- Single-qubit inverse `T` gate `T† = diag(1, exp(-i π / 4))`. -/
noncomputable def phaseTdg : Gate 1 :=
  diagGate (fun x ↦ if x 0 then Complex.exp (-(Complex.I * (π / 4))) else 1) fun x ↦ by
    cases x 0
    · simp
    · exact exp_neg_I_pi_div_four_mul_star

/-- Matrix entry formula for `phaseTdg`. -/
@[simp]
theorem phaseTdg_apply (y x : Fin 1 → Bool) :
    phaseTdg.1 y x =
      if y = x then (if x 0 then Complex.exp (-(Complex.I * (π / 4))) else 1) else 0 :=
  diagGate_apply _ _ y x

private lemma mul_gate1_apply (U V : Gate 1) (a b : Bool) :
    (U * V).1 (fun _ ↦ a) (fun _ ↦ b) =
      U.1 (fun _ ↦ a) (fun _ ↦ true) * V.1 (fun _ ↦ true) (fun _ ↦ b) +
      U.1 (fun _ ↦ a) (fun _ ↦ false) * V.1 (fun _ ↦ false) (fun _ ↦ b) := by
  change (U.1 * V.1) (fun _ ↦ a) (fun _ ↦ b) = _
  rw [Matrix.mul_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Fintype.sum_equiv eqv1.symm
    (fun c ↦ U.1 (fun _ ↦ a) (fun _ ↦ c) * V.1 (fun _ ↦ c) (fun _ ↦ b)) _ (fun _ ↦ rfl),
    Fintype.sum_bool]

/-- Single-qubit Pauli-`Y` gate `Y = S · X · S† = [[0, -i], [i, 0]]`. -/
noncomputable def pauliY : Gate 1 :=
  phaseS * Gate.not * phaseSdg

/-- Matrix entry formula for `pauliY`. -/
theorem pauliY_apply (y x : Fin 1 → Bool) :
    pauliY.1 y x = if y 0 = !x 0 then (if x 0 then -Complex.I else Complex.I) else 0 := by
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx, pauliY]
  simp only [mul_gate1_apply, phaseS_apply, phaseSdg_apply, Gate.not_apply, fin1_eq_iff]
  cases y 0 <;> cases x 0 <;> simp

/-- Two-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)`. -/
noncomputable def ctrlZ : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- Matrix entry formula for `ctrlZ`. -/
theorem ctrlZ_apply (y x : Fin 2 → Bool) :
    ctrlZ.1 y x = if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [ctrlZ, Gate.controlled_apply, Gate.pauliZ_apply, if_congr (fin2_eq_iff y x) rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ if i = 0 then x 1 else x 0) fun x ↦ by
    funext i; fin_cases i <;> simp

/-- Three-qubit controlled-SWAP (Fredkin) gate: swaps wires 1 and 2 when wire 0 is `true`. -/
noncomputable def cswapGate : Gate 3 :=
  Gate.ofInvolutive
    (fun x ↦ if x 0 then fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x)
    fun x ↦ by
      funext i
      by_cases hx : x 0
      · fin_cases i <;> simp [hx]
      · simp [hx]

/-- Matrix entry formula for `cswapGate`. -/
theorem cswapGate_apply (y x : Fin 3 → Bool) :
    cswapGate.1 y x =
      if y = (if x 0 then fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x)
      then 1 else 0 :=
  Gate.ofPerm_apply _ y x

/-- Three-qubit doubly-controlled `Z` gate `CCZ = diag(1, 1, 1, 1, 1, 1, 1, -1)`. -/
noncomputable def cczGate : Gate 3 :=
  diagGate (fun x ↦ if x 0 && x 1 && x 2 then -1 else 1) fun x ↦ by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- Matrix entry formula for `cczGate`. -/
@[simp]
theorem cczGate_apply (y x : Fin 3 → Bool) :
    cczGate.1 y x = if y = x then (if x 0 && x 1 && x 2 then -1 else 1) else 0 :=
  diagGate_apply _ _ y x

/-- Three-qubit phase-incorrect controlled-SWAP gate (`CSWAP*`, Appendix A.2): agrees with
`cswapGate` on every computational basis state except `|100⟩ ↦ -|100⟩`. -/
noncomputable def cswapStarGate : Gate 3 :=
  diagGate (fun x ↦ if x 0 && !x 1 && !x 2 then -1 else 1) (fun x ↦ by
      cases x 0 <;> cases x 1 <;> cases x 2 <;> simp) * cswapGate

/-- Matrix entry formula for `cswapStarGate`. -/
theorem cswapStarGate_apply (y x : Fin 3 → Bool) :
    cswapStarGate.1 y x =
      if y = (if x 0 then fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x) then
        (if x 0 && !x 1 && !x 2 then -1 else 1)
      else 0 := by
  change (Matrix.diagonal (fun z : Fin 3 → Bool ↦ if z 0 && !z 1 && !z 2 then (-1 : ℂ) else 1) *
    cswapGate.1) y x = _
  rw [Matrix.diagonal_mul, cswapGate_apply]
  by_cases hy :
      y = (if x 0 then fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x)
  · rw [ite_eq_left hy, ite_eq_left hy, mul_one, hy]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp [hx0, hx1, hx2]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

/-- Four-qubit triply-controlled `Z` gate `C³Z`. -/
noncomputable def c3zGate : Gate 4 :=
  diagGate (fun x ↦ if x 0 && x 1 && x 2 && x 3 then -1 else 1) fun x ↦ by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp

/-! ### Algebraic identities for elementary gates -/

private lemma ext_gate1 {U V : Gate 1}
    (h : ∀ a b : Bool, U.1 (fun _ ↦ a) (fun _ ↦ b) = V.1 (fun _ ↦ a) (fun _ ↦ b)) : U = V := by
  apply Subtype.ext
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx]
  exact h (y 0) (x 0)

/-- `S * S† = 1`. -/
theorem phaseS_mul_phaseSdg : phaseS * phaseSdg = 1 := by
  apply ext_gate1; intro a b
  rw [mul_gate1_apply]
  cases a <;> cases b <;> simp [fin1_eq_iff]

/-- `S† = S⁻¹`. -/
theorem phaseSdg_eq_inv : phaseSdg = phaseS⁻¹ :=
  (inv_eq_of_mul_eq_one_right phaseS_mul_phaseSdg).symm

/-- `S = (S†)⁻¹`. -/
theorem phaseS_eq_inv_phaseSdg : phaseS = phaseSdg⁻¹ := by
  rw [phaseSdg_eq_inv, inv_inv]

/-- `S * S = Z`. -/
theorem phaseS_mul_self : phaseS * phaseS = Gate.pauliZ := by
  apply ext_gate1; intro a b
  rw [mul_gate1_apply]
  cases a <;> cases b <;> simp [fin1_eq_iff]

/-- `S† = S * S * S` (expressing `S†` in `{H, S, CNOT}`). -/
theorem phaseSdg_eq_pow_three : phaseSdg = phaseS * phaseS * phaseS := by
  apply ext_gate1; intro a b
  simp only [mul_gate1_apply, phaseS_apply, phaseSdg_apply, fin1_eq_iff]
  cases a <;> cases b <;> simp

/-- `T * T† = 1`. -/
theorem phaseT_mul_phaseTdg : Gate.phaseT * phaseTdg = 1 := by
  apply ext_gate1; intro a b
  rw [mul_gate1_apply]
  cases a <;> cases b <;> simp [fin1_eq_iff, ← Complex.exp_add]

/-- `T† = T⁻¹`. -/
theorem phaseTdg_eq_inv : phaseTdg = Gate.phaseT⁻¹ :=
  (inv_eq_of_mul_eq_one_right phaseT_mul_phaseTdg).symm

/-- `T = (T†)⁻¹`. -/
theorem phaseT_eq_inv_phaseTdg : Gate.phaseT = phaseTdg⁻¹ := by
  rw [phaseTdg_eq_inv, inv_inv]

/-- `X * X = 1`. -/
theorem pauliX_mul_self : Gate.not * Gate.not = 1 := by
  apply ext_gate1; intro a b
  rw [mul_gate1_apply]
  cases a <;> cases b <;> simp [Gate.not_apply, fin1_eq_iff]

/-- `Z * Z = 1`. -/
theorem pauliZ_mul_self : Gate.pauliZ * Gate.pauliZ = 1 := by
  apply ext_gate1; intro a b
  rw [mul_gate1_apply]
  cases a <;> cases b <;> simp [fin1_eq_iff]

/-- `Y * Y = 1`. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  apply ext_gate1; intro a b
  rw [mul_gate1_apply]
  cases a <;> cases b <;> simp [pauliY_apply, fin1_eq_iff]

/-- `H * Z * H = X` (basis change `B_X = H` in Section 2.2). -/
theorem hadamard_mul_pauliZ_mul_hadamard : Gate.hadamard * Gate.pauliZ * Gate.hadamard =
    Gate.not := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply ext_gate1; intro a b
  simp only [mul_gate1_apply, Gate.hadamard_apply, Gate.pauliZ_apply, Gate.not_apply, fin1_eq_iff]
  cases a <;> cases b <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, ↓reduceIte, one_mul, mul_one, neg_mul, mul_neg, mul_zero,
      add_zero, zero_add]
  · ring
  · ring_nf; rw [h2]; norm_num
  · ring_nf; rw [h2]; norm_num
  · ring

/-- `(S * H) * Z * (H * S†) = Y` (basis change `B_Y = S H` in Section 2.2). -/
theorem basisY_mul_pauliZ_mul_inv :
    (phaseS * Gate.hadamard) * Gate.pauliZ * (Gate.hadamard * phaseSdg) = pauliY := by
  calc
    (phaseS * Gate.hadamard) * Gate.pauliZ * (Gate.hadamard * phaseSdg)
      = phaseS * (Gate.hadamard * Gate.pauliZ * Gate.hadamard) * phaseSdg := by group
    _ = phaseS * Gate.not * phaseSdg := by rw [hadamard_mul_pauliZ_mul_hadamard]
    _ = pauliY := rfl

/-- `Y * Z = i * X` (used in `Q_X Z = i X`, Section 2.1). -/
theorem pauliY_mul_pauliZ : pauliY.1 * Gate.pauliZ.1 = Complex.I • Gate.not.1 := by
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx]
  have h := mul_gate1_apply pauliY Gate.pauliZ (y 0) (x 0)
  change (pauliY * Gate.pauliZ).1 _ _ = _
  rw [h]
  cases y 0 <;> cases x 0 <;> simp [pauliY_apply, Gate.not_apply, fin1_eq_iff]

/-- `(-X) * Z = i * Y` (used in `Q_Y Z = i Y`, Section 2.1). -/
theorem neg_pauliX_mul_pauliZ : (-Gate.not.1) * Gate.pauliZ.1 = Complex.I • pauliY.1 := by
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx, Matrix.neg_mul]
  have h := mul_gate1_apply Gate.not Gate.pauliZ (y 0) (x 0)
  change -((Gate.not * Gate.pauliZ).1 _ _) = _
  rw [h]
  cases y 0 <;> cases x 0 <;> simp [pauliY_apply, Gate.not_apply, fin1_eq_iff]

/-- `S† * X * S† * X = (-i) • I`: global phase `-i` realized by 4 elementary Clifford gates. -/
theorem phaseSdg_mul_not_sq :
    (phaseSdg * Gate.not * phaseSdg * Gate.not).1 = (-Complex.I) • (1 : Matrix _ _ ℂ) := by
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hy, hx]
  simp only [mul_gate1_apply, phaseSdg_apply, Gate.not_apply, fin1_eq_iff, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  cases y 0 <;> cases x 0 <;> simp

/-- `CNOT * CNOT = 1`. -/
theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 := by
  apply Subtype.ext
  ext y x
  change (Gate.cnot.1 * Gate.cnot.1) y x = (1 : Matrix _ _ ℂ) y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ z : Fin 2 → Bool,
      Gate.cnot.1 y z * Gate.cnot.1 z x =
        if z = Function.update x 1 (x 1 ^^ x 0) then Gate.cnot.1 y z else 0 := by
    intro z
    rw [Gate.cnot_apply z x]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun z _ ↦ hsum z, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    Gate.cnot_apply]
  have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
      ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
    funext i; fin_cases i <;> simp [Function.update]
  rw [hinv]

/-- `CZ * CZ = 1`. -/
theorem ctrlZ_mul_self : ctrlZ * ctrlZ = 1 := by
  apply Subtype.ext
  ext y x
  change (ctrlZ.1 * ctrlZ.1) y x = (1 : Matrix _ _ ℂ) y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [ctrlZ_apply]
  rw [Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx; cases y 0 <;> cases y 1 <;> simp
    · simp [hyx]
  · intro z _ hzy; simp [Ne.symm hzy]
  · intro hy; exact absurd (mem_univ y) hy

/-- `CSWAP * CSWAP = 1`. -/
theorem cswapGate_mul_self : cswapGate * cswapGate = 1 := by
  apply Subtype.ext
  ext y x
  change (cswapGate.1 * cswapGate.1) y x = (1 : Matrix _ _ ℂ) y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  let f : (Fin 3 → Bool) → Fin 3 → Bool :=
    fun z ↦ if z 0 then fun i ↦ if i = 1 then z 2 else if i = 2 then z 1 else z 0 else z
  have hf : Function.Involutive f := fun z ↦ by
    funext i; by_cases hz : z 0
    · fin_cases i <;> simp [f, hz]
    · simp [f, hz]
  have hcs : ∀ a b : Fin 3 → Bool, cswapGate.1 a b = if a = f b then 1 else 0 :=
    fun a b ↦ cswapGate_apply a b
  have hsum : ∀ z : Fin 3 → Bool,
      cswapGate.1 y z * cswapGate.1 z x = if z = f x then cswapGate.1 y z else 0 := by
    intro z
    rw [hcs z x]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun z _ ↦ hsum z, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    hcs, hf]

/-! ### Elementary Clifford+T gate set and layered circuits -/

/-- Elementary 1- and 2-qubit Clifford+`T` gate tags. -/
inductive ElemGate : Type
  /-- Hadamard gate `H`. -/
  | gH
  /-- Phase gate `S = diag(1, i)`. -/
  | gS
  /-- Inverse phase gate `S† = diag(1, -i)`. -/
  | gSdg
  /-- Pauli-`X` gate. -/
  | gX
  /-- Pauli-`Y` gate. -/
  | gY
  /-- Pauli-`Z` gate. -/
  | gZ
  /-- Controlled-NOT gate `CNOT`. -/
  | gCNOT
  /-- Controlled-`Z` gate `CZ`. -/
  | gCZ
  /-- `T` gate `diag(1, exp(i π / 4))`. -/
  | gT
  /-- `T†` gate `diag(1, exp(-i π / 4))`. -/
  | gTdg
  deriving DecidableEq

namespace ElemGate

/-- Number of qubits acted on by an elementary gate (`1` or `2`). -/
@[reducible, expose] def arity : ElemGate → ℕ
  | .gCNOT | .gCZ => 2
  | _ => 1

/-- Whether an elementary gate is a non-Clifford `T` or `T†` gate. -/
@[expose] def isT : ElemGate → Bool
  | .gT | .gTdg => true
  | _ => false

/-- Adjoint (inverse) of an elementary Clifford+`T` gate. -/
@[expose] def dagger : ElemGate → ElemGate
  | .gS => .gSdg
  | .gSdg => .gS
  | .gT => .gTdg
  | .gTdg => .gT
  | g => g

/-- Adjoint preserves gate arity. -/
@[simp]
theorem arity_dagger (g : ElemGate) : g.dagger.arity = g.arity := by
  cases g <;> rfl

/-- Adjoint preserves the Clifford-vs-`T` classification. -/
@[simp]
theorem isT_dagger (g : ElemGate) : g.dagger.isT = g.isT := by
  cases g <;> rfl

/-- `H` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gH : ElemGate.gH.isT = false := by rfl

/-- `S` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gS : ElemGate.gS.isT = false := by rfl

/-- `S†` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gSdg : ElemGate.gSdg.isT = false := by rfl

/-- `X` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gX : ElemGate.gX.isT = false := by rfl

/-- `Y` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gY : ElemGate.gY.isT = false := by rfl

/-- `Z` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gZ : ElemGate.gZ.isT = false := by rfl

/-- `CNOT` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gCNOT : ElemGate.gCNOT.isT = false := by rfl

/-- `CZ` is a Clifford gate (`isT = false`). -/
@[simp] theorem isT_gCZ : ElemGate.gCZ.isT = false := by rfl

/-- `T` is a `T` gate (`isT = true`). -/
@[simp] theorem isT_gT : ElemGate.gT.isT = true := by rfl

/-- `T†` is a `T` gate (`isT = true`). -/
@[simp] theorem isT_gTdg : ElemGate.gTdg.isT = true := by rfl

/-- Adjoint is involutive on `ElemGate`. -/
@[simp]
theorem dagger_dagger (g : ElemGate) : g.dagger.dagger = g := by
  cases g <;> rfl

/-- The unitary matrix in `Cslib.Quantum.Gate` denoted by an elementary gate. -/
noncomputable def toGate : (g : ElemGate) → Gate g.arity
  | .gH => Gate.hadamard
  | .gS => phaseS
  | .gSdg => phaseSdg
  | .gX => Gate.not
  | .gY => pauliY
  | .gZ => Gate.pauliZ
  | .gCNOT => Gate.cnot
  | .gCZ => ctrlZ
  | .gT => Gate.phaseT
  | .gTdg => phaseTdg

/-- The unitary of `g.dagger` is the group inverse of `g.toGate`. -/
theorem toGate_dagger (g : ElemGate) :
    g.dagger.toGate = (g.arity_dagger.symm ▸ g.toGate⁻¹ : Gate g.dagger.arity) := by
  cases g with
  | gH => exact (inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self).symm
  | gS => exact phaseSdg_eq_inv
  | gSdg => exact phaseS_eq_inv_phaseSdg
  | gX => exact (inv_eq_of_mul_eq_one_right pauliX_mul_self).symm
  | gY => exact (inv_eq_of_mul_eq_one_right pauliY_mul_self).symm
  | gZ => exact (inv_eq_of_mul_eq_one_right pauliZ_mul_self).symm
  | gCNOT => exact (inv_eq_of_mul_eq_one_right cnot_mul_self).symm
  | gCZ => exact (inv_eq_of_mul_eq_one_right ctrlZ_mul_self).symm
  | gT => exact phaseTdg_eq_inv
  | gTdg => exact phaseT_eq_inv_phaseTdg

end ElemGate

/-- The Clifford+`T` gate set inside `Σ k, Gate k` for `Cslib.Quantum.Circuit.IsOver`. -/
def cliffordTGateSet : Set (Σ k, Gate k) :=
  {p | ∃ g : ElemGate, p = ⟨g.arity, g.toGate⟩}

/-- An elementary Clifford+`T` gate placed on distinct wires of an `N`-qubit register. -/
@[ext]
structure PlacedElemGate (N : ℕ) where
  /-- The elementary Clifford+`T` gate. -/
  gate : ElemGate
  /-- The ordered distinct qubit wires on which it acts. -/
  wires : Fin gate.arity ↪ Fin N

namespace PlacedElemGate

/-- Convert a placed elementary gate to a `Cslib.Quantum.PlacedGate`. -/
noncomputable def toPlacedGate {N : ℕ} (g : PlacedElemGate N) : PlacedGate N :=
  ⟨g.gate.arity, g.gate.toGate, g.wires⟩

/-- Adjoint of a placed elementary gate on the same wires. -/
@[expose] def dagger {N : ℕ} (g : PlacedElemGate N) : PlacedElemGate N :=
  ⟨g.gate.dagger, (Fin.castOrderIso g.gate.arity_dagger).toEquiv.toEmbedding.trans g.wires⟩

/-- Map the wires of a placed elementary gate along an embedding `Fin M ↪ Fin N`. -/
@[expose] def mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (g : PlacedElemGate M) : PlacedElemGate N :=
  ⟨g.gate, g.wires.trans e⟩

/-- Mapping wires commutes with `toPlacedGate`. -/
@[simp]
theorem toPlacedGate_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (g : PlacedElemGate M) :
    (g.mapWires e).toPlacedGate = g.toPlacedGate.mapWires e := by
  rfl

/-- The unitary of `g.dagger` is the inverse of the unitary of `g`. -/
theorem matrix_dagger {N : ℕ} (g : PlacedElemGate N) :
    g.dagger.toPlacedGate.matrix = g.toPlacedGate.matrix⁻¹ := by
  rcases g with ⟨gt, w⟩
  have hcast : ∀ {k : ℕ} (h : k = k) (e : Fin k ↪ Fin N),
      (Fin.castOrderIso h).toEquiv.toEmbedding.trans e = e := fun _ e ↦ by
    ext i; rfl
  have hplace_inv : ∀ {k : ℕ} (h : k = k) (e : Fin k ↪ Fin N) (U V : Gate k),
      U = V⁻¹ → place ((Fin.castOrderIso h).toEquiv.toEmbedding.trans e) U = (place e V)⁻¹ := by
    intro k h e U V hUV
    rw [hcast h e, hUV, map_inv]
  cases gt with
  | gH => exact hplace_inv rfl w _ _ (inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self).symm
  | gS => exact hplace_inv rfl w _ _ phaseSdg_eq_inv
  | gSdg => exact hplace_inv rfl w _ _ phaseS_eq_inv_phaseSdg
  | gX => exact hplace_inv rfl w _ _ (inv_eq_of_mul_eq_one_right pauliX_mul_self).symm
  | gY => exact hplace_inv rfl w _ _ (inv_eq_of_mul_eq_one_right pauliY_mul_self).symm
  | gZ => exact hplace_inv rfl w _ _ (inv_eq_of_mul_eq_one_right pauliZ_mul_self).symm
  | gCNOT => exact hplace_inv rfl w _ _ (inv_eq_of_mul_eq_one_right cnot_mul_self).symm
  | gCZ => exact hplace_inv rfl w _ _ (inv_eq_of_mul_eq_one_right ctrlZ_mul_self).symm
  | gT => exact hplace_inv rfl w _ _ phaseTdg_eq_inv
  | gTdg => exact hplace_inv rfl w _ _ phaseT_eq_inv_phaseTdg

/-- Construct a placed 1-qubit elementary gate on wire `w`. -/
@[expose] def mk1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) : PlacedElemGate N :=
  ⟨g, ⟨fun _ ↦ w, fun i j _ ↦ by
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    exact Fin.ext (hi.trans hj.symm)⟩⟩

/-- Construct a placed 2-qubit elementary gate on distinct wires `w₀ ≠ w₁`. -/
@[expose] def mk2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    PlacedElemGate N :=
  ⟨g, ⟨fun i ↦ if i.val = 0 then w₀ else w₁, fun i j hij ↦ by
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · exact Fin.ext (hi0.trans hj0.symm)
    · simp only [hi0, hj1, ↓reduceIte, one_ne_zero] at hij; exact absurd hij hne
    · simp only [hi1, hj0, one_ne_zero, ↓reduceIte] at hij; exact absurd hij.symm hne
    · exact Fin.ext (hi1.trans hj1.symm)⟩⟩

/-- Underlying elementary gate of `mk1`. -/
@[simp]
theorem gate_mk1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (mk1 g hg w).gate = g := by rfl

/-- Wire of `mk1` at any index `i`. -/
@[simp]
theorem wires_mk1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) (i : Fin g.arity) :
    (mk1 g hg w).wires i = w := by rfl

/-- Underlying elementary gate of `mk2`. -/
@[simp]
theorem gate_mk2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (mk2 g hg w₀ w₁ hne).gate = g := by rfl

/-- First wire of `mk2` (`i.val = 0`). -/
@[simp]
theorem wires_mk2_zero {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁)
    (i : Fin g.arity) (hi : i.val = 0) :
    (mk2 g hg w₀ w₁ hne).wires i = w₀ := by
  change (if i.val = 0 then w₀ else w₁) = w₀
  simp [hi]

/-- Second wire of `mk2` (`i.val ≠ 0`). -/
@[simp]
theorem wires_mk2_one {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁)
    (i : Fin g.arity) (hi : i.val ≠ 0) :
    (mk2 g hg w₀ w₁ hne).wires i = w₁ := by
  change (if i.val = 0 then w₀ else w₁) = w₁
  simp [hi]

/-- Wire embedding evaluation of `mk2`. -/
theorem wires_mk2_apply {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁)
    (i : Fin g.arity) :
    (mk2 g hg w₀ w₁ hne).wires i = if i.val = 0 then w₀ else w₁ := by rfl

end PlacedElemGate

/-- A single parallel layer of pairwise wire-disjoint elementary Clifford or `T`/`T†` gates. -/
@[ext]
structure Layer (N : ℕ) where
  /-- `true` for a `T`/`T†` layer; `false` for a Clifford layer. -/
  isTLayer : Bool
  /-- The gates executed simultaneously in this layer. -/
  gates : List (PlacedElemGate N)
  /-- Every gate in the layer matches `isTLayer`. -/
  kind_ok : ∀ g ∈ gates, g.gate.isT = isTLayer
  /-- Gates in the layer act on pairwise disjoint qubit wires. -/
  disjoint : gates.Pairwise fun g₁ g₂ ↦ ∀ i j, g₁.wires i ≠ g₂.wires j

namespace Layer

/-- Underlying `Cslib.Quantum.Circuit` of a single layer. -/
noncomputable def toCircuit {N : ℕ} (L : Layer N) : Circuit N :=
  L.gates.map PlacedElemGate.toPlacedGate

/-- Unitary matrix of a single layer. -/
noncomputable def matrix {N : ℕ} (L : Layer N) : unitaryGroup (Fin N → Bool) ℂ :=
  Circuit.matrix L.toCircuit

/-- Singleton layer containing one elementary gate. -/
@[expose] def singleton {N : ℕ} (g : PlacedElemGate N) : Layer N where
  isTLayer := g.gate.isT
  gates := [g]
  kind_ok := by intro x hx; rw [List.mem_singleton.mp hx]
  disjoint := List.pairwise_singleton _ _

/-- Number of Clifford gates in a layer. -/
@[expose] def cliffordCount {N : ℕ} (L : Layer N) : ℕ :=
  if L.isTLayer then 0 else L.gates.length

/-- Number of `T`/`T†` gates in a layer. -/
@[expose] def tCount {N : ℕ} (L : Layer N) : ℕ :=
  if L.isTLayer then L.gates.length else 0

/-- Adjoint (inverse) of a parallel layer. -/
@[expose] def dagger {N : ℕ} (L : Layer N) : Layer N where
  isTLayer := L.isTLayer
  gates := L.gates.reverse.map PlacedElemGate.dagger
  kind_ok := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_reverse] at hg₀
    simpa [PlacedElemGate.dagger] using L.kind_ok g₀ hg₀
  disjoint := by
    rw [List.pairwise_map]
    refine List.pairwise_reverse.mpr (L.disjoint.imp ?_)
    intro a b hab i j
    exact fun h ↦ hab _ _ h.symm

/-- Map all wires in a layer through an embedding `Fin M ↪ Fin N`. -/
@[expose] def mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) : Layer N where
  isTLayer := L.isTLayer
  gates := L.gates.map (PlacedElemGate.mapWires e)
  kind_ok := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact L.kind_ok g₀ hg₀
  disjoint := by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun hab i j h ↦ hab i j (e.injective h)

/-- Merge two wire-disjoint layers of the same kind into a single parallel layer. -/
@[expose] def merge {N : ℕ} (L₁ L₂ : Layer N) (hk : L₁.isTLayer = L₂.isTLayer)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) : Layer N where
  isTLayer := L₁.isTLayer
  gates := L₁.gates ++ L₂.gates
  kind_ok := by
    intro g hg
    rcases List.mem_append.mp hg with h₁ | h₂
    · exact L₁.kind_ok g h₁
    · rw [hk]; exact L₂.kind_ok g h₂
  disjoint := List.pairwise_append.mpr ⟨L₁.disjoint, L₂.disjoint, hdisj⟩

/-- The unitary of `L.dagger` is `L.matrix⁻¹`. -/
theorem matrix_dagger {N : ℕ} (L : Layer N) : L.dagger.matrix = L.matrix⁻¹ := by
  have haux : ∀ gs : List (PlacedElemGate N),
      Circuit.matrix ((gs.reverse.map PlacedElemGate.dagger).map PlacedElemGate.toPlacedGate) =
      (Circuit.matrix (gs.map PlacedElemGate.toPlacedGate))⁻¹ := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, _root_.mul_inv_rev,
        ih, PlacedElemGate.matrix_dagger]
  exact haux L.gates

/-- Mapping wires commutes with `toCircuit`. -/
@[simp]
theorem toCircuit_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) :
    (L.mapWires e).toCircuit = Circuit.mapWires e L.toCircuit := by
  simp only [toCircuit, mapWires, Circuit.mapWires, List.map_map]
  rfl

/-- Unitary matrix of `L.mapWires e`. -/
theorem matrix_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) (y x : Fin N → Bool) :
    (L.mapWires e).matrix.1 y x =
      if AgreeOff e y x then L.matrix.1 (y ∘ e) (x ∘ e) else 0 := by
  rw [matrix, toCircuit_mapWires]
  exact Circuit.matrix_mapWires e L.toCircuit y x

/-- `dagger` preserves `cliffordCount`. -/
@[simp]
theorem cliffordCount_dagger {N : ℕ} (L : Layer N) : L.dagger.cliffordCount = L.cliffordCount := by
  simp [cliffordCount, dagger]

/-- `dagger` preserves `tCount`. -/
@[simp]
theorem tCount_dagger {N : ℕ} (L : Layer N) : L.dagger.tCount = L.tCount := by
  simp [tCount, dagger]

/-- `mapWires` preserves `cliffordCount`. -/
@[simp]
theorem cliffordCount_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) :
    (L.mapWires e).cliffordCount = L.cliffordCount := by
  simp [cliffordCount, mapWires]

/-- `mapWires` preserves `tCount`. -/
@[simp]
theorem tCount_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) :
    (L.mapWires e).tCount = L.tCount := by
  simp [tCount, mapWires]

/-- `merge` sums `cliffordCount`. -/
@[simp]
theorem cliffordCount_merge {N : ℕ} (L₁ L₂ : Layer N) (hk : L₁.isTLayer = L₂.isTLayer)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (L₁.merge L₂ hk hdisj).cliffordCount = L₁.cliffordCount + L₂.cliffordCount := by
  simp only [cliffordCount, merge, hk, List.length_append]
  split_ifs <;> simp

/-- `merge` sums `tCount`. -/
@[simp]
theorem tCount_merge {N : ℕ} (L₁ L₂ : Layer N) (hk : L₁.isTLayer = L₂.isTLayer)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (L₁.merge L₂ hk hdisj).tCount = L₁.tCount + L₂.tCount := by
  simp only [tCount, merge, hk, List.length_append]
  split_ifs <;> simp

/-- `merge` produces the sequential product of the two layer unitaries. -/
theorem matrix_merge {N : ℕ} (L₁ L₂ : Layer N) (hk : L₁.isTLayer = L₂.isTLayer)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (L₁.merge L₂ hk hdisj).matrix = L₂.matrix * L₁.matrix := by
  simp [matrix, toCircuit, merge]

/-- `isTLayer` field of a singleton layer. -/
@[simp]
theorem isTLayer_singleton {N : ℕ} (g : PlacedElemGate N) :
    (singleton g).isTLayer = g.gate.isT := by rfl

/-- `gates` field of a singleton layer. -/
@[simp]
theorem gates_singleton {N : ℕ} (g : PlacedElemGate N) :
    (singleton g).gates = [g] := by rfl

/-- `isTLayer` field of `Layer.mapWires`. -/
@[simp]
theorem isTLayer_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) :
    (L.mapWires e).isTLayer = L.isTLayer := by rfl

/-- `gates` field of `Layer.mapWires`. -/
@[simp]
theorem gates_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (L : Layer M) :
    (L.mapWires e).gates = L.gates.map (PlacedElemGate.mapWires e) := by rfl

/-- `isTLayer` field of `Layer.merge`. -/
@[simp]
theorem isTLayer_merge {N : ℕ} (L₁ L₂ : Layer N) (hk : L₁.isTLayer = L₂.isTLayer)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (L₁.merge L₂ hk hdisj).isTLayer = L₁.isTLayer := by rfl

/-- `gates` field of `Layer.merge`. -/
@[simp]
theorem gates_merge {N : ℕ} (L₁ L₂ : Layer N) (hk : L₁.isTLayer = L₂.isTLayer)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (L₁.merge L₂ hk hdisj).gates = L₁.gates ++ L₂.gates := by rfl

/-- `tCount` of a `T` layer equals its number of gates. -/
theorem tCount_of_isTLayer {N : ℕ} (L : Layer N) (h : L.isTLayer = true) :
    L.tCount = L.gates.length := by
  simp [tCount, h]

/-- `tCount` of a Clifford layer is `0`. -/
theorem tCount_of_not_isTLayer {N : ℕ} (L : Layer N) (h : L.isTLayer = false) :
    L.tCount = 0 := by
  simp [tCount, h]

/-- `cliffordCount` of a `T` layer is `0`. -/
theorem cliffordCount_of_isTLayer {N : ℕ} (L : Layer N) (h : L.isTLayer = true) :
    L.cliffordCount = 0 := by
  simp [cliffordCount, h]

/-- `cliffordCount` of a Clifford layer equals its number of gates. -/
theorem cliffordCount_of_not_isTLayer {N : ℕ} (L : Layer N) (h : L.isTLayer = false) :
    L.cliffordCount = L.gates.length := by
  simp [cliffordCount, h]

end Layer

/-- A layered Clifford+`T` quantum circuit on `N` qubits (with zero ancilla qubits beyond `N`). -/
@[ext]
structure LayeredCircuit (N : ℕ) where
  /-- The sequence of parallel Clifford or `T`/`T†` layers, applied first to last. -/
  layers : List (Layer N)

namespace LayeredCircuit

/-- Empty layered circuit (identity). -/
@[expose] def empty {N : ℕ} : LayeredCircuit N := ⟨[]⟩

/-- Sequential composition of two layered circuits. -/
@[expose] def append {N : ℕ} (C₁ C₂ : LayeredCircuit N) : LayeredCircuit N :=
  ⟨C₁.layers ++ C₂.layers⟩

instance {N : ℕ} : Append (LayeredCircuit N) := ⟨append⟩

/-- Prepend a single layer to a layered circuit. -/
@[expose] def cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) : LayeredCircuit N :=
  ⟨L :: C.layers⟩

/-- Flatten a layered circuit into a `Cslib.Quantum.Circuit`. -/
noncomputable def toCircuit {N : ℕ} (C : LayeredCircuit N) : Circuit N :=
  (C.layers.map Layer.toCircuit).flatten

/-- Unitary matrix implemented by a layered circuit. -/
noncomputable def matrix {N : ℕ} (C : LayeredCircuit N) : unitaryGroup (Fin N → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- Action of a layered circuit on `N`-qubit states. -/
noncomputable def eval {N : ℕ} (C : LayeredCircuit N) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  Circuit.eval C.toCircuit

/-- Total number of elementary Clifford gates in `C`. -/
@[expose] def cliffordCount {N : ℕ} (C : LayeredCircuit N) : ℕ :=
  (C.layers.map Layer.cliffordCount).sum

/-- Total number of `T` and `T†` gates in `C`. -/
@[expose] def tCount {N : ℕ} (C : LayeredCircuit N) : ℕ :=
  (C.layers.map Layer.tCount).sum

/-- Number of Clifford layers (Clifford-depth) in `C`. -/
@[expose] def cliffordDepth {N : ℕ} (C : LayeredCircuit N) : ℕ :=
  (C.layers.filter fun L ↦ !L.isTLayer).length

/-- Number of `T`/`T†` layers (`T`-depth) in `C`. -/
@[expose] def tDepth {N : ℕ} (C : LayeredCircuit N) : ℕ :=
  (C.layers.filter fun L ↦ L.isTLayer).length

/-- Total number of parallel layers in `C`. -/
@[expose] def depth {N : ℕ} (C : LayeredCircuit N) : ℕ :=
  C.layers.length

/-- Every flattened layered circuit lies over `cliffordTGateSet`. -/
theorem isOver_cliffordT {N : ℕ} (C : LayeredCircuit N) :
    Circuit.IsOver cliffordTGateSet C.toCircuit := by
  intro p hp
  simp only [toCircuit, List.mem_flatten, List.mem_map] at hp
  obtain ⟨c, ⟨L, _, rfl⟩, hpL⟩ := hp
  simp only [Layer.toCircuit, List.mem_map] at hpL
  obtain ⟨g, _, rfl⟩ := hpL
  exact ⟨g.gate, rfl⟩

/-- `toCircuit` of the empty layered circuit. -/
@[simp]
theorem toCircuit_empty {N : ℕ} : (empty : LayeredCircuit N).toCircuit = [] := by
  rfl

/-- `toCircuit` of `cons`. -/
@[simp]
theorem toCircuit_cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) :
    (cons L C).toCircuit = L.toCircuit ++ C.toCircuit := by
  rfl

/-- `toCircuit` of `++`. -/
@[simp]
theorem toCircuit_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) :
    (C₁ ++ C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit := by
  change ((C₁.layers ++ C₂.layers).map Layer.toCircuit).flatten = _
  simp [toCircuit]

/-- `matrix` of the empty layered circuit. -/
@[simp]
theorem matrix_empty {N : ℕ} : (empty : LayeredCircuit N).matrix = 1 := by
  rfl

/-- `matrix` of `cons`. -/
@[simp]
theorem matrix_cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) :
    (cons L C).matrix = C.matrix * L.matrix := by
  simp [matrix, Layer.matrix]

/-- `matrix` of `++`. -/
@[simp]
theorem matrix_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) :
    (C₁ ++ C₂).matrix = C₂.matrix * C₁.matrix := by
  simp [matrix]

/-- `eval` of `empty`. -/
@[simp]
theorem eval_empty {N : ℕ} (ψ : Qubits N) : (empty : LayeredCircuit N).eval ψ = ψ := by
  simp [eval]

/-- `eval` of `++`. -/
theorem eval_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) (ψ : Qubits N) :
    (C₁ ++ C₂).eval ψ = C₂.eval (C₁.eval ψ) := by
  simp [eval, Circuit.eval_append]

/-- Associativity of `++`. -/
theorem append_assoc {N : ℕ} (C₁ C₂ C₃ : LayeredCircuit N) :
    (C₁ ++ C₂) ++ C₃ = C₁ ++ (C₂ ++ C₃) := by
  ext1; exact List.append_assoc _ _ _

/-- `cliffordCount` of `empty`. -/
@[simp]
theorem cliffordCount_empty {N : ℕ} : (empty : LayeredCircuit N).cliffordCount = 0 := by rfl

/-- `tCount` of `empty`. -/
@[simp]
theorem tCount_empty {N : ℕ} : (empty : LayeredCircuit N).tCount = 0 := by rfl

/-- `cliffordDepth` of `empty`. -/
@[simp]
theorem cliffordDepth_empty {N : ℕ} : (empty : LayeredCircuit N).cliffordDepth = 0 := by rfl

/-- `tDepth` of `empty`. -/
@[simp]
theorem tDepth_empty {N : ℕ} : (empty : LayeredCircuit N).tDepth = 0 := by rfl

/-- `cliffordCount` of `++`. -/
@[simp]
theorem cliffordCount_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) :
    (C₁ ++ C₂).cliffordCount = C₁.cliffordCount + C₂.cliffordCount := by
  change ((C₁.layers ++ C₂.layers).map Layer.cliffordCount).sum = _
  simp [cliffordCount]

/-- `tCount` of `++`. -/
@[simp]
theorem tCount_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) :
    (C₁ ++ C₂).tCount = C₁.tCount + C₂.tCount := by
  change ((C₁.layers ++ C₂.layers).map Layer.tCount).sum = _
  simp [tCount]

/-- `cliffordDepth` of `++`. -/
@[simp]
theorem cliffordDepth_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) :
    (C₁ ++ C₂).cliffordDepth = C₁.cliffordDepth + C₂.cliffordDepth := by
  change ((C₁.layers ++ C₂.layers).filter _).length = _
  simp [cliffordDepth]

/-- `tDepth` of `++`. -/
@[simp]
theorem tDepth_append {N : ℕ} (C₁ C₂ : LayeredCircuit N) :
    (C₁ ++ C₂).tDepth = C₁.tDepth + C₂.tDepth := by
  change ((C₁.layers ++ C₂.layers).filter _).length = _
  simp [tDepth]

/-- `cliffordCount` of `cons`. -/
@[simp]
theorem cliffordCount_cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) :
    (cons L C).cliffordCount = L.cliffordCount + C.cliffordCount := by rfl

/-- `tCount` of `cons`. -/
@[simp]
theorem tCount_cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) :
    (cons L C).tCount = L.tCount + C.tCount := by rfl

/-- `cliffordDepth` of `cons`. -/
@[simp]
theorem cliffordDepth_cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) :
    (cons L C).cliffordDepth = (if !L.isTLayer then 1 else 0) + C.cliffordDepth := by
  cases h : L.isTLayer <;> simp [cliffordDepth, cons, h, Nat.add_comm]

/-- `tDepth` of `cons`. -/
@[simp]
theorem tDepth_cons {N : ℕ} (L : Layer N) (C : LayeredCircuit N) :
    (cons L C).tDepth = (if L.isTLayer then 1 else 0) + C.tDepth := by
  cases h : L.isTLayer <;> simp [tDepth, cons, h, Nat.add_comm]

/-- Total depth equals Clifford-depth plus `T`-depth. -/
theorem depth_eq_cliffordDepth_add_tDepth {N : ℕ} (C : LayeredCircuit N) :
    C.depth = C.cliffordDepth + C.tDepth := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    have hc : (⟨L :: ls⟩ : LayeredCircuit N) = cons L ⟨ls⟩ := rfl
    rw [hc, cliffordDepth_cons, tDepth_cons]
    change ls.length + 1 = _
    have hih : ls.length = (⟨ls⟩ : LayeredCircuit N).cliffordDepth +
        (⟨ls⟩ : LayeredCircuit N).tDepth := ih
    cases L.isTLayer <;> simp <;> omega

/-- Adjoint (inverse) of a layered circuit. -/
@[expose] def dagger {N : ℕ} (C : LayeredCircuit N) : LayeredCircuit N :=
  ⟨C.layers.reverse.map Layer.dagger⟩

private theorem dagger_cons_eq {N : ℕ} (L : Layer N) (ls : List (Layer N)) :
    (⟨L :: ls⟩ : LayeredCircuit N).dagger =
      (⟨ls⟩ : LayeredCircuit N).dagger ++ ⟨[L.dagger]⟩ := by
  ext1; change ((L :: ls).reverse.map Layer.dagger) = (ls.reverse.map Layer.dagger) ++ [L.dagger]
  simp

/-- The unitary of `C.dagger` is `C.matrix⁻¹`. -/
theorem matrix_dagger {N : ℕ} (C : LayeredCircuit N) : C.dagger.matrix = C.matrix⁻¹ := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => simp [dagger, matrix, toCircuit]
  | cons L ls ih =>
    have h2 : (⟨L :: ls⟩ : LayeredCircuit N) = cons L ⟨ls⟩ := rfl
    rw [dagger_cons_eq, matrix_append, h2, matrix_cons, _root_.mul_inv_rev, ih]
    have h3 : (⟨[L.dagger]⟩ : LayeredCircuit N).matrix = L.dagger.matrix := by
      simp [matrix, toCircuit, Layer.matrix]
    rw [h3, Layer.matrix_dagger]

/-- `dagger` preserves `cliffordCount`. -/
@[simp]
theorem cliffordCount_dagger {N : ℕ} (C : LayeredCircuit N) :
    C.dagger.cliffordCount = C.cliffordCount := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    rw [dagger_cons_eq, cliffordCount_append, ih]
    simp [cliffordCount, Nat.add_comm]

/-- `dagger` preserves `tCount`. -/
@[simp]
theorem tCount_dagger {N : ℕ} (C : LayeredCircuit N) : C.dagger.tCount = C.tCount := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    rw [dagger_cons_eq, tCount_append, ih]
    simp [tCount, Nat.add_comm]

/-- `dagger` preserves `cliffordDepth`. -/
@[simp]
theorem cliffordDepth_dagger {N : ℕ} (C : LayeredCircuit N) :
    C.dagger.cliffordDepth = C.cliffordDepth := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    have h2 : (⟨L :: ls⟩ : LayeredCircuit N) = cons L ⟨ls⟩ := rfl
    rw [dagger_cons_eq, cliffordDepth_append, ih, h2, cliffordDepth_cons]
    have h3 : (⟨[L.dagger]⟩ : LayeredCircuit N).cliffordDepth = if !L.isTLayer then 1 else 0 := by
      cases h : L.isTLayer <;> simp [cliffordDepth, Layer.dagger, h]
    rw [h3]; omega

/-- `dagger` preserves `tDepth`. -/
@[simp]
theorem tDepth_dagger {N : ℕ} (C : LayeredCircuit N) : C.dagger.tDepth = C.tDepth := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    have h2 : (⟨L :: ls⟩ : LayeredCircuit N) = cons L ⟨ls⟩ := rfl
    rw [dagger_cons_eq, tDepth_append, ih, h2, tDepth_cons]
    have h3 : (⟨[L.dagger]⟩ : LayeredCircuit N).tDepth = if L.isTLayer then 1 else 0 := by
      cases h : L.isTLayer <;> simp [tDepth, Layer.dagger, h]
    rw [h3]; omega

/-- Map every wire of a layered circuit along an embedding `Fin M ↪ Fin N`. -/
@[expose] def mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) : LayeredCircuit N :=
  ⟨C.layers.map (Layer.mapWires e)⟩

/-- `mapWires` commutes with `toCircuit`. -/
theorem toCircuit_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).toCircuit = Circuit.mapWires e C.toCircuit := by
  rcases C with ⟨ls⟩
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    have h1 : (⟨L :: ls⟩ : LayeredCircuit M).mapWires e =
        cons (L.mapWires e) ((⟨ls⟩ : LayeredCircuit M).mapWires e) := rfl
    have h2 : (⟨L :: ls⟩ : LayeredCircuit M) = cons L ⟨ls⟩ := rfl
    rw [h1, toCircuit_cons, h2, toCircuit_cons, ih]
    simp [Circuit.mapWires, Layer.toCircuit_mapWires]

/-- Matrix entries of `C.mapWires e`. -/
theorem matrix_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M)
    (y x : Fin N → Bool) :
    (C.mapWires e).matrix.1 y x =
      if AgreeOff e y x then C.matrix.1 (y ∘ e) (x ∘ e) else 0 := by
  rw [matrix, toCircuit_mapWires]
  exact Circuit.matrix_mapWires e C.toCircuit y x

/-- `mapWires` equals `Cslib.Quantum.place e` on the unitary matrix. -/
theorem matrix_mapWires_eq_place {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).matrix = place e C.matrix := by
  apply Subtype.ext
  ext y x
  rw [matrix_mapWires, place_apply]
  have hiff : AgreeOff e y x ↔ ∀ j, (¬∃ i, e i = j) → y j = x j := by
    simp [AgreeOff]
  rw [if_congr hiff rfl rfl]

/-- `mapWires` distributes over `++`. -/
@[simp]
theorem mapWires_append {M N : ℕ} (e : Fin M ↪ Fin N) (C₁ C₂ : LayeredCircuit M) :
    (C₁ ++ C₂).mapWires e = C₁.mapWires e ++ C₂.mapWires e := by
  ext1; exact List.map_append

/-- `mapWires` commutes with `dagger`. -/
theorem mapWires_dagger {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    C.dagger.mapWires e = (C.mapWires e).dagger := by
  ext1
  simp only [mapWires, dagger, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun L _ ↦ ?_
  ext1
  · rfl
  · simp only [Function.comp_apply, Layer.mapWires, Layer.dagger, List.map_reverse, List.map_map]
    congr 1

/-- `mapWires` preserves `cliffordCount`. -/
@[simp]
theorem cliffordCount_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).cliffordCount = C.cliffordCount := by
  simp only [cliffordCount, mapWires, List.map_map]
  congr 1; exact List.map_congr_left fun L _ ↦ Layer.cliffordCount_mapWires e L

/-- `mapWires` preserves `tCount`. -/
@[simp]
theorem tCount_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).tCount = C.tCount := by
  simp only [tCount, mapWires, List.map_map]
  congr 1; exact List.map_congr_left fun L _ ↦ Layer.tCount_mapWires e L

/-- `mapWires` preserves `cliffordDepth`. -/
@[simp]
theorem cliffordDepth_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).cliffordDepth = C.cliffordDepth := by
  simp [cliffordDepth, mapWires, Layer.mapWires, List.filter_map, Function.comp_def]

/-- `mapWires` preserves `tDepth`. -/
@[simp]
theorem tDepth_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).tDepth = C.tDepth := by
  simp [tDepth, mapWires, Layer.mapWires, List.filter_map, Function.comp_def]

/-- Single-gate layered circuit. -/
@[expose] def single {N : ℕ} (g : PlacedElemGate N) : LayeredCircuit N :=
  ⟨[Layer.singleton g]⟩

/-- Single 1-qubit gate layered circuit. -/
@[expose] def single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) : LayeredCircuit N :=
  single (PlacedElemGate.mk1 g hg w)

/-- Single 2-qubit gate layered circuit. -/
@[expose] def single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    LayeredCircuit N :=
  single (PlacedElemGate.mk2 g hg w₀ w₁ hne)

/-- `layers` of a single-gate layered circuit. -/
@[simp]
theorem layers_single {N : ℕ} (g : PlacedElemGate N) :
    (single g).layers = [Layer.singleton g] := by rfl

/-- `layers` of a single 1-qubit gate layered circuit. -/
@[simp]
theorem layers_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (single1 g hg w).layers = [Layer.singleton (PlacedElemGate.mk1 g hg w)] := by rfl

/-- `layers` of a single 2-qubit gate layered circuit. -/
@[simp]
theorem layers_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (single2 g hg w₀ w₁ hne).layers = [Layer.singleton (PlacedElemGate.mk2 g hg w₀ w₁ hne)] := by
  rfl

/-- `layers` of `LayeredCircuit.mapWires`. -/
@[simp]
theorem layers_mapWires {M N : ℕ} (e : Fin M ↪ Fin N) (C : LayeredCircuit M) :
    (C.mapWires e).layers = C.layers.map (Layer.mapWires e) := by rfl

/-- Underlying circuit of `single1`. -/
theorem toCircuit_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (single1 g hg w).toCircuit = [(PlacedElemGate.mk1 g hg w).toPlacedGate] := by
  simp [single1, single, toCircuit, Layer.toCircuit, Layer.singleton]

/-- Underlying circuit of `single2`. -/
theorem toCircuit_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) :
    (single2 g hg w₀ w₁ hne).toCircuit = [(PlacedElemGate.mk2 g hg w₀ w₁ hne).toPlacedGate] := by
  simp [single2, single, toCircuit, Layer.toCircuit, Layer.singleton]

/-- `tCount` of a singleton-layer circuit. -/
theorem tCount_singleton_layer {N : ℕ} (L : Layer N) :
    (⟨[L]⟩ : LayeredCircuit N).tCount = L.tCount := by
  simp [tCount]

/-- `tDepth` of a singleton-layer circuit. -/
theorem tDepth_singleton_layer {N : ℕ} (L : Layer N) :
    (⟨[L]⟩ : LayeredCircuit N).tDepth = if L.isTLayer then 1 else 0 := by
  cases h : L.isTLayer <;> simp [tDepth, h]

/-- `cliffordCount` of a singleton-layer circuit. -/
theorem cliffordCount_singleton_layer {N : ℕ} (L : Layer N) :
    (⟨[L]⟩ : LayeredCircuit N).cliffordCount = L.cliffordCount := by
  simp [cliffordCount]

/-- `cliffordDepth` of a singleton-layer circuit. -/
theorem cliffordDepth_singleton_layer {N : ℕ} (L : Layer N) :
    (⟨[L]⟩ : LayeredCircuit N).cliffordDepth = if L.isTLayer then 0 else 1 := by
  cases h : L.isTLayer <;> simp [cliffordDepth, h]

/-- `T`-count of a single 1-qubit gate circuit. -/
theorem tCount_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (single1 g hg w).tCount = if g.isT then 1 else 0 := by
  cases hg' : g.isT <;>
    simp [single1, single, tCount, Layer.singleton, Layer.tCount, PlacedElemGate.mk1, hg']

/-- `T`-depth of a single 1-qubit gate circuit. -/
theorem tDepth_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (single1 g hg w).tDepth = if g.isT then 1 else 0 := by
  cases hg' : g.isT <;>
    simp [single1, single, tDepth, Layer.singleton, PlacedElemGate.mk1, hg']

/-- Clifford-count of a single 1-qubit gate circuit. -/
theorem cliffordCount_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (single1 g hg w).cliffordCount = if g.isT then 0 else 1 := by
  cases hg' : g.isT <;>
    simp [single1, single, cliffordCount, Layer.singleton, Layer.cliffordCount,
      PlacedElemGate.mk1, hg']

/-- Clifford-depth of a single 1-qubit gate circuit. -/
theorem cliffordDepth_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (single1 g hg w).cliffordDepth = if g.isT then 0 else 1 := by
  cases hg' : g.isT <;>
    simp [single1, single, cliffordDepth, Layer.singleton, PlacedElemGate.mk1, hg']

/-- `T`-count of a single 2-qubit gate circuit. -/
theorem tCount_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (single2 g hg w₀ w₁ hne).tCount = if g.isT then 1 else 0 := by
  cases hg' : g.isT <;>
    simp [single2, single, tCount, Layer.singleton, Layer.tCount, PlacedElemGate.mk2, hg']

/-- `T`-depth of a single 2-qubit gate circuit. -/
theorem tDepth_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (single2 g hg w₀ w₁ hne).tDepth = if g.isT then 1 else 0 := by
  cases hg' : g.isT <;>
    simp [single2, single, tDepth, Layer.singleton, PlacedElemGate.mk2, hg']

/-- Clifford-count of a single 2-qubit gate circuit. -/
theorem cliffordCount_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) :
    (single2 g hg w₀ w₁ hne).cliffordCount = if g.isT then 0 else 1 := by
  cases hg' : g.isT <;>
    simp [single2, single, cliffordCount, Layer.singleton, Layer.cliffordCount,
      PlacedElemGate.mk2, hg']

/-- Clifford-depth of a single 2-qubit gate circuit. -/
theorem cliffordDepth_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N)
    (hne : w₀ ≠ w₁) :
    (single2 g hg w₀ w₁ hne).cliffordDepth = if g.isT then 0 else 1 := by
  cases hg' : g.isT <;>
    simp [single2, single, cliffordDepth, Layer.singleton, PlacedElemGate.mk2, hg']

/-- Concatenation of a list of layered circuits. -/
def concat {N : ℕ} : List (LayeredCircuit N) → LayeredCircuit N
  | [] => empty
  | C :: Cs => C ++ concat Cs

/-- `concat` of the empty list is `empty`. -/
@[simp]
theorem concat_nil {N : ℕ} : (concat ([] : List (LayeredCircuit N))) = empty := by rfl

/-- `concat` of `C :: Cs` is `C ++ concat Cs`. -/
@[simp]
theorem concat_cons {N : ℕ} (C : LayeredCircuit N) (Cs : List (LayeredCircuit N)) :
    concat (C :: Cs) = C ++ concat Cs := by rfl

/-- `matrix` of `concat []`. -/
theorem matrix_concat_nil {N : ℕ} :
    (concat ([] : List (LayeredCircuit N))).matrix = 1 := by rfl

/-- `matrix` of `concat`. -/
theorem matrix_concat_cons {N : ℕ} (C : LayeredCircuit N) (Cs : List (LayeredCircuit N)) :
    (concat (C :: Cs)).matrix = (concat Cs).matrix * C.matrix :=
  matrix_append C (concat Cs)

/-- `eval` of `concat []`. -/
theorem eval_concat_nil {N : ℕ} (ψ : Qubits N) :
    (concat ([] : List (LayeredCircuit N))).eval ψ = ψ :=
  eval_empty ψ

/-- `eval` of `concat (C :: Cs)`. -/
theorem eval_concat_cons {N : ℕ} (C : LayeredCircuit N) (Cs : List (LayeredCircuit N))
    (ψ : Qubits N) :
    (concat (C :: Cs)).eval ψ = (concat Cs).eval (C.eval ψ) :=
  eval_append C (concat Cs) ψ

/-- `cliffordCount` of `concat`. -/
theorem cliffordCount_concat {N : ℕ} (Cs : List (LayeredCircuit N)) :
    (concat Cs).cliffordCount = (Cs.map cliffordCount).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => simp [concat, ih]

/-- `tCount` of `concat`. -/
theorem tCount_concat {N : ℕ} (Cs : List (LayeredCircuit N)) :
    (concat Cs).tCount = (Cs.map tCount).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => simp [concat, ih]

/-- `cliffordDepth` of `concat`. -/
theorem cliffordDepth_concat {N : ℕ} (Cs : List (LayeredCircuit N)) :
    (concat Cs).cliffordDepth = (Cs.map cliffordDepth).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => simp [concat, ih]

/-- `tDepth` of `concat`. -/
theorem tDepth_concat {N : ℕ} (Cs : List (LayeredCircuit N)) :
    (concat Cs).tDepth = (Cs.map tDepth).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih => simp [concat, ih]

/-- `eval` agrees with `unitaryEquiv` of `matrix`. -/
theorem eval_eq_unitaryEquiv {N : ℕ} (C : LayeredCircuit N) :
    C.eval = unitaryEquiv C.matrix := by rfl

/-- Amplitude of `C.eval (ket x)` at `y` is the `(y, x)` matrix entry of `C.matrix`. -/
theorem eval_ket_apply {N : ℕ} (C : LayeredCircuit N) (x y : Fin N → Bool) :
    (C.eval (ket x)).ofLp y = C.matrix.1 y x :=
  Circuit.eval_ket_apply C.toCircuit x y

/-- `matrix` equals `Circuit.matrix` of `toCircuit`. -/
theorem matrix_eq_circuit_matrix {N : ℕ} (C : LayeredCircuit N) :
    C.matrix = Circuit.matrix C.toCircuit := by rfl

/-- `toCircuit` of a circuit is the flattened list of layer circuits. -/
theorem toCircuit_eq_flatten {N : ℕ} (C : LayeredCircuit N) :
    C.toCircuit = (C.layers.map Layer.toCircuit).flatten := by rfl

/-- `toCircuit` of a singleton-layer circuit equals `L.toCircuit`. -/
@[simp]
theorem toCircuit_singleton_layer {N : ℕ} (L : Layer N) :
    (⟨[L]⟩ : LayeredCircuit N).toCircuit = L.toCircuit := by
  simp [toCircuit]

/-- `matrix` of a singleton-layer circuit equals `L.matrix`. -/
@[simp]
theorem matrix_singleton_layer {N : ℕ} (L : Layer N) :
    (⟨[L]⟩ : LayeredCircuit N).matrix = L.matrix := by
  simp [matrix, Layer.matrix]

/-- `matrix` of a single-gate circuit equals the gate's placed unitary matrix. -/
theorem matrix_single {N : ℕ} (g : PlacedElemGate N) :
    (single g).matrix = g.toPlacedGate.matrix := by
  simp [single, Layer.matrix, Layer.toCircuit, Layer.singleton]

end LayeredCircuit

/-- `Layer.toCircuit` maps `PlacedElemGate.toPlacedGate` across `L.gates`. -/
theorem Layer.toCircuit_eq_map {N : ℕ} (L : Layer N) :
    L.toCircuit = L.gates.map PlacedElemGate.toPlacedGate := by rfl

/-- `Layer.matrix` equals `Circuit.matrix L.toCircuit`. -/
theorem Layer.matrix_eq_circuit_matrix {N : ℕ} (L : Layer N) :
    L.matrix = Circuit.matrix L.toCircuit := by rfl

/-- `PlacedElemGate.toPlacedGate` preserves gate arity, unitary, and wire embedding. -/
theorem PlacedElemGate.toPlacedGate_eq {N : ℕ} (g : PlacedElemGate N) :
    g.toPlacedGate = ⟨g.gate.arity, g.gate.toGate, g.wires⟩ := by rfl

/-- Equation lemmas for `ElemGate.toGate` on constructors. -/
@[simp] theorem ElemGate.toGate_gH : ElemGate.gH.toGate = Gate.hadamard := by rfl
/-- Equation lemma for `ElemGate.gS.toGate`. -/
@[simp] theorem ElemGate.toGate_gS : ElemGate.gS.toGate = phaseS := by rfl
/-- Equation lemma for `ElemGate.gSdg.toGate`. -/
@[simp] theorem ElemGate.toGate_gSdg : ElemGate.gSdg.toGate = phaseSdg := by rfl
/-- Equation lemma for `ElemGate.gX.toGate`. -/
@[simp] theorem ElemGate.toGate_gX : ElemGate.gX.toGate = Gate.not := by rfl
/-- Equation lemma for `ElemGate.gY.toGate`. -/
@[simp] theorem ElemGate.toGate_gY : ElemGate.gY.toGate = pauliY := by rfl
/-- Equation lemma for `ElemGate.gZ.toGate`. -/
@[simp] theorem ElemGate.toGate_gZ : ElemGate.gZ.toGate = Gate.pauliZ := by rfl
/-- Equation lemma for `ElemGate.gCNOT.toGate`. -/
@[simp] theorem ElemGate.toGate_gCNOT : ElemGate.gCNOT.toGate = Gate.cnot := by rfl
/-- Equation lemma for `ElemGate.gCZ.toGate`. -/
@[simp] theorem ElemGate.toGate_gCZ : ElemGate.gCZ.toGate = ctrlZ := by rfl
/-- Equation lemma for `ElemGate.gT.toGate`. -/
@[simp] theorem ElemGate.toGate_gT : ElemGate.gT.toGate = Gate.phaseT := by rfl
/-- Equation lemma for `ElemGate.gTdg.toGate`. -/
@[simp] theorem ElemGate.toGate_gTdg : ElemGate.gTdg.toGate = phaseTdg := by rfl

end Papers.arxiv_2004_04170
