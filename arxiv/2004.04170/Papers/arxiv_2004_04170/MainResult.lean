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

public import Papers.arxiv_2004_04170.SelectCircuit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Result, Asymptotic Scaling, and Concrete Hamiltonian Witnesses (§1 & §2.3)

This module proves the headline theorem `selectH_main_result` of Wan (`arXiv:2004.04170`),
establishes the asymptotic `Asymptotics.IsBigO` scaling theorems for fixed `k` (`O(n)` `T`- and
Clifford-count, `O(log n)` `T`-depth, `O((log n)^2)` Clifford-depth), and exhibits concrete
non-degenerate `n = 4, k = 2` and `n = 6, k = 4` fermionic Hamiltonian witnesses.

## Main results

* `Papers.arxiv_2004_04170.selectH_main_result`: Main Result combining CAR LCU decomposition,
  ancilla-free Clifford+`T` circuit realization of `Select(H)`, and exact resource counts.
* `Papers.arxiv_2004_04170.selectKCircuit_tCount_isBigO`,
  `Papers.arxiv_2004_04170.selectKCircuit_cliffordCount_isBigO`,
  `Papers.arxiv_2004_04170.selectKCircuit_tDepth_isBigO`,
  `Papers.arxiv_2004_04170.selectKCircuit_cliffordDepth_isBigO`: asymptotic scaling theorems.
* `Papers.arxiv_2004_04170.witness_quadratic_hamiltonian`,
  `Papers.arxiv_2004_04170.witness_quartic_hamiltonian`: non-degenerate `k = 2` and `k = 4`
  witnesses instantiating `selectH_main_result`.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset Asymptotics Filter

/-! ### Main Result (Abstract / Section 1 & Section 2.3) -/

/-- **Main Result (Wan, arXiv:2004.04170, Section 1 & Section 2.3)**:
For every `n > 0`, `k : ℕ`, and Hermitian even-degree `k`-spin-orbital fermionic Hamiltonian
`H : FermionicHamiltonian n k`, there exist a nonnegative LCU decomposition
`H = ∑_j α_j T_j` into canonical fermionic Pauli-string unitaries (`α_j ≥ 0`) and a unitary map
`H_sel` on the `selectKRegWidth n k`-qubit selection register such that:
1. `H_sel (encodeCanonicalTerm T) = T.toUnitary` for every term `T` in the decomposition;
2. the ancilla-free Clifford+`T` circuit `selectKCircuit n k` on `selectKRegWidth n k + n` qubits
   implements `selectUnitary H_sel` on every computational basis state
   `|encodeCanonicalTerm T⟩ ⊗ |φ⟩`;
3. `selectKCircuit n k` has exact `T`-count `(48 ⌊k / 2⌋ + 8 k)(n - 1) + 28 ⌊k / 2⌋`,
   exact `T`-depth `(48 ⌊k / 2⌋ + 8 k) ⌈log₂ n⌉ + 16 ⌊k / 2⌋`,
   `O(k n)` Clifford-count, and `O(k ⌈log₂ n⌉^2)` Clifford-depth. -/
theorem selectH_main_result {n k : ℕ} (hn : 0 < n) (H : FermionicHamiltonian n k) :
    ∃ (terms : List (ℝ × CanonicalFermionicPauliTerm n k))
      (H_sel : (Fin (selectKRegWidth n k) → Bool) → unitaryGroup (Fin n → Bool) ℂ),
      (∀ t ∈ terms, 0 ≤ t.1) ∧
      H.toMatrix = (terms.map fun t ↦ (t.1 : ℂ) • t.2.toUnitary.1).sum ∧
      (∀ t ∈ terms, H_sel (encodeCanonicalTerm t.2) = t.2.toUnitary) ∧
      (∀ t ∈ terms, ∀ φ : Fin n → Bool,
        (selectKCircuit n k).eval (ket (Fin.append (encodeCanonicalTerm t.2) φ)) =
          unitaryEquiv (selectUnitary H_sel) (ket (Fin.append (encodeCanonicalTerm t.2) φ))) ∧
      (selectKCircuit n k).tCount = (48 * (k / 2) + 8 * k) * (n - 1) + 28 * (k / 2) ∧
      (selectKCircuit n k).tDepth = (48 * (k / 2) + 8 * k) * Nat.clog 2 n + 16 * (k / 2) ∧
      (selectKCircuit n k).cliffordCount ≤
        (264 * (k / 2) + 44 * k) * (n - 1) + 12 * (k / 2) * n + 4 * n + 32 * (k / 2) + k + 1 ∧
      (selectKCircuit n k).cliffordDepth ≤
        (6 * (k / 2) + k) * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) +
          4 * Nat.clog 2 n + 44 * (k / 2) + k + 1 := by
  classical
  obtain ⟨terms, hnonneg, hdecomp⟩ := fermionicHamiltonian_lcu_decomp H
  have henc_inj : ∀ T₁ T₂ : CanonicalFermionicPauliTerm n k,
      encodeCanonicalTerm T₁ = encodeCanonicalTerm T₂ → T₁.toUnitary = T₂.toUnitary := by
    intro T₁ T₂ heq
    apply unitary_eq_of_eval_ket
    intro φ
    have h1 := selectKCircuit_eval_canonicalTerm hn T₁ φ (fun _ ↦ T₁.toUnitary) rfl
    have h2 := selectKCircuit_eval_canonicalTerm hn T₂ φ (fun _ ↦ T₂.toUnitary) rfl
    rw [heq] at h1
    have h3 : unitaryEquiv (selectUnitary (fun _ ↦ T₁.toUnitary))
        (ket (Fin.append (encodeCanonicalTerm T₂) φ)) =
        unitaryEquiv (selectUnitary (fun _ ↦ T₂.toUnitary))
          (ket (Fin.append (encodeCanonicalTerm T₂) φ)) := h1.symm.trans h2
    ext y
    have h3y := congrArg (fun v : Qubits (selectKRegWidth n k + n) ↦
      v.ofLp (Fin.append (encodeCanonicalTerm T₂) y)) h3
    rw [selectUnitary_eval_ket, selectUnitary_eval_ket] at h3y
    have hL : (fun i : Fin (selectKRegWidth n k) ↦
        Fin.append (encodeCanonicalTerm T₂) y (Fin.castAdd n i)) = encodeCanonicalTerm T₂ :=
      funext fun i ↦ Fin.append_left _ _ i
    have hR : (fun j : Fin n ↦ Fin.append (encodeCanonicalTerm T₂) y
        (Fin.natAdd (selectKRegWidth n k) j)) = y :=
      funext fun j ↦ Fin.append_right _ _ j
    rw [hL, hR, ite_eq_left rfl, ite_eq_left rfl] at h3y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact h3y
  let H_sel : (Fin (selectKRegWidth n k) → Bool) → unitaryGroup (Fin n → Bool) ℂ :=
    fun ℓ ↦ if h : ∃ T : CanonicalFermionicPauliTerm n k, encodeCanonicalTerm T = ℓ
            then h.choose.toUnitary else 1
  have hH_sel : ∀ T : CanonicalFermionicPauliTerm n k,
      H_sel (encodeCanonicalTerm T) = T.toUnitary := by
    intro T
    have hex : ∃ T' : CanonicalFermionicPauliTerm n k,
        encodeCanonicalTerm T' = encodeCanonicalTerm T := ⟨T, rfl⟩
    dsimp only [H_sel]
    rw [dite_eq_left hex]
    exact henc_inj hex.choose T hex.choose_spec
  have hc := selectKCircuit_costs n k
  exact ⟨terms, H_sel, hnonneg, hdecomp, fun t _ ↦ hH_sel t.2,
    fun t _ φ ↦ selectKCircuit_eval_canonicalTerm hn t.2 φ H_sel (hH_sel t.2),
    hc.1 hn, hc.2.1 hn, hc.2.2.1, hc.2.2.2⟩

/-! ### Asymptotic `IsBigO` scaling theorems for fixed `k` (§1 & §2.3) -/

private lemma clog_le_const_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have h1 := Nat.clog_le_two_mul_logb (b := 2) (n := n) (by norm_num) hn
  rw [Real.logb, Nat.cast_ofNat] at h1
  calc (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := h1
    _ = (2 / Real.log 2) * Real.log (n : ℝ) := by ring

/-- For fixed `k`, `selectKCircuit n k` has `T`-count `O(n)` as `n → ∞`. -/
theorem selectKCircuit_tCount_isBigO (k : ℕ) :
    (fun n : ℕ ↦ ((selectKCircuit n k).tCount : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigO_iff]
  let A : ℕ := 48 * (k / 2) + 8 * k
  let B : ℕ := 28 * (k / 2)
  refine ⟨((A + B : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnat : (selectKCircuit n k).tCount ≤ (A + B) * n := by
    have hc := (selectKCircuit_costs n k).1 (by omega)
    have h1 : A * (n - 1) ≤ A * n := Nat.mul_le_mul_left A (Nat.sub_le n 1)
    have h2 : B ≤ B * n := Nat.le_mul_of_pos_right B (by omega)
    have h3 : A * n + B * n = (A + B) * n := (Nat.add_mul A B n).symm
    dsimp only [A, B] at h1 h2 h3 ⊢
    omega
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hnat

/-- For fixed `k`, `selectKCircuit n k` has Clifford-count `O(n)` as `n → ∞`. -/
theorem selectKCircuit_cliffordCount_isBigO (k : ℕ) :
    (fun n : ℕ ↦ ((selectKCircuit n k).cliffordCount : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigO_iff]
  let A : ℕ := 264 * (k / 2) + 44 * k
  let B : ℕ := 12 * (k / 2) + 4
  let C : ℕ := 32 * (k / 2) + k + 1
  refine ⟨((A + B + C : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnat : (selectKCircuit n k).cliffordCount ≤ (A + B + C) * n := by
    have hc := (selectKCircuit_costs n k).2.2.1
    have h1 : A * (n - 1) ≤ A * n := Nat.mul_le_mul_left A (Nat.sub_le n 1)
    have h2 : C ≤ C * n := Nat.le_mul_of_pos_right C (by omega)
    have h3 : A * n + 12 * (k / 2) * n + 4 * n + C * n = (A + B + C) * n := by
      dsimp only [B]; ring
    dsimp only [A, B, C] at h1 h2 h3 ⊢
    omega
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hnat

/-- For fixed `k`, `selectKCircuit n k` has `T`-depth `O(log n)` as `n → ∞`. -/
theorem selectKCircuit_tDepth_isBigO (k : ℕ) :
    (fun n : ℕ ↦ ((selectKCircuit n k).tDepth : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := ((48 * (k / 2) + 8 * k : ℕ) : ℝ)
  let B : ℝ := ((16 * (k / 2) : ℕ) : ℝ)
  refine ⟨A * (2 / Real.log 2) + B * (1 / Real.log 2), ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hc := (selectKCircuit_costs n k).2.1 (by omega)
  have hclog := clog_le_const_mul_log hn
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := le_of_lt (lt_of_lt_of_le hlog2 hlog_ge)
  rw [hc, Real.norm_natCast, Real.norm_of_nonneg hlog_pos]
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have h1 : A * (Nat.clog 2 n : ℝ) ≤ A * ((2 / Real.log 2) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hclog hA
  have h1le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
    rw [one_div_mul_eq_div]; exact (one_le_div hlog2).mpr hlog_ge
  have h2 : B ≤ B * ((1 / Real.log 2) * Real.log (n : ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1le hB
  have hcast : (((48 * (k / 2) + 8 * k) * Nat.clog 2 n + 16 * (k / 2) : ℕ) : ℝ) =
      A * (Nat.clog 2 n : ℝ) + B := by
    dsimp only [A, B]; push_cast; rfl
  rw [hcast]
  linarith [show (A * (2 / Real.log 2) + B * (1 / Real.log 2)) * Real.log (n : ℝ) =
    A * ((2 / Real.log 2) * Real.log (n : ℝ)) + B * ((1 / Real.log 2) * Real.log (n : ℝ)) by ring]

/-- For fixed `k`, `selectKCircuit n k` has Clifford-depth `O((log n)^2)` as `n → ∞`. -/
theorem selectKCircuit_cliffordDepth_isBigO (k : ℕ) :
    (fun n : ℕ ↦ ((selectKCircuit n k).cliffordDepth : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) := by
  rw [isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₀ : ℝ := 2 / Real.log 2
  let c₁ : ℝ := 1 / Real.log 2
  let K : ℝ := ((6 * (k / 2) + k : ℕ) : ℝ)
  let L : ℝ := ((44 * (k / 2) + k + 1 : ℕ) : ℝ)
  refine ⟨4 * K * c₀ ^ 2 + (42 * K + 4) * (c₀ * c₁) + L * c₁ ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hc : ((selectKCircuit n k).cliffordDepth : ℝ) ≤
      (((6 * (k / 2) + k) * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) +
        4 * Nat.clog 2 n + 44 * (k / 2) + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (selectKCircuit_costs n k).2.2.2
  have hclog := clog_le_const_mul_log hn
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_ge
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg _)]
  have h1le : (1 : ℝ) ≤ c₁ * Real.log (n : ℝ) := by
    dsimp only [c₁]; rw [one_div_mul_eq_div]; exact (one_le_div hlog2).mpr hlog_ge
  have hc0_nonneg : 0 ≤ c₀ := div_nonneg (by norm_num) (le_of_lt hlog2)
  have hclog_sq : (Nat.clog 2 n : ℝ) ^ 2 ≤ c₀ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have hmul := mul_self_le_mul_self (Nat.cast_nonneg _) hclog
    linarith [show (c₀ * Real.log (n : ℝ)) * (c₀ * Real.log (n : ℝ)) =
      c₀ ^ 2 * (Real.log (n : ℝ)) ^ 2 by ring,
      show (Nat.clog 2 n : ℝ) * (Nat.clog 2 n : ℝ) = (Nat.clog 2 n : ℝ) ^ 2 by ring]
  have hclog_lin : (Nat.clog 2 n : ℝ) ≤ c₀ * c₁ * (Real.log (n : ℝ)) ^ 2 := by
    calc (Nat.clog 2 n : ℝ) ≤ c₀ * Real.log (n : ℝ) := hclog
      _ = (c₀ * Real.log (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (c₀ * Real.log (n : ℝ)) * (c₁ * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1le (mul_nonneg hc0_nonneg (le_of_lt hlog_pos))
      _ = c₀ * c₁ * (Real.log (n : ℝ)) ^ 2 := by ring
  have hconst_sq : (1 : ℝ) ≤ c₁ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have hmul := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) h1le
    linarith [show (c₁ * Real.log (n : ℝ)) * (c₁ * Real.log (n : ℝ)) =
      c₁ ^ 2 * (Real.log (n : ℝ)) ^ 2 by ring]
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have ht1 : 4 * K * (Nat.clog 2 n : ℝ) ^ 2 ≤ 4 * K * (c₀ ^ 2 * (Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hclog_sq (by linarith)
  have ht2 : (42 * K + 4) * (Nat.clog 2 n : ℝ) ≤
      (42 * K + 4) * (c₀ * c₁ * (Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hclog_lin (by linarith)
  have ht3 : L * 1 ≤ L * (c₁ ^ 2 * (Real.log (n : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hconst_sq hL
  have hcast :
      (((6 * (k / 2) + k) * ((42 + 4 * Nat.clog 2 n) * Nat.clog 2 n) +
        4 * Nat.clog 2 n + 44 * (k / 2) + k + 1 : ℕ) : ℝ) =
      4 * K * (Nat.clog 2 n : ℝ) ^ 2 + (42 * K + 4) * (Nat.clog 2 n : ℝ) + L * 1 := by
    dsimp only [K, L]; push_cast; ring
  have hrhs :
      (4 * K * c₀ ^ 2 + (42 * K + 4) * (c₀ * c₁) + L * c₁ ^ 2) * (Real.log (n : ℝ)) ^ 2 =
      4 * K * (c₀ ^ 2 * (Real.log (n : ℝ)) ^ 2) +
        (42 * K + 4) * (c₀ * c₁ * (Real.log (n : ℝ)) ^ 2) +
        L * (c₁ ^ 2 * (Real.log (n : ℝ)) ^ 2) := by ring
  linarith

/-! ### Non-degenerate joint non-vacuity witnesses (`k = 2` and `k = 4`) -/

private lemma mul_pauliXMat_entry {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (q : Fin n)
    (y x : Fin n → Bool) :
    (A * pauliXMat n q) y x = A y (Function.update x q (!x q)) := by
  rw [Matrix.mul_apply]
  simp only [pauliXMat_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma mul_pauliYMat_entry {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (q : Fin n)
    (y x : Fin n → Bool) :
    (A * pauliYMat n q) y x =
      (if x q then -Complex.I else Complex.I) * A y (Function.update x q (!x q)) := by
  rw [Matrix.mul_apply]
  cases hx : x q <;>
    simp [pauliYMat_apply, hx, mul_comm]

private lemma mul_pauliZMat_entry {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (q : Fin n)
    (y x : Fin n → Bool) :
    (A * pauliZMat n q) y x = (if x q then (-1 : ℂ) else 1) * A y x := by
  rw [Matrix.mul_apply]
  simp only [pauliZMat_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_comm]

private lemma zStringMat_mul_entry {n : ℕ} (p q : Fin n)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y x : Fin n → Bool) :
    (zStringMat n p q * A) y x =
      (if p < q then if rangeXor y (p.val + 1) q.val then (-1 : ℂ) else 1 else 1) * A y x := by
  rw [Matrix.mul_apply]
  simp only [zStringMat_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Non-degenerate quadratic (`n = 4, k = 2`) hopping Hamiltonian witness
`H = a₀† a₂ + a₂† a₀`: verifies `H.toMatrix ≠ 0` and instantiates `selectH_main_result` with
exact `T`-count `220` and exact `T`-depth `144`. -/
theorem witness_quadratic_hamiltonian :
    ∃ H : FermionicHamiltonian 4 2,
      H.toMatrix ≠ 0 ∧
      ∃ (terms : List (ℝ × CanonicalFermionicPauliTerm 4 2))
        (H_sel : (Fin (selectKRegWidth 4 2) → Bool) → unitaryGroup (Fin 4 → Bool) ℂ),
        (∀ t ∈ terms, 0 ≤ t.1) ∧
        H.toMatrix = (terms.map fun t ↦ (t.1 : ℂ) • t.2.toUnitary.1).sum ∧
        (∀ t ∈ terms, ∀ φ : Fin 4 → Bool,
          (selectKCircuit 4 2).eval (ket (Fin.append (encodeCanonicalTerm t.2) φ)) =
            unitaryEquiv (selectUnitary H_sel) (ket (Fin.append (encodeCanonicalTerm t.2) φ))) ∧
        (selectKCircuit 4 2).tCount = 220 ∧
        (selectKCircuit 4 2).tDepth = 144 := by
  let m₁ : FermionMonomial 4 := [.create 0, .annihilate 2]
  let m₂ : FermionMonomial 4 := [.create 2, .annihilate 0]
  have hstar : star (m₁.toMatrix + m₂.toMatrix) = m₁.toMatrix + m₂.toMatrix := by
    simp only [m₁, m₂, FermionMonomial.toMatrix_cons, FermionMonomial.toMatrix_nil,
      FermionOp.toMatrix_create, FermionOp.toMatrix_annihilate, mul_one, star_add, star_mul,
      star_jwCreate, star_jwAnnihilate, add_comm]
  let H : FermionicHamiltonian 4 2 :=
    { terms := [(1, m₁), (1, m₂)]
      even_degree := by intro t ht; rcases List.mem_cons.mp ht with rfl | ht
                        · simp [m₁]
                        · rcases List.mem_singleton.mp ht with rfl; simp [m₂]
      max_sites := by intro t ht; rcases List.mem_cons.mp ht with rfl | ht
                      · rw [FermionMonomial.sites_eq]
                        simp only [m₁, List.map_cons, List.map_nil, FermionOp.site_create,
                          FermionOp.site_annihilate]; decide
                      · rcases List.mem_singleton.mp ht with rfl
                        rw [FermionMonomial.sites_eq]
                        simp only [m₂, List.map_cons, List.map_nil, FermionOp.site_create,
                          FermionOp.site_annihilate]; decide
      hermitian := by simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_smul] using hstar }
  have hnz : H.toMatrix ≠ 0 := by
    intro h0
    let y₀ : Fin 4 → Bool := fun j ↦ decide (j = 0)
    let x₀ : Fin 4 → Bool := fun j ↦ decide (j = 2)
    have hent : H.toMatrix y₀ x₀ = 0 := by rw [h0]; rfl
    have hhop : H.toMatrix =
        (1 : ℂ) • (jwCreate 4 0 * jwAnnihilate 4 2) +
          star (1 : ℂ) • (jwCreate 4 2 * jwAnnihilate 4 0) := by
      rw [FermionicHamiltonian.toMatrix_eq]
      simp [H, m₁, m₂, FermionMonomial.toMatrix_cons, FermionMonomial.toMatrix_nil,
        FermionOp.toMatrix_create, FermionOp.toMatrix_annihilate]
    rw [hhop, jw_hopping_eq (n := 4) (p := 0) (q := 2) (by decide) (1 : ℂ)] at hent
    simp only [Complex.one_re, Complex.one_im, Complex.ofReal_one, Complex.ofReal_zero,
      one_smul, zero_smul, add_zero, Matrix.smul_apply, Matrix.mul_add, Matrix.add_apply,
      smul_eq_mul, zStringMat_mul_entry, mul_pauliXMat_entry, mul_pauliYMat_entry,
      pauliXMat_apply, pauliYMat_apply] at hent
    have hx1 : y₀ =
        Function.update (Function.update x₀ 2 (!(x₀ 2))) 0
          (!(Function.update x₀ 2 (!(x₀ 2)) 0)) := by
      funext j; fin_cases j <;> decide
    have hry : rangeXor y₀ ((0 : Fin 4).val + 1) (2 : Fin 4).val = false := by
      rw [show (2 : Fin 4).val = ((0 : Fin 4).val + 1).succ by decide, rangeXor_succ]
      decide
    have hx2 : x₀ 2 = true := by decide
    have hx0 : x₀ 0 = false := by decide
    rw [hry] at hent
    have hval : ((1 / 2 : ℂ) * (1 * 1 + 1 * (-Complex.I * Complex.I))) = 0 := by
      simpa only [hx1, show (0 : Fin 4) < 2 by decide, ↓reduceIte, Bool.false_eq_true,
        Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 2 by decide),
        hx2, hx0] using hent
    have hval' : (1 : ℂ) = 0 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg] at hval; norm_num at hval
    norm_num at hval'
  obtain ⟨terms, H_sel, hnonneg, hdecomp, _, heval, htc, htd, _, _⟩ :=
    selectH_main_result (show 0 < 4 by omega) H
  refine ⟨H, hnz, terms, H_sel, hnonneg, hdecomp, heval, ?_, ?_⟩
  · simpa using htc
  · have hclog4 : Nat.clog 2 4 = 2 := by decide
    simpa [hclog4] using htd

/-- Non-degenerate quartic (`n = 6, k = 4`) Hamiltonian witness
`H = a₀† a₂ n₄ + n₄ a₂† a₀` (matching Section 2.3 line 322's `a_p† a_q n_r + h.c.` example):
verifies `H.toMatrix ≠ 0` and instantiates `selectH_main_result` with exact `T`-count `696` and
exact `T`-depth `416`. -/
theorem witness_quartic_hamiltonian :
    ∃ H : FermionicHamiltonian 6 4,
      H.toMatrix ≠ 0 ∧
      ∃ (terms : List (ℝ × CanonicalFermionicPauliTerm 6 4))
        (H_sel : (Fin (selectKRegWidth 6 4) → Bool) → unitaryGroup (Fin 6 → Bool) ℂ),
        (∀ t ∈ terms, 0 ≤ t.1) ∧
        H.toMatrix = (terms.map fun t ↦ (t.1 : ℂ) • t.2.toUnitary.1).sum ∧
        (∀ t ∈ terms, ∀ φ : Fin 6 → Bool,
          (selectKCircuit 6 4).eval (ket (Fin.append (encodeCanonicalTerm t.2) φ)) =
            unitaryEquiv (selectUnitary H_sel) (ket (Fin.append (encodeCanonicalTerm t.2) φ))) ∧
        (selectKCircuit 6 4).tCount = 696 ∧
        (selectKCircuit 6 4).tDepth = 416 := by
  let m₁ : FermionMonomial 6 := [.create 0, .annihilate 2, .create 4, .annihilate 4]
  let m₂ : FermionMonomial 6 := [.create 4, .annihilate 4, .create 2, .annihilate 0]
  have hstar : star (m₁.toMatrix + m₂.toMatrix) = m₁.toMatrix + m₂.toMatrix := by
    simp only [m₁, m₂, FermionMonomial.toMatrix_cons, FermionMonomial.toMatrix_nil,
      FermionOp.toMatrix_create, FermionOp.toMatrix_annihilate, mul_one, star_add, star_mul,
      star_jwCreate, star_jwAnnihilate, Matrix.mul_assoc, add_comm]
  let H : FermionicHamiltonian 6 4 :=
    { terms := [(1, m₁), (1, m₂)]
      even_degree := by intro t ht; rcases List.mem_cons.mp ht with rfl | ht
                        · simp [m₁]
                        · rcases List.mem_singleton.mp ht with rfl; simp [m₂]
      max_sites := by intro t ht; rcases List.mem_cons.mp ht with rfl | ht
                      · rw [FermionMonomial.sites_eq]
                        simp only [m₁, List.map_cons, List.map_nil, FermionOp.site_create,
                          FermionOp.site_annihilate]; decide
                      · rcases List.mem_singleton.mp ht with rfl
                        rw [FermionMonomial.sites_eq]
                        simp only [m₂, List.map_cons, List.map_nil, FermionOp.site_create,
                          FermionOp.site_annihilate]; decide
      hermitian := by simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_smul] using hstar }
  have hnz : H.toMatrix ≠ 0 := by
    intro h0
    let y₀ : Fin 6 → Bool := fun j ↦ decide (j = 0 ∨ j = 4)
    let x₀ : Fin 6 → Bool := fun j ↦ decide (j = 2 ∨ j = 4)
    have hent : H.toMatrix y₀ x₀ = 0 := by rw [h0]; rfl
    have hnum4 : jwCreate 6 4 * jwAnnihilate 6 4 = (1 / 2 : ℂ) • (1 - pauliZMat 6 4) := by
      have hcX : zPrefixMat 6 (4 : Fin 6).val * pauliXMat 6 4 =
          pauliXMat 6 4 * zPrefixMat 6 (4 : Fin 6).val := by
        rw [zPrefixMat_mul_pauliXMat]; simp
      have hcY : zPrefixMat 6 (4 : Fin 6).val * pauliYMat 6 4 =
          pauliYMat 6 4 * zPrefixMat 6 (4 : Fin 6).val := by
        rw [zPrefixMat_mul_pauliYMat]; simp
      have hcomm : (pauliXMat 6 4 - Complex.I • pauliYMat 6 4) * zPrefixMat 6 (4 : Fin 6).val =
          zPrefixMat 6 (4 : Fin 6).val * (pauliXMat 6 4 - Complex.I • pauliYMat 6 4) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hcX, hcY]
      rw [jwCreate_eq_pauli, jwAnnihilate_eq_pauli]
      have hmul :
          zPrefixMat 6 (4 : Fin 6).val *
              ((1 / 2 : ℂ) • (pauliXMat 6 4 - Complex.I • pauliYMat 6 4)) *
              (zPrefixMat 6 (4 : Fin 6).val *
                ((1 / 2 : ℂ) • (pauliXMat 6 4 + Complex.I • pauliYMat 6 4))) =
            ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              ((pauliXMat 6 4 - Complex.I • pauliYMat 6 4) *
                (pauliXMat 6 4 + Complex.I • pauliYMat 6 4)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        congr 1
        rw [← Matrix.mul_assoc (zPrefixMat 6 (4 : Fin 6).val * _),
          Matrix.mul_assoc (zPrefixMat 6 (4 : Fin 6).val), hcomm, ← Matrix.mul_assoc,
          zPrefixMat_mul_self, Matrix.one_mul]
      rw [hmul]
      ext y x
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        pauliXMat_mul_self, pauliYMat_mul_self, pauliXMat_mul_pauliYMat, pauliYMat_mul_pauliXMat,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    have hnum_comm : ∀ M : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ,
        (M * (jwCreate 6 4 * jwAnnihilate 6 4)) y₀ x₀ = M y₀ x₀ := by
      intro M
      rw [hnum4, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, mul_pauliZMat_entry]
      have hx4 : x₀ 4 = true := by decide
      rw [hx4, ite_eq_left rfl]; ring
    have hnum_left : ∀ M : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ,
        ((jwCreate 6 4 * jwAnnihilate 6 4) * M) y₀ x₀ = M y₀ x₀ := by
      intro M
      rw [hnum4, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      have hmulZ : (pauliZMat 6 4 * M) y₀ x₀ = (-1 : ℂ) * M y₀ x₀ := by
        rw [Matrix.mul_apply]
        have hy4 : y₀ 4 = true := by decide
        have h1 : ∀ z : Fin 6 → Bool, pauliZMat 6 4 y₀ z * M z x₀ =
            if y₀ = z then (-1 : ℂ) * M y₀ x₀ else 0 := by
          intro z; rw [pauliZMat_apply]
          by_cases hz : y₀ = z
          · subst hz; rw [ite_eq_left rfl, ite_eq_left rfl, hy4, ite_eq_left rfl]
          · rw [ite_eq_right hz, ite_eq_right hz, zero_mul]
        simp [h1]
      rw [hmulZ]; ring
    have hH_ent : H.toMatrix y₀ x₀ =
        ((1 : ℂ) • (jwCreate 6 0 * jwAnnihilate 6 2) +
          star (1 : ℂ) • (jwCreate 6 2 * jwAnnihilate 6 0)) y₀ x₀ := by
      have h1 : H.toMatrix =
          (jwCreate 6 0 * jwAnnihilate 6 2) * (jwCreate 6 4 * jwAnnihilate 6 4) +
            (jwCreate 6 4 * jwAnnihilate 6 4) * (jwCreate 6 2 * jwAnnihilate 6 0) := by
        rw [FermionicHamiltonian.toMatrix_eq]
        simp [H, m₁, m₂, FermionMonomial.toMatrix_cons, FermionMonomial.toMatrix_nil,
          FermionOp.toMatrix_create, FermionOp.toMatrix_annihilate, Matrix.mul_assoc]
      rw [h1, Matrix.add_apply, Matrix.add_apply, hnum_comm, hnum_left]
      simp
    rw [hH_ent, jw_hopping_eq (n := 6) (p := 0) (q := 2) (by decide) (1 : ℂ)] at hent
    simp only [Complex.one_re, Complex.one_im, Complex.ofReal_one, Complex.ofReal_zero,
      one_smul, zero_smul, add_zero, Matrix.smul_apply, Matrix.mul_add, Matrix.add_apply,
      smul_eq_mul, zStringMat_mul_entry, mul_pauliXMat_entry, mul_pauliYMat_entry,
      pauliXMat_apply, pauliYMat_apply] at hent
    have hx1 : y₀ =
        Function.update (Function.update x₀ 2 (!(x₀ 2))) 0
          (!(Function.update x₀ 2 (!(x₀ 2)) 0)) := by
      funext j; fin_cases j <;> decide
    have hry : rangeXor y₀ ((0 : Fin 6).val + 1) (2 : Fin 6).val = false := by
      rw [show (2 : Fin 6).val = ((0 : Fin 6).val + 1).succ by decide, rangeXor_succ]
      decide
    have hx2 : x₀ 2 = true := by decide
    have hx0 : x₀ 0 = false := by decide
    rw [hry] at hent
    have hval : ((1 / 2 : ℂ) * (1 * 1 + 1 * (-Complex.I * Complex.I))) = 0 := by
      simpa only [hx1, show (0 : Fin 6) < 2 by decide, ↓reduceIte, Bool.false_eq_true,
        Function.update_self, Function.update_of_ne (show (0 : Fin 6) ≠ 2 by decide),
        hx2, hx0] using hent
    have hval' : (1 : ℂ) = 0 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg] at hval; norm_num at hval
    norm_num at hval'
  obtain ⟨terms, H_sel, hnonneg, hdecomp, _, heval, htc, htd, _, _⟩ :=
    selectH_main_result (show 0 < 6 by omega) H
  refine ⟨H, hnz, terms, H_sel, hnonneg, hdecomp, heval, ?_, ?_⟩
  · simpa using htc
  · have hclog6 : Nat.clog 2 6 = 3 := by decide
    simpa [hclog6] using htd

end Papers.arxiv_2004_04170
