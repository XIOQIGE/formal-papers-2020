module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Gwinner, Marcin Briański, Wojciech
   Burkot, Łukasz Czerwiński, Vladyslav Hlembotskyi, "Benchmarking 16-element quantum search
   algorithms on superconducting quantum processors", arXiv:2007.06539,
   https://arxiv.org/abs/2007.06539. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_06539.Defs

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Topology-Aware Quantum Circuit Identities (`arXiv:2007.06539`, §3 & Appendix B)

This module constructs and verifies the elementary and line-topology gate decompositions of
Section 3 and Appendix B of `arXiv:2007.06539` using only single-qubit gates and native `CNOT`
two-qubit gates on `Cslib.Quantum.Circuit`:

1. **`SWAP` and `CZ` native-CNOT decompositions (`main.tex:959, 976`)**:
   - `swapCnotCircuit`: exact `SWAP` in `3` `CNOT`s.
   - `czCnotCircuit`: exact `CZ` in `1` `CNOT` (+ two `H` gates).
2. **Margolus gate (`fig:margolus`, `main.tex:982-992`)**:
   - `margolusCircuit`: `3`-`CNOT` circuit with `R₁ = U₃(π/4, 0, 0)` and `R₂ = U₃(-π/4, 0, 0)`
     equals `margolusGate` identically on all `8` basis states and matches Toffoli on ancilla `|0⟩`.
3. **Line-topology `CCZ` implementations (`fig:swap`, `fig:swap_simplified_better`,
   `main.tex:972-975, 994-1016`)**:
   - `cczNaiveCircuit`: naïve `2`-`SWAP` + `6`-`CNOT` = `12`-`CNOT` circuit equals `cczGate`.
   - `cczSimplifiedCircuit`: simplified `8`-`CNOT` line-topology circuit equals `cczGate`
     with zero global phase, achieving `8 < 12`.
4. **Wire-lifting, bit-flip masks, and general diffusion decomposition**:
   - `circuit_mapWires_matrix`, `twoQubitCount_mapWires`, `xMaskCircuit`.
   - `neg_diffusionGate_eq_hadamard_x_mcz`: `-G_k = H^{⊗k} X^{⊗k} MCZ_k X^{⊗k} H^{⊗k}` for all `k`.
-/

public section

namespace Papers.arxiv_2007_06539

open Matrix Finset Cslib.Quantum Cslib.Circuits.Frontier

/-! ### Core basis-action lemmas for elementary placed gates -/

/-- Two `n`-qubit gates are equal if they agree on all computational basis states `|x⟩`. -/
theorem gate_eq_of_eval_ket {n : ℕ} {U V : Gate n}
    (h : ∀ x : Fin n → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hy := congrFun (congrArg WithLp.ofLp (h x)) y
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hy

/-- Evaluating a placed `CNOT` on a basis state flips the target bit iff the control is `true`. -/
theorem placed2_cnot_eval_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placed2 Gate.cnot c t h).eval (ket x) = ket (Function.update x t (xor (x t) (x c))) := by
  ext y
  rw [PlacedGate.eval_ket_apply, placed2_matrix_apply, ket_apply]
  have hmat :
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ wire2 c t h) (x ∘ wire2 c t h) =
        if y c = x c ∧ y t = xor (x t) (x c) then 1 else 0 := by
    rw [Gate.cnot_apply]
    have hiff :
        (y ∘ wire2 c t h = Function.update (x ∘ wire2 c t h) 1
          (xor ((x ∘ wire2 c t h) 1) ((x ∘ wire2 c t h) 0))) ↔
        (y c = x c ∧ y t = xor (x t) (x c)) := by
      simp [funext_iff, Fin.forall_fin_two, wire2_zero, wire2_one]
    exact if_congr hiff rfl rfl
  rw [hmat]
  have hall :
      ((∀ k, k ≠ c → k ≠ t → y k = x k) ∧ (y c = x c ∧ y t = xor (x t) (x c))) ↔
        y = Function.update x t (xor (x t) (x c)) := by
    constructor
    · rintro ⟨hoff, hc, ht⟩
      funext j
      by_cases hjt : j = t
      · subst hjt; simp [ht]
      · rw [Function.update_of_ne hjt]
        by_cases hjc : j = c
        · subst hjc; exact hc
        · exact hoff j hjc hjt
    · rintro rfl
      exact ⟨fun j _ hjt ↦ Function.update_of_ne hjt _ _,
        Function.update_of_ne h _ _, Function.update_self _ _ _⟩
  by_cases h1 : ∀ k, k ≠ c → k ≠ t → y k = x k
  · by_cases h2 : y c = x c ∧ y t = xor (x t) (x c)
    · have hy := hall.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy]
    · have hy : y ≠ Function.update x t (xor (x t) (x c)) := fun h' ↦ h2 (hall.mpr h').2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hy]
  · have hy : y ≠ Function.update x t (xor (x t) (x c)) := fun h' ↦ h1 (hall.mpr h').1
    rw [ite_eq_right h1, ite_eq_right hy]

/-- Evaluating a placed `NOT` (`X`) gate on a basis state flips wire `i`. -/
theorem placed1_not_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placed1 Gate.not i).eval (ket x) = ket (Function.update x i (!x i)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, placed1_matrix_apply, ket_apply]
  have hmat :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ wire1 i) (x ∘ wire1 i) =
        if y i = !x i then 1 else 0 := by
    rw [Gate.not_apply]
    have hiff : (y ∘ wire1 i = fun _ ↦ !(x ∘ wire1 i) 0) ↔ y i = !x i := by
      simp [funext_iff, wire1_apply]
    exact if_congr hiff rfl rfl
  rw [hmat]
  have hall :
      ((∀ j, j ≠ i → y j = x j) ∧ y i = !x i) ↔ y = Function.update x i (!x i) := by
    constructor
    · rintro ⟨hoff, hi⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · rw [Function.update_of_ne hji]; exact hoff j hji
    · rintro rfl
      exact ⟨fun j hji ↦ Function.update_of_ne hji _ _, Function.update_self _ _ _⟩
  by_cases h1 : ∀ j, j ≠ i → y j = x j
  · by_cases h2 : y i = !x i
    · have hy := hall.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy]
    · have hy : y ≠ Function.update x i (!x i) := fun h' ↦ h2 (hall.mpr h').2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hy]
  · have hy : y ≠ Function.update x i (!x i) := fun h' ↦ h1 (hall.mpr h').1
    rw [ite_eq_right h1, ite_eq_right hy]

private theorem placed1_diag_eval_ket {n : ℕ} (U : Gate 1) (f : Bool → ℂ)
    (hU : ∀ y x : Fin 1 → Bool, (U : Matrix _ _ ℂ) y x = if y 0 = x 0 then f (x 0) else 0)
    (i : Fin n) (x : Fin n → Bool) :
    (placed1 U i).eval (ket x) = f (x i) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placed1_matrix_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, hU]
  simp only [Function.comp_apply, wire1_apply]
  have hall : ((∀ j, j ≠ i → y j = x j) ∧ y i = x i) ↔ y = x := by
    constructor
    · rintro ⟨hoff, hi⟩
      funext j
      by_cases hji : j = i
      · subst hji; exact hi
      · exact hoff j hji
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h1 : ∀ j, j ≠ i → y j = x j
  · by_cases h2 : y i = x i
    · have hy := hall.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy, mul_one]
    · have hy : y ≠ x := fun h' ↦ h2 (hall.mpr h').2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hy, mul_zero]
  · have hy : y ≠ x := fun h' ↦ h1 (hall.mpr h').1
    rw [ite_eq_right h1, ite_eq_right hy, mul_zero]

/-- Evaluating a placed `Z` gate on a basis state. -/
theorem placed1_pauliZ_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placed1 Gate.pauliZ i).eval (ket x) = (if x i then (-1 : ℂ) else 1) • ket x :=
  placed1_diag_eval_ket Gate.pauliZ (fun b ↦ if b then (-1 : ℂ) else 1) (fun y x ↦ by
    rw [Gate.pauliZ_apply]
    by_cases h : y 0 = x 0 <;> simp [h]) i x

/-- Evaluating a placed `T` gate on a basis state. -/
theorem placed1_phaseT_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placed1 Gate.phaseT i).eval (ket x) =
      (if x i then Complex.exp (Complex.I * (Real.pi / 4)) else 1) • ket x :=
  placed1_diag_eval_ket Gate.phaseT
    (fun b ↦ if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
    Gate.phaseT_apply i x

/-- Evaluating a placed `T†` gate on a basis state. -/
theorem placed1_phaseTdag_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placed1 phaseTdagGate i).eval (ket x) =
      (if x i then Complex.exp (-Complex.I * (Real.pi / 4)) else 1) • ket x :=
  placed1_diag_eval_ket phaseTdagGate
    (fun b ↦ if b then Complex.exp (-Complex.I * (Real.pi / 4)) else 1)
    phaseTdagGate_apply i x

/-- Evaluating a placed `H` gate on a basis state. -/
theorem placed1_hadamard_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placed1 Gate.hadamard i).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x i false) +
        ((if x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x i true) := by
  ext y
  rw [placed1_hadamard_eval_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hupd (b : Bool) : (Function.update y i b = x) ↔
      (x i = b ∧ ∀ j, j ≠ i → y j = x j) := by
    constructor
    · intro h
      refine ⟨by simpa using (congrFun h i).symm, fun j hji ↦ ?_⟩
      simpa [Function.update_of_ne hji] using congrFun h j
    · rintro ⟨hb, hoff⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [hb]
      · rw [Function.update_of_ne hji]; exact hoff j hji
  have hy_eq (b : Bool) : (y = Function.update x i b) ↔
      (y i = b ∧ ∀ j, j ≠ i → y j = x j) := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h i, fun j hji ↦ ?_⟩
      simpa [Function.update_of_ne hji] using congrFun h j
    · rintro ⟨hb, hoff⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [hb]
      · rw [Function.update_of_ne hji]; exact hoff j hji
  rw [if_congr (hupd false) rfl rfl, if_congr (hupd true) rfl rfl,
    if_congr (hy_eq false) rfl rfl, if_congr (hy_eq true) rfl rfl]
  by_cases hoff : ∀ j, j ≠ i → y j = x j
  · cases hyi : y i <;> cases hxi : x i <;> simp
  · simp [hoff]

/-! ### 1. Native-`CNOT` `SWAP` (`3` `CNOT`s) and `CZ` (`1` `CNOT`) (`main.tex:959, 976`) -/

/-- Complete edge graph on 2 qubits `0 — 1`. -/
def edgeGraph2 : SimpleGraph (Fin 2) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Explicit edge characterization of `edgeGraph2`. -/
theorem edgeGraph2_adj_iff (u v : Fin 2) : edgeGraph2.Adj u v ↔ u ≠ v := by rfl

/-- Native-`CNOT` `SWAP` circuit on 2 qubits (`3` `CNOT`s, `main.tex:959`). -/
noncomputable def swapCnotCircuit : Circuit 2 :=
  [placed2 Gate.cnot 0 1 (by decide),
   placed2 Gate.cnot 1 0 (by decide),
   placed2 Gate.cnot 0 1 (by decide)]

/-- `swapCnotCircuit` uses exactly `3` two-qubit (`CNOT`) gates (`main.tex:959`). -/
theorem swapCnotCircuit_twoQubitCount : twoQubitCount swapCnotCircuit = 3 := by
  simp [swapCnotCircuit, placed2_arity]

/-- `swapCnotCircuit` is native-`CNOT` topology-aware on `edgeGraph2`. -/
theorem swapCnotCircuit_topologyAware : IsNativeCnotTopologyAware edgeGraph2 swapCnotCircuit :=
  ((isNativeCnotTopologyAware_nil edgeGraph2).cons_cnot 0 1 (by decide)
    (by decide : (0 : Fin 2) ≠ 1)).cons_cnot 1 0 (by decide)
    (by decide : (1 : Fin 2) ≠ 0) |>.cons_cnot 0 1 (by decide) (by decide : (0 : Fin 2) ≠ 1)

/-- `swapCnotCircuit` implements `swapGate` identically. -/
theorem swapCnotCircuit_matrix : swapCnotCircuit.matrix = swapGate := by
  apply gate_eq_of_eval_ket
  intro x
  change swapCnotCircuit.eval (ket x) = _
  simp only [swapCnotCircuit, Circuit.eval_cons, Circuit.eval_nil, placed2_cnot_eval_ket]
  ext y
  rw [ket_apply, unitaryEquiv_apply, mulVec, dotProduct]
  have hterm (z : Fin 2 → Bool) :
      (swapGate : Matrix _ _ ℂ) y z * (ket x).ofLp z =
        if z = x then (swapGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change _ = ∑ z : Fin 2 → Bool, (swapGate : Matrix _ _ ℂ) y z * (ket x).ofLp z
  simp_rw [hterm]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, swapGate_apply]
  have hiff :
      (y = Function.update (Function.update (Function.update x 1 (xor (x 1) (x 0))) 0
        (xor (Function.update x 1 (xor (x 1) (x 0)) 0)
          (Function.update x 1 (xor (x 1) (x 0)) 1))) 1
        (xor (Function.update (Function.update x 1 (xor (x 1) (x 0))) 0
          (xor (Function.update x 1 (xor (x 1) (x 0)) 0)
            (Function.update x 1 (xor (x 1) (x 0)) 1)) 1)
          (Function.update (Function.update x 1 (xor (x 1) (x 0))) 0
            (xor (Function.update x 1 (xor (x 1) (x 0)) 0)
              (Function.update x 1 (xor (x 1) (x 0)) 1)) 0))) ↔
      (y 0 = x 1 ∧ y 1 = x 0) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    cases x 0 <;> cases x 1 <;> simp
  exact if_congr hiff rfl rfl

/-- Native-`CNOT` `CZ` circuit on 2 qubits (`1` `CNOT` + two `H` gates, `main.tex:976`). -/
noncomputable def czCnotCircuit : Circuit 2 :=
  [placed1 Gate.hadamard 1,
   placed2 Gate.cnot 0 1 (by decide),
   placed1 Gate.hadamard 1]

/-- `czCnotCircuit` uses exactly `1` two-qubit (`CNOT`) gate (`main.tex:976`). -/
theorem czCnotCircuit_twoQubitCount : twoQubitCount czCnotCircuit = 1 := by
  simp [czCnotCircuit, placed1_arity, placed2_arity]

/-- `czCnotCircuit` is native-`CNOT` topology-aware on `edgeGraph2`. -/
theorem czCnotCircuit_topologyAware : IsNativeCnotTopologyAware edgeGraph2 czCnotCircuit :=
  ((isNativeCnotTopologyAware_nil edgeGraph2).cons_placed1 Gate.hadamard 1).cons_cnot
    0 1 (by decide) (by decide : (0 : Fin 2) ≠ 1) |>.cons_placed1 Gate.hadamard 1

/-- `czCnotCircuit` implements `czGate` identically. -/
theorem czCnotCircuit_matrix : czCnotCircuit.matrix = czGate := by
  apply gate_eq_of_eval_ket
  intro x
  change czCnotCircuit.eval (ket x) = _
  simp only [czCnotCircuit, Circuit.eval_cons, Circuit.eval_nil, placed1_hadamard_eval_ket,
    map_add, map_smul, placed2_cnot_eval_ket, Function.update_idem]
  have hsqrt2 :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hterm (z : Fin 2 → Bool) :
      (czGate : Matrix _ _ ℂ) y z * (ket x).ofLp z =
        if z = x then (czGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change _ = ∑ z : Fin 2 → Bool, (czGate : Matrix _ _ ℂ) y z * (ket x).ofLp z
  simp_rw [hterm]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, czGate_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have heq (b : Bool) : (y = Function.update x 1 b) ↔ (y 0 = x 0 ∧ y 1 = b) := by
    simp [funext_iff, Fin.forall_fin_two]
  have hyx : y = x ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp [funext_iff, Fin.forall_fin_two]
  simp only [heq, hyx]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] <;>
    first
    | (ring; done)
    | linear_combination 2 * hsqrt2
    | linear_combination -2 * hsqrt2

/-! ### 2. Margolus gate (`fig:margolus`, `main.tex:982-992`) -/

/-- Line-topology coupling graph on 3 qubits `0 — 1 — 2` (`fig:margolus`, `fig:swap`,
`fig:swap_simplified_better`, `fig:better_diffusor`). -/
def lineGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Explicit edge characterization of `lineGraph3`. -/
theorem lineGraph3_adj_iff (u v : Fin 3) :
    lineGraph3.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rfl

/-- The 3-qubit Margolus circuit from `fig:margolus` (`main.tex:984-990`) on wires `(q_0, q_1,
q_2)` with `R₁ = U₃(π/4, 0, 0)` and `R₂ = U₃(-π/4, 0, 0)`. -/
noncomputable def margolusCircuit : Circuit 3 :=
  [placed1 (ryGate (Real.pi / 4)) 1,
   placed2 Gate.cnot 2 1 (by decide),
   placed1 (ryGate (Real.pi / 4)) 1,
   placed2 Gate.cnot 0 1 (by decide),
   placed1 (ryGate (-(Real.pi / 4))) 1,
   placed2 Gate.cnot 2 1 (by decide),
   placed1 (ryGate (-(Real.pi / 4))) 1]

/-- `margolusCircuit` uses exactly `3` two-qubit (`CNOT`) gates (`main.tex:985-987`). -/
theorem margolusCircuit_twoQubitCount : twoQubitCount margolusCircuit = 3 := by
  simp [margolusCircuit, placed1_arity, placed2_arity]

/-- `margolusCircuit` is native-`CNOT` topology-aware for `lineGraph3`. -/
theorem margolusCircuit_topologyAware :
    IsNativeCnotTopologyAware lineGraph3 margolusCircuit := by
  have h01 : lineGraph3.Adj 0 1 := (lineGraph3_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h21 : lineGraph3.Adj 2 1 :=
    (lineGraph3_adj_iff 2 1).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  exact (((((((isNativeCnotTopologyAware_nil lineGraph3).cons_placed1 _ 1).cons_cnot
    2 1 (by decide) h21).cons_placed1 _ 1).cons_cnot
    0 1 (by decide) h01).cons_placed1 _ 1).cons_cnot
    2 1 (by decide) h21).cons_placed1 _ 1

/-- Helper evaluating a placed single-qubit gate `U` on wire `1` of a 3-qubit basis vector. -/
private theorem placed1_wire1_eval_ket (U : Gate 1) (a b c : Bool) :
    (placed1 U 1).eval (ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c)) =
      ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ b)) •
        ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => false | 2 => c) +
      ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ b)) •
        ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => true | 2 => c) := by
  ext y
  rw [PlacedGate.eval_ket_apply, placed1_matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hcond :
      (∀ j : Fin 3, j ≠ 1 → y j = (match j with | 0 => a | 1 => b | 2 => c)) ↔
        (y 0 = a ∧ y 2 = c) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 2 (by decide)⟩
    · rintro ⟨h0, h2⟩ j hj; fin_cases j <;> first | exact h0 | exact absurd rfl hj | exact h2
  have heq (d : Bool) :
      (y = fun i : Fin 3 ↦ match i with | 0 => a | 1 => d | 2 => c) ↔
        (y 0 = a ∧ y 1 = d ∧ y 2 = c) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
  rw [if_congr hcond rfl rfl, if_congr (heq false) rfl rfl, if_congr (heq true) rfl rfl]
  have hcomp_y : y ∘ wire1 (1 : Fin 3) = fun _ ↦ y 1 := by funext i; simp [wire1_apply]
  have hcomp_x : (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c) ∘ wire1 (1 : Fin 3) =
      fun _ ↦ b := by funext i; simp [wire1_apply]
  rw [hcomp_y, hcomp_x]
  by_cases h02 : y 0 = a ∧ y 2 = c
  · cases hy1 : y 1 <;> simp [h02]
  · have h1 : ¬ (y 0 = a ∧ y 1 = false ∧ y 2 = c) := fun h ↦ h02 ⟨h.1, h.2.2⟩
    have h2 : ¬ (y 0 = a ∧ y 1 = true ∧ y 2 = c) := fun h ↦ h02 ⟨h.1, h.2.2⟩
    simp [h02, h1, h2]

/-- **Theorem (`fig:margolus`, `main.tex:982-992`)**: the 3-`CNOT` Margolus circuit implements
`margolusGate` identically on all `8` computational basis states. -/
theorem margolusCircuit_matrix : margolusCircuit.matrix = margolusGate := by
  have hsector (a c : Bool) :
      let R₁ := ryGate (Real.pi / 4)
      let R₂ := ryGate (-(Real.pi / 4))
      let Xc : Gate 1 := if c then Gate.not else 1
      let Xa : Gate 1 := if a then Gate.not else 1
      R₂ * Xc * R₂ * Xa * R₁ * Xc * R₁ =
        if a && c then Gate.not else if a then Gate.pauliZ else 1 := by
    intro R₁ R₂ Xc Xa
    have hR1R2 : R₂ * R₁ = 1 := by
      rw [show R₂ * R₁ = ryGate (-(Real.pi / 4) + Real.pi / 4) from ryGate_mul _ _]
      simpa using ryGate_zero
    have hR1R1 : R₁ * R₁ = ryGate (Real.pi / 2) := by
      rw [show R₁ * R₁ = ryGate (Real.pi / 4 + Real.pi / 4) from ryGate_mul _ _]
      congr 1; ring
    have hR2R2 : R₂ * R₂ = ryGate (-(Real.pi / 2)) := by
      rw [show R₂ * R₂ = ryGate (-(Real.pi / 4) + -(Real.pi / 4)) from ryGate_mul _ _]
      congr 1; ring
    have hnot2 : Gate.not * Gate.not = 1 := by
      have h1 (w : Fin 1 → Bool) : unitaryEquiv Gate.not (ket w) = ket (fun _ ↦ !w 0) := by
        ext y; rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
        have ht (z : Fin 1 → Bool) : (Gate.not : Matrix _ _ ℂ) y z * (ket w).ofLp z =
            if z = w then (Gate.not : Matrix _ _ ℂ) y z else 0 := by
          rw [ket_apply]; split_ifs <;> simp
        simp_rw [ht]
        rw [Finset.sum_eq_single w (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
        simp [Gate.not_apply]
      apply gate_eq_of_eval_ket
      intro x
      rw [unitaryEquiv_mul, unitaryEquiv_one, h1, h1]
      congr 1; funext i; rw [Fin.eq_zero i]; simp
    cases a <;> cases c
    · simp only [Xc, Xa, Bool.false_eq_true, ↓reduceIte, mul_one, Bool.and_false]
      calc R₂ * R₂ * R₁ * R₁
          = R₂ * (R₂ * R₁) * R₁ := by simp only [mul_assoc]
        _ = R₂ * 1 * R₁ := by rw [hR1R2]
        _ = R₂ * R₁ := by rw [mul_one]
        _ = 1 := hR1R2
    · simp only [Xc, Xa, Bool.false_eq_true, ↓reduceIte, mul_one, Bool.false_and]
      calc R₂ * Gate.not * R₂ * R₁ * Gate.not * R₁
          = R₂ * Gate.not * (R₂ * R₁) * Gate.not * R₁ := by simp only [mul_assoc]
        _ = R₂ * (Gate.not * Gate.not) * R₁ := by rw [hR1R2]; simp only [mul_one, mul_assoc]
        _ = R₂ * R₁ := by rw [hnot2, mul_one]
        _ = 1 := hR1R2
    · simp only [Xc, Xa, Bool.false_eq_true, ↓reduceIte, mul_one, Bool.and_false]
      have hconj := not_mul_ryGate_mul_not (-(Real.pi / 2))
      have hX_R22 : ryGate (-(Real.pi / 2)) * Gate.not = Gate.not * ryGate (Real.pi / 2) := by
        calc ryGate (-(Real.pi / 2)) * Gate.not
            = (Gate.not * Gate.not) * ryGate (-(Real.pi / 2)) * Gate.not := by
              rw [hnot2, one_mul]
          _ = Gate.not * (Gate.not * ryGate (-(Real.pi / 2)) * Gate.not) := by
              simp only [mul_assoc]
          _ = Gate.not * ryGate (-(-(Real.pi / 2))) := by rw [hconj]
          _ = Gate.not * ryGate (Real.pi / 2) := by rw [neg_neg]
      calc R₂ * R₂ * Gate.not * R₁ * R₁
          = (R₂ * R₂) * Gate.not * (R₁ * R₁) := by simp only [mul_assoc]
        _ = (ryGate (-(Real.pi / 2)) * Gate.not) * ryGate (Real.pi / 2) := by rw [hR2R2, hR1R1]
        _ = Gate.not * (ryGate (Real.pi / 2) * ryGate (Real.pi / 2)) := by rw [hX_R22, mul_assoc]
        _ = Gate.not * ryGate Real.pi := by rw [ryGate_mul]; congr 2; ring
        _ = Gate.pauliZ := not_mul_ryGate_pi
    · simp only [Xc, Xa, ↓reduceIte, Bool.and_true]
      have h1 := ryGate_mul_not_mul_ryGate (Real.pi / 4)
      have h2 := ryGate_mul_not_mul_ryGate (-(Real.pi / 4))
      calc R₂ * Gate.not * R₂ * Gate.not * R₁ * Gate.not * R₁
          = (R₂ * Gate.not * R₂) * Gate.not * (R₁ * Gate.not * R₁) := by simp only [mul_assoc]
        _ = Gate.not * Gate.not * Gate.not := by rw [h1, h2]
        _ = Gate.not := by rw [hnot2, one_mul]
  have hplaced_cnot_sector (ctrl : Fin 3) (hct : ctrl ≠ 1) (a c : Bool) (ψ : Qubits 1) :
      let embed (φ : Qubits 1) : Qubits 3 :=
        φ.ofLp (fun _ ↦ false) •
            ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => false | 2 => c) +
          φ.ofLp (fun _ ↦ true) •
            ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => true | 2 => c)
      (placed2 Gate.cnot ctrl 1 hct).eval (embed ψ) =
        embed (unitaryEquiv (if (if ctrl = 0 then a else c) then Gate.not else 1) ψ) := by
    intro embed
    have hnot_apply (φ : Qubits 1) (d : Bool) :
        (unitaryEquiv Gate.not φ).ofLp (fun _ ↦ d) = φ.ofLp (fun _ ↦ !d) := by
      rw [unitaryEquiv_apply, mulVec, dotProduct]
      let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [Fintype.sum_equiv eqv1 _
        (fun b ↦ (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) (fun _ ↦ b) *
          φ.ofLp (fun _ ↦ b)) (fun z ↦ by
          have hz : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
          conv_lhs => rw [hz]
          rfl), Fintype.sum_bool]
      cases d <;> simp [Gate.not_apply, funext_iff]
    dsimp only [embed]
    rw [map_add, map_smul, map_smul, placed2_cnot_eval_ket, placed2_cnot_eval_ket]
    have hc_val (b : Bool) :
        (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c) ctrl =
          if ctrl = 0 then a else c := by
      fin_cases ctrl
      · rfl
      · exact absurd rfl hct
      · rfl
    simp only [hc_val]
    have hupd_eq (b : Bool) :
        Function.update (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c) 1
          (xor b (if ctrl = 0 then a else c)) =
        (fun i : Fin 3 ↦ match i with
          | 0 => a
          | 1 => xor b (if ctrl = 0 then a else c)
          | 2 => c) := by
      funext i; fin_cases i <;> rfl
    rw [hupd_eq false, hupd_eq true]
    cases hcv : (if ctrl = 0 then a else c)
    · simp [unitaryEquiv_one]
    · simp [hnot_apply, add_comm]
  have hplaced1_sector (U : Gate 1) (a c : Bool) (ψ : Qubits 1) :
      let embed (φ : Qubits 1) : Qubits 3 :=
        φ.ofLp (fun _ ↦ false) •
            ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => false | 2 => c) +
          φ.ofLp (fun _ ↦ true) •
            ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => true | 2 => c)
      (placed1 U 1).eval (embed ψ) = embed (unitaryEquiv U ψ) := by
    intro embed
    dsimp only [embed]
    rw [map_add, map_smul, map_smul, placed1_wire1_eval_ket, placed1_wire1_eval_ket]
    have hu (d : Bool) :
        (unitaryEquiv U ψ).ofLp (fun _ ↦ d) =
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) (fun _ ↦ false) *
            ψ.ofLp (fun _ ↦ false) +
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) (fun _ ↦ true) *
            ψ.ofLp (fun _ ↦ true) := by
      rw [unitaryEquiv_apply, mulVec, dotProduct]
      let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [Fintype.sum_equiv eqv1 _
        (fun b ↦ (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) (fun _ ↦ b) *
          ψ.ofLp (fun _ ↦ b)) (fun z ↦ by
          have hz : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
          conv_lhs => rw [hz]
          rfl), Fintype.sum_bool, add_comm]
    rw [hu false, hu true]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  apply gate_eq_of_eval_ket
  intro x
  let a := x 0
  let b := x 1
  let c := x 2
  have hx : x = fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c := by
    funext i; fin_cases i <;> rfl
  let embed (φ : Qubits 1) : Qubits 3 :=
    φ.ofLp (fun _ ↦ false) •
        ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => false | 2 => c) +
      φ.ofLp (fun _ ↦ true) •
        ket (fun i : Fin 3 ↦ match i with | 0 => a | 1 => true | 2 => c)
  have hket_embed : ket x = embed (ket (fun _ ↦ b)) := by
    rw [hx]; dsimp only [embed]; cases b <;> simp [ket_apply, funext_iff]
  change margolusCircuit.eval (ket x) = _
  conv_lhs => rw [hket_embed]
  simp only [margolusCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [hplaced1_sector, hplaced_cnot_sector, hplaced1_sector, hplaced_cnot_sector,
    hplaced1_sector, hplaced_cnot_sector, hplaced1_sector]
  simp only [← unitaryEquiv_mul, ← mul_assoc, show (2 : Fin 3) ≠ 0 by decide,
    ↓reduceIte]
  rw [hsector a c]
  ext y
  conv_rhs => rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hterm (z : Fin 3 → Bool) :
      (margolusGate : Matrix _ _ ℂ) y z * (ket x).ofLp z =
        if z = x then (margolusGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change _ = ∑ z : Fin 3 → Bool, (margolusGate : Matrix _ _ ℂ) y z * (ket x).ofLp z
  simp_rw [hterm]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, margolusGate_apply]
  have h1eval (U : Gate 1) (d : Bool) :
      (unitaryEquiv U (ket (fun _ ↦ b))).ofLp (fun _ ↦ d) =
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) (fun _ ↦ b) := by
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    have ht (z : Fin 1 → Bool) :
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) z * (ket (fun _ ↦ b)).ofLp z =
          if z = fun _ ↦ b then
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ d) z
          else 0 := by
      rw [ket_apply]; split_ifs <;> simp
    simp_rw [ht]
    rw [Finset.sum_eq_single (fun _ ↦ b) (fun z _ hz ↦ ite_eq_right hz)
      (fun h ↦ absurd (mem_univ _) h)]
    simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1eval, ket_apply]
  have heq (d : Bool) :
      (y = fun i : Fin 3 ↦ match i with | 0 => a | 1 => d | 2 => c) ↔
        (y 0 = a ∧ y 1 = d ∧ y 2 = c) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
  rw [if_congr (heq false) rfl rfl, if_congr (heq true) rfl rfl]
  change _ =
    if y 0 = a ∧ y 2 = c then
      if a && c then if y 1 = !b then 1 else 0
      else if y 1 = b then if a && b then (-1 : ℂ) else 1 else 0
    else 0
  cases ha : a <;> cases hb : b <;> cases hc : c <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    cases hy2 : y 2 <;> simp [Gate.not_apply, Gate.pauliZ_apply, funext_iff]

/-! ### 3. Line-topology `CCZ` circuits (`fig:swap`, `fig:swap_simplified_better`) -/

private def bits3 (a b c : Bool) : Fin 3 → Bool :=
  fun i ↦ match i with | 0 => a | 1 => b | 2 => c

private theorem bits3_eta (x : Fin 3 → Bool) : x = bits3 (x 0) (x 1) (x 2) := by
  funext i; fin_cases i <;> rfl

private theorem bits3_zero (a b c : Bool) : bits3 a b c 0 = a := by rfl
private theorem bits3_one (a b c : Bool) : bits3 a b c 1 = b := by rfl
private theorem bits3_two (a b c : Bool) : bits3 a b c 2 = c := by rfl

private theorem cnot01_bits3 (a b c : Bool) :
    (placed2 Gate.cnot 0 1 (by decide)).eval (ket (bits3 a b c)) =
      ket (bits3 a (xor b a) c) := by
  rw [placed2_cnot_eval_ket]
  congr 1; funext i; fin_cases i <;> rfl

private theorem cnot12_bits3 (a b c : Bool) :
    (placed2 Gate.cnot 1 2 (by decide)).eval (ket (bits3 a b c)) =
      ket (bits3 a b (xor c b)) := by
  rw [placed2_cnot_eval_ket]
  congr 1; funext i; fin_cases i <;> rfl

private theorem cnot21_bits3 (a b c : Bool) :
    (placed2 Gate.cnot 2 1 (by decide)).eval (ket (bits3 a b c)) =
      ket (bits3 a (xor b c) c) := by
  rw [placed2_cnot_eval_ket]
  congr 1; funext i; fin_cases i <;> rfl

private theorem swap01_bits3 (a b c : Bool) :
    (Circuit.mapWires (wire2 0 1 (by decide)) swapCnotCircuit).eval (ket (bits3 a b c)) =
      ket (bits3 b a c) := by
  simp only [swapCnotCircuit, Circuit.mapWires_cons, Circuit.mapWires_nil, placed2_mapWires,
    wire2_zero, wire2_one, Circuit.eval_cons, Circuit.eval_nil, placed2_cnot_eval_ket]
  congr 1
  funext i
  fin_cases i <;>
    simp only [bits3, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)] <;>
    cases a <;> cases b <;> rfl

private theorem ccz_phase_check (n : ℤ) (h : n % 8 = 0 ∨ n % 8 = 4) :
    Complex.exp ((n : ℂ) * (Complex.I * (Real.pi / 4))) = if n % 8 = 4 then (-1 : ℂ) else 1 := by
  have hdiv : n = 8 * (n / 8) + n % 8 := by omega
  have hexp8 (q : ℤ) : Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using Complex.exp_int_mul_two_pi_mul_I q
  conv_lhs => rw [hdiv]
  push_cast
  have hrewrite :
      ((8 : ℂ) * (n / 8 : ℤ) + (n % 8 : ℤ)) * (Complex.I * (Real.pi / 4)) =
        (n / 8 : ℤ) * (2 * Real.pi * Complex.I) + (n % 8 : ℤ) * (Complex.I * (Real.pi / 4)) := by
    ring
  rw [hrewrite, Complex.exp_add, hexp8, one_mul]
  rcases h with h0 | h4
  · simp [h0]
  · rw [h4, ite_eq_left rfl]
    simp only [Int.cast_ofNat]
    have hpi : (4 : ℂ) * (Complex.I * (Real.pi / 4)) = (Real.pi : ℂ) * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]

private theorem exp_octant_mul (m n : ℤ) :
    Complex.exp ((m : ℂ) * (Complex.I * (Real.pi / 4))) *
        Complex.exp ((n : ℂ) * (Complex.I * (Real.pi / 4))) =
      Complex.exp (((m + n : ℤ) : ℂ) * (Complex.I * (Real.pi / 4))) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phaseT_factor_eq (b : Bool) :
    (if b then Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
      Complex.exp (((if b then (1 : ℤ) else (0 : ℤ)) : ℤ) * (Complex.I * (Real.pi / 4))) := by
  cases b <;> simp

private theorem phaseTdag_factor_eq (b : Bool) :
    (if b then Complex.exp (-Complex.I * (Real.pi / 4)) else 1) =
      Complex.exp (((if b then (-1 : ℤ) else (0 : ℤ)) : ℤ) * (Complex.I * (Real.pi / 4))) := by
  cases b <;> simp

private theorem pauliZ_factor_eq (b : Bool) :
    (if b then (-1 : ℂ) else 1) =
      Complex.exp (((if b then (4 : ℤ) else (0 : ℤ)) : ℤ) * (Complex.I * (Real.pi / 4))) := by
  cases b
  · simp
  · simp only [↓reduceIte, Int.cast_ofNat]
    have hpi : (4 : ℂ) * (Complex.I * (Real.pi / 4)) = (Real.pi : ℂ) * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]

private theorem eval_cczGate_ket (x : Fin 3 → Bool) :
    unitaryEquiv cczGate (ket x) = (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hterm (z : Fin 3 → Bool) :
      (cczGate : Matrix _ _ ℂ) y z * (ket x).ofLp z =
        if z = x then (cczGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change (∑ z : Fin 3 → Bool, (cczGate : Matrix _ _ ℂ) y z * (ket x).ofLp z) = _
  simp_rw [hterm]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, cczGate_apply]
  split_ifs <;> simp

/-- Naïve line-topology `CCZ` circuit from `fig:swap` (`main.tex:994-1004`), with each `SWAP`
expanded into `3` native `CNOT`s (`6 + 2 × 3 = 12` `CNOT`s total). -/
noncomputable def cczNaiveCircuit : Circuit 3 :=
  [placed2 Gate.cnot 0 1 (by decide),
   placed1 phaseTdagGate 1,
   placed2 Gate.cnot 2 1 (by decide),
   placed1 Gate.phaseT 1,
   placed2 Gate.cnot 0 1 (by decide),
   placed1 Gate.phaseT 0,
   placed1 phaseTdagGate 1,
   placed2 Gate.cnot 2 1 (by decide),
   placed1 Gate.phaseT 1] ++
  Circuit.mapWires (wire2 0 1 (by decide)) swapCnotCircuit ++
  [placed2 Gate.cnot 2 1 (by decide),
   placed1 phaseTdagGate 1,
   placed1 Gate.phaseT 2,
   placed2 Gate.cnot 2 1 (by decide)] ++
  Circuit.mapWires (wire2 0 1 (by decide)) swapCnotCircuit

/-- `cczNaiveCircuit` uses `12` two-qubit (`CNOT`) gates (`main.tex:972, 994-1004`). -/
theorem cczNaiveCircuit_twoQubitCount : twoQubitCount cczNaiveCircuit = 12 := by
  simp [cczNaiveCircuit, swapCnotCircuit, placed1_arity, placed2_arity, placed2_mapWires]

/-- `cczNaiveCircuit` is native-`CNOT` topology-aware for `lineGraph3`. -/
theorem cczNaiveCircuit_topologyAware :
    IsNativeCnotTopologyAware lineGraph3 cczNaiveCircuit := by
  have h01 : lineGraph3.Adj 0 1 := (lineGraph3_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h21 : lineGraph3.Adj 2 1 :=
    (lineGraph3_adj_iff 2 1).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hhom : ∀ u v, edgeGraph2.Adj u v →
      lineGraph3.Adj (wire2 0 1 (by decide) u) (wire2 0 1 (by decide) v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [edgeGraph2, lineGraph3_adj_iff, wire2_zero, wire2_one]
  have hsw := swapCnotCircuit_topologyAware.mapWires (wire2 0 1 (by decide)) hhom
  have hpart1 : IsNativeCnotTopologyAware lineGraph3
      [placed2 Gate.cnot 0 1 (by decide),
       placed1 phaseTdagGate 1,
       placed2 Gate.cnot 2 1 (by decide),
       placed1 Gate.phaseT 1,
       placed2 Gate.cnot 0 1 (by decide),
       placed1 Gate.phaseT 0,
       placed1 phaseTdagGate 1,
       placed2 Gate.cnot 2 1 (by decide),
       placed1 Gate.phaseT 1] :=
    (((((((((isNativeCnotTopologyAware_nil lineGraph3).cons_placed1 _ 1).cons_cnot
      2 1 (by decide) h21).cons_placed1 _ 1).cons_placed1 _ 0).cons_cnot
      0 1 (by decide) h01).cons_placed1 _ 1).cons_cnot
      2 1 (by decide) h21).cons_placed1 _ 1).cons_cnot 0 1 (by decide) h01
  have hpart2 : IsNativeCnotTopologyAware lineGraph3
      [placed2 Gate.cnot 2 1 (by decide),
       placed1 phaseTdagGate 1,
       placed1 Gate.phaseT 2,
       placed2 Gate.cnot 2 1 (by decide)] :=
    ((((isNativeCnotTopologyAware_nil lineGraph3).cons_cnot
      2 1 (by decide) h21).cons_placed1 _ 2).cons_placed1 _ 1).cons_cnot 2 1 (by decide) h21
  exact ((hpart1.append hsw).append hpart2).append hsw

/-- **Theorem (`fig:swap`, `main.tex:994-1004`)**: the naïve `12`-`CNOT` line-topology circuit
implements `cczGate` identically. -/
theorem cczNaiveCircuit_matrix : cczNaiveCircuit.matrix = cczGate := by
  apply gate_eq_of_eval_ket
  intro x
  rw [bits3_eta x, eval_cczGate_ket]
  generalize x 0 = a, x 1 = b, x 2 = c
  change cczNaiveCircuit.eval (ket (bits3 a b c)) = _
  simp only [cczNaiveCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    cnot01_bits3, cnot21_bits3, swap01_bits3, placed1_phaseT_eval_ket, placed1_phaseTdag_eval_ket,
    bits3_zero, bits3_one, bits3_two, map_smul, smul_smul]
  conv_lhs => simp only [phaseT_factor_eq, phaseTdag_factor_eq]
  cases a <;> cases b <;> cases c <;>
    (simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
       Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, exp_octant_mul];
     congr 1;
     rw [ccz_phase_check _ (by decide)];
     norm_num)

/-- Simplified line-topology `CCZ` circuit from `fig:swap_simplified_better`
(`main.tex:974, 1006-1016`), using only `8` native `CNOT`s on `lineGraph3`. -/
noncomputable def cczSimplifiedCircuit : Circuit 3 :=
  [placed1 phaseTdagGate 0,
   placed1 phaseTdagGate 1,
   placed1 phaseTdagGate 2,
   placed2 Gate.cnot 0 1 (by decide),
   placed2 Gate.cnot 1 2 (by decide),
   placed2 Gate.cnot 0 1 (by decide),
   placed1 phaseTdagGate 2,
   placed2 Gate.cnot 1 2 (by decide),
   placed2 Gate.cnot 0 1 (by decide),
   placed1 Gate.pauliZ 2,
   placed1 Gate.pauliZ 1,
   placed1 Gate.phaseT 2,
   placed1 Gate.phaseT 1,
   placed2 Gate.cnot 1 2 (by decide),
   placed2 Gate.cnot 0 1 (by decide),
   placed1 Gate.pauliZ 2,
   placed1 Gate.phaseT 2,
   placed2 Gate.cnot 1 2 (by decide)]

/-- `cczSimplifiedCircuit` uses only `8` two-qubit (`CNOT`) gates
(`main.tex:974, 1006-1016`). -/
theorem cczSimplifiedCircuit_twoQubitCount : twoQubitCount cczSimplifiedCircuit = 8 := by
  simp [cczSimplifiedCircuit, placed1_arity, placed2_arity]

/-- `cczSimplifiedCircuit` is native-`CNOT` topology-aware for `lineGraph3`. -/
theorem cczSimplifiedCircuit_topologyAware :
    IsNativeCnotTopologyAware lineGraph3 cczSimplifiedCircuit := by
  have h01 : lineGraph3.Adj 0 1 := (lineGraph3_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : lineGraph3.Adj 1 2 :=
    (lineGraph3_adj_iff 1 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  unfold cczSimplifiedCircuit
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h01
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h12
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h01
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h12
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h01
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h12
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h01
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_placed1
  apply IsNativeCnotTopologyAware.cons_cnot _ _ _ h12
  exact isNativeCnotTopologyAware_nil lineGraph3

/-- **Theorem (`fig:swap_simplified_better`, `main.tex:974, 1006-1016`)**: the simplified `8`-`CNOT`
line-topology circuit implements `cczGate` identically with zero global phase. -/
theorem cczSimplifiedCircuit_matrix : cczSimplifiedCircuit.matrix = cczGate := by
  apply gate_eq_of_eval_ket
  intro x
  rw [bits3_eta x, eval_cczGate_ket]
  generalize x 0 = a, x 1 = b, x 2 = c
  change cczSimplifiedCircuit.eval (ket (bits3 a b c)) = _
  simp only [cczSimplifiedCircuit, Circuit.eval_cons, Circuit.eval_nil,
    cnot01_bits3, cnot12_bits3, placed1_phaseT_eval_ket, placed1_phaseTdag_eval_ket,
    placed1_pauliZ_eval_ket, bits3_zero, bits3_one, bits3_two, map_smul, smul_smul]
  conv_lhs => simp only [phaseT_factor_eq, phaseTdag_factor_eq, pauliZ_factor_eq]
  cases a <;> cases b <;> cases c <;>
    (simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
       Bool.not_true, Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
       exp_octant_mul];
     congr 1;
     rw [ccz_phase_check _ (by decide)];
     norm_num)

/-- The simplified line-topology `CCZ` circuit strictly reduces `CNOT` count from `12` to `8`
(`main.tex:972-974`). -/
theorem ccz_cnot_reduction :
    twoQubitCount cczSimplifiedCircuit < twoQubitCount cczNaiveCircuit := by
  rw [cczSimplifiedCircuit_twoQubitCount, cczNaiveCircuit_twoQubitCount]
  norm_num

/-! ### 4. Wire-lifting utilities, bit-flip masks, and general diffusion decomposition -/

/-- Lifting a circuit `C : Circuit m` along `e : Fin m ↪ Fin n` implements `place e C.matrix`. -/
theorem circuit_mapWires_matrix {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    (Circuit.mapWires e C).matrix = place e C.matrix := by
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_mapWires, place_apply]
  have hiff : AgreeOff e y x ↔ ∀ j, (¬ ∃ i, e i = j) → y j = x j := by
    simp only [AgreeOff, not_exists]
  exact if_congr hiff rfl rfl

/-- Lifting a circuit along an embedding preserves its two-qubit gate count. -/
theorem twoQubitCount_mapWires {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    twoQubitCount (Circuit.mapWires e C) = twoQubitCount C := by
  induction C with
  | nil => simp
  | cons g C ih =>
    simp only [Circuit.mapWires_cons, twoQubitCount_cons, ih]
    rfl

/-- Composition law for `place`: `place e U * place e V = place e (U * V)`. -/
theorem place_mul {m n : ℕ} (e : Fin m ↪ Fin n) (U V : Gate m) :
    place e U * place e V = place e (U * V) := by
  let C : Circuit m :=
    [{ arity := m, gate := V, wires := Function.Embedding.refl _ },
     { arity := m, gate := U, wires := Function.Embedding.refl _ }]
  have hC := circuit_mapWires_matrix e C
  have hlhs : (Circuit.mapWires e C).matrix = place e U * place e V := by
    simp only [C, Circuit.mapWires_cons, Circuit.mapWires_nil, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul]
    congr 1
  have hrhs : C.matrix = U * V := by
    simp only [C, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    congr 1 <;> (apply Subtype.ext; ext y x; simp [PlacedGate.matrix_apply, Function.comp_def])
  rw [hlhs, hrhs] at hC
  exact hC

/-- Circuit applying `X` (`Gate.not`) to every wire `i` where `mask i = true`. -/
noncomputable def xMaskCircuit {n : ℕ} (mask : Fin n → Bool) : Circuit n :=
  (List.finRange n).filterMap fun i ↦ if mask i then some (placed1 Gate.not i) else none

/-- Explicit gate-list characterization of `xMaskCircuit mask`. -/
theorem xMaskCircuit_eq_filterMap {n : ℕ} (mask : Fin n → Bool) :
    xMaskCircuit mask =
      (List.finRange n).filterMap fun i ↦ if mask i then some (placed1 Gate.not i) else none := by
  rfl

/-- `xMaskCircuit mask` uses zero two-qubit gates. -/
theorem twoQubitCount_xMaskCircuit {n : ℕ} (mask : Fin n → Bool) :
    twoQubitCount (xMaskCircuit mask) = 0 := by
  suffices ∀ l : List (Fin n),
      twoQubitCount (l.filterMap fun i ↦ if mask i then some (placed1 Gate.not i) else none) = 0
    from this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases mask a
    · simpa using ih
    · simpa [placed1_arity] using ih

/-- Every gate in `xMaskCircuit mask` has arity at most `1`. -/
theorem xMaskCircuit_arity_le_one {n : ℕ} (mask : Fin n → Bool) :
    ∀ g ∈ xMaskCircuit mask, g.arity ≤ 1 := by
  intro g hg
  rcases List.mem_filterMap.mp hg with ⟨i, _, hi⟩
  by_cases hm : mask i = true
  · simp only [hm, ↓reduceIte, Option.some.injEq] at hi
    subst hi; simp [placed1_arity]
  · simp [hm] at hi

/-- `xMaskCircuit mask` is native-`CNOT` topology-aware for every coupling graph `G`. -/
theorem xMaskCircuit_topologyAware {n : ℕ} (G : SimpleGraph (Fin n)) (mask : Fin n → Bool) :
    IsNativeCnotTopologyAware G (xMaskCircuit mask) :=
  isNativeCnotTopologyAware_of_arity_le_one G (xMaskCircuit_arity_le_one mask)

/-- `xMaskCircuit mask` implements `bitFlipGate mask` identically. -/
theorem xMaskCircuit_matrix {n : ℕ} (mask : Fin n → Bool) :
    (xMaskCircuit mask).matrix = bitFlipGate mask := by
  have hlist (l : List (Fin n)) (hl : l.Nodup) (x : Fin n → Bool) :
      Circuit.eval
          (l.filterMap fun i ↦ if mask i then some (placed1 Gate.not i) else none) (ket x) =
        ket fun j ↦ if j ∈ l ∧ mask j then !x j else x j := by
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      have ha_not : a ∉ l := (List.nodup_cons.mp hl).1
      have hl_nd : l.Nodup := (List.nodup_cons.mp hl).2
      rw [List.filterMap_cons]
      cases hma : mask a
      · simp only [Bool.false_eq_true, ↓reduceIte, ih hl_nd]
        congr 1; funext j
        by_cases hja : j = a
        · subst hja; simp [hma, ha_not]
        · simp [hja]
      · simp only [↓reduceIte, Circuit.eval_cons, placed1_not_eval_ket, ih hl_nd]
        congr 1; funext j
        by_cases hja : j = a
        · subst hja; simp [hma, ha_not]
        · simp [hja]
  apply gate_eq_of_eval_ket
  intro x
  change (xMaskCircuit mask).eval (ket x) = _
  rw [xMaskCircuit, hlist (List.finRange n) (List.nodup_finRange n) x]
  ext y
  rw [ket_apply, unitaryEquiv_bitFlipGate_apply, ket_apply]
  have hiff : (y = fun j ↦ if j ∈ List.finRange n ∧ mask j then !x j else x j) ↔
      (fun i ↦ xor (y i) (mask i)) = x := by
    simp only [funext_iff, List.mem_finRange, true_and]
    constructor <;> intro h j
    · rw [h j]; cases mask j <;> cases x j <;> rfl
    · have hj := h j; cases hm : mask j <;> cases hx : x j <;> cases hy : y j <;> simp_all
  exact if_congr hiff rfl rfl

private theorem placed1_hadamard_involutive {n : ℕ} (a : Fin n) (ψ : Qubits n) :
    (placed1 Gate.hadamard a).eval ((placed1 Gate.hadamard a).eval ψ) = ψ := by
  have hsqrt2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext y
  simp only [placed1_hadamard_eval_apply, Function.update_idem, Function.update_self,
    Bool.false_eq_true, ↓reduceIte, one_mul]
  cases hya : y a
  · have hyf : Function.update y a false = y := by
      funext j; by_cases h : j = a <;> simp [h, hya]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hyf]
    linear_combination (2 * ψ.ofLp y) * hsqrt2
  · have hyt : Function.update y a true = y := by
      funext j; by_cases h : j = a <;> simp [h, hya]
    simp only [↓reduceIte, hyt]
    linear_combination (2 * ψ.ofLp y) * hsqrt2

private theorem placed1_hadamard_comm {n : ℕ} {a b : Fin n} (hab : a ≠ b) (ψ : Qubits n) :
    (placed1 Gate.hadamard a).eval ((placed1 Gate.hadamard b).eval ψ) =
      (placed1 Gate.hadamard b).eval ((placed1 Gate.hadamard a).eval ψ) := by
  ext y
  have hcomm (u v : Bool) :
      Function.update (Function.update y a u) b v =
        Function.update (Function.update y b v) a u := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [hab]
    · by_cases hjb : j = b
      · subst hjb; simp [hja]
      · simp [hja, hjb]
  simp only [placed1_hadamard_eval_apply, Function.update_of_ne hab, Function.update_of_ne hab.symm,
    hcomm]
  cases y a <;> cases y b <;> simp <;> ring

/-- The full Hadamard layer `H^{⊗k}` is involutive (`(H^{⊗k})² = I`). -/
theorem hadamardLayer_matrix_mul_self (k : ℕ) :
    (hadamardLayer k).matrix * (hadamardLayer k).matrix = 1 := by
  have hcomm_list (a : Fin k) (l : List (Fin k)) (ha : a ∉ l) (ψ : Qubits k) :
      (placed1 Gate.hadamard a).eval (Circuit.eval (l.map (placed1 Gate.hadamard)) ψ) =
        Circuit.eval (l.map (placed1 Gate.hadamard)) ((placed1 Gate.hadamard a).eval ψ) := by
    induction l generalizing ψ with
    | nil => simp
    | cons b l ih =>
      have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
      have hal : a ∉ l := fun h ↦ ha (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, Circuit.eval_cons]
      rw [ih hal, placed1_hadamard_comm hab]
  have hlist (l : List (Fin k)) (hl : l.Nodup) (ψ : Qubits k) :
      Circuit.eval (l.map (placed1 Gate.hadamard))
        (Circuit.eval (l.map (placed1 Gate.hadamard)) ψ) = ψ := by
    induction l generalizing ψ with
    | nil => simp
    | cons a l ih =>
      have ha : a ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      simp only [List.map_cons, Circuit.eval_cons]
      rw [← hcomm_list a l ha, ih hl', placed1_hadamard_involutive]
  apply gate_eq_of_eval_ket
  intro x
  rw [unitaryEquiv_mul, unitaryEquiv_one]
  change (hadamardLayer k).eval ((hadamardLayer k).eval (ket x)) = ket x
  rw [hadamardLayer_eq_map]
  exact hlist (List.finRange k) (List.nodup_finRange k) (ket x)

/-- **General diffusion decomposition (`main.tex:976, 1017-1036`)**: for every `k : ℕ`,
`H^{⊗k} X^{⊗k} MCZ_k X^{⊗k} H^{⊗k} = -G_k`, where `MCZ_k = singlePhaseOracle (fun _ ↦ true)`. -/
theorem neg_diffusionGate_eq_hadamard_x_mcz (k : ℕ) (ψ : Qubits k) :
    unitaryEquiv ((hadamardLayer k).matrix * bitFlipGate (fun _ ↦ true) *
        singlePhaseOracle (fun _ ↦ true) * bitFlipGate (fun _ ↦ true) *
        (hadamardLayer k).matrix) ψ =
      (-1 : ℂ) • unitaryEquiv (diffusionGate k) ψ := by
  have hconj :
      bitFlipGate (fun _ : Fin k ↦ true) * singlePhaseOracle (fun _ : Fin k ↦ true) *
        bitFlipGate (fun _ : Fin k ↦ true) = singlePhaseOracle (fun _ : Fin k ↦ false) := by
    have h1 := bitFlipGate_conj_singlePhaseOracle (fun _ : Fin k ↦ true)
    have hbf := bitFlipGate_mul_self (fun _ : Fin k ↦ true)
    calc bitFlipGate (fun _ : Fin k ↦ true) * singlePhaseOracle (fun _ : Fin k ↦ true) *
          bitFlipGate (fun _ : Fin k ↦ true)
        = bitFlipGate (fun _ : Fin k ↦ true) *
            (bitFlipGate (fun _ : Fin k ↦ true) * singlePhaseOracle (fun _ : Fin k ↦ false) *
              bitFlipGate (fun _ : Fin k ↦ true)) * bitFlipGate (fun _ : Fin k ↦ true) := by rw [h1]
      _ = (bitFlipGate (fun _ : Fin k ↦ true) * bitFlipGate (fun _ : Fin k ↦ true)) *
            singlePhaseOracle (fun _ : Fin k ↦ false) *
            (bitFlipGate (fun _ : Fin k ↦ true) * bitFlipGate (fun _ : Fin k ↦ true)) := by
          simp only [mul_assoc]
      _ = singlePhaseOracle (fun _ : Fin k ↦ false) := by rw [hbf, one_mul, mul_one]
  have hassoc :
      (hadamardLayer k).matrix * bitFlipGate (fun _ ↦ true) *
          singlePhaseOracle (fun _ ↦ true) * bitFlipGate (fun _ ↦ true) *
          (hadamardLayer k).matrix =
        (hadamardLayer k).matrix * singlePhaseOracle (fun _ ↦ false) *
          (hadamardLayer k).matrix := by
    calc _ = (hadamardLayer k).matrix *
            (bitFlipGate (fun _ ↦ true) * singlePhaseOracle (fun _ ↦ true) *
              bitFlipGate (fun _ ↦ true)) * (hadamardLayer k).matrix := by
          simp only [mul_assoc]
      _ = _ := by rw [hconj]
  rw [hassoc, unitaryEquiv_mul, unitaryEquiv_mul]
  have horacle (φ : Qubits k) :
      unitaryEquiv (singlePhaseOracle (fun _ ↦ false)) φ =
        φ - (2 * φ.ofLp (fun _ ↦ false)) • ket (fun _ ↦ false) := by
    ext y
    rw [unitaryEquiv_singlePhaseOracle_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ket_apply]
    by_cases hy : y = fun _ ↦ false
    · subst hy; simp; ring
    · simp [hy]
  rw [horacle, map_sub, map_smul]
  have hHH :
      unitaryEquiv (hadamardLayer k).matrix (unitaryEquiv (hadamardLayer k).matrix ψ) = ψ := by
    rw [← unitaryEquiv_mul, hadamardLayer_matrix_mul_self, unitaryEquiv_one]
  have hH0 : unitaryEquiv (hadamardLayer k).matrix (ket (fun _ ↦ false)) = uniformState k :=
    hadamardLayer_eval_ket_zero k
  let H : Matrix (Fin k → Bool) (Fin k → Bool) ℂ := (hadamardLayer k).matrix
  have hH_star : star H = H := by
    have hunit : star H * H = 1 := Matrix.mem_unitaryGroup_iff'.mp (hadamardLayer k).matrix.2
    have hsq : H * H = 1 := congrArg Subtype.val (hadamardLayer_matrix_mul_self k)
    calc star H = star H * 1 := (Matrix.mul_one _).symm
      _ = star H * (H * H) := by rw [hsq]
      _ = (star H * H) * H := (Matrix.mul_assoc _ _ _).symm
      _ = H := by rw [hunit, Matrix.one_mul]
  have hH_col0 (x : Fin k → Bool) :
      H (fun _ ↦ false) x = (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) := by
    have hcol : H x (fun _ ↦ false) = (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) := by
      have h1 := congrFun (congrArg WithLp.ofLp (hadamardLayer_eval_ket_zero k)) x
      rwa [Circuit.eval_ket_apply, uniformState_apply] at h1
    have hst := congrFun (congrFun hH_star (fun _ ↦ false)) x
    rw [← hst, Matrix.star_apply, hcol, Complex.star_def, Complex.conj_ofReal]
  have hHψ0 :
      (unitaryEquiv (hadamardLayer k).matrix ψ).ofLp (fun _ ↦ false) =
        (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) * ∑ x : Fin k → Bool, ψ.ofLp x := by
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact congrArg (· * ψ.ofLp x) (hH_col0 x)
  rw [hHH, hH0, hHψ0]
  have hinv_sq :
      (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) =
        ((2 ^ k : ℕ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  ext y
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    uniformState_apply]
  have hdiff :
      (unitaryEquiv (diffusionGate k) ψ).ofLp y =
        (2 / ((2 ^ k : ℕ) : ℂ)) * (∑ x : Fin k → Bool, ψ.ofLp x) - ψ.ofLp y := by
    have h := unitaryEquiv_place_diffusionGate_apply (Equiv.refl (Fin k)).toEmbedding ψ y
    have hplace_id :
        place (Equiv.refl (Fin k)).toEmbedding (diffusionGate k) = diffusionGate k := by
      apply Subtype.ext; ext a b; simp [place_apply, Function.comp_def]
    rw [hplace_id] at h
    rw [h]
    congr 1
    congr 1
    · push_cast; rfl
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact congrArg ψ.ofLp (funext fun i ↦ glue_apply_emb (Equiv.refl (Fin k)).toEmbedding w y i)
  rw [hdiff, div_eq_mul_inv]
  linear_combination -(2 * ∑ x : Fin k → Bool, ψ.ofLp x) * hinv_sq

end Papers.arxiv_2007_06539
