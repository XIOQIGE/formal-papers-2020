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

public import Papers.arxiv_2007_06539.CircuitIdentities

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Topology-Aware Local Diffusion Circuits (`arXiv:2007.06539`, Appendix B)

This module constructs and verifies the hardware-topology-aware 2-qubit and 3-qubit diffusion
circuits used on IBM Q Vigo (`main.tex:718, 853, 976, 1017-1036`):

- `diffusorAdjCircuit`: adjacent 2-qubit diffusor (`-G_2`) in `1` `CNOT` (`main.tex:976`).
- `diffusorSeparatedNaiveCircuit` (`7` `CNOT`s) and `diffusorSeparatedImprovedCircuit` (`3`
  `CNOT`s): separated 2-qubit diffusors on `(q_0, q_2)` across ancilla `q_1 = |0⟩`
  (`fig:better_diffusor`, `main.tex:976, 1017-1036`), proving strict `CNOT` reduction `3 < 7` and
  a sharpness counterexample (`diffusorSeparatedImproved_ne_at_ancilla_one`) showing that the
  `q_1 = |0⟩` hypothesis cannot be dropped.
- `diffusor3LineAncillaCircuit`: 3-qubit diffusor (`-G_3`) on line-separated qubits `(0, 2, 3)`
  of the 4-qubit line `0 — 1 — 2 — 3` with ancilla `q_1 = |0⟩` in `10` `CNOT`s (`main.tex:718,
  853`).
-/

public section

namespace Papers.arxiv_2007_06539

open Matrix Finset Cslib.Quantum Cslib.Circuits.Frontier

/-! ### Private 3-qubit basis and sum helpers -/

private def dBits3 (a b c : Bool) : Fin 3 → Bool :=
  fun i ↦ match i with | 0 => a | 1 => b | 2 => c

private theorem dBits3_eta (x : Fin 3 → Bool) : x = dBits3 (x 0) (x 1) (x 2) := by
  funext i; fin_cases i <;> rfl

private theorem cnot01_dBits3 (a b c : Bool) :
    (placed2 Gate.cnot 0 1 (by decide)).eval (ket (dBits3 a b c)) =
      ket (dBits3 a (xor b a) c) := by
  rw [placed2_cnot_eval_ket]
  congr 1; funext i; fin_cases i <;> rfl

private theorem eval_five_append {n : ℕ} (C₁ C₂ C₃ C₄ C₅ : Circuit n) (ψ : Qubits n) :
    (C₁ ++ C₂ ++ C₃ ++ C₄ ++ C₅).eval ψ =
      C₅.eval (C₄.eval (C₃.eval (C₂.eval (C₁.eval ψ)))) := by
  simp only [Circuit.eval_append]

private theorem qubits_eq_sum_ket {n : ℕ} (φ : Qubits n) :
    φ = ∑ x : Fin n → Bool, φ.ofLp x • ket x := by
  have hsum (s : Finset (Fin n → Bool)) (y : Fin n → Bool) :
      (∑ x ∈ s, φ.ofLp x • ket x).ofLp y = ∑ x ∈ s, (φ.ofLp x • ket x).ofLp y := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  ext y
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [Ne.symm hx]) (fun h ↦ absurd (mem_univ _) h)]
  simp

private theorem swap01_dBits3 (a b c : Bool) :
    (Circuit.mapWires (wire2 (0 : Fin 3) 1 (by decide)) swapCnotCircuit).eval
        (ket (dBits3 a b c)) =
      ket (dBits3 b a c) := by
  change unitaryEquiv
    (Circuit.mapWires (wire2 (0 : Fin 3) 1 (by decide)) swapCnotCircuit).matrix _ = _
  rw [circuit_mapWires_matrix, swapCnotCircuit_matrix]
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  have ht (z : Fin 3 → Bool) :
      (place (wire2 (0 : Fin 3) 1 (by decide)) swapGate : Matrix _ _ ℂ) y z *
          (ket (dBits3 a b c)).ofLp z =
        if z = dBits3 a b c then
          (place (wire2 (0 : Fin 3) 1 (by decide)) swapGate : Matrix _ _ ℂ) y z
        else 0 := by rw [ket_apply]; split_ifs <;> simp
  change (∑ z : Fin 3 → Bool, _) = _
  simp_rw [ht]
  rw [Finset.sum_eq_single (dBits3 a b c) (fun z _ hz ↦ ite_eq_right hz)
    (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, place_apply, swapGate_apply, Function.comp_apply, wire2_zero, wire2_one,
    dBits3]
  have h1 : (∀ j : Fin 3, (¬ ∃ i, wire2 (0 : Fin 3) 1 (by decide) i = j) →
      y j = (match j with | 0 => a | 1 => b | 2 => c)) ↔ y 2 = c := by
    constructor
    · intro h; exact h 2 fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [wire2_zero, wire2_one] at hi
    · intro h j hj; fin_cases j
      · exact absurd ⟨0, wire2_zero (0 : Fin 3) 1 _⟩ hj
      · exact absurd ⟨1, wire2_one (0 : Fin 3) 1 _⟩ hj
      · exact h
  have h2 : (y = dBits3 b a c) ↔ (y 0 = b ∧ y 1 = a ∧ y 2 = c) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases a <;> cases b <;> cases c <;> simp

private theorem eval_place_czGate_ket {n : ℕ} (e : Fin 2 ↪ Fin n) (u : Fin n → Bool) :
    unitaryEquiv (place e czGate) (ket u) =
      (if u (e 0) && u (e 1) then (-1 : ℂ) else 1) • ket u := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have ht (z : Fin n → Bool) :
      (place e czGate : Matrix _ _ ℂ) y z * (ket u).ofLp z =
        if z = u then (place e czGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change (∑ z : Fin n → Bool, _) = _
  simp_rw [ht]
  rw [Finset.sum_eq_single u (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, place_apply, czGate_apply, Function.comp_apply]
  have hall : ((∀ j, (¬ ∃ i, e i = j) → y j = u j) ∧ y ∘ e = u ∘ e) ↔ y = u := by
    constructor
    · rintro ⟨hoff, hon⟩; funext j
      by_cases hj : ∃ i, e i = j
      · rcases hj with ⟨i, rfl⟩; exact congrFun hon i
      · exact hoff j hj
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h1 : ∀ j, (¬ ∃ i, e i = j) → y j = u j
  · by_cases h2 : y ∘ e = u ∘ e
    · have hy := hall.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy, mul_one]
    · have hy : y ≠ u := fun h' ↦ h2 (hall.mpr h').2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hy, mul_zero]
  · have hy : y ≠ u := fun h' ↦ h1 (hall.mpr h').1
    rw [ite_eq_right h1, ite_eq_right hy, mul_zero]

private theorem eval_place_cczGate_ket {n : ℕ} (e : Fin 3 ↪ Fin n) (u : Fin n → Bool) :
    unitaryEquiv (place e cczGate) (ket u) =
      (if u (e 0) && u (e 1) && u (e 2) then (-1 : ℂ) else 1) • ket u := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have ht (z : Fin n → Bool) :
      (place e cczGate : Matrix _ _ ℂ) y z * (ket u).ofLp z =
        if z = u then (place e cczGate : Matrix _ _ ℂ) y z else 0 := by
    rw [ket_apply]; split_ifs <;> simp
  change (∑ z : Fin n → Bool, _) = _
  simp_rw [ht]
  rw [Finset.sum_eq_single u (fun z _ hz ↦ ite_eq_right hz) (fun h ↦ absurd (mem_univ _) h)]
  simp only [↓reduceIte, place_apply, cczGate_apply, Function.comp_apply]
  have hall : ((∀ j, (¬ ∃ i, e i = j) → y j = u j) ∧ y ∘ e = u ∘ e) ↔ y = u := by
    constructor
    · rintro ⟨hoff, hon⟩; funext j
      by_cases hj : ∃ i, e i = j
      · rcases hj with ⟨i, rfl⟩; exact congrFun hon i
      · exact hoff j hj
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases h1 : ∀ j, (¬ ∃ i, e i = j) → y j = u j
  · by_cases h2 : y ∘ e = u ∘ e
    · have hy := hall.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy, mul_one]
    · have hy : y ≠ u := fun h' ↦ h2 (hall.mpr h').2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hy, mul_zero]
  · have hy : y ≠ u := fun h' ↦ h1 (hall.mpr h').1
    rw [ite_eq_right h1, ite_eq_right hy, mul_zero]

private theorem place_preserves_zero_off {n m : ℕ} (e : Fin m ↪ Fin n) (a : Fin n)
    (ha : ∀ i : Fin m, e i ≠ a) (U : Gate m) (φ : Qubits n)
    (hφ : ∀ x : Fin n → Bool, x a = true → φ.ofLp x = 0) :
    ∀ x : Fin n → Bool, x a = true → (unitaryEquiv (place e U) φ).ofLp x = 0 := by
  intro x hxa
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hza : z a = true
  · rw [hφ z hza, mul_zero]
  · rw [place_apply]
    have hnot : ¬ (∀ j, (¬ ∃ i, e i = j) → x j = z j) := by
      intro h
      have h1 := h a fun ⟨i, hi⟩ ↦ ha i hi
      rw [hxa] at h1
      exact hza h1.symm
    rw [ite_eq_right hnot, zero_mul]

/-! ### 1. Adjacent 2-qubit diffusor (`1` `CNOT`, `main.tex:976`) -/

/-- Adjacent 2-qubit diffusor circuit implementing `-G_2` in `1` `CNOT` (`main.tex:976`). -/
noncomputable def diffusorAdjCircuit : Circuit 2 :=
  hadamardLayer 2 ++ xMaskCircuit (fun _ ↦ true) ++ czCnotCircuit ++
    xMaskCircuit (fun _ ↦ true) ++ hadamardLayer 2

/-- `diffusorAdjCircuit` uses exactly `1` two-qubit (`CNOT`) gate (`main.tex:976`). -/
theorem diffusorAdjCircuit_twoQubitCount : twoQubitCount diffusorAdjCircuit = 1 := by
  simp [diffusorAdjCircuit, twoQubitCount_append, twoQubitCount_hadamardLayer,
    twoQubitCount_xMaskCircuit, czCnotCircuit_twoQubitCount]

/-- `diffusorAdjCircuit` is native-`CNOT` topology-aware for `edgeGraph2`. -/
theorem diffusorAdjCircuit_topologyAware :
    IsNativeCnotTopologyAware edgeGraph2 diffusorAdjCircuit :=
  ((((hadamardLayer_topologyAware edgeGraph2).append
      (xMaskCircuit_topologyAware edgeGraph2 _)).append
      czCnotCircuit_topologyAware).append
      (xMaskCircuit_topologyAware edgeGraph2 _)).append
      (hadamardLayer_topologyAware edgeGraph2)

/-- **Theorem (`main.tex:976`)**: `diffusorAdjCircuit` implements `-G_2` identically. -/
theorem diffusorAdjCircuit_eval (ψ : Qubits 2) :
    diffusorAdjCircuit.eval ψ = (-1 : ℂ) • unitaryEquiv (diffusionGate 2) ψ := by
  have hcz : czGate = singlePhaseOracle (fun _ : Fin 2 ↦ true) := by
    apply Subtype.ext; ext y x
    rw [czGate_apply, singlePhaseOracle_apply]
    have hiff : (x = fun _ : Fin 2 ↦ true) ↔ (x 0 && x 1) = true := by
      simp [funext_iff, Fin.forall_fin_two]
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]; exact if_congr hiff.symm rfl rfl
    · simp [hyx]
  change unitaryEquiv diffusorAdjCircuit.matrix ψ = _
  simp only [diffusorAdjCircuit, Circuit.matrix_append, xMaskCircuit_matrix, czCnotCircuit_matrix,
    hcz]
  simpa only [mul_assoc] using neg_diffusionGate_eq_hadamard_x_mcz 2 ψ

/-! ### 2. Separated 2-qubit diffusors (`fig:better_diffusor`, `7` vs. `3` `CNOT`s) -/

/-- Naïve separated 2-qubit diffusor on qubits `(0, 2)` separated by ancilla `1`
(`fig:better_diffusor` (a), `main.tex:976, 1019-1025`), using `2` `SWAP`s + `1` `CZ` = `7`
`CNOT`s. -/
noncomputable def diffusorSeparatedNaiveCircuit : Circuit 3 :=
  Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2) ++
  Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) ++
  Circuit.mapWires (wire2 0 1 (by decide)) swapCnotCircuit ++
  Circuit.mapWires (wire2 1 2 (by decide)) czCnotCircuit ++
  Circuit.mapWires (wire2 0 1 (by decide)) swapCnotCircuit ++
  Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) ++
  Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2)

/-- `diffusorSeparatedNaiveCircuit` uses `7` two-qubit (`CNOT`) gates
(`fig:better_diffusor` (a), `main.tex:976, 1019`). -/
theorem diffusorSeparatedNaiveCircuit_twoQubitCount :
    twoQubitCount diffusorSeparatedNaiveCircuit = 7 := by
  simp [diffusorSeparatedNaiveCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_hadamardLayer, twoQubitCount_xMaskCircuit, swapCnotCircuit_twoQubitCount,
    czCnotCircuit_twoQubitCount]

/-- `diffusorSeparatedNaiveCircuit` is native-`CNOT` topology-aware for `lineGraph3`. -/
theorem diffusorSeparatedNaiveCircuit_topologyAware :
    IsNativeCnotTopologyAware lineGraph3 diffusorSeparatedNaiveCircuit := by
  have h01 : ∀ u v, edgeGraph2.Adj u v →
      lineGraph3.Adj (wire2 0 1 (by decide) u) (wire2 0 1 (by decide) v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [edgeGraph2_adj_iff, lineGraph3_adj_iff, wire2_zero, wire2_one]
  have h12 : ∀ u v, edgeGraph2.Adj u v →
      lineGraph3.Adj (wire2 1 2 (by decide) u) (wire2 1 2 (by decide) v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [edgeGraph2_adj_iff, lineGraph3_adj_iff, wire2_zero, wire2_one]
  have h02_1q : ∀ {C : Circuit 2}, (∀ g ∈ C, g.arity ≤ 1) →
      IsNativeCnotTopologyAware lineGraph3 (Circuit.mapWires (wire2 0 2 (by decide)) C) := by
    intro C hC
    refine isNativeCnotTopologyAware_of_arity_le_one lineGraph3 fun g hg ↦ ?_
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hC g₀ hg₀
  exact ((((((h02_1q (hadamardLayer_arity_le_one 2)).append
      (h02_1q (xMaskCircuit_arity_le_one _))).append
      (swapCnotCircuit_topologyAware.mapWires _ h01)).append
      (czCnotCircuit_topologyAware.mapWires _ h12)).append
      (swapCnotCircuit_topologyAware.mapWires _ h01)).append
      (h02_1q (xMaskCircuit_arity_le_one _))).append
      (h02_1q (hadamardLayer_arity_le_one 2))

/-- **Theorem (`fig:better_diffusor` (a), `main.tex:1019-1025`)**: the naïve `7`-`CNOT` separated
diffusor implements `-G_2` on qubits `(0, 2)` for every 3-qubit state `ψ`. -/
theorem diffusorSeparatedNaiveCircuit_eval (ψ : Qubits 3) :
    diffusorSeparatedNaiveCircuit.eval ψ =
      (-1 : ℂ) • unitaryEquiv (place (wire2 0 2 (by decide)) (diffusionGate 2)) ψ := by
  have hmid :
      place (wire2 (0 : Fin 3) 1 (by decide)) swapGate *
          place (wire2 (1 : Fin 3) 2 (by decide)) czGate *
          place (wire2 (0 : Fin 3) 1 (by decide)) swapGate =
        place (wire2 (0 : Fin 3) 2 (by decide)) czGate := by
    apply gate_eq_of_eval_ket
    intro x
    rw [dBits3_eta x]
    generalize x 0 = a, x 1 = b, x 2 = c
    have hsw (u v w : Bool) :
        unitaryEquiv (place (wire2 (0 : Fin 3) 1 (by decide)) swapGate) (ket (dBits3 u v w)) =
          ket (dBits3 v u w) := by
      rw [← swapCnotCircuit_matrix, ← circuit_mapWires_matrix]
      exact swap01_dBits3 u v w
    rw [unitaryEquiv_mul, unitaryEquiv_mul, hsw, eval_place_czGate_ket, map_smul, hsw,
      eval_place_czGate_ket]
    simp [wire2_zero, wire2_one, dBits3]
  have hmat :
      diffusorSeparatedNaiveCircuit.matrix =
        place (wire2 (0 : Fin 3) 2 (by decide)) diffusorAdjCircuit.matrix := by
    simp only [diffusorSeparatedNaiveCircuit, Circuit.matrix_append, circuit_mapWires_matrix,
      swapCnotCircuit_matrix, czCnotCircuit_matrix]
    calc place (wire2 (0 : Fin 3) 2 (by decide)) (hadamardLayer 2).matrix *
            (place (wire2 (0 : Fin 3) 2 (by decide)) (xMaskCircuit (fun _ ↦ true)).matrix *
              (place (wire2 (0 : Fin 3) 1 (by decide)) swapGate *
                (place (wire2 (1 : Fin 3) 2 (by decide)) czGate *
                  (place (wire2 (0 : Fin 3) 1 (by decide)) swapGate *
                    (place (wire2 (0 : Fin 3) 2 (by decide))
                        (xMaskCircuit (fun _ ↦ true)).matrix *
                      place (wire2 (0 : Fin 3) 2 (by decide)) (hadamardLayer 2).matrix)))))
        = place (wire2 (0 : Fin 3) 2 (by decide)) (hadamardLayer 2).matrix *
            place (wire2 (0 : Fin 3) 2 (by decide)) (xMaskCircuit (fun _ ↦ true)).matrix *
            (place (wire2 (0 : Fin 3) 1 (by decide)) swapGate *
              place (wire2 (1 : Fin 3) 2 (by decide)) czGate *
              place (wire2 (0 : Fin 3) 1 (by decide)) swapGate) *
            place (wire2 (0 : Fin 3) 2 (by decide)) (xMaskCircuit (fun _ ↦ true)).matrix *
            place (wire2 (0 : Fin 3) 2 (by decide)) (hadamardLayer 2).matrix := by
          simp only [mul_assoc]
      _ = place (wire2 (0 : Fin 3) 2 (by decide)) diffusorAdjCircuit.matrix := by
          rw [hmid]
          simp only [place_mul, diffusorAdjCircuit, Circuit.matrix_append, czCnotCircuit_matrix,
            mul_assoc]
  have hneg :
      (diffusorAdjCircuit.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        (-1 : ℂ) • (diffusionGate 2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
    ext y x
    have hx := congrFun (congrArg WithLp.ofLp (diffusorAdjCircuit_eval (ket x))) y
    simpa [Circuit.eval_ket_apply, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
      PiLp.smul_apply, smul_eq_mul] using hx
  change unitaryEquiv diffusorSeparatedNaiveCircuit.matrix ψ = _
  rw [hmat]
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul,
    unitaryEquiv_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [place_apply, place_apply, hneg]
  split_ifs <;> simp

/-- Improved separated 2-qubit diffusor on qubits `(0, 2)` separated by ancilla `q_1 = |0⟩`
(`fig:better_diffusor` (b), `main.tex:976, 1027-1035`), using only `3` native `CNOT`s. -/
noncomputable def diffusorSeparatedImprovedCircuit : Circuit 3 :=
  Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2) ++
  Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) ++
  [placed2 Gate.cnot 0 1 (by decide)] ++
  Circuit.mapWires (wire2 1 2 (by decide)) czCnotCircuit ++
  [placed2 Gate.cnot 0 1 (by decide)] ++
  Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) ++
  Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2)

/-- `diffusorSeparatedImprovedCircuit` uses only `3` two-qubit (`CNOT`) gates
(`fig:better_diffusor` (b), `main.tex:976, 1027`). -/
theorem diffusorSeparatedImprovedCircuit_twoQubitCount :
    twoQubitCount diffusorSeparatedImprovedCircuit = 3 := by
  simp [diffusorSeparatedImprovedCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_hadamardLayer, twoQubitCount_xMaskCircuit, placed2_arity,
    czCnotCircuit_twoQubitCount]

/-- `diffusorSeparatedImprovedCircuit` is native-`CNOT` topology-aware for `lineGraph3`. -/
theorem diffusorSeparatedImprovedCircuit_topologyAware :
    IsNativeCnotTopologyAware lineGraph3 diffusorSeparatedImprovedCircuit := by
  have h01 : lineGraph3.Adj 0 1 := (lineGraph3_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : ∀ u v, edgeGraph2.Adj u v →
      lineGraph3.Adj (wire2 1 2 (by decide) u) (wire2 1 2 (by decide) v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [edgeGraph2_adj_iff, lineGraph3_adj_iff, wire2_zero, wire2_one]
  have h02_1q : ∀ {C : Circuit 2}, (∀ g ∈ C, g.arity ≤ 1) →
      IsNativeCnotTopologyAware lineGraph3 (Circuit.mapWires (wire2 0 2 (by decide)) C) := by
    intro C hC
    refine isNativeCnotTopologyAware_of_arity_le_one lineGraph3 fun g hg ↦ ?_
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hC g₀ hg₀
  have hcnot01 : IsNativeCnotTopologyAware lineGraph3 [placed2 Gate.cnot 0 1 (by decide)] :=
    (isNativeCnotTopologyAware_nil lineGraph3).cons_cnot 0 1 (by decide) h01
  exact ((((((h02_1q (hadamardLayer_arity_le_one 2)).append
      (h02_1q (xMaskCircuit_arity_le_one _))).append hcnot01).append
      (czCnotCircuit_topologyAware.mapWires _ h12)).append hcnot01).append
      (h02_1q (xMaskCircuit_arity_le_one _))).append
      (h02_1q (hadamardLayer_arity_le_one 2))

/-- **Theorem (`fig:better_diffusor` (b), `main.tex:976, 1027-1035`)**: on any 3-qubit state `ψ`
whose separating qubit `q_1` is in `|0⟩`, the `3`-`CNOT` improved circuit implements `-G_2` on
qubits `(0, 2)` and leaves `q_1` in `|0⟩`. -/
theorem diffusorSeparatedImprovedCircuit_eval (ψ : Qubits 3)
    (hψ : ∀ x : Fin 3 → Bool, x 1 = true → ψ.ofLp x = 0) :
    diffusorSeparatedImprovedCircuit.eval ψ =
      (-1 : ℂ) • unitaryEquiv (place (wire2 0 2 (by decide)) (diffusionGate 2)) ψ := by
  rw [← diffusorSeparatedNaiveCircuit_eval ψ]
  simp only [diffusorSeparatedImprovedCircuit, diffusorSeparatedNaiveCircuit, Circuit.eval_append]
  congr 1; congr 1
  set φ := (Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true))).eval
    ((Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2)).eval ψ)
  have hnot1 : ∀ i : Fin 2, wire2 (0 : Fin 3) 2 (by decide) i ≠ 1 := by
    intro i; fin_cases i <;> simp [wire2_zero, wire2_one]
  have hφ : ∀ x : Fin 3 → Bool, x 1 = true → φ.ofLp x = 0 := by
    change ∀ x, x 1 = true →
      (unitaryEquiv (Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true))).matrix
        (unitaryEquiv (Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2)).matrix ψ)).ofLp x
        = 0
    rw [circuit_mapWires_matrix, circuit_mapWires_matrix]
    exact place_preserves_zero_off _ 1 hnot1 _ _ (place_preserves_zero_off _ 1 hnot1 _ ψ hψ)
  rw [qubits_eq_sum_ket φ, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx1 : x 1 = true
  · rw [hφ x hx1, zero_smul, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
  · have hx1f : x 1 = false := Bool.eq_false_iff.mpr hx1
    simp only [map_smul]
    congr 1
    rw [dBits3_eta x, hx1f]
    generalize x 0 = a, x 2 = c
    simp only [Circuit.eval_cons, Circuit.eval_nil, cnot01_dBits3, swap01_dBits3, Bool.false_xor]
    change (placed2 Gate.cnot 0 1 (by decide)).eval
        (unitaryEquiv (Circuit.mapWires (wire2 (1 : Fin 3) 2 (by decide)) czCnotCircuit).matrix
          (ket (dBits3 a a c))) =
      (Circuit.mapWires (wire2 (0 : Fin 3) 1 (by decide)) swapCnotCircuit).eval
        (unitaryEquiv (Circuit.mapWires (wire2 (1 : Fin 3) 2 (by decide)) czCnotCircuit).matrix
          (ket (dBits3 false a c)))
    rw [circuit_mapWires_matrix, czCnotCircuit_matrix, eval_place_czGate_ket, eval_place_czGate_ket]
    simp only [wire2_zero, wire2_one, dBits3, map_smul, cnot01_dBits3, swap01_dBits3, Bool.xor_self]

/-- The improved separated 2-qubit diffusor strictly reduces `CNOT` count from `7` to `3`
(`fig:better_diffusor`, `main.tex:976`). -/
theorem diffusorSeparated_cnot_reduction :
    twoQubitCount diffusorSeparatedImprovedCircuit <
      twoQubitCount diffusorSeparatedNaiveCircuit := by
  rw [diffusorSeparatedImprovedCircuit_twoQubitCount, diffusorSeparatedNaiveCircuit_twoQubitCount]
  norm_num

/-- **Sharpness witness (`fig:better_diffusor`, `main.tex:1034`)**: the `q_1 = |0⟩` ancilla
hypothesis in `diffusorSeparatedImprovedCircuit_eval` is strictly necessary; on `|0, 1, 0⟩`
(`q_1 = |1⟩`), the `3`-`CNOT` circuit disagrees with `-G_2` on `(q_0, q_2)`. -/
theorem diffusorSeparatedImproved_ne_at_ancilla_one :
    diffusorSeparatedImprovedCircuit.eval (ket (fun i : Fin 3 ↦ i = 1)) ≠
      (-1 : ℂ) • unitaryEquiv (place (wire2 0 2 (by decide)) (diffusionGate 2))
        (ket (fun i : Fin 3 ↦ i = 1)) := by
  intro heq
  have hcoord := congrFun (congrArg WithLp.ofLp heq) (dBits3 true true false)
  have hket_eq : (fun i : Fin 3 ↦ decide (i = 1)) = dBits3 false true false := by
    funext i; fin_cases i <;> rfl
  have hrhs :
      ((-1 : ℂ) • unitaryEquiv (place (wire2 (0 : Fin 3) 2 (by decide)) (diffusionGate 2))
        (ket (fun i : Fin 3 ↦ decide (i = 1)))).ofLp (dBits3 true true false) = (-1 / 2 : ℂ) := by
    rw [hket_eq, PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply, mulVec, dotProduct]
    have ht (z : Fin 3 → Bool) :
        (place (wire2 (0 : Fin 3) 2 (by decide)) (diffusionGate 2) : Matrix _ _ ℂ)
            (dBits3 true true false) z * (ket (dBits3 false true false)).ofLp z =
          if z = dBits3 false true false then
            (place (wire2 (0 : Fin 3) 2 (by decide)) (diffusionGate 2) : Matrix _ _ ℂ)
              (dBits3 true true false) z
          else 0 := by rw [ket_apply]; split_ifs <;> simp
    change (-1 : ℂ) * (∑ z : Fin 3 → Bool, _) = _
    simp_rw [ht]
    rw [Finset.sum_eq_single (dBits3 false true false) (fun z _ hz ↦ ite_eq_right hz)
      (fun h ↦ absurd (mem_univ _) h)]
    simp only [↓reduceIte, place_apply, diffusionGate_apply]
    have hoff : ∀ j, (¬ ∃ i, wire2 (0 : Fin 3) 2 (by decide) i = j) →
        dBits3 true true false j = dBits3 false true false j := by
      intro j hj; fin_cases j
      · exact absurd ⟨0, wire2_zero (0 : Fin 3) 2 _⟩ hj
      · rfl
      · exact absurd ⟨1, wire2_one (0 : Fin 3) 2 _⟩ hj
    have hne : dBits3 true true false ∘ wire2 (0 : Fin 3) 2 (by decide) ≠
        dBits3 false true false ∘ wire2 (0 : Fin 3) 2 (by decide) := by
      intro h; have := congrFun h 0; simp [wire2_zero, dBits3] at this
    rw [ite_eq_left hoff, ite_eq_right hne]
    norm_num
  let midC : Circuit 3 :=
    [placed2 Gate.cnot 0 1 (by decide)] ++
    Circuit.mapWires (wire2 1 2 (by decide)) czCnotCircuit ++
    [placed2 Gate.cnot 0 1 (by decide)]
  have hmid_one (a c : Bool) :
      midC.eval (ket (dBits3 a true c)) =
        (if (!a) && c then (-1 : ℂ) else 1) • ket (dBits3 a true c) := by
    simp only [midC, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, cnot01_dBits3,
      Bool.true_xor]
    change (placed2 Gate.cnot 0 1 (by decide)).eval
        (unitaryEquiv (Circuit.mapWires (wire2 (1 : Fin 3) 2 (by decide)) czCnotCircuit).matrix
          (ket (dBits3 a (!a) c))) = _
    rw [circuit_mapWires_matrix, czCnotCircuit_matrix, eval_place_czGate_ket]
    simp only [wire2_zero, wire2_one, dBits3, map_smul, cnot01_dBits3]
    congr 2; funext i; fin_cases i <;> cases a <;> rfl
  have hfr2 : List.finRange 2 = [0, 1] := by decide
  have hH02_eq :
      Circuit.mapWires (wire2 (0 : Fin 3) 2 (by decide)) (hadamardLayer 2) =
        [placed1 Gate.hadamard 0, placed1 Gate.hadamard 2] := by
    rw [hadamardLayer_eq_map, hfr2]
    simp [placed1_mapWires, wire2_zero, wire2_one]
  have hX02_eq :
      Circuit.mapWires (wire2 (0 : Fin 3) 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) =
        [placed1 Gate.not 0, placed1 Gate.not 2] := by
    rw [xMaskCircuit_eq_filterMap, hfr2]
    simp [placed1_mapWires, wire2_zero, wire2_one]
  have hH0 (a b c : Bool) :
      (placed1 Gate.hadamard 0).eval (ket (dBits3 a b c)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (dBits3 false b c) +
          ((if a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (dBits3 true b c) := by
    rw [placed1_hadamard_eval_ket]
    congr 1
    · congr 2; funext i; fin_cases i <;> rfl
    · congr 2; funext i; fin_cases i <;> rfl
  have hH2 (a b c : Bool) :
      (placed1 Gate.hadamard 2).eval (ket (dBits3 a b c)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (dBits3 a b false) +
          ((if c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (dBits3 a b true) := by
    rw [placed1_hadamard_eval_ket]
    congr 1
    · congr 2; funext i; fin_cases i <;> rfl
    · congr 2; funext i; fin_cases i <;> rfl
  have hX0 (a b c : Bool) :
      (placed1 Gate.not 0).eval (ket (dBits3 a b c)) = ket (dBits3 (!a) b c) := by
    rw [placed1_not_eval_ket]; congr 1; funext i; fin_cases i <;> rfl
  have hX2 (a b c : Bool) :
      (placed1 Gate.not 2).eval (ket (dBits3 a b c)) = ket (dBits3 a b (!c)) := by
    rw [placed1_not_eval_ket]; congr 1; funext i; fin_cases i <;> rfl
  have hsqrt2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hlhs :
      (diffusorSeparatedImprovedCircuit.eval (ket (fun i : Fin 3 ↦ decide (i = 1)))).ofLp
        (dBits3 true true false) = (1 / 2 : ℂ) := by
    rw [hket_eq]
    have hsplit :
        diffusorSeparatedImprovedCircuit =
          Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2) ++
          Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) ++
          midC ++
          Circuit.mapWires (wire2 0 2 (by decide)) (xMaskCircuit (fun _ ↦ true)) ++
          Circuit.mapWires (wire2 0 2 (by decide)) (hadamardLayer 2) := by
      simp [diffusorSeparatedImprovedCircuit, midC, List.append_assoc]
    rw [hsplit, eval_five_append, hH02_eq, hX02_eq]
    simp only [Circuit.eval_cons, Circuit.eval_nil, hH0, hH2, hX0, hX2, map_add, map_smul,
      hmid_one, Bool.not_false, Bool.not_true, Bool.and_false,
      Bool.and_true, ↓reduceIte, Bool.false_eq_true, one_mul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ket_apply]
    have hneq (a c : Bool) :
        (dBits3 true true false = dBits3 a true c) ↔ (a = true ∧ c = false) := by
      constructor
      · intro h; exact ⟨(congrFun h 0).symm, (congrFun h 2).symm⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [hneq, and_self, and_false, false_and, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hs4 : s * (s * (s * s)) = (1 / 4 : ℂ) := by
      calc s * (s * (s * s)) = (s * s) * (s * s) := by ring
        _ = (1 / 2 : ℂ) * (1 / 2 : ℂ) := by rw [hsqrt2]
        _ = (1 / 4 : ℂ) := by norm_num
    linear_combination 2 * hs4
  rw [hlhs, hrhs] at hcoord
  norm_num at hcoord

/-! ### 3. Line-topology 3-qubit diffusor with ancilla (`10` `CNOT`s, `main.tex:718, 853`) -/

/-- Line-topology coupling graph on 4 qubits `0 — 1 — 2 — 3` (isomorphic to the `(q_0, q_1, q_3,
q_4)` subgraph of IBM Q Vigo). -/
def lineGraph4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Explicit edge characterization of `lineGraph4`. -/
theorem lineGraph4_adj_iff (u v : Fin 4) :
    lineGraph4.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  rfl

/-- Wire embedding of data qubits `(0, 2, 3)` inside the 4-qubit line `0 — 1 — 2 — 3` with ancilla
at wire `1`. -/
def line4DataEmb : Fin 3 ↪ Fin 4 :=
  wire3 0 2 3 (by decide) (by decide) (by decide)

/-- Wire index `0` of `line4DataEmb` is `0`. -/
theorem line4DataEmb_zero : line4DataEmb 0 = 0 :=
  wire3_zero (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)

/-- Wire index `1` of `line4DataEmb` is `2`. -/
theorem line4DataEmb_one : line4DataEmb 1 = 2 :=
  wire3_one (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)

/-- Wire index `2` of `line4DataEmb` is `3`. -/
theorem line4DataEmb_two : line4DataEmb 2 = 3 :=
  wire3_two (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)

/-- Topology-aware 3-qubit diffusor (`-G_3`) on data qubits `(0, 2, 3)` of `lineGraph4` using
ancilla qubit `1 = |0⟩` (`1 + 8 + 1 = 10` `CNOT`s, `main.tex:718, 853`). -/
noncomputable def diffusor3LineAncillaCircuit : Circuit 4 :=
  Circuit.mapWires line4DataEmb (hadamardLayer 3) ++
  Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true)) ++
  [placed2 Gate.cnot 0 1 (by decide)] ++
  Circuit.mapWires (wire3 1 2 3 (by decide) (by decide) (by decide)) cczSimplifiedCircuit ++
  [placed2 Gate.cnot 0 1 (by decide)] ++
  Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true)) ++
  Circuit.mapWires line4DataEmb (hadamardLayer 3)

/-- `diffusor3LineAncillaCircuit` uses `10` two-qubit (`CNOT`) gates (`main.tex:718, 853`). -/
theorem diffusor3LineAncillaCircuit_twoQubitCount :
    twoQubitCount diffusor3LineAncillaCircuit = 10 := by
  simp [diffusor3LineAncillaCircuit, twoQubitCount_append, twoQubitCount_mapWires,
    twoQubitCount_hadamardLayer, twoQubitCount_xMaskCircuit, placed2_arity,
    cczSimplifiedCircuit_twoQubitCount]

/-- `diffusor3LineAncillaCircuit` is native-`CNOT` topology-aware for `lineGraph4`. -/
theorem diffusor3LineAncillaCircuit_topologyAware :
    IsNativeCnotTopologyAware lineGraph4 diffusor3LineAncillaCircuit := by
  have h01 : lineGraph4.Adj 0 1 := (lineGraph4_adj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h123 : ∀ u v, lineGraph3.Adj u v →
      lineGraph4.Adj (wire3 1 2 3 (by decide) (by decide) (by decide) u)
        (wire3 1 2 3 (by decide) (by decide) (by decide) v) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [lineGraph3_adj_iff, lineGraph4_adj_iff, wire3_zero, wire3_one, wire3_two]
  have hdata_1q : ∀ {C : Circuit 3}, (∀ g ∈ C, g.arity ≤ 1) →
      IsNativeCnotTopologyAware lineGraph4 (Circuit.mapWires line4DataEmb C) := by
    intro C hC
    refine isNativeCnotTopologyAware_of_arity_le_one lineGraph4 fun g hg ↦ ?_
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hC g₀ hg₀
  have hcnot01 : IsNativeCnotTopologyAware lineGraph4 [placed2 Gate.cnot 0 1 (by decide)] :=
    (isNativeCnotTopologyAware_nil lineGraph4).cons_cnot 0 1 (by decide) h01
  exact ((((((hdata_1q (hadamardLayer_arity_le_one 3)).append
      (hdata_1q (xMaskCircuit_arity_le_one _))).append hcnot01).append
      (cczSimplifiedCircuit_topologyAware.mapWires _ h123)).append hcnot01).append
      (hdata_1q (xMaskCircuit_arity_le_one _))).append
      (hdata_1q (hadamardLayer_arity_le_one 3))

/-- **Theorem (`main.tex:718, 853`)**: on any 4-qubit state `ψ` with ancilla `q_1 = |0⟩`,
`diffusor3LineAncillaCircuit` implements `-G_3` on data qubits `(0, 2, 3)` and preserves
`q_1 = |0⟩`. -/
theorem diffusor3LineAncillaCircuit_eval (ψ : Qubits 4)
    (hψ : ∀ x : Fin 4 → Bool, x 1 = true → ψ.ofLp x = 0) :
    diffusor3LineAncillaCircuit.eval ψ =
      (-1 : ℂ) • unitaryEquiv (place line4DataEmb (diffusionGate 3)) ψ := by
  let mid4 : Circuit 4 :=
    [placed2 Gate.cnot 0 1 (by decide)] ++
    Circuit.mapWires (wire3 1 2 3 (by decide) (by decide) (by decide)) cczSimplifiedCircuit ++
    [placed2 Gate.cnot 0 1 (by decide)]
  have hmid (φ : Qubits 4) (hφ : ∀ x : Fin 4 → Bool, x 1 = true → φ.ofLp x = 0) :
      mid4.eval φ = unitaryEquiv (place line4DataEmb cczGate) φ := by
    rw [qubits_eq_sum_ket φ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx1 : x 1 = true
    · rw [hφ x hx1, zero_smul, map_zero, map_zero]
    · have hx1f : x 1 = false := Bool.eq_false_iff.mpr hx1
      simp only [map_smul]
      congr 1
      simp only [mid4, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
        placed2_cnot_eval_ket, hx1f, Bool.false_xor]
      change (placed2 Gate.cnot 0 1 (by decide)).eval
          (unitaryEquiv
            (Circuit.mapWires (wire3 (1 : Fin 4) 2 3 (by decide) (by decide) (by decide))
              cczSimplifiedCircuit).matrix (ket (Function.update x 1 (x 0)))) = _
      rw [circuit_mapWires_matrix, cczSimplifiedCircuit_matrix, eval_place_cczGate_ket,
        eval_place_cczGate_ket, map_smul, placed2_cnot_eval_ket]
      have hback :
          Function.update (Function.update x 1 (x 0)) 1
            (xor (Function.update x 1 (x 0) 1) (Function.update x 1 (x 0) 0)) = x := by
        funext i
        fin_cases i <;> simp [Function.update_self, Function.update_of_ne, hx1f]
      rw [hback]
      congr 1
      simp only [wire3_zero, wire3_one, wire3_two, line4DataEmb_zero, line4DataEmb_one,
        line4DataEmb_two, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
  have hsplit :
      diffusor3LineAncillaCircuit =
        Circuit.mapWires line4DataEmb (hadamardLayer 3) ++
        Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true)) ++
        mid4 ++
        Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true)) ++
        Circuit.mapWires line4DataEmb (hadamardLayer 3) := by
    simp [diffusor3LineAncillaCircuit, mid4, List.append_assoc]
  rw [hsplit, eval_five_append]
  have hnot1 : ∀ i : Fin 3, line4DataEmb i ≠ 1 := by
    intro i; fin_cases i <;> simp [line4DataEmb_zero, line4DataEmb_one, line4DataEmb_two]
  have hφ : ∀ x : Fin 4 → Bool, x 1 = true →
      ((Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true))).eval
        ((Circuit.mapWires line4DataEmb (hadamardLayer 3)).eval ψ)).ofLp x = 0 := by
    change ∀ x, x 1 = true →
      (unitaryEquiv (Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true))).matrix
        (unitaryEquiv (Circuit.mapWires line4DataEmb (hadamardLayer 3)).matrix ψ)).ofLp x = 0
    rw [circuit_mapWires_matrix, circuit_mapWires_matrix]
    exact place_preserves_zero_off _ 1 hnot1 _ _ (place_preserves_zero_off _ 1 hnot1 _ ψ hψ)
  rw [hmid _ hφ]
  change unitaryEquiv (Circuit.mapWires line4DataEmb (hadamardLayer 3)).matrix
    (unitaryEquiv (Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true))).matrix
      (unitaryEquiv (place line4DataEmb cczGate)
        (unitaryEquiv (Circuit.mapWires line4DataEmb (xMaskCircuit (fun _ ↦ true))).matrix
          (unitaryEquiv (Circuit.mapWires line4DataEmb (hadamardLayer 3)).matrix ψ)))) = _
  simp only [circuit_mapWires_matrix, xMaskCircuit_matrix, ← unitaryEquiv_mul, place_mul]
  have hccz : cczGate = singlePhaseOracle (fun _ : Fin 3 ↦ true) := by
    apply Subtype.ext; ext y x
    rw [cczGate_apply, singlePhaseOracle_apply]
    have hiff : (x = fun _ : Fin 3 ↦ true) ↔ (x 0 && x 1 && x 2) = true := by
      constructor
      · rintro rfl; rfl
      · intro h; simp only [Bool.and_eq_true] at h
        funext i; fin_cases i <;> tauto
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]; exact if_congr hiff.symm rfl rfl
    · simp [hyx]
  have hmat3 :
      (((hadamardLayer 3).matrix * (bitFlipGate (fun _ ↦ true) *
          (cczGate * (bitFlipGate (fun _ ↦ true) * (hadamardLayer 3).matrix))) : Gate 3) :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
        (-1 : ℂ) • (diffusionGate 3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
    rw [hccz]
    ext y x
    have hx := congrFun (congrArg WithLp.ofLp (neg_diffusionGate_eq_hadamard_x_mcz 3 (ket x))) y
    simpa only [mul_assoc, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, PiLp.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.smul_apply] using hx
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul,
    unitaryEquiv_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [place_apply, place_apply, hmat3]
  split_ifs <;> simp

end Papers.arxiv_2007_06539
