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

public import Papers.arxiv_2004_04170.ParallelCircuits
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ancilla-Free Clifford+T Gate Decompositions

This module constructs and verifies the ancilla-free Clifford+`T` decompositions of `CCZ`,
Toffoli, Fredkin (`CSWAP`), the rotation `A = S† H T H S`, the phase-incorrect controlled-SWAP
(`CSWAP*`), and dirty-ancilla `C³Z` used in Sections 2.1–2.3 and Appendices A.1–A.2 of
`arXiv:2004.04170`.

## Main definitions

* `Papers.arxiv_2004_04170.cczCircuit`, `toffoliCircuit`, `cswapCircuit`: exact 0-ancilla
  Clifford+`T` decompositions (`T`-count `7`, `T`-depth `4`).
* `Papers.arxiv_2004_04170.gateACircuit`, `gateAdgCircuit`: `A = S† H T H S` and `A†`
  (`T`-count `1`, `T`-depth `1`).
* `Papers.arxiv_2004_04170.cswapStarCircuit`: Appendix A.2 phase-incorrect controlled-SWAP
  (`T`-count `4`, `T`-depth `4`).
* `Papers.arxiv_2004_04170.c3zDirtyCircuit`: 0-clean-ancilla `C³Z` using one restored dirty wire
  (`T`-count `28`, `T`-depth `16`).

## Main results

* `Papers.arxiv_2004_04170.cczCircuit_matrix`, `toffoliCircuit_matrix`, `cswapCircuit_matrix`:
  exact unitary correctness of `CCZ`, Toffoli, and `CSWAP`.
* `Papers.arxiv_2004_04170.cswapStarCircuit_matrix`: Appendix A.2 proof that `cswapStarCircuit`
  implements `cswapStarGate` (differing from controlled-SWAP solely on `|100⟩ ↦ -|100⟩`).
* `Papers.arxiv_2004_04170.c3zDirtyCircuit_eval_ket`: exact action of dirty-wire `C³Z`.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset Real

private lemma fin1_eq_iff (y x : Fin 1 → Bool) : (y = x) ↔ y 0 = x 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩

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

private lemma unitary_inv_val_eq_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : (U⁻¹).1 = star U.1 := by
  have h1 : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have h2 : U.1 * (U⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel U)
  calc
    (U⁻¹).1 = 1 * (U⁻¹).1 := (Matrix.one_mul _).symm
    _ = (star U.1 * U.1) * (U⁻¹).1 := by rw [h1]
    _ = star U.1 * (U.1 * (U⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = star U.1 := by rw [h2, Matrix.mul_one]

/-! ### Count and depth `simp` lemmas for single-gate circuits -/

/-- `T`-count of a single 1-qubit gate circuit. -/
@[simp]
theorem tCount_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).tCount = if g.isT then 1 else 0 :=
  LayeredCircuit.tCount_single1 g hg w

/-- `T`-depth of a single 1-qubit gate circuit. -/
@[simp]
theorem tDepth_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).tDepth = if g.isT then 1 else 0 :=
  LayeredCircuit.tDepth_single1 g hg w

/-- Clifford-count of a single 1-qubit gate circuit. -/
@[simp]
theorem cliffordCount_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).cliffordCount = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordCount_single1 g hg w

/-- Clifford-depth of a single 1-qubit gate circuit. -/
@[simp]
theorem cliffordDepth_single1 {N : ℕ} (g : ElemGate) (hg : g.arity = 1) (w : Fin N) :
    (LayeredCircuit.single1 g hg w).cliffordDepth = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordDepth_single1 g hg w

/-- `T`-count of a single 2-qubit gate circuit. -/
@[simp]
theorem tCount_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (LayeredCircuit.single2 g hg w₀ w₁ hne).tCount = if g.isT then 1 else 0 :=
  LayeredCircuit.tCount_single2 g hg w₀ w₁ hne

/-- `T`-depth of a single 2-qubit gate circuit. -/
@[simp]
theorem tDepth_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2) (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (LayeredCircuit.single2 g hg w₀ w₁ hne).tDepth = if g.isT then 1 else 0 :=
  LayeredCircuit.tDepth_single2 g hg w₀ w₁ hne

/-- Clifford-count of a single 2-qubit gate circuit. -/
@[simp]
theorem cliffordCount_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2)
    (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (LayeredCircuit.single2 g hg w₀ w₁ hne).cliffordCount = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordCount_single2 g hg w₀ w₁ hne

/-- Clifford-depth of a single 2-qubit gate circuit. -/
@[simp]
theorem cliffordDepth_single2 {N : ℕ} (g : ElemGate) (hg : g.arity = 2)
    (w₀ w₁ : Fin N) (hne : w₀ ≠ w₁) :
    (LayeredCircuit.single2 g hg w₀ w₁ hne).cliffordDepth = if g.isT then 0 else 1 :=
  LayeredCircuit.cliffordDepth_single2 g hg w₀ w₁ hne

/-! ### Ancilla-free Clifford+T decompositions of CCZ, Toffoli, CSWAP, A, CSWAP*, and C³Z -/

private def cczTLayer1 : Layer 3 where
  isTLayer := true
  gates := [PlacedElemGate.mk1 .gT rfl 0,
    PlacedElemGate.mk1 .gT rfl 1,
    PlacedElemGate.mk1 .gT rfl 2]
  kind_ok := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  disjoint := by decide

private def cczTLayer2 : Layer 3 where
  isTLayer := true
  gates := [PlacedElemGate.mk1 .gTdg rfl 1,
    PlacedElemGate.mk1 .gTdg rfl 2]
  kind_ok := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  disjoint := by decide

/-- Exact 0-ancilla Clifford+`T` circuit for `CCZ` on 3 qubits (`T`-count `7`, `T`-depth `4`,
Clifford-count `6`, Clifford-depth `6`). -/
def cczCircuit : LayeredCircuit 3 :=
  ⟨[cczTLayer1]⟩ ++
    LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide) ++
    ⟨[cczTLayer2]⟩ ++
    LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
    LayeredCircuit.single1 .gT rfl 2 ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide) ++
    LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
    LayeredCircuit.single1 .gTdg rfl 2 ++
    LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide)

/-- `cczCircuit` has `T`-count `7`. -/
theorem cczCircuit_tCount : cczCircuit.tCount = 7 := by
  have h1 : (⟨[cczTLayer1]⟩ : LayeredCircuit 3).tCount = 3 := by rfl
  have h2 : (⟨[cczTLayer2]⟩ : LayeredCircuit 3).tCount = 2 := by rfl
  simp [cczCircuit, h1, h2]

/-- `cczCircuit` has `T`-depth `4`. -/
theorem cczCircuit_tDepth : cczCircuit.tDepth = 4 := by
  have h1 : (⟨[cczTLayer1]⟩ : LayeredCircuit 3).tDepth = 1 := by rfl
  have h2 : (⟨[cczTLayer2]⟩ : LayeredCircuit 3).tDepth = 1 := by rfl
  simp [cczCircuit, h1, h2]

/-- `cczCircuit` has Clifford-count `6`. -/
theorem cczCircuit_cliffordCount : cczCircuit.cliffordCount = 6 := by
  have h1 : (⟨[cczTLayer1]⟩ : LayeredCircuit 3).cliffordCount = 0 := by rfl
  have h2 : (⟨[cczTLayer2]⟩ : LayeredCircuit 3).cliffordCount = 0 := by rfl
  simp [cczCircuit, h1, h2]

/-- `cczCircuit` has Clifford-depth `6`. -/
theorem cczCircuit_cliffordDepth : cczCircuit.cliffordDepth = 6 := by
  have h1 : (⟨[cczTLayer1]⟩ : LayeredCircuit 3).cliffordDepth = 0 := by rfl
  have h2 : (⟨[cczTLayer2]⟩ : LayeredCircuit 3).cliffordDepth = 0 := by rfl
  simp [cczCircuit, h1, h2]

private lemma exp_phase_poly_ccz (a b c : Bool) :
    (if a then Complex.exp (Complex.I * (π / 4)) else 1) *
    (if b then Complex.exp (Complex.I * (π / 4)) else 1) *
    (if c then Complex.exp (Complex.I * (π / 4)) else 1) *
    (if b ^^ a then Complex.exp (-(Complex.I * (π / 4))) else 1) *
    (if c ^^ b then Complex.exp (-(Complex.I * (π / 4))) else 1) *
    (if (c ^^ b) ^^ a then Complex.exp (Complex.I * (π / 4)) else 1) *
    (if ((c ^^ b) ^^ a) ^^ b then Complex.exp (-(Complex.I * (π / 4))) else 1) =
    if a && b && c then -1 else 1 := by
  have h4 : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (Complex.I * ((π : ℂ) / 4)) = -1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hpi : Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) +
        Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) = π * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]
  have hcan : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (-(Complex.I * ((π : ℂ) / 4))) = 1 := by
    rw [← Complex.exp_add]; simp
  cases a <;> cases b <;> cases c <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false,
    Bool.not_true, Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
  · calc _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) *
        (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) := by ring
      _ = 1 := by rw [hcan]; ring
  · calc _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) *
        (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) := by ring
      _ = 1 := by rw [hcan]; ring
  · calc _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) *
        (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) := by ring
      _ = 1 := by rw [hcan]; ring
  · calc _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) *
        (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) := by ring
      _ = 1 := by rw [hcan]; ring
  · calc _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) *
        (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) := by ring
      _ = 1 := by rw [hcan]; ring
  · calc _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) *
        (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) := by ring
      _ = 1 := by rw [hcan]; ring
  · exact h4

/-- `cczCircuit` implements `cczGate` exactly. -/
theorem cczCircuit_matrix : cczCircuit.matrix = cczGate := by
  apply LayeredCircuit.matrix_eq_of_eval_ket
  intro x
  have h1 : ∀ (a b c : Bool) (x₀ : Fin 3 → Bool),
      x₀ 0 = a → x₀ 1 = b → x₀ 2 = c →
      cczCircuit.eval (ket x₀) = (if a && b && c then (-1 : ℂ) else 1) • ket x₀ := by
    intro a b c x₀ h0 h1 h2
    simp only [cczCircuit, LayeredCircuit.eval_append]
    have ht1 : (⟨[cczTLayer1]⟩ : LayeredCircuit 3).eval (ket x₀) =
        ((if x₀ 2 then Complex.exp (Complex.I * (π / 4)) else 1) *
         ((if x₀ 1 then Complex.exp (Complex.I * (π / 4)) else 1) *
          (if x₀ 0 then Complex.exp (Complex.I * (π / 4)) else 1))) • ket x₀ := by
      have heq : (⟨[cczTLayer1]⟩ : LayeredCircuit 3).toCircuit =
          (LayeredCircuit.single1 .gT rfl 0 ++
           LayeredCircuit.single1 .gT rfl 1 ++
           LayeredCircuit.single1 .gT rfl 2).toCircuit := by
        simp [cczTLayer1, Layer.toCircuit_eq_map, LayeredCircuit.toCircuit_singleton_layer,
          LayeredCircuit.toCircuit_single1]
      rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_eq_circuit_matrix, heq,
        ← LayeredCircuit.matrix_eq_circuit_matrix, ← LayeredCircuit.eval_eq_unitaryEquiv]
      simp only [LayeredCircuit.eval_append, eval_single1_phaseT, map_smul, smul_smul]
      congr 1; ring
    rw [ht1, map_smul, eval_single2_cnot, map_smul, eval_single2_cnot]
    let x₁ := Function.update (Function.update x₀ 2 (x₀ 2 ^^ x₀ 1)) 1
      ((Function.update x₀ 2 (x₀ 2 ^^ x₀ 1)) 1 ^^ (Function.update x₀ 2 (x₀ 2 ^^ x₀ 1)) 0)
    have ht2 : (⟨[cczTLayer2]⟩ : LayeredCircuit 3).eval (ket x₁) =
        ((if x₁ 2 then Complex.exp (-(Complex.I * (π / 4))) else 1) *
         (if x₁ 1 then Complex.exp (-(Complex.I * (π / 4))) else 1)) • ket x₁ := by
      have heq : (⟨[cczTLayer2]⟩ : LayeredCircuit 3).toCircuit =
          (LayeredCircuit.single1 .gTdg rfl 1 ++
           LayeredCircuit.single1 .gTdg rfl 2).toCircuit := by
        simp [cczTLayer2, Layer.toCircuit_eq_map, LayeredCircuit.toCircuit_singleton_layer,
          LayeredCircuit.toCircuit_single1]
      rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_eq_circuit_matrix, heq,
        ← LayeredCircuit.matrix_eq_circuit_matrix, ← LayeredCircuit.eval_eq_unitaryEquiv]
      simp only [LayeredCircuit.eval_append, eval_single1_phaseTdg, map_smul, smul_smul]
      congr 1; ring
    rw [map_smul, ht2, smul_smul, map_smul, eval_single2_cnot, map_smul, eval_single1_phaseT,
      smul_smul, map_smul, eval_single2_cnot, map_smul, eval_single2_cnot, map_smul,
      eval_single1_phaseTdg, smul_smul, map_smul, eval_single2_cnot]
    have hxend :
        Function.update
          (Function.update
            (Function.update
              (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
              1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0))
            2 ((Function.update
                (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0)) 2 ^^
              (Function.update
                (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0)) 1))
          2 ((Function.update
              (Function.update
                (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0))
              2 ((Function.update
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                  1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                    (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0)) 2 ^^
                (Function.update
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                  1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                    (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0)) 1)) 2 ^^
            (Function.update
              (Function.update
                (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0))
              2 ((Function.update
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                  1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                    (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0)) 2 ^^
                (Function.update
                  (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0))
                  1 ((Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 1 ^^
                    (Function.update x₁ 2 (x₁ 2 ^^ x₁ 0)) 0)) 1)) 0) = x₀ := by
      funext i; fin_cases i <;>
        cases h0' : x₀ 0 <;> cases h1' : x₀ 1 <;> cases h2' : x₀ 2 <;>
        simp [x₁, Function.update, h0', h1', h2']
    rw [hxend]
    congr 1
    have hx10 : x₁ 0 = a := by simp [x₁, h0]
    have hx11 : x₁ 1 = (b ^^ a) := by simp [x₁, h0, h1]
    have hx12 : x₁ 2 = (c ^^ b) := by simp [x₁, h1, h2]
    simp only [Function.update_self, Function.update_of_ne, Fin.isValue,
      show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 2 by decide,
      ne_eq, not_false_eq_true, hx10, hx11, hx12, h0, h1, h2]
    have hba : ((b ^^ a) ^^ a) = b := by cases a <;> cases b <;> decide
    rw [hba, ← exp_phase_poly_ccz a b c]
    ring
  rw [h1 (x 0) (x 1) (x 2) x rfl rfl rfl]
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, cczGate_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact 0-ancilla Clifford+`T` circuit for Toffoli (`T`-count `7`, `T`-depth `4`,
Clifford-count `8`, Clifford-depth `8`; Appendix A.1). -/
def toffoliCircuit : LayeredCircuit 3 :=
  LayeredCircuit.single1 .gH rfl 2 ++ cczCircuit ++ LayeredCircuit.single1 .gH rfl 2

/-- `toffoliCircuit` has `T`-count `7`. -/
theorem toffoliCircuit_tCount : toffoliCircuit.tCount = 7 := by
  simp [toffoliCircuit, cczCircuit_tCount]

/-- `toffoliCircuit` has `T`-depth `4`. -/
theorem toffoliCircuit_tDepth : toffoliCircuit.tDepth = 4 := by
  simp [toffoliCircuit, cczCircuit_tDepth]

/-- `toffoliCircuit` has Clifford-count `8`. -/
theorem toffoliCircuit_cliffordCount : toffoliCircuit.cliffordCount = 8 := by
  simp [toffoliCircuit, cczCircuit_cliffordCount]

/-- `toffoliCircuit` has Clifford-depth `8`. -/
theorem toffoliCircuit_cliffordDepth : toffoliCircuit.cliffordDepth = 8 := by
  simp [toffoliCircuit, cczCircuit_cliffordDepth]

/-- `toffoliCircuit` implements `Gate.toffoli` exactly. -/
theorem toffoliCircuit_matrix : toffoliCircuit.matrix = Gate.toffoli := by
  apply LayeredCircuit.matrix_eq_of_eval_ket
  intro x
  have h2inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hccz : ∀ z : Fin 3 → Bool,
      cczCircuit.eval (ket z) = (if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) • ket z := by
    intro z
    rw [LayeredCircuit.eval_eq_unitaryEquiv, cczCircuit_matrix]
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, cczGate_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [toffoliCircuit, LayeredCircuit.eval_append]
  rw [eval_single1_hadamard]
  simp only [map_smul, map_add, hccz]
  simp only [Function.update_self, Function.update_of_ne, Fin.isValue,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ne_eq, not_false_eq_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [eval_single1_hadamard, eval_single1_hadamard]
  simp only [Function.update_self, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
    smul_smul, smul_add, one_smul]
  have hupd_f : (Function.update (Function.update x 2 false) 2 false) = Function.update x 2 false :=
    Function.update_idem _ _ _
  have hupd_tf : (Function.update (Function.update x 2 true) 2 false) = Function.update x 2 false :=
    Function.update_idem _ _ _
  have hupd_ft : (Function.update (Function.update x 2 false) 2 true) = Function.update x 2 true :=
    Function.update_idem _ _ _
  have hupd_tt : (Function.update (Function.update x 2 true) 2 true) = Function.update x 2 true :=
    Function.update_idem _ _ _
  ext y
  simp only [hupd_f, hupd_tf, hupd_ft, hupd_tt, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, unitaryEquiv_apply, mulVec, dotProduct,
    Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change _ = if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
  all_goals
    by_cases hyf : y = Function.update x 2 false
    · subst hyf
      have hne : Function.update x 2 false ≠ Function.update x 2 true := fun h ↦ by
        have := congrFun h 2; simp at this
      simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, hne, ↓reduceIte]
      first | (ring; done) | (ring_nf; rw [h2inv]; norm_num)
    · by_cases hyt : y = Function.update x 2 true
      · subst hyt
        have hne : Function.update x 2 true ≠ Function.update x 2 false := fun h ↦ by
          have := congrFun h 2; simp at this
        simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, hne, ↓reduceIte]
        first | (ring; done) | (ring_nf; rw [h2inv]; norm_num)
      · simp [hyf, hyt]

/-- Exact 0-ancilla Clifford+`T` circuit for controlled-SWAP (Fredkin gate) via 1 Toffoli and
2 CNOTs (`T`-count `7`, `T`-depth `4`, Clifford-count `10`, Clifford-depth `10`; Appendix A.1). -/
def cswapCircuit : LayeredCircuit 3 :=
  LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) ++
    toffoliCircuit ++
    LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide)

/-- `cswapCircuit` has `T`-count `7`. -/
theorem cswapCircuit_tCount : cswapCircuit.tCount = 7 := by
  simp [cswapCircuit, toffoliCircuit_tCount]

/-- `cswapCircuit` has `T`-depth `4`. -/
theorem cswapCircuit_tDepth : cswapCircuit.tDepth = 4 := by
  simp [cswapCircuit, toffoliCircuit_tDepth]

/-- `cswapCircuit` has Clifford-count `10`. -/
theorem cswapCircuit_cliffordCount : cswapCircuit.cliffordCount = 10 := by
  simp [cswapCircuit, toffoliCircuit_cliffordCount]

/-- `cswapCircuit` has Clifford-depth `10`. -/
theorem cswapCircuit_cliffordDepth : cswapCircuit.cliffordDepth = 10 := by
  simp [cswapCircuit, toffoliCircuit_cliffordDepth]

/-- `cswapCircuit` implements `cswapGate` exactly. -/
theorem cswapCircuit_matrix : cswapCircuit.matrix = cswapGate := by
  apply LayeredCircuit.matrix_eq_of_eval_ket
  intro x
  have htof : ∀ z : Fin 3 → Bool,
      toffoliCircuit.eval (ket z) = ket (Function.update z 2 (z 2 ^^ (z 0 && z 1))) := by
    intro z
    rw [LayeredCircuit.eval_eq_unitaryEquiv, toffoliCircuit_matrix]
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, Gate.toffoli, Gate.ofInvolutive,
      Gate.ofPerm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rfl
  simp only [cswapCircuit, LayeredCircuit.eval_append]
  rw [eval_single2_cnot, htof, eval_single2_cnot]
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, cswapGate_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq : Function.update
      (Function.update (Function.update x 1 (x 1 ^^ x 2)) 2
        ((Function.update x 1 (x 1 ^^ x 2)) 2 ^^
          ((Function.update x 1 (x 1 ^^ x 2)) 0 && (Function.update x 1 (x 1 ^^ x 2)) 1)))
      1 ((Function.update (Function.update x 1 (x 1 ^^ x 2)) 2
          ((Function.update x 1 (x 1 ^^ x 2)) 2 ^^
            ((Function.update x 1 (x 1 ^^ x 2)) 0 && (Function.update x 1 (x 1 ^^ x 2)) 1))) 1 ^^
        (Function.update (Function.update x 1 (x 1 ^^ x 2)) 2
          ((Function.update x 1 (x 1 ^^ x 2)) 2 ^^
            ((Function.update x 1 (x 1 ^^ x 2)) 0 && (Function.update x 1 (x 1 ^^ x 2)) 1))) 2) =
      if x 0 then fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x := by
    funext i; fin_cases i <;>
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [Function.update, hx0, hx1, hx2]
  rw [heq]

/-- The single-qubit gate `A = S† H T H S` used in Appendix A.2 (`T`-count `1`, `T`-depth `1`,
Clifford-count `4`, Clifford-depth `4`). -/
def gateACircuit : LayeredCircuit 1 :=
  LayeredCircuit.single1 .gS rfl 0 ++
    LayeredCircuit.single1 .gH rfl 0 ++
    LayeredCircuit.single1 .gT rfl 0 ++
    LayeredCircuit.single1 .gH rfl 0 ++
    LayeredCircuit.single1 .gSdg rfl 0

/-- The inverse gate `A† = S† H T† H S` (`T`-count `1`, `T`-depth `1`, Clifford-count `4`). -/
def gateAdgCircuit : LayeredCircuit 1 :=
  gateACircuit.dagger

/-- `gateAdgCircuit` equals `gateACircuit.dagger`. -/
@[simp]
theorem gateAdgCircuit_eq_dagger : gateAdgCircuit = gateACircuit.dagger := by rfl

/-- `gateACircuit` has `T`-count `1`. -/
theorem gateACircuit_tCount : gateACircuit.tCount = 1 := by
  simp [gateACircuit]

/-- `gateACircuit` has `T`-depth `1`. -/
theorem gateACircuit_tDepth : gateACircuit.tDepth = 1 := by
  simp [gateACircuit]

/-- `gateACircuit` has Clifford-count `4`. -/
theorem gateACircuit_cliffordCount : gateACircuit.cliffordCount = 4 := by
  simp [gateACircuit]

/-- `gateACircuit` has Clifford-depth `4`. -/
theorem gateACircuit_cliffordDepth : gateACircuit.cliffordDepth = 4 := by
  simp [gateACircuit]

/-- Unitary matrix of `gateACircuit`: `S† H T H S`. -/
theorem gateACircuit_matrix :
    gateACircuit.matrix = phaseSdg * Gate.hadamard * Gate.phaseT * Gate.hadamard * phaseS := by
  have hsingle1 : ∀ (g : ElemGate) (hg : g.arity = 1),
      (LayeredCircuit.single1 g hg 0).matrix =
        (hg.symm ▸ g.toGate : Gate 1) := by
    intro g hg
    apply Subtype.ext; ext y x
    rw [matrix_single1 g hg 0]
    have hall : ∀ j : Fin 1, j ≠ 0 → y j = x j := fun j hj ↦ absurd (Fin.eq_zero j) hj
    rw [ite_eq_left hall]
    have hy : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ by rw [Fin.eq_zero i]
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
    cases g <;> try exact absurd hg (by decide)
    all_goals simp only [hy, hx]
  simp only [gateACircuit, LayeredCircuit.matrix_append, hsingle1, ElemGate.toGate_gS,
    ElemGate.toGate_gH, ElemGate.toGate_gT, ElemGate.toGate_gSdg, mul_assoc]

/-- Exact formula `A = exp(i π / 8) · (cos(π/8) I + i sin(π/8) Y)` (Appendix A.2). -/
theorem gateACircuit_matrix_eq_exp_Y :
    gateACircuit.matrix.1 =
      Complex.exp (Complex.I * (π / 8)) •
        ((Real.cos (π / 8) : ℂ) • (1 : Matrix _ _ ℂ) +
         (Complex.I * (Real.sin (π / 8) : ℂ)) • pauliY.1) := by
  rw [gateACircuit_matrix]
  have hT := Gate.phaseT_eq_comb_pauliZ
  change phaseSdg.1 * Gate.hadamard.1 * Gate.phaseT.1 * Gate.hadamard.1 * phaseS.1 = _
  rw [hT]
  have hconj1 :
      phaseSdg.1 * Gate.hadamard.1 * (1 : Matrix _ _ ℂ) * Gate.hadamard.1 * phaseS.1 = 1 := by
    have h : phaseSdg * Gate.hadamard * 1 * Gate.hadamard * phaseS = 1 := by
      calc
        phaseSdg * Gate.hadamard * 1 * Gate.hadamard * phaseS
          = phaseSdg * (Gate.hadamard * Gate.hadamard) * phaseS := by group
        _ = phaseSdg * phaseS := by rw [Gate.hadamard_mul_self, mul_one]
        _ = 1 := by rw [phaseSdg_eq_inv, inv_mul_cancel]
    exact congrArg Subtype.val h
  have hconjZ :
      phaseSdg.1 * Gate.hadamard.1 * Gate.pauliZ.1 * Gate.hadamard.1 * phaseS.1 = -pauliY.1 := by
    have hHZH : Gate.hadamard.1 * Gate.pauliZ.1 * Gate.hadamard.1 = Gate.not.1 :=
      congrArg Subtype.val hadamard_mul_pauliZ_mul_hadamard
    have hSX : phaseSdg.1 * Gate.not.1 * phaseS.1 = -pauliY.1 := by
      ext y x
      have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [hy, hx]
      have h := mul_gate1_apply (phaseSdg * Gate.not) phaseS (y 0) (x 0)
      have h' := mul_gate1_apply phaseSdg Gate.not (y 0)
      change (phaseSdg * Gate.not * phaseS).1 _ _ = _
      rw [h, h' true, h' false]
      cases y 0 <;> cases x 0 <;> simp [Gate.not_apply, pauliY_apply, fin1_eq_iff]
    calc
      phaseSdg.1 * Gate.hadamard.1 * Gate.pauliZ.1 * Gate.hadamard.1 * phaseS.1
        = phaseSdg.1 * (Gate.hadamard.1 * Gate.pauliZ.1 * Gate.hadamard.1) * phaseS.1 := by
            simp only [Matrix.mul_assoc]
      _ = phaseSdg.1 * Gate.not.1 * phaseS.1 := by rw [hHZH]
      _ = -pauliY.1 := hSX
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hconj1, hconjZ,
    smul_neg, smul_add, smul_smul]
  rw [← neg_smul]
  congr 1
  congr 1; ring

private lemma gateAdgCircuit_matrix_eq_exp_Y :
    gateAdgCircuit.matrix.1 =
      Complex.exp (-(Complex.I * (π / 8))) •
        ((Real.cos (π / 8) : ℂ) • (1 : Matrix _ _ ℂ) -
         (Complex.I * (Real.sin (π / 8) : ℂ)) • pauliY.1) := by
  have hinv : gateAdgCircuit.matrix.1 = star gateACircuit.matrix.1 := by
    rw [gateAdgCircuit, LayeredCircuit.matrix_dagger]
    exact unitary_inv_val_eq_star gateACircuit.matrix
  have hYstar : star pauliY.1 = pauliY.1 := by
    ext y x; rw [Matrix.star_apply, pauliY_apply, pauliY_apply]
    cases y 0 <;> cases x 0 <;> simp
  rw [hinv, gateACircuit_matrix_eq_exp_Y, star_smul, star_add, star_smul, star_smul,
    star_one, hYstar]
  have hexp : star (Complex.exp (Complex.I * ((π : ℂ) / 8))) =
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [map_mul, map_div₀, map_ofNat]
  rw [hexp]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
    sub_eq_add_neg]

/-- Conjugation law `X · A · X = e^{i π/4} A†` for `A = S† H T H S`. -/
theorem pauliX_mul_gateA_mul_pauliX :
    Gate.not.1 * gateACircuit.matrix.1 * Gate.not.1 =
      Complex.exp (Complex.I * (π / 4)) • gateAdgCircuit.matrix.1 := by
  have hXYX : Gate.not.1 * pauliY.1 * Gate.not.1 = -pauliY.1 := by
    ext y x
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    rw [hy, hx]
    have h := mul_gate1_apply (Gate.not * pauliY) Gate.not (y 0) (x 0)
    have h' := mul_gate1_apply Gate.not pauliY (y 0)
    change (Gate.not * pauliY * Gate.not).1 _ _ = _
    rw [h, h' true, h' false]
    cases y 0 <;> cases x 0 <;> simp [Gate.not_apply, pauliY_apply, fin1_eq_iff]
  have hXX : Gate.not.1 * Gate.not.1 = 1 := congrArg Subtype.val pauliX_mul_self
  rw [gateACircuit_matrix_eq_exp_Y, gateAdgCircuit_matrix_eq_exp_Y]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hXX, hXYX, smul_neg, smul_smul, sub_eq_add_neg]
  have hexp_mul : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (-(Complex.I * ((π : ℂ) / 8))) = Complex.exp (Complex.I * ((π : ℂ) / 8)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_mul]

private lemma gateA_pow_four_mul_X :
    gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1 *
    Gate.not.1 * gateACircuit.matrix.1 * gateACircuit.matrix.1 = -Gate.pauliZ.1 := by
  have hY2 : pauliY.1 * pauliY.1 = 1 := congrArg Subtype.val pauliY_mul_self
  have hXX : Gate.not.1 * Gate.not.1 = 1 := congrArg Subtype.val pauliX_mul_self
  have hXA : Gate.not.1 * gateACircuit.matrix.1 =
      Complex.exp (Complex.I * (π / 4)) • (gateAdgCircuit.matrix.1 * Gate.not.1) := by
    calc
      Gate.not.1 * gateACircuit.matrix.1
        = (Gate.not.1 * gateACircuit.matrix.1 * Gate.not.1) * Gate.not.1 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hXX, Matrix.mul_one]
      _ = _ := by rw [pauliX_mul_gateA_mul_pauliX, Matrix.smul_mul]
  have hstep :
      gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1 * Gate.not.1 *
        gateACircuit.matrix.1 * gateACircuit.matrix.1 =
      Complex.exp (Complex.I * (π / 2)) •
        ((gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1) *
         (gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1) * Gate.not.1) := by
    calc
      gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1 * Gate.not.1 *
          gateACircuit.matrix.1 * gateACircuit.matrix.1
        = gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1 *
            (Gate.not.1 * gateACircuit.matrix.1) * gateACircuit.matrix.1 := by
            simp only [Matrix.mul_assoc]
      _ = Complex.exp (Complex.I * (π / 4)) •
            (gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1 *
              (Gate.not.1 * gateACircuit.matrix.1)) := by
            nth_rw 1 [hXA]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = Complex.exp (Complex.I * (π / 4)) • (Complex.exp (Complex.I * (π / 4)) •
            ((gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1) *
             (gateAdgCircuit.matrix.1 * gateAdgCircuit.matrix.1) * Gate.not.1)) := by
            rw [hXA]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by
            rw [smul_smul, ← Complex.exp_add]; congr 2; ring
  rw [hstep, gateAdgCircuit_matrix_eq_exp_Y]
  have hsq :
      (((Real.cos (π / 8) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin (π / 8) : ℂ)) • pauliY.1) *
       ((Real.cos (π / 8) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin (π / 8) : ℂ)) • pauliY.1)) =
      (Real.cos (π / 4) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin (π / 4) : ℂ)) • pauliY.1 := by
    have hc : Real.cos (π / 4) = Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 := by
      have h := Real.cos_two_mul (π / 8)
      have h2 : 2 * (π / 8) = π / 4 := by ring
      rw [h2] at h
      linarith [Real.cos_sq_add_sin_sq (π / 8)]
    have hs : Real.sin (π / 4) = 2 * Real.sin (π / 8) * Real.cos (π / 8) := by
      have h := Real.sin_two_mul (π / 8)
      have h2 : 2 * (π / 8) = π / 4 := by ring
      rwa [h2] at h
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hY2]
    rw [hc, hs]; push_cast
    ext y x
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hfourth :
      (((Real.cos (π / 4) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin (π / 4) : ℂ)) • pauliY.1) *
       ((Real.cos (π / 4) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin (π / 4) : ℂ)) • pauliY.1)) =
      (-Complex.I) • pauliY.1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hY2, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    ext y x
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq, hsq2]
    ring
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hfourth]
  have hexp0 : Complex.exp (Complex.I * ((π : ℂ) / 2)) *
      (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) * Complex.exp (-(Complex.I * ((π : ℂ) / 8))) *
      (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) * Complex.exp (-(Complex.I * ((π : ℂ) / 8))))) =
      1 := by
    simp only [← Complex.exp_add]
    have h0 : Complex.I * ((π : ℂ) / 2) +
        (-(Complex.I * ((π : ℂ) / 8)) + -(Complex.I * ((π : ℂ) / 8)) +
          (-(Complex.I * ((π : ℂ) / 8)) + -(Complex.I * ((π : ℂ) / 8)))) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hnegIY : (-Complex.I) • (pauliY.1 * Gate.not.1) = -Gate.pauliZ.1 := by
    ext y x
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    rw [hy, hx]
    have h := mul_gate1_apply pauliY Gate.not (y 0) (x 0)
    change (-Complex.I) * ((pauliY * Gate.not).1 _ _) = _
    rw [h]
    cases y 0 <;> cases x 0 <;> simp [pauliY_apply, Gate.not_apply, fin1_eq_iff]
  rw [← hnegIY]
  congr 1
  calc _ = (Complex.exp (Complex.I * ((π : ℂ) / 2)) *
      (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) *
        Complex.exp (-(Complex.I * ((π : ℂ) / 8))) *
        (Complex.exp (-(Complex.I * ((π : ℂ) / 8))) *
          Complex.exp (-(Complex.I * ((π : ℂ) / 8)))))) * (-Complex.I) := by ring
    _ = -Complex.I := by rw [hexp0, one_mul]

private def emb2Of3 : Fin 1 ↪ Fin 3 :=
  ⟨fun _ ↦ 2, fun i j _ ↦ Fin.ext (by omega)⟩

/-- Exact 0-ancilla Clifford+`T` circuit for phase-incorrect controlled-SWAP (`CSWAP*`,
Appendix A.2): `T`-count `4`, `T`-depth `4`, Clifford-count `21`, Clifford-depth `21`. -/
def cswapStarCircuit : LayeredCircuit 3 :=
  LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) ++
    gateACircuit.mapWires emb2Of3 ++
    LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
    gateACircuit.mapWires emb2Of3 ++
    LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
    gateAdgCircuit.mapWires emb2Of3 ++
    LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
    gateAdgCircuit.mapWires emb2Of3 ++
    LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide)

/-- Structural decomposition of `cswapStarCircuit` into its 9 elementary blocks. -/
theorem cswapStarCircuit_eq (e₂ : Fin 1 ↪ Fin 3) (he₂ : e₂ 0 = 2) :
    cswapStarCircuit =
      LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) ++
        gateACircuit.mapWires e₂ ++
        LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
        gateACircuit.mapWires e₂ ++
        LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
        gateAdgCircuit.mapWires e₂ ++
        LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
        gateAdgCircuit.mapWires e₂ ++
        LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) := by
  have heq : emb2Of3 = e₂ := by
    ext i
    rw [Fin.eq_zero i, he₂]; rfl
  rw [cswapStarCircuit, heq]

/-- `cswapStarCircuit` has `T`-count `4`. -/
theorem cswapStarCircuit_tCount : cswapStarCircuit.tCount = 4 := by
  simp [cswapStarCircuit, gateAdgCircuit, gateACircuit_tCount]

/-- `cswapStarCircuit` has `T`-depth `4`. -/
theorem cswapStarCircuit_tDepth : cswapStarCircuit.tDepth = 4 := by
  simp [cswapStarCircuit, gateAdgCircuit, gateACircuit_tDepth]

/-- `cswapStarCircuit` has Clifford-count `21`. -/
theorem cswapStarCircuit_cliffordCount : cswapStarCircuit.cliffordCount = 21 := by
  simp [cswapStarCircuit, gateAdgCircuit, gateACircuit_cliffordCount]

/-- `cswapStarCircuit` has Clifford-depth `21`. -/
theorem cswapStarCircuit_cliffordDepth : cswapStarCircuit.cliffordDepth = 21 := by
  simp [cswapStarCircuit, gateAdgCircuit, gateACircuit_cliffordDepth]

private lemma cswapStar_middle_gate (c a' : Bool) :
    let A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := gateACircuit.matrix.1
    let Adg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := gateAdgCircuit.matrix.1
    let X : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := Gate.not.1
    let Xa : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := if a' then X else 1
    let Xc : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := if c then X else 1
    Adg * Xa * Adg * Xc * A * Xa * A =
      if !c then 1 else if a' then X else -Gate.pauliZ.1 := by
  intro A Adg X Xa Xc
  have hAAdg : Adg * A = 1 := by
    have h : gateAdgCircuit.matrix * gateACircuit.matrix = 1 := by
      rw [gateAdgCircuit, LayeredCircuit.matrix_dagger, inv_mul_cancel]
    exact congrArg Subtype.val h
  have hAdgA : A * Adg = 1 := by
    have h : gateACircuit.matrix * gateAdgCircuit.matrix = 1 := by
      rw [gateAdgCircuit, LayeredCircuit.matrix_dagger, mul_inv_cancel]
    exact congrArg Subtype.val h
  have hXX : X * X = 1 := congrArg Subtype.val pauliX_mul_self
  have hXAX : X * A * X = Complex.exp (Complex.I * (π / 4)) • Adg := pauliX_mul_gateA_mul_pauliX
  have hXAdgX : X * Adg * X = Complex.exp (-(Complex.I * (π / 4))) • A := by
    have h := congrArg (fun M : Matrix _ _ ℂ ↦
      Complex.exp (-(Complex.I * (π / 4))) • (X * M * X)) hXAX
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc] at h
    have h1 : Complex.exp (-(Complex.I * ((π : ℂ) / 4))) *
        Complex.exp (Complex.I * ((π : ℂ) / 4)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hL : X * (X * A * X) * X = A := by
      calc
        X * (X * A * X) * X = (X * X) * A * (X * X) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hXX, Matrix.one_mul, Matrix.mul_one]
    rw [h1, one_smul] at h
    calc
      X * Adg * X = Complex.exp (-(Complex.I * (π / 4))) • (X * (X * A * X) * X) := by
        simpa [Matrix.mul_assoc] using h.symm
      _ = Complex.exp (-(Complex.I * (π / 4))) • A := by rw [hL]
  cases c <;> cases a'
  · simp only [Xa, Xc, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Matrix.mul_one]
    calc
      Adg * Adg * A * A = Adg * (Adg * A) * A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAAdg, Matrix.mul_one, hAAdg]
  · simp only [Xa, Xc, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Matrix.mul_one]
    calc
      Adg * X * Adg * A * X * A = Adg * X * (Adg * A) * X * A := by simp only [Matrix.mul_assoc]
      _ = Adg * (X * X) * A := by rw [hAAdg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXX, Matrix.mul_one, hAAdg]
  · simp only [Xa, Xc, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Matrix.mul_one]
    exact gateA_pow_four_mul_X
  · simp only [Xa, Xc, ↓reduceIte, Bool.not_true]
    have h1 : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
        Complex.exp (-(Complex.I * ((π : ℂ) / 4))) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      Adg * X * Adg * X * A * X * A
        = Adg * (X * Adg * X) * A * ((X * A * X) * X) := by
          simp only [Matrix.mul_assoc, hXX, Matrix.mul_one]
      _ = Adg * (Complex.exp (-(Complex.I * (π / 4))) • A) * A *
            ((Complex.exp (Complex.I * (π / 4)) • Adg) * X) := by rw [hXAdgX, hXAX]
      _ = (Complex.exp (Complex.I * (π / 4)) * Complex.exp (-(Complex.I * (π / 4)))) •
            ((Adg * A) * (A * Adg) * X) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = X := by rw [h1, one_smul, hAAdg, hAdgA, Matrix.one_mul, Matrix.one_mul]

/-- Appendix A.2 theorem: `cswapStarCircuit` implements `cswapStarGate` exactly (differing from
controlled-SWAP only by `|100⟩ ↦ -|100⟩`). -/
theorem cswapStarCircuit_matrix : cswapStarCircuit.matrix = cswapStarGate := by
  let mid : LayeredCircuit 3 :=
    gateACircuit.mapWires emb2Of3 ++
      LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
      gateACircuit.mapWires emb2Of3 ++
      LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
      gateAdgCircuit.mapWires emb2Of3 ++
      LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide) ++
      gateAdgCircuit.mapWires emb2Of3
  have hmid_mat : ∀ y x : Fin 3 → Bool,
      mid.matrix.1 y x =
        if y 0 = x 0 ∧ y 1 = x 1 then
          ((if !x 0 then (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            else if x 1 then Gate.not.1 else -Gate.pauliZ.1)
              (fun _ ↦ y 2) (fun _ ↦ x 2))
        else 0 := by
    have hblock : ∀ (U V : unitaryGroup (Fin 3 → Bool) ℂ)
        (f g : Bool → Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
        (∀ y x, U.1 y x =
          if y 0 = x 0 ∧ y 1 = x 1 then f (x 0) (x 1) (fun _ ↦ y 2) (fun _ ↦ x 2) else 0) →
        (∀ y x, V.1 y x =
          if y 0 = x 0 ∧ y 1 = x 1 then g (x 0) (x 1) (fun _ ↦ y 2) (fun _ ↦ x 2) else 0) →
        ∀ y x, (U * V).1 y x =
          if y 0 = x 0 ∧ y 1 = x 1 then
            (f (x 0) (x 1) * g (x 0) (x 1)) (fun _ ↦ y 2) (fun _ ↦ x 2)
          else 0 := by
      intro U V f g hU hV y x
      change (U.1 * V.1) y x = _
      rw [Matrix.mul_apply]
      simp_rw [hU, hV]
      by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
      · rw [ite_eq_left h01]
        have hsum : (∑ z : Fin 3 → Bool,
            (if y 0 = z 0 ∧ y 1 = z 1 then f (z 0) (z 1) (fun _ ↦ y 2) (fun _ ↦ z 2) else 0) *
            (if z 0 = x 0 ∧ z 1 = x 1 then g (x 0) (x 1) (fun _ ↦ z 2) (fun _ ↦ x 2) else 0)) =
            ∑ b : Bool,
              f (x 0) (x 1) (fun _ ↦ y 2) (fun _ ↦ b) *
                g (x 0) (x 1) (fun _ ↦ b) (fun _ ↦ x 2) := by
          rw [← Finset.sum_subset (s₁ := {Function.update x 2 false, Function.update x 2 true})
            (Finset.subset_univ _)]
          · rw [Finset.sum_pair (by intro h; have := congrFun h 2; simp at this),
              Fintype.sum_bool, add_comm]
            simp [h01.1, h01.2]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            by_cases hz01 : z 0 = x 0 ∧ z 1 = x 1
            · exfalso
              cases hz2 : z 2
              · exact hz.1 (funext fun i ↦ by fin_cases i <;> simp [hz01.1, hz01.2, hz2])
              · exact hz.2 (funext fun i ↦ by fin_cases i <;> simp [hz01.1, hz01.2, hz2])
            · simp [hz01]
        rw [hsum, Matrix.mul_apply]
        let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
        rw [← Fintype.sum_equiv eqv1.symm
          (fun b ↦ f (x 0) (x 1) (fun _ ↦ y 2) (fun _ ↦ b) *
            g (x 0) (x 1) (fun _ ↦ b) (fun _ ↦ x 2)) _ (fun _ ↦ rfl)]
      · rw [ite_eq_right h01]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        split_ifs with hA hB
        · exact absurd ⟨hA.1.trans hB.1, hA.2.trans hB.2⟩ h01
        · simp
        · simp
        · simp
    have hmap2 : ∀ (C : LayeredCircuit 1) (y x : Fin 3 → Bool),
        (C.mapWires emb2Of3).matrix.1 y x =
          if y 0 = x 0 ∧ y 1 = x 1 then C.matrix.1 (fun _ ↦ y 2) (fun _ ↦ x 2) else 0 := by
      intro C y x
      rw [LayeredCircuit.matrix_mapWires]
      have hagree : AgreeOff emb2Of3 y x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
        constructor
        · intro h
          refine ⟨h 0 fun i hi ↦ ?_, h 1 fun i hi ↦ ?_⟩
          · change (2 : Fin 3) = 0 at hi; exact absurd hi (by decide)
          · change (2 : Fin 3) = 1 at hi; exact absurd hi (by decide)
        · intro ⟨h0, h1⟩ j hj; fin_cases j
          · exact h0
          · exact h1
          · exact absurd rfl (hj 0)
      rw [if_congr hagree rfl rfl]; rfl
    have hcnot12 : ∀ y x : Fin 3 → Bool,
        (LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide)).matrix.1 y x =
          if y 0 = x 0 ∧ y 1 = x 1 then
            ((if x 1 then Gate.not.1 else 1) (fun _ ↦ y 2) (fun _ ↦ x 2))
          else 0 := by
      intro y x
      have h := congrArg (fun ψ : Qubits 3 ↦ ψ.ofLp y)
        (eval_single2_cnot (N := 3) 1 2 (by decide) x)
      rw [LayeredCircuit.eval_ket_apply, ket_apply] at h
      rw [h]
      by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
      · rw [ite_eq_left h01]
        have hy2 : (y = Function.update x 2 (x 2 ^^ x 1)) ↔ y 2 = (x 2 ^^ x 1) := by
          constructor
          · intro h'; simp [h']
          · intro h'; funext j; fin_cases j <;> simp [h01.1, h01.2, h']
        rw [if_congr hy2 rfl rfl]
        cases hx1 : x 1 <;> cases hy2' : y 2 <;> cases hx2 : x 2 <;>
          simp [Gate.not_apply, fin1_eq_iff]
      · rw [ite_eq_right h01, ite_eq_right (fun h' ↦ h01 ⟨by simp [h'], by simp [h']⟩)]
    have hcnot02 : ∀ y x : Fin 3 → Bool,
        (LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide)).matrix.1 y x =
          if y 0 = x 0 ∧ y 1 = x 1 then
            ((if x 0 then Gate.not.1 else 1) (fun _ ↦ y 2) (fun _ ↦ x 2))
          else 0 := by
      intro y x
      have h := congrArg (fun ψ : Qubits 3 ↦ ψ.ofLp y)
        (eval_single2_cnot (N := 3) 0 2 (by decide) x)
      rw [LayeredCircuit.eval_ket_apply, ket_apply] at h
      rw [h]
      by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
      · rw [ite_eq_left h01]
        have hy2 : (y = Function.update x 2 (x 2 ^^ x 0)) ↔ y 2 = (x 2 ^^ x 0) := by
          constructor
          · intro h'; simp [h']
          · intro h'; funext j; fin_cases j <;> simp [h01.1, h01.2, h']
        rw [if_congr hy2 rfl rfl]
        cases hx0 : x 0 <;> cases hy2' : y 2 <;> cases hx2 : x 2 <;>
          simp [Gate.not_apply, fin1_eq_iff]
      · rw [ite_eq_right h01, ite_eq_right (fun h' ↦ h01 ⟨by simp [h'], by simp [h']⟩)]
    intro y x
    simp only [mid, LayeredCircuit.matrix_append]
    let f1 : Bool → Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      fun _ b ↦ gateAdgCircuit.matrix.1 * (if b then Gate.not.1 else 1)
    let f2 : Bool → Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      fun a b ↦ f1 a b * gateAdgCircuit.matrix.1
    let f3 : Bool → Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      fun a b ↦ f2 a b * (if a then Gate.not.1 else 1)
    let f4 : Bool → Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      fun a b ↦ f3 a b * gateACircuit.matrix.1
    let f5 : Bool → Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      fun a b ↦ f4 a b * (if b then Gate.not.1 else 1)
    have h1 := hblock _ _ (fun _ _ ↦ gateAdgCircuit.matrix.1)
      (fun _ b ↦ if b then Gate.not.1 else 1) (hmap2 gateAdgCircuit) hcnot12
    have h2 := hblock _ _ f1 (fun _ _ ↦ gateAdgCircuit.matrix.1) h1 (hmap2 gateAdgCircuit)
    have h3 := hblock _ _ f2 (fun a _ ↦ if a then Gate.not.1 else 1) h2 hcnot02
    have h4 := hblock _ _ f3 (fun _ _ ↦ gateACircuit.matrix.1) h3 (hmap2 gateACircuit)
    have h5 := hblock _ _ f4 (fun _ b ↦ if b then Gate.not.1 else 1) h4 hcnot12
    have h6 := hblock _ _ f5 (fun _ _ ↦ gateACircuit.matrix.1) h5 (hmap2 gateACircuit)
    have hmul_eq :
        ((gateAdgCircuit.mapWires emb2Of3).matrix *
          ((LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide)).matrix *
            ((gateAdgCircuit.mapWires emb2Of3).matrix *
              ((LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide)).matrix *
                ((gateACircuit.mapWires emb2Of3).matrix *
                  ((LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide)).matrix *
                    (gateACircuit.mapWires emb2Of3).matrix)))))) =
        (((((((gateAdgCircuit.mapWires emb2Of3).matrix *
          (LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide)).matrix) *
          (gateAdgCircuit.mapWires emb2Of3).matrix) *
          (LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide)).matrix) *
          (gateACircuit.mapWires emb2Of3).matrix) *
          (LayeredCircuit.single2 .gCNOT rfl 1 2 (by decide)).matrix) *
          (gateACircuit.mapWires emb2Of3).matrix) := by group
    rw [hmul_eq, h6 y x]
    by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
    · rw [ite_eq_left h01, ite_eq_left h01]
      exact congrFun (congrFun (cswapStar_middle_gate (x 0) (x 1)) (fun _ ↦ y 2)) (fun _ ↦ x 2)
    · rw [ite_eq_right h01, ite_eq_right h01]
  apply LayeredCircuit.matrix_eq_of_eval_ket
  intro x
  have hfull : cswapStarCircuit =
      LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) ++ mid ++
        LayeredCircuit.single2 .gCNOT rfl 2 1 (by decide) := by
    simp only [cswapStarCircuit, mid, LayeredCircuit.append_assoc]
  rw [hfull, LayeredCircuit.eval_append, LayeredCircuit.eval_append, eval_single2_cnot]
  let x' := Function.update x 1 (x 1 ^^ x 2)
  have hmid_eval : mid.eval (ket x') =
      if !x' 0 then ket x'
      else if x' 1 then ket (Function.update x' 2 (!x' 2))
      else (if x' 2 then (1 : ℂ) else -1) • ket x' := by
    ext y
    rw [LayeredCircuit.eval_ket_apply, hmid_mat]
    by_cases h01 : y 0 = x' 0 ∧ y 1 = x' 1
    · rw [ite_eq_left h01]
      have hy_eq : y = x' ↔ y 2 = x' 2 := by
        constructor
        · intro h; rw [h]
        · intro h; funext j; fin_cases j <;> simp [h01.1, h01.2, h]
      have hy_flip : y = Function.update x' 2 (!x' 2) ↔ y 2 = !x' 2 := by
        constructor
        · intro h; simp [h]
        · intro h; funext j; fin_cases j <;> simp [h01.1, h01.2, h]
      cases hx0 : x' 0 <;> cases hx1 : x' 1
      · simp only [Bool.not_false, ↓reduceIte, ket_apply, Matrix.one_apply,
          if_congr (fin1_eq_iff _ _) rfl rfl, if_congr hy_eq rfl rfl]
      · simp only [Bool.not_false, ↓reduceIte, ket_apply, Matrix.one_apply,
          if_congr (fin1_eq_iff _ _) rfl rfl, if_congr hy_eq rfl rfl]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, ket_apply, Matrix.neg_apply, Gate.pauliZ_apply,
          if_congr hy_eq rfl rfl]
        cases y 2 <;> cases x' 2 <;> simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ket_apply, Gate.not_apply,
          if_congr (fin1_eq_iff _ _) rfl rfl, if_congr hy_flip rfl rfl]
    · rw [ite_eq_right h01]
      have hne1 : y ≠ x' := fun h ↦ h01 ⟨by rw [h], by rw [h]⟩
      have hne2 : y ≠ Function.update x' 2 (!x' 2) := fun h ↦ h01 ⟨by simp [h], by simp [h]⟩
      cases x' 0 <;> cases x' 1
      · simp [ket_apply, hne1]
      · simp [ket_apply, hne1]
      · cases x' 2 <;> simp [ket_apply, hne1]
      · simp [ket_apply, hne2]
  rw [hmid_eval]
  have hx'0 : x' 0 = x 0 := by simp [x']
  have hx'1 : x' 1 = (x 1 ^^ x 2) := by simp [x']
  have hx'2 : x' 2 = x 2 := by simp [x']
  have hst1 : Function.update x' 1 (x' 1 ^^ x' 2) = x := by
    funext i; fin_cases i <;> simp [x']
  have hst2 : x 1 ≠ x 2 → Function.update (Function.update x' 2 (!x' 2)) 1
      ((Function.update x' 2 (!x' 2)) 1 ^^ (Function.update x' 2 (!x' 2)) 2) =
      fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 := by
    intro hneq
    funext i; fin_cases i <;>
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [x', hx0, hx1, hx2, Function.update] at hneq ⊢
  have hunit : unitaryEquiv cswapStarGate (ket x) =
      (if x 0 && !x 1 && !x 2 then (-1 : ℂ) else 1) •
        ket (if x 0 then fun i ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x) := by
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, cswapStarGate_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hunit]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
  · simp [hx'0, hx0, eval_single2_cnot, hst1]
  · simp [hx'0, hx0, eval_single2_cnot, hst1]
  · simp [hx'0, hx0, eval_single2_cnot, hst1]
  · simp [hx'0, hx0, eval_single2_cnot, hst1]
  · rw [hx'0, hx'1, hx'2, hx0, hx1, hx2]
    simp only [Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, map_smul, eval_single2_cnot, hst1]
    congr 2; funext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · have hstep := hst2 (by simp [hx1, hx2])
    rw [hx'0, hx'1]
    simp only [hx0, hx1, hx2, Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [eval_single2_cnot, hstep]
    congr 1; funext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · have hstep := hst2 (by simp [hx1, hx2])
    rw [hx'0, hx'1]
    simp only [hx0, hx1, hx2, Bool.not_true, Bool.not_false, Bool.true_xor, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [eval_single2_cnot, hstep]
    congr 1; funext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rw [hx'0, hx'1, hx'2, hx0, hx1, hx2]
    simp only [Bool.not_true, Bool.true_xor, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, one_smul, eval_single2_cnot, hst1]
    congr 1; funext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- Dirty-ancilla-assisted 0-clean-ancilla Clifford+`T` circuit for triply-controlled `Z`
(`C³Z` on wires `0, 1, 2, 3`, using wire `4` as an arbitrary dirty wire that is restored
unchanged; `T`-count `28`, `T`-depth `16`, Clifford-count `28`). -/
def c3zDirtyCircuit : LayeredCircuit 5 :=
  let embTof : Fin 3 ↪ Fin 5 :=
    ⟨fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 4, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let embCcz : Fin 3 ↪ Fin 5 :=
    ⟨fun i ↦ if i = 0 then 4 else if i = 1 then 2 else 3, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  toffoliCircuit.mapWires embTof ++
    cczCircuit.mapWires embCcz ++
    toffoliCircuit.mapWires embTof ++
    cczCircuit.mapWires embCcz

/-- `c3zDirtyCircuit` has `T`-count `28`. -/
theorem c3zDirtyCircuit_tCount : c3zDirtyCircuit.tCount = 28 := by
  simp [c3zDirtyCircuit, toffoliCircuit_tCount, cczCircuit_tCount]

/-- `c3zDirtyCircuit` has `T`-depth `16`. -/
theorem c3zDirtyCircuit_tDepth : c3zDirtyCircuit.tDepth = 16 := by
  simp [c3zDirtyCircuit, toffoliCircuit_tDepth, cczCircuit_tDepth]

/-- `c3zDirtyCircuit` has Clifford-count `28`. -/
theorem c3zDirtyCircuit_cliffordCount : c3zDirtyCircuit.cliffordCount = 28 := by
  simp [c3zDirtyCircuit, toffoliCircuit_cliffordCount, cczCircuit_cliffordCount]

/-- `c3zDirtyCircuit` has Clifford-depth `28`. -/
theorem c3zDirtyCircuit_cliffordDepth : c3zDirtyCircuit.cliffordDepth = 28 := by
  simp [c3zDirtyCircuit, toffoliCircuit_cliffordDepth, cczCircuit_cliffordDepth]

/-- `c3zDirtyCircuit` applies `(-1)^{x_0 ∧ x_1 ∧ x_2 ∧ x_3}` and leaves the dirty wire `4`
strictly unchanged. -/
theorem c3zDirtyCircuit_eval_ket (x : Fin 5 → Bool) :
    c3zDirtyCircuit.eval (ket x) =
      (if x 0 && x 1 && x 2 && x 3 then (-1 : ℂ) else 1) • ket x := by
  let embTof : Fin 3 ↪ Fin 5 :=
    ⟨fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 4, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let embCcz : Fin 3 ↪ Fin 5 :=
    ⟨fun i ↦ if i = 0 then 4 else if i = 1 then 2 else 3, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have htof : ∀ z : Fin 5 → Bool,
      (toffoliCircuit.mapWires embTof).eval (ket z) =
        ket (Function.update z 4 (z 4 ^^ (z 0 && z 1))) := by
    intro z; ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, toffoliCircuit_matrix,
      ket_apply]
    change (if AgreeOff embTof y z then
        (Gate.ofPerm _).1 (y ∘ embTof) (z ∘ embTof) else 0) = _
    rw [Gate.ofPerm_apply]
    change (if AgreeOff embTof y z then
        if y ∘ embTof = Function.update (z ∘ embTof) 2 ((z ∘ embTof) 2 ^^
          ((z ∘ embTof) 0 && (z ∘ embTof) 1)) then 1 else 0 else 0) = _
    have hiff : (AgreeOff embTof y z ∧
        y ∘ embTof = Function.update (z ∘ embTof) 2 ((z ∘ embTof) 2 ^^
          ((z ∘ embTof) 0 && (z ∘ embTof) 1))) ↔
        y = Function.update z 4 (z 4 ^^ (z 0 && z 1)) := by
      constructor
      · intro ⟨h1, h2⟩; funext j; fin_cases j
        · exact congrFun h2 0
        · exact congrFun h2 1
        · exact h1 2 fun i hi ↦ by fin_cases i <;> exact absurd hi (by decide)
        · exact h1 3 fun i hi ↦ by fin_cases i <;> exact absurd hi (by decide)
        · exact congrFun h2 2
      · intro h; subst h
        refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
        · have hj4 : j ≠ 4 := fun h' ↦ hj 2 (by subst h'; rfl)
          simp [hj4]
        · fin_cases i
          · change Function.update z 4 (z 4 ^^ (z 0 && z 1)) 0 = z 0; simp
          · change Function.update z 4 (z 4 ^^ (z 0 && z 1)) 1 = z 1; simp
          · change Function.update z 4 (z 4 ^^ (z 0 && z 1)) 4 = (z 4 ^^ (z 0 && z 1)); simp
    rw [← ite_and, if_congr hiff rfl rfl]
  have hccz : ∀ z : Fin 5 → Bool,
      (cczCircuit.mapWires embCcz).eval (ket z) =
        (if z 4 && z 2 && z 3 then (-1 : ℂ) else 1) • ket z := by
    intro z; ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, cczCircuit_matrix,
      cczGate_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hiff : (AgreeOff embCcz y z ∧ y ∘ embCcz = z ∘ embCcz) ↔ y = z := by
      constructor
      · intro ⟨h1, h2⟩; funext j; fin_cases j
        · exact h1 0 fun i hi ↦ by fin_cases i <;> exact absurd hi (by decide)
        · exact h1 1 fun i hi ↦ by fin_cases i <;> exact absurd hi (by decide)
        · exact congrFun h2 1
        · exact congrFun h2 2
        · exact congrFun h2 0
      · intro h; subst h; exact ⟨AgreeOff.refl _ _, rfl⟩
    rw [← ite_and, if_congr hiff rfl rfl]
    by_cases hyz : y = z
    · rw [ite_eq_left hyz, ite_eq_left hyz, mul_one]; rfl
    · rw [ite_eq_right hyz, ite_eq_right hyz, mul_zero]
  simp only [c3zDirtyCircuit, LayeredCircuit.eval_append]
  rw [htof, hccz, map_smul, htof, map_smul, hccz, smul_smul]
  have hrestore : Function.update (Function.update x 4 (x 4 ^^ (x 0 && x 1))) 4
      ((Function.update x 4 (x 4 ^^ (x 0 && x 1))) 4 ^^
        ((Function.update x 4 (x 4 ^^ (x 0 && x 1))) 0 &&
          (Function.update x 4 (x 4 ^^ (x 0 && x 1))) 1)) = x := by
    funext i; fin_cases i <;> simp [Function.update]
  rw [hrestore]
  congr 1
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    cases hx3 : x 3 <;> cases hx4 : x 4 <;>
    simp [Function.update, hx2, hx3]

end Papers.arxiv_2004_04170
