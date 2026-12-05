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

public import Papers.arxiv_2004_04170.SwapUp
public import Papers.arxiv_2004_04170.JordanWigner
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Select(Q/P)`, `Inject(U)`, `Inject(Z)`, and `Inject*(Z)` Subroutines (Eqs. (7), (9) & §2.2)

This module constructs and verifies the `Select(Q)`, `Select(Q₁)`, `Select(P)` Clifford gadgets
(Eq. (7) & §2.3), the unified `SwapUp`/`SwapUp*`-conjugated injection framework `injectMidCircuit`
and `injectMidStarCircuit`, the phase-cancellation theorem (`injectMidStarCircuit_matrix_eq`), and
`Inject(U)`, `Inject(Z)`, `Inject*(Z)` along with singly-, doubly-, and triply-controlled
`Inject*(Z)` circuits and Rows 1–2 of Table 1.

## Main definitions

* `Papers.arxiv_2004_04170.selectQCircuit`, `selectQ1Circuit`, `selectPCircuit`: Eq. (7) & §2.3.
* `Papers.arxiv_2004_04170.injectMidCircuit`, `injectMidStarCircuit`: general `SwapUp`/`SwapUp*`
  conjugated single-target injection circuits.
* `Papers.arxiv_2004_04170.injectCircuit`, `injectZCircuit`, `injectZStarCircuit`: Eq. (9) & §2.2.
* `Papers.arxiv_2004_04170.ctrlInjectZStarCircuit`, `ctrl2InjectZStarCircuit`,
  `ctrl3DirtyInjectZStarCircuit`: controlled `Inject*(Z)` circuits.

## Main results

* `Papers.arxiv_2004_04170.injectMidCircuit_eval_ket`: general `Inject(U)` semantics.
* `Papers.arxiv_2004_04170.injectMidStarCircuit_matrix_eq`: §2.2 phase-cancellation identity.
* `Papers.arxiv_2004_04170.injectZStarCircuit_matrix_eq`: `Inject*(Z) = Inject(Z)`.
* `Papers.arxiv_2004_04170.table1_injectZ`, `table1_injectZStar`: Rows 1–2 of Table 1.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### `Fin.append` index helpers -/

/-- Left-branch evaluation of `Fin.append` by index inequality. -/
theorem finAppend_of_lt {m n : ℕ} {α : Type*} (u : Fin m → α) (v : Fin n → α)
    (i : Fin (m + n)) (hi : i.val < m) :
    Fin.append u v i = u ⟨i.val, hi⟩ := by
  have h : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [h]
  exact Fin.append_left u v ⟨i.val, hi⟩

/-- Right-branch evaluation of `Fin.append` by index inequality. -/
theorem finAppend_of_ge {m n : ℕ} {α : Type*} (u : Fin m → α) (v : Fin n → α)
    (i : Fin (m + n)) (hi : m ≤ i.val) :
    Fin.append u v i = v ⟨i.val - m, by omega⟩ := by
  have h : i = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
    Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
  conv_lhs => rw [h]
  exact Fin.append_right u v ⟨i.val - m, by omega⟩

/-! ### Elementary 1- and 2-qubit `Select(Q)`, `Select(Q₁)`, and `Select(P)` circuits (Eq. (7)) -/

/-- Controlled Pauli-`Y` Clifford circuit on wires `(0 = ctrl, 1 = target)`:
`S†₁ · CNOT_{0,1} · S₁` (matrix `S₁ · CNOT_{0,1} · S†₁`, `T`-count `0`, Clifford-count `3`). -/
def ctrlYCircuit : LayeredCircuit 2 :=
  LayeredCircuit.single1 .gSdg rfl 1 ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide) ++
    LayeredCircuit.single1 .gS rfl 1

/-- `ctrlYCircuit` has `T`-count `0`. -/
@[simp] theorem ctrlYCircuit_tCount : ctrlYCircuit.tCount = 0 := by
  simp [ctrlYCircuit]

/-- `ctrlYCircuit` has `T`-depth `0`. -/
@[simp] theorem ctrlYCircuit_tDepth : ctrlYCircuit.tDepth = 0 := by
  simp [ctrlYCircuit]

/-- `ctrlYCircuit` has Clifford-count `3`. -/
theorem ctrlYCircuit_cliffordCount : ctrlYCircuit.cliffordCount = 3 := by
  simp [ctrlYCircuit]

/-- `ctrlYCircuit` has Clifford-depth `3`. -/
theorem ctrlYCircuit_cliffordDepth : ctrlYCircuit.cliffordDepth = 3 := by
  simp [ctrlYCircuit]

/-- Action of `ctrlYCircuit` on computational basis states: applies `Y` to wire `1` iff wire `0`
is `true`. -/
theorem ctrlYCircuit_eval_ket (x : Fin 2 → Bool) :
    ctrlYCircuit.eval (ket x) =
      if x 0 then (if x 1 then -Complex.I else Complex.I) • ket (Function.update x 1 (!x 1))
      else ket x := by
  simp only [ctrlYCircuit, LayeredCircuit.eval_append, eval_single1_phaseSdg, eval_single2_cnot,
    eval_single1_phaseS, map_smul, smul_smul]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, Bool.xor_false, one_mul,
      one_smul]
    rw [← hx1, Function.update_eq_self]
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, Bool.xor_false]
    rw [← hx1, Function.update_eq_self]
    have hmul : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hmul, one_smul]
  · simp only [↓reduceIte, Function.update_self, Bool.xor_true, Bool.not_false,
      Bool.false_eq_true, one_mul]
  · simp only [↓reduceIte, Function.update_self, Bool.xor_true, Bool.not_true,
      Bool.false_eq_true, mul_one]

private def emb02Fin3 : Fin 2 ↪ Fin 3 :=
  ⟨fun i ↦ if i = 0 then 0 else 2, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- Eq. (7) `Select(Q)` circuit on 3 wires `(0 = P₁_hi, 1 = P₁_lo, 2 = target)`:
maps `|00⟩ ↦ +Y`, `|01⟩ ↦ -Y`, `|10⟩ ↦ -X`, `|11⟩ ↦ +X` (satisfying `(-i) Q_{P₁} Z = P₁`). -/
def selectQCircuit : LayeredCircuit 3 :=
  LayeredCircuit.single1 .gZ rfl 0 ++
    LayeredCircuit.single1 .gZ rfl 1 ++
    LayeredCircuit.single1 .gX rfl 0 ++
    ctrlYCircuit.mapWires emb02Fin3 ++
    LayeredCircuit.single1 .gX rfl 0 ++
    LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide)

/-- `selectQCircuit` is purely Clifford (`T`-count `0`). -/
@[simp] theorem selectQCircuit_tCount : selectQCircuit.tCount = 0 := by
  simp [selectQCircuit]

/-- `selectQCircuit` has `T`-depth `0`. -/
@[simp] theorem selectQCircuit_tDepth : selectQCircuit.tDepth = 0 := by
  simp [selectQCircuit]

/-- `selectQCircuit` has Clifford-count `8`. -/
theorem selectQCircuit_cliffordCount : selectQCircuit.cliffordCount = 8 := by
  simp [selectQCircuit, ctrlYCircuit_cliffordCount]

/-- `selectQCircuit` has Clifford-depth `8`. -/
theorem selectQCircuit_cliffordDepth : selectQCircuit.cliffordDepth = 8 := by
  simp [selectQCircuit, ctrlYCircuit_cliffordDepth]

/-- Section 2.3 1-bit `Select(Q₁)` circuit on 2 wires `(0 = P₁, 1 = target)`:
maps `|0⟩ ↦ +Y` (for `P₁ = X`) and `|1⟩ ↦ -X` (for `P₁ = Y`). -/
def selectQ1Circuit : LayeredCircuit 2 :=
  LayeredCircuit.single1 .gZ rfl 0 ++
    LayeredCircuit.single1 .gX rfl 0 ++
    ctrlYCircuit ++
    LayeredCircuit.single1 .gX rfl 0 ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide)

/-- `selectQ1Circuit` is purely Clifford (`T`-count `0`). -/
@[simp] theorem selectQ1Circuit_tCount : selectQ1Circuit.tCount = 0 := by
  simp [selectQ1Circuit]

/-- `selectQ1Circuit` has `T`-depth `0`. -/
@[simp] theorem selectQ1Circuit_tDepth : selectQ1Circuit.tDepth = 0 := by
  simp [selectQ1Circuit]

/-- `selectQ1Circuit` has Clifford-count `7`. -/
theorem selectQ1Circuit_cliffordCount : selectQ1Circuit.cliffordCount = 7 := by
  simp [selectQ1Circuit, ctrlYCircuit_cliffordCount]

/-- `selectQ1Circuit` has Clifford-depth `7`. -/
theorem selectQ1Circuit_cliffordDepth : selectQ1Circuit.cliffordDepth = 7 := by
  simp [selectQ1Circuit, ctrlYCircuit_cliffordDepth]

/-- Eq. (7) `Select(P)` circuit on 2 wires `(0 = P₂, 1 = target)`:
maps `|0⟩ ↦ X` and `|1⟩ ↦ Y`. -/
def selectPCircuit : LayeredCircuit 2 :=
  LayeredCircuit.single1 .gX rfl 0 ++
    LayeredCircuit.single2 .gCNOT rfl 0 1 (by decide) ++
    LayeredCircuit.single1 .gX rfl 0 ++
    ctrlYCircuit

/-- `selectPCircuit` is purely Clifford (`T`-count `0`). -/
@[simp] theorem selectPCircuit_tCount : selectPCircuit.tCount = 0 := by
  simp [selectPCircuit]

/-- `selectPCircuit` has `T`-depth `0`. -/
@[simp] theorem selectPCircuit_tDepth : selectPCircuit.tDepth = 0 := by
  simp [selectPCircuit]

/-- `selectPCircuit` has Clifford-count `6`. -/
theorem selectPCircuit_cliffordCount : selectPCircuit.cliffordCount = 6 := by
  simp [selectPCircuit, ctrlYCircuit_cliffordCount]

/-- `selectPCircuit` has Clifford-depth `6`. -/
theorem selectPCircuit_cliffordDepth : selectPCircuit.cliffordDepth = 6 := by
  simp [selectPCircuit, ctrlYCircuit_cliffordDepth]

/-- Selected 1-qubit unitary `Q_{P₁}` for `P₁ ∈ {+X, -X, +Y, -Y}` encoded by `a : Fin 2 → Bool`:
`00 ↦ +Y`, `01 ↦ -Y`, `10 ↦ -X`, `11 ↦ +X`. -/
noncomputable def selectQGate (a : Fin 2 → Bool) : Gate 1 :=
  let sgn : Gate 1 :=
    ⟨(if a 0 ^^ a 1 then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]; cases a 0 ^^ a 1 <;> simp⟩
  sgn * (if a 0 then Gate.not else pauliY)

/-- Selected 1-qubit unitary `Q_{P₁}` for 1-bit `P₁ ∈ {X, Y}` (`false ↦ +Y`, `true ↦ -X`). -/
noncomputable def selectQ1Gate (b : Bool) : Gate 1 :=
  if b then
    ⟨(-1 : ℂ) • Gate.not.1, by
      rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h' : Gate.not.1 * star Gate.not.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Gate.not.2
      simp [h']⟩
  else pauliY

/-- Selected 1-qubit unitary `P₂` for 1-bit `P₂ ∈ {X, Y}` (`false ↦ X`, `true ↦ Y`). -/
noncomputable def selectPGate (b : Bool) : Gate 1 :=
  if b then pauliY else Gate.not

/-- Matrix-entry formula for `selectQGate`. -/
theorem selectQGate_apply (a : Fin 2 → Bool) (y x : Bool) :
    (selectQGate a).1 (fun _ ↦ y) (fun _ ↦ x) =
      if y = !x then
        (if a 0 ^^ a 1 then (-1 : ℂ) else 1) *
          (if a 0 then 1 else if x then -Complex.I else Complex.I)
      else 0 := by
  change (((if a 0 ^^ a 1 then (-1 : ℂ) else 1) •
    (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) *
    (if a 0 then Gate.not else pauliY).1) (fun _ ↦ y) (fun _ ↦ x) = _
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases y <;> cases x <;>
    simp [Gate.not_apply, pauliY_apply, funext_iff]

/-- Matrix-entry formula for `selectQ1Gate`. -/
theorem selectQ1Gate_apply (b y x : Bool) :
    (selectQ1Gate b).1 (fun _ ↦ y) (fun _ ↦ x) =
      if y = !x then (if b then (-1 : ℂ) else if x then -Complex.I else Complex.I) else 0 := by
  cases b <;> cases y <;> cases x <;>
    simp [selectQ1Gate, Gate.not_apply, pauliY_apply, funext_iff]

/-- Matrix-entry formula for `selectPGate`. -/
theorem selectPGate_apply (b y x : Bool) :
    (selectPGate b).1 (fun _ ↦ y) (fun _ ↦ x) =
      if y = !x then (if b then (if x then -Complex.I else Complex.I) else 1) else 0 := by
  cases b <;> cases y <;> cases x <;>
    simp [selectPGate, Gate.not_apply, pauliY_apply, funext_iff]

private lemma eval_ctrlY_emb02 (z : Fin 3 → Bool) :
    (ctrlYCircuit.mapWires emb02Fin3).eval (ket z) =
      if z 0 then (if z 2 then -Complex.I else Complex.I) • ket (Function.update z 2 (!z 2))
      else ket z := by
  simp only [ctrlYCircuit, LayeredCircuit.mapWires_append,
    LayeredCircuit.single1_mapWires, LayeredCircuit.single2_mapWires]
  change (LayeredCircuit.single1 .gSdg rfl 2 ++
    LayeredCircuit.single2 .gCNOT rfl 0 2 (by decide) ++
    LayeredCircuit.single1 .gS rfl 2).eval (ket z) = _
  simp only [LayeredCircuit.eval_append, eval_single1_phaseSdg, eval_single2_cnot,
    eval_single1_phaseS, map_smul, smul_smul]
  cases hz0 : z 0 <;> cases hz2 : z 2
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, Bool.xor_false, one_mul,
      one_smul]
    rw [← hz2, Function.update_eq_self]
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, Bool.xor_false]
    rw [← hz2, Function.update_eq_self]
    have hmul : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hmul, one_smul]
  · simp only [↓reduceIte, Function.update_self, Bool.xor_true, Bool.not_false,
      Bool.false_eq_true, one_mul]
  · simp only [↓reduceIte, Function.update_self, Bool.xor_true, Bool.not_true,
      Bool.false_eq_true, mul_one]

private lemma eval_selectQ_ket (a : Fin 2 → Bool) (b : Bool) :
    selectQCircuit.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
      ((if a 0 ^^ a 1 then (-1 : ℂ) else 1) *
        (if a 0 then 1 else if b then -Complex.I else Complex.I)) •
        ket (Fin.append a (fun _ : Fin 1 ↦ !b)) := by
  simp only [selectQCircuit, LayeredCircuit.eval_append, eval_single1_pauliZ, eval_single1_pauliX,
    eval_ctrlY_emb02, map_smul]
  have h0 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 0 = a 0 := fun _ ↦ rfl
  have h1 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 1 = a 1 := fun _ ↦ rfl
  have h2 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 2 = c := fun _ ↦ rfl
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases b
  all_goals
    simp only [h0, h1, h2, ha0, ha1, Function.update_self, Function.update_of_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, map_smul, eval_single1_pauliX,
      eval_single2_cnot, Bool.xor_false, Bool.xor_true, smul_smul, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, one_smul]
    first
    | (refine congrArg₂ (· • ·) rfl (congrArg ket (funext fun i ↦ ?_))
       fin_cases i <;> simp [Function.update, h0, h1, h2, ha0, ha1])
    | (refine congrArg ket (funext fun i ↦ ?_)
       fin_cases i <;> simp [Function.update, h0, h1, h2, ha0, ha1])

private lemma eval_selectQ1_ket (a : Fin 1 → Bool) (b : Bool) :
    selectQ1Circuit.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
      ((if a 0 then (-1 : ℂ) else if b then -Complex.I else Complex.I)) •
        ket (Fin.append a (fun _ : Fin 1 ↦ !b)) := by
  simp only [selectQ1Circuit, LayeredCircuit.eval_append, eval_single1_pauliZ, eval_single1_pauliX,
    ctrlYCircuit_eval_ket, map_smul]
  have h0 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 0 = a 0 := fun _ ↦ rfl
  have h1 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 1 = c := fun _ ↦ rfl
  cases ha0 : a 0 <;> cases b
  all_goals
    simp only [h0, h1, ha0, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      map_smul, eval_single1_pauliX, eval_single2_cnot, Bool.xor_false, Bool.xor_true,
      smul_smul, one_mul]
    refine congrArg₂ (· • ·) rfl (congrArg ket (funext fun i ↦ ?_))
    fin_cases i <;> simp [Function.update, h0, h1, ha0]

private lemma eval_selectP_ket (a : Fin 1 → Bool) (b : Bool) :
    selectPCircuit.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
      (if a 0 then (if b then -Complex.I else Complex.I) else 1) •
        ket (Fin.append a (fun _ : Fin 1 ↦ !b)) := by
  simp only [selectPCircuit, LayeredCircuit.eval_append, eval_single1_pauliX, eval_single2_cnot,
    ctrlYCircuit_eval_ket]
  have h0 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 0 = a 0 := fun _ ↦ rfl
  have h1 : ∀ c : Bool, Fin.append a (fun _ : Fin 1 ↦ c) 1 = c := fun _ ↦ rfl
  cases ha0 : a 0 <;> cases b
  · simp only [h0, h1, ha0, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Bool.not_false, Bool.not_true, Bool.xor_true,
      Bool.false_eq_true, ↓reduceIte, one_smul]
    refine congrArg ket (funext fun i ↦ ?_)
    fin_cases i <;> simp [Function.update, h0, h1, ha0]
  · simp only [h0, h1, ha0, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Bool.not_false, Bool.not_true, Bool.xor_true,
      Bool.false_eq_true, ↓reduceIte, one_smul]
    refine congrArg ket (funext fun i ↦ ?_)
    fin_cases i <;> simp [Function.update, h0, h1, ha0]
  · simp only [h0, h1, ha0, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Bool.not_false, Bool.not_true, Bool.xor_false,
      Bool.false_eq_true, ↓reduceIte]
    refine congrArg₂ (· • ·) rfl (congrArg ket (funext fun i ↦ ?_))
    fin_cases i <;> simp [Function.update, h0, h1, ha0]
  · simp only [h0, h1, ha0, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, Bool.not_false, Bool.not_true, Bool.xor_false, ↓reduceIte]
    refine congrArg₂ (· • ·) rfl (congrArg ket (funext fun i ↦ ?_))
    fin_cases i <;> simp [Function.update, h0, h1, ha0]

/-- Action of `selectQGate a` on `ket (fun _ ↦ b)` agrees with `selectQCircuit`. -/
theorem selectQCircuit_eval_ket (a : Fin 2 → Bool) (b : Bool) :
    selectQCircuit.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
      (selectQGate a).1 (fun _ ↦ false) (fun _ ↦ b) •
        ket (Fin.append a (fun _ : Fin 1 ↦ false)) +
      (selectQGate a).1 (fun _ ↦ true) (fun _ ↦ b) •
        ket (Fin.append a (fun _ : Fin 1 ↦ true)) := by
  rw [eval_selectQ_ket]
  have hmat : ∀ y : Bool, (selectQGate a).1 (fun _ ↦ y) (fun _ ↦ b) =
      if y = !b then
        (if a 0 ^^ a 1 then (-1 : ℂ) else 1) *
          (if a 0 then 1 else if b then -Complex.I else Complex.I)
      else 0 := by
    intro y
    change (((if a 0 ^^ a 1 then (-1 : ℂ) else 1) •
      (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) *
      (if a 0 then Gate.not else pauliY).1) (fun _ ↦ y) (fun _ ↦ b) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases y <;> cases b <;>
      simp [Gate.not_apply, pauliY_apply, funext_iff]
  rw [hmat false, hmat true]
  cases b <;> simp

/-- Action of `selectQ1Gate (a 0)` agrees with `selectQ1Circuit`. -/
theorem selectQ1Circuit_eval_ket (a : Fin 1 → Bool) (b : Bool) :
    selectQ1Circuit.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
      (selectQ1Gate (a 0)).1 (fun _ ↦ false) (fun _ ↦ b) •
        ket (Fin.append a (fun _ : Fin 1 ↦ false)) +
      (selectQ1Gate (a 0)).1 (fun _ ↦ true) (fun _ ↦ b) •
        ket (Fin.append a (fun _ : Fin 1 ↦ true)) := by
  rw [eval_selectQ1_ket]
  have hmat : ∀ y : Bool, (selectQ1Gate (a 0)).1 (fun _ ↦ y) (fun _ ↦ b) =
      if y = !b then (if a 0 then (-1 : ℂ) else if b then -Complex.I else Complex.I) else 0 := by
    intro y
    cases ha0 : a 0 <;> cases y <;> cases b <;>
      simp [selectQ1Gate, Gate.not_apply, pauliY_apply, funext_iff]
  rw [hmat false, hmat true]
  cases b <;> simp

/-- Action of `selectPGate (a 0)` agrees with `selectPCircuit`. -/
theorem selectPCircuit_eval_ket (a : Fin 1 → Bool) (b : Bool) :
    selectPCircuit.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
      (selectPGate (a 0)).1 (fun _ ↦ false) (fun _ ↦ b) •
        ket (Fin.append a (fun _ : Fin 1 ↦ false)) +
      (selectPGate (a 0)).1 (fun _ ↦ true) (fun _ ↦ b) •
        ket (Fin.append a (fun _ : Fin 1 ↦ true)) := by
  rw [eval_selectP_ket]
  have hmat : ∀ y : Bool, (selectPGate (a 0)).1 (fun _ ↦ y) (fun _ ↦ b) =
      if y = !b then (if a 0 then (if b then -Complex.I else Complex.I) else 1) else 0 := by
    intro y
    cases ha0 : a 0 <;> cases y <;> cases b <;>
      simp [selectPGate, Gate.not_apply, pauliY_apply, funext_iff]
  rw [hmat false, hmat true]
  cases b <;> simp

/-! ### Unified `SwapUp`-conjugated injection framework (Eqs. (9)–(10) & §2.2) -/

/-- Embedding of `SwapUp` wires `(d + n)` into `(k_aux + d + n)` after `k_aux` auxiliary wires. -/
def injectSwapEmb (k_aux n : ℕ) :
    Fin (Nat.clog 2 n + n) ↪ Fin (k_aux + Nat.clog 2 n + n) :=
  ⟨fun i ↦ ⟨k_aux + i.val, by omega⟩, fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)⟩

/-- Embedding of `k_aux` auxiliary wires plus target qubit `0` into `(k_aux + d + n)`. -/
def injectMidEmb (k_aux n : ℕ) (hn : 0 < n) :
    Fin (k_aux + 1) ↪ Fin (k_aux + Nat.clog 2 n + n) :=
  ⟨fun i ↦ if h : i.val < k_aux then ⟨i.val, by omega⟩ else ⟨k_aux + Nat.clog 2 n, by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv
    by_cases hi : i.val < k_aux <;> by_cases hj : j.val < k_aux
    · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · simp only [hi, hj, ↓reduceDIte] at hv; omega
    · exact Fin.ext (by omega)⟩

/-- Embedding of the `n`-qubit system block into `(k_aux + d + n)`. -/
def injectSysEmb (k_aux n : ℕ) : Fin n ↪ Fin (k_aux + Nat.clog 2 n + n) :=
  ⟨fun j ↦ ⟨k_aux + Nat.clog 2 n + j.val, by omega⟩, fun i j hij ↦ by
    have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)⟩

private lemma injectSwapEmb_val (k_aux n : ℕ) (i : Fin (Nat.clog 2 n + n)) :
    (injectSwapEmb k_aux n i).val = k_aux + i.val := rfl

/-- Value of `injectSysEmb k_aux n j`. -/
theorem injectSysEmb_val (k_aux n : ℕ) (j : Fin n) :
    (injectSysEmb k_aux n j).val = k_aux + Nat.clog 2 n + j.val := by rfl

private lemma injectMidEmb_lt {k_aux n : ℕ} (hn : 0 < n) (i : Fin (k_aux + 1))
    (hi : i.val < k_aux) : (injectMidEmb k_aux n hn i).val = i.val := by
  change (if h : i.val < k_aux then (⟨i.val, _⟩ : Fin _) else ⟨k_aux + Nat.clog 2 n, _⟩).val = _
  rw [dite_eq_left hi]

private lemma injectMidEmb_last {k_aux n : ℕ} (hn : 0 < n) :
    injectMidEmb k_aux n hn (Fin.last k_aux) = injectSysEmb k_aux n ⟨0, hn⟩ := by
  apply Fin.ext
  change (if h : k_aux < k_aux then (⟨k_aux, _⟩ : Fin _) else ⟨k_aux + Nat.clog 2 n, _⟩).val =
    k_aux + Nat.clog 2 n + 0
  rw [dite_eq_right (lt_irrefl k_aux)]; dsimp only; omega

/-- General `SwapUp`-conjugated circuit `SwapUp ++ Mid(aux, target 0) ++ SwapUp†` on
`k_aux + ⌈log₂ n⌉ + n` wires. -/
def injectMidCircuit (k_aux n : ℕ) (Mid : LayeredCircuit (k_aux + 1)) :
    LayeredCircuit (k_aux + Nat.clog 2 n + n) :=
  if hn : 0 < n then
    (swapUpCircuit n).mapWires (injectSwapEmb k_aux n) ++
      Mid.mapWires (injectMidEmb k_aux n hn) ++
      ((swapUpCircuit n).dagger).mapWires (injectSwapEmb k_aux n)
  else LayeredCircuit.empty

/-- General `SwapUp*`-conjugated circuit `SwapUp* ++ Mid(aux, target 0) ++ SwapUp*†` on
`k_aux + ⌈log₂ n⌉ + n` wires (§2.2). -/
def injectMidStarCircuit (k_aux n : ℕ) (Mid : LayeredCircuit (k_aux + 1)) :
    LayeredCircuit (k_aux + Nat.clog 2 n + n) :=
  if hn : 0 < n then
    (swapUpStarCircuit n).mapWires (injectSwapEmb k_aux n) ++
      Mid.mapWires (injectMidEmb k_aux n hn) ++
      ((swapUpStarCircuit n).dagger).mapWires (injectSwapEmb k_aux n)
  else LayeredCircuit.empty

private lemma comp_injectSwapEmb {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (ψ : Fin n → Bool) :
    Fin.append (Fin.append a ctrl) ψ ∘ injectSwapEmb k_aux n = Fin.append ctrl ψ := by
  funext i
  rw [Function.comp_apply]
  by_cases hi : i.val < Nat.clog 2 n
  · rw [finAppend_of_lt _ _ _ (by rw [injectSwapEmb_val]; omega),
      finAppend_of_ge _ _ _ (by dsimp only; rw [injectSwapEmb_val]; omega),
      finAppend_of_lt _ _ _ hi]
    congr 1; exact Fin.ext (by dsimp only; rw [injectSwapEmb_val]; omega)
  · rw [finAppend_of_ge _ _ _ (by rw [injectSwapEmb_val]; omega),
      finAppend_of_ge _ _ _ (by omega)]
    congr 1; exact Fin.ext (by dsimp only; rw [injectSwapEmb_val]; omega)

private lemma eval_swapUp_in_inject {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) :
    ((swapUpCircuit n).mapWires (injectSwapEmb k_aux n)).eval
      (ket (Fin.append (Fin.append a ctrl) φ)) =
      ket (Fin.append (Fin.append a ctrl) (φ ∘ swapUpPerm n ctrl)) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, comp_injectSwapEmb, ket_apply]
  have hmat := congrArg (fun ψ : Qubits (Nat.clog 2 n + n) ↦ ψ.ofLp (y ∘ injectSwapEmb k_aux n))
    (swapUpCircuit_eval_ket n ctrl φ)
  rw [LayeredCircuit.eval_ket_apply, ket_apply] at hmat
  rw [hmat]
  have hiff : (AgreeOff (injectSwapEmb k_aux n) y (Fin.append (Fin.append a ctrl) φ) ∧
      y ∘ injectSwapEmb k_aux n = Fin.append ctrl (φ ∘ swapUpPerm n ctrl)) ↔
      y = Fin.append (Fin.append a ctrl) (φ ∘ swapUpPerm n ctrl) := by
    constructor
    · intro ⟨hA, hB⟩; funext w
      by_cases hw : w.val < k_aux
      · have hnot : ∀ i, injectSwapEmb k_aux n i ≠ w := fun i hi ↦ by
          have hv := congrArg Fin.val hi; rw [injectSwapEmb_val] at hv; omega
        rw [hA w hnot, finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ _ hw,
          finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ _ hw]
      · have hi := congrFun hB ⟨w.val - k_aux, by omega⟩
        have hweq : injectSwapEmb k_aux n ⟨w.val - k_aux, by omega⟩ = w :=
          Fin.ext (by rw [injectSwapEmb_val]; dsimp only; omega)
        rw [Function.comp_apply, hweq] at hi
        rw [hi]
        by_cases hwd : w.val < k_aux + Nat.clog 2 n
        · rw [finAppend_of_lt _ _ _ (by dsimp only; omega),
            finAppend_of_lt _ _ w hwd, finAppend_of_ge _ _ _ (by dsimp only; omega)]
        · rw [finAppend_of_ge _ _ _ (by dsimp only; omega),
            finAppend_of_ge _ _ w (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
    · intro h; subst h
      refine ⟨fun w hw ↦ ?_, comp_injectSwapEmb a ctrl (φ ∘ swapUpPerm n ctrl)⟩
      have hlt : w.val < k_aux := by
        by_contra hge
        apply hw ⟨w.val - k_aux, by omega⟩
        exact Fin.ext (by rw [injectSwapEmb_val]; dsimp only; omega)
      rw [finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ _ hlt,
        finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ _ hlt]
  rw [← ite_and, if_congr hiff rfl rfl]

private lemma eval_swapUp_dagger_in_inject {k_aux n : ℕ} (a : Fin k_aux → Bool)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) :
    (((swapUpCircuit n).dagger).mapWires (injectSwapEmb k_aux n)).eval
      (ket (Fin.append (Fin.append a ctrl) (φ ∘ swapUpPerm n ctrl))) =
      ket (Fin.append (Fin.append a ctrl) φ) := by
  rw [LayeredCircuit.mapWires_dagger, ← eval_swapUp_in_inject a ctrl φ,
    ← LayeredCircuit.eval_append, LayeredCircuit.eval_eq_unitaryEquiv,
    LayeredCircuit.matrix_append, LayeredCircuit.matrix_dagger, inv_mul_cancel]
  ext y; simp

/-- General evaluation theorem for `injectMidCircuit`: whenever `Mid` preserves the `k_aux`
auxiliary bits and applies a 1-qubit gate `U a` to its last wire, `injectMidCircuit k_aux n Mid`
applies `U a` directly to system qubit `x : Fin n` conditioned on `|a⟩ ⊗ |natToBits ⌈log₂ n⌉ x⟩`.
-/
theorem injectMidCircuit_eval_ket {k_aux n : ℕ} (Mid : LayeredCircuit (k_aux + 1))
    (U : (Fin k_aux → Bool) → Gate 1)
    (hMid : ∀ (a : Fin k_aux → Bool) (b : Bool),
      Mid.eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
        (U a).1 (fun _ ↦ false) (fun _ ↦ b) • ket (Fin.append a (fun _ : Fin 1 ↦ false)) +
        (U a).1 (fun _ ↦ true) (fun _ ↦ b) • ket (Fin.append a (fun _ : Fin 1 ↦ true)))
    (a : Fin k_aux → Bool) (x : Fin n) (φ : Fin n → Bool) :
    (injectMidCircuit k_aux n Mid).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val)) φ)) =
      (U a).1 (fun _ ↦ false) (fun _ ↦ φ x) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val))
          (Function.update φ x false)) +
      (U a).1 (fun _ ↦ true) (fun _ ↦ φ x) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val))
          (Function.update φ x true)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact x.elim0)
  rw [injectMidCircuit, dite_eq_left hn, LayeredCircuit.eval_append, LayeredCircuit.eval_append,
    eval_swapUp_in_inject]
  let ctrl := natToBits (Nat.clog 2 n) x.val
  let σ := swapUpPerm n ctrl
  have hσ0 : σ ⟨0, hn⟩ = x := swapUpPerm_zero x.isLt
  have hupd_comp : ∀ b : Bool,
      Function.update (φ ∘ σ) ⟨0, hn⟩ b = (Function.update φ x b) ∘ σ := by
    intro b; funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [hσ0]
    · have hne : σ i ≠ x := fun h ↦ hi (σ.injective (h.trans hσ0.symm))
      simp [hi, hne]
  have hmid_step : (Mid.mapWires (injectMidEmb k_aux n hn)).eval
      (ket (Fin.append (Fin.append a ctrl) (φ ∘ σ))) =
      (U a).1 (fun _ ↦ false) (fun _ ↦ φ x) •
        ket (Fin.append (Fin.append a ctrl) (Function.update (φ ∘ σ) ⟨0, hn⟩ false)) +
      (U a).1 (fun _ ↦ true) (fun _ ↦ φ x) •
        ket (Fin.append (Fin.append a ctrl) (Function.update (φ ∘ σ) ⟨0, hn⟩ true)) := by
    have hcomp_in : Fin.append (Fin.append a ctrl) (φ ∘ σ) ∘ injectMidEmb k_aux n hn =
        Fin.append a (fun _ : Fin 1 ↦ φ x) := by
      funext i
      rw [Function.comp_apply]
      by_cases hi : i.val < k_aux
      · rw [finAppend_of_lt _ _ _ (by rw [injectMidEmb_lt hn i hi]; omega),
          finAppend_of_lt _ _ _ (by dsimp only; rw [injectMidEmb_lt hn i hi]; exact hi),
          finAppend_of_lt _ _ i hi]
        congr 1; exact Fin.ext (by dsimp only; exact injectMidEmb_lt hn i hi)
      · have hi_last : i = Fin.last k_aux := Fin.ext (by dsimp only [Fin.val_last]; omega)
        subst hi_last
        rw [injectMidEmb_last hn, finAppend_of_ge _ _ _ (by rw [injectSysEmb_val]; omega),
          finAppend_of_ge _ _ _ (by dsimp only [Fin.val_last]; omega), Function.comp_apply]
        have h0 : (⟨(injectSysEmb k_aux n ⟨0, hn⟩).val - (k_aux + Nat.clog 2 n), by omega⟩ :
            Fin n) = ⟨0, hn⟩ :=
          Fin.ext (by dsimp only; rw [injectSysEmb_val]; dsimp only; omega)
        rw [h0, hσ0]
    ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, hcomp_in]
    have hm := congrArg (fun ψ : Qubits (k_aux + 1) ↦ ψ.ofLp (y ∘ injectMidEmb k_aux n hn))
      (hMid a (φ x))
    rw [LayeredCircuit.eval_ket_apply] at hm
    rw [hm]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    have hiff_b : ∀ b : Bool,
        (AgreeOff (injectMidEmb k_aux n hn) y (Fin.append (Fin.append a ctrl) (φ ∘ σ)) ∧
          y ∘ injectMidEmb k_aux n hn = Fin.append a (fun _ : Fin 1 ↦ b)) ↔
        y = Fin.append (Fin.append a ctrl) (Function.update (φ ∘ σ) ⟨0, hn⟩ b) := by
      intro b; constructor
      · intro ⟨hA, hB⟩; funext w
        by_cases hw : w.val < k_aux
        · have h1 := congrFun hB ⟨w.val, by omega⟩
          have he : injectMidEmb k_aux n hn ⟨w.val, by omega⟩ = w :=
            Fin.ext (injectMidEmb_lt hn ⟨w.val, by omega⟩ hw)
          rw [Function.comp_apply, he, finAppend_of_lt _ _ _ (by dsimp only; exact hw)] at h1
          rw [h1, finAppend_of_lt _ _ w (by omega), finAppend_of_lt _ _ _ hw]
        · by_cases hw0 : w.val = k_aux + Nat.clog 2 n
          · have h1 := congrFun hB (Fin.last k_aux)
            have he : injectMidEmb k_aux n hn (Fin.last k_aux) = w := by
              rw [injectMidEmb_last hn]
              exact Fin.ext (by rw [injectSysEmb_val]; dsimp only; omega)
            rw [Function.comp_apply, he,
              finAppend_of_ge _ _ _ (by dsimp only [Fin.val_last]; omega)] at h1
            rw [h1, finAppend_of_ge _ _ w (by omega)]
            have hz : (⟨w.val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) = ⟨0, hn⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hz, Function.update_self]
          · have hnot : ∀ i, injectMidEmb k_aux n hn i ≠ w := fun i hi ↦ by
              have hv := congrArg Fin.val hi
              by_cases hlt : i.val < k_aux
              · rw [injectMidEmb_lt hn i hlt] at hv; omega
              · have : i = Fin.last k_aux := Fin.ext (by dsimp only [Fin.val_last]; omega)
                subst this; rw [injectMidEmb_last hn] at hi
                have hv' := congrArg Fin.val hi
                rw [injectSysEmb_val] at hv'; dsimp only at hv'; omega
            rw [hA w hnot]
            by_cases hwd : w.val < k_aux + Nat.clog 2 n
            · rw [finAppend_of_lt _ _ w hwd, finAppend_of_lt _ _ w hwd]
            · rw [finAppend_of_ge _ _ w (by omega), finAppend_of_ge _ _ w (by omega)]
              have hy0 : (⟨w.val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) ≠ ⟨0, hn⟩ :=
                fun h ↦ hw0 (by have := congrArg Fin.val h; dsimp only at this; omega)
              rw [Function.update_of_ne hy0]
      · intro h; subst h
        refine ⟨fun w hw ↦ ?_, funext fun i ↦ ?_⟩
        · by_cases hwd : w.val < k_aux + Nat.clog 2 n
          · rw [finAppend_of_lt _ _ w hwd, finAppend_of_lt _ _ w hwd]
          · rw [finAppend_of_ge _ _ w (by omega), finAppend_of_ge _ _ w (by omega)]
            have hy0 : (⟨w.val - (k_aux + Nat.clog 2 n), by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := by
              intro heq; apply hw (Fin.last k_aux)
              rw [injectMidEmb_last hn]
              have hv := congrArg Fin.val heq; dsimp only at hv
              exact Fin.ext (by rw [injectSysEmb_val]; dsimp only; omega)
            rw [Function.update_of_ne hy0]
        · rw [Function.comp_apply]
          by_cases hi : i.val < k_aux
          · rw [finAppend_of_lt _ _ _ (by rw [injectMidEmb_lt hn i hi]; omega),
              finAppend_of_lt _ _ _ (by dsimp only; rw [injectMidEmb_lt hn i hi]; exact hi),
              finAppend_of_lt _ _ i hi]
            congr 1; exact Fin.ext (by dsimp only; exact injectMidEmb_lt hn i hi)
          · have hi_last : i = Fin.last k_aux := Fin.ext (by dsimp only [Fin.val_last]; omega)
            subst hi_last
            rw [injectMidEmb_last hn, finAppend_of_ge _ _ _ (by rw [injectSysEmb_val]; omega),
              finAppend_of_ge _ _ _ (by dsimp only [Fin.val_last]; omega)]
            have hz : (⟨(injectSysEmb k_aux n ⟨0, hn⟩).val - (k_aux + Nat.clog 2 n), by omega⟩ :
                Fin n) = ⟨0, hn⟩ :=
              Fin.ext (by dsimp only; rw [injectSysEmb_val]; dsimp only; omega)
            rw [hz, Function.update_self]
    by_cases hA : AgreeOff (injectMidEmb k_aux n hn) y (Fin.append (Fin.append a ctrl) (φ ∘ σ))
    · rw [ite_eq_left hA]
      congr 1
      · by_cases hb : y ∘ injectMidEmb k_aux n hn = Fin.append a (fun _ : Fin 1 ↦ false)
        · rw [ite_eq_left hb, ite_eq_left ((hiff_b false).mp ⟨hA, hb⟩)]
        · rw [ite_eq_right hb, ite_eq_right (fun hy ↦ hb ((hiff_b false).mpr hy).2)]
      · by_cases hb : y ∘ injectMidEmb k_aux n hn = Fin.append a (fun _ : Fin 1 ↦ true)
        · rw [ite_eq_left hb, ite_eq_left ((hiff_b true).mp ⟨hA, hb⟩)]
        · rw [ite_eq_right hb, ite_eq_right (fun hy ↦ hb ((hiff_b true).mpr hy).2)]
    · rw [ite_eq_right hA,
        ite_eq_right (fun hy ↦ hA ((hiff_b false).mpr hy).1),
        ite_eq_right (fun hy ↦ hA ((hiff_b true).mpr hy).1)]
      simp
  rw [hmid_step, map_add, map_smul, map_smul, hupd_comp false, hupd_comp true,
    eval_swapUp_dagger_in_inject, eval_swapUp_dagger_in_inject]

/-- Section 2.2 phase-cancellation theorem: whenever `Mid` is diagonal in the computational basis,
`injectMidStarCircuit k_aux n Mid` implements the EXACT same unitary matrix as
`injectMidCircuit k_aux n Mid` (because `SwapUp* = D · SwapUp` with diagonal `D` commuting with
`Mid`). -/
theorem injectMidStarCircuit_matrix_eq {k_aux n : ℕ} (Mid : LayeredCircuit (k_aux + 1))
    (hdiag : ∀ y x : Fin (k_aux + 1) → Bool, y ≠ x → Mid.matrix.1 y x = 0) :
    (injectMidStarCircuit k_aux n Mid).matrix = (injectMidCircuit k_aux n Mid).matrix := by
  by_cases hn : 0 < n
  · rw [injectMidStarCircuit, injectMidCircuit, dite_eq_left hn, dite_eq_left hn]
    simp only [LayeredCircuit.matrix_append, LayeredCircuit.mapWires_dagger,
      LayeredCircuit.matrix_dagger]
    obtain ⟨d, D, _, hD_diag, hstar⟩ := swapUpStarCircuit_eq_diag_mul_swapUp n
    have hplace_star : ((swapUpStarCircuit n).mapWires (injectSwapEmb k_aux n)).matrix =
        place (injectSwapEmb k_aux n) D *
          ((swapUpCircuit n).mapWires (injectSwapEmb k_aux n)).matrix := by
      rw [LayeredCircuit.matrix_mapWires_eq_place, LayeredCircuit.matrix_mapWires_eq_place,
        hstar, map_mul]
    rw [hplace_star, _root_.mul_inv_rev]
    have hcomm : place (injectSwapEmb k_aux n) D * (Mid.mapWires (injectMidEmb k_aux n hn)).matrix =
        (Mid.mapWires (injectMidEmb k_aux n hn)).matrix * place (injectSwapEmb k_aux n) D := by
      apply Subtype.ext; ext y x
      change ((place (injectSwapEmb k_aux n) D).1 *
          (Mid.mapWires (injectMidEmb k_aux n hn)).matrix.1) y x =
        ((Mid.mapWires (injectMidEmb k_aux n hn)).matrix.1 *
          (place (injectSwapEmb k_aux n) D).1) y x
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hD_mat : ∀ a b, (place (injectSwapEmb k_aux n) D).1 a b =
          if a = b then d (b ∘ injectSwapEmb k_aux n) else 0 := by
        intro a b
        rw [place_apply, hD_diag]
        have hiff : ((∀ j, (¬∃ i, injectSwapEmb k_aux n i = j) → a j = b j) ∧
            a ∘ injectSwapEmb k_aux n = b ∘ injectSwapEmb k_aux n) ↔ a = b := by
          constructor
          · intro ⟨h1, h2⟩; funext j
            by_cases hj : ∃ i, injectSwapEmb k_aux n i = j
            · rcases hj with ⟨i, rfl⟩; exact congrFun h2 i
            · exact h1 j hj
          · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
        rw [← ite_and, if_congr hiff rfl rfl]
      have hM_mat : ∀ a b, a ≠ b →
          (Mid.mapWires (injectMidEmb k_aux n hn)).matrix.1 a b = 0 := by
        intro a b hab
        rw [LayeredCircuit.matrix_mapWires]
        by_cases hA : AgreeOff (injectMidEmb k_aux n hn) a b
        · rw [ite_eq_left hA]
          apply hdiag
          intro heq; apply hab; funext j
          by_cases hj : ∃ i, injectMidEmb k_aux n hn i = j
          · rcases hj with ⟨i, rfl⟩; exact congrFun heq i
          · exact hA j (fun i hi ↦ hj ⟨i, hi⟩)
        · rw [ite_eq_right hA]
      simp_rw [hD_mat]
      rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        by_cases hyx : y = x
        · subst hyx; ring
        · rw [hM_mat y x hyx, mul_zero, zero_mul]
      · intro z _ hzx; rw [ite_eq_right hzx, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hzy; rw [ite_eq_right hzy.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ y) h
    let S := ((swapUpCircuit n).mapWires (injectSwapEmb k_aux n)).matrix
    let P := place (injectSwapEmb k_aux n) D
    let M := (Mid.mapWires (injectMidEmb k_aux n hn)).matrix
    change S⁻¹ * P⁻¹ * (M * (P * S)) = S⁻¹ * (M * S)
    calc
      S⁻¹ * P⁻¹ * (M * (P * S))
        = S⁻¹ * (P⁻¹ * (M * P)) * S := by group
      _ = S⁻¹ * (P⁻¹ * (P * M)) * S := by rw [← hcomm]
      _ = S⁻¹ * (M * S) := by group
  · rw [injectMidStarCircuit, injectMidCircuit, dite_eq_right hn, dite_eq_right hn]

/-! ### Resource bounds for `injectMidCircuit` and `injectMidStarCircuit` -/

/-- `T`-count bound for `injectMidCircuit`. -/
theorem injectMidCircuit_tCount_le {k_aux n : ℕ} (Mid : LayeredCircuit (k_aux + 1)) :
    (injectMidCircuit k_aux n Mid).tCount ≤ 28 * (n - 1) + Mid.tCount := by
  rw [injectMidCircuit]; split_ifs
  · simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      LayeredCircuit.tCount_dagger]
    have h := swapUpCircuit_tCount_le n; omega
  · simp

/-- `T`-depth bound for `injectMidCircuit`. -/
theorem injectMidCircuit_tDepth_le {k_aux n : ℕ} (Mid : LayeredCircuit (k_aux + 1)) :
    (injectMidCircuit k_aux n Mid).tDepth ≤ 32 * Nat.clog 2 n + Mid.tDepth := by
  rw [injectMidCircuit]; split_ifs
  · simp only [LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_mapWires,
      LayeredCircuit.tDepth_dagger]
    have h := swapUpCircuit_tDepth_le n; omega
  · simp

/-- Exact `T`-count for `injectMidStarCircuit` (`n ≥ 1`). -/
theorem injectMidStarCircuit_tCount {k_aux n : ℕ} (Mid : LayeredCircuit (k_aux + 1))
    (hn : 0 < n) :
    (injectMidStarCircuit k_aux n Mid).tCount = 8 * (n - 1) + Mid.tCount := by
  rw [injectMidStarCircuit, dite_eq_left hn]
  simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
    LayeredCircuit.tCount_dagger, swapUpStarCircuit_tCount]
  omega

/-- Exact `T`-depth for `injectMidStarCircuit` (`n ≥ 1`). -/
theorem injectMidStarCircuit_tDepth {k_aux n : ℕ} (Mid : LayeredCircuit (k_aux + 1))
    (hn : 0 < n) :
    (injectMidStarCircuit k_aux n Mid).tDepth = 8 * Nat.clog 2 n + Mid.tDepth := by
  rw [injectMidStarCircuit, dite_eq_left hn]
  simp only [LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_mapWires,
    LayeredCircuit.tDepth_dagger, swapUpStarCircuit_tDepth]
  omega

/-- Clifford-count bound for `injectMidStarCircuit`. -/
theorem injectMidStarCircuit_cliffordCount_le {k_aux n : ℕ}
    (Mid : LayeredCircuit (k_aux + 1)) :
    (injectMidStarCircuit k_aux n Mid).cliffordCount ≤ 44 * (n - 1) + Mid.cliffordCount := by
  rw [injectMidStarCircuit]; split_ifs
  · simp only [LayeredCircuit.cliffordCount_append, LayeredCircuit.cliffordCount_mapWires,
      LayeredCircuit.cliffordCount_dagger]
    have h := swapUpStarCircuit_cliffordCount_le n; omega
  · simp

/-- Clifford-depth bound for `injectMidStarCircuit`. -/
theorem injectMidStarCircuit_cliffordDepth_le {k_aux n : ℕ}
    (Mid : LayeredCircuit (k_aux + 1)) :
    (injectMidStarCircuit k_aux n Mid).cliffordDepth ≤
      (42 + 4 * Nat.clog 2 n) * Nat.clog 2 n + Mid.cliffordDepth := by
  rw [injectMidStarCircuit]; split_ifs
  · simp only [LayeredCircuit.cliffordDepth_append, LayeredCircuit.cliffordDepth_mapWires,
      LayeredCircuit.cliffordDepth_dagger]
    have h := swapUpStarCircuit_cliffordDepth_le n; nlinarith
  · simp

/-- Clifford-count bound for `injectMidCircuit`. -/
theorem injectMidCircuit_cliffordCount_le {k_aux n : ℕ}
    (Mid : LayeredCircuit (k_aux + 1)) :
    (injectMidCircuit k_aux n Mid).cliffordCount ≤ 48 * (n - 1) + Mid.cliffordCount := by
  rw [injectMidCircuit]; split_ifs
  · simp only [LayeredCircuit.cliffordCount_append, LayeredCircuit.cliffordCount_mapWires,
      LayeredCircuit.cliffordCount_dagger]
    have h := swapUpCircuit_cliffordCount_le n; omega
  · simp

/-- Clifford-depth bound for `injectMidCircuit`. -/
theorem injectMidCircuit_cliffordDepth_le {k_aux n : ℕ}
    (Mid : LayeredCircuit (k_aux + 1)) :
    (injectMidCircuit k_aux n Mid).cliffordDepth ≤
      (88 + 16 * Nat.clog 2 n) * Nat.clog 2 n + Mid.cliffordDepth := by
  rw [injectMidCircuit]; split_ifs
  · simp only [LayeredCircuit.cliffordDepth_append, LayeredCircuit.cliffordDepth_mapWires,
      LayeredCircuit.cliffordDepth_dagger]
    have h := swapUpCircuit_cliffordDepth_le n; nlinarith
  · simp

/-! ### `Inject(U)`, `Inject(Z)`, `Inject*(Z)`, and controlled `Inject*(Z)` circuits -/

private def zeroAuxEmb (n : ℕ) : Fin (0 + Nat.clog 2 n + n) ↪ Fin (Nat.clog 2 n + n) :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma zeroAuxEmb_val (n : ℕ) (i : Fin (0 + Nat.clog 2 n + n)) :
    (zeroAuxEmb n i).val = i.val := rfl

/-- General `Inject(U)` circuit of Eq. (9) on `⌈log₂ n⌉ + n` qubits. -/
def injectCircuit (n : ℕ) (U : LayeredCircuit 1) : LayeredCircuit (Nat.clog 2 n + n) :=
  (injectMidCircuit 0 n U).mapWires (zeroAuxEmb n)

/-- `Inject(Z)` circuit of Section 2.1 / Table 1 on `⌈log₂ n⌉ + n` qubits. -/
def injectZCircuit (n : ℕ) : LayeredCircuit (Nat.clog 2 n + n) :=
  injectCircuit n (LayeredCircuit.single1 .gZ rfl 0)

/-- `Inject*(Z)` circuit of Section 2.2 / Table 1 on `⌈log₂ n⌉ + n` qubits. -/
def injectZStarCircuit (n : ℕ) : LayeredCircuit (Nat.clog 2 n + n) :=
  (injectMidStarCircuit 0 n (LayeredCircuit.single1 .gZ rfl 0)).mapWires (zeroAuxEmb n)

/-- Section 2.2 exact equivalence: `injectZStarCircuit n` and `injectZCircuit n` implement the
exact same unitary matrix on all `2^{⌈log₂ n⌉ + n}` computational basis states. -/
theorem injectZStarCircuit_matrix_eq (n : ℕ) :
    (injectZStarCircuit n).matrix = (injectZCircuit n).matrix := by
  rw [injectZStarCircuit, injectZCircuit, injectCircuit,
    LayeredCircuit.matrix_mapWires_eq_place, LayeredCircuit.matrix_mapWires_eq_place]
  congr 1
  refine injectMidStarCircuit_matrix_eq (LayeredCircuit.single1 .gZ rfl 0) fun y x hyx ↦ ?_
  rw [matrix_single1 .gZ rfl 0, ElemGate.toGate_gZ, Gate.pauliZ_apply]
  have hne : y 0 ≠ x 0 := fun h ↦ hyx (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
  simp [hne]

/-- Exact Eq. (9) evaluation of `injectZCircuit n`: applies `Z_x` conditioned on `|x⟩`. -/
theorem injectZCircuit_eval_ket {n : ℕ} (x : Fin n) (φ : Fin n → Bool) :
    (injectZCircuit n).eval (ket (Fin.append (natToBits (Nat.clog 2 n) x.val) φ)) =
      (if φ x then (-1 : ℂ) else 1) • ket (Fin.append (natToBits (Nat.clog 2 n) x.val) φ) := by
  have hmid : ∀ (a : Fin 0 → Bool) (b : Bool),
      (LayeredCircuit.single1 .gZ rfl 0).eval (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
        Gate.pauliZ.1 (fun _ ↦ false) (fun _ ↦ b) • ket (Fin.append a (fun _ : Fin 1 ↦ false)) +
        Gate.pauliZ.1 (fun _ ↦ true) (fun _ ↦ b) • ket (Fin.append a (fun _ : Fin 1 ↦ true)) := by
    intro a b
    rw [eval_single1_pauliZ]
    have h0 : Fin.append a (fun _ : Fin 1 ↦ b) 0 = b := rfl
    rw [h0]
    cases b <;> simp [Gate.pauliZ_apply]
  have h1 := injectMidCircuit_eval_ket (LayeredCircuit.single1 .gZ rfl 0) (fun _ ↦ Gate.pauliZ)
    hmid Fin.elim0 x φ
  have hcomp : ∀ (ψ : Fin n → Bool),
      Fin.append (natToBits (Nat.clog 2 n) x.val) ψ ∘ zeroAuxEmb n =
        Fin.append (Fin.append Fin.elim0 (natToBits (Nat.clog 2 n) x.val)) ψ := by
    intro ψ; funext i
    rw [Function.comp_apply]
    by_cases hi : i.val < Nat.clog 2 n
    · rw [finAppend_of_lt _ _ _ (by rw [zeroAuxEmb_val]; exact hi),
        finAppend_of_lt _ _ i (by omega),
        finAppend_of_ge _ _ _ (by dsimp only; omega)]
      rfl
    · rw [finAppend_of_ge _ _ _ (by rw [zeroAuxEmb_val]; omega),
        finAppend_of_ge _ _ i (by omega)]
      congr 1; exact Fin.ext (by dsimp only; rw [zeroAuxEmb_val]; omega)
  ext y
  rw [injectZCircuit, injectCircuit, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires,
    hcomp]
  have h1' := congrArg (fun ψ : Qubits (0 + Nat.clog 2 n + n) ↦ ψ.ofLp (y ∘ zeroAuxEmb n)) h1
  rw [LayeredCircuit.eval_ket_apply] at h1'
  rw [h1']
  have hA : AgreeOff (zeroAuxEmb n) y (Fin.append (natToBits (Nat.clog 2 n) x.val) φ) := by
    intro j hj
    exact absurd (Fin.ext rfl : zeroAuxEmb n ⟨j.val, by omega⟩ = j) (hj ⟨j.val, by omega⟩)
  rw [ite_eq_left hA]
  have heq_iff : ∀ ψ : Fin n → Bool,
      y ∘ zeroAuxEmb n = Fin.append (Fin.append Fin.elim0 (natToBits (Nat.clog 2 n) x.val)) ψ ↔
        y = Fin.append (natToBits (Nat.clog 2 n) x.val) ψ := by
    intro ψ; constructor
    · intro h; funext j
      have hj := congrFun h ⟨j.val, by omega⟩
      rw [← hcomp ψ] at hj; exact hj
    · intro h; subst h; exact hcomp ψ
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply, heq_iff]
  cases hφx : φ x
  · have hupd : Function.update φ x false = φ := by rw [← hφx, Function.update_eq_self]
    simp [Gate.pauliZ_apply, hupd]
  · have hupd : Function.update φ x true = φ := by rw [← hφx, Function.update_eq_self]
    simp [Gate.pauliZ_apply, hupd]

/-- Exact §2.2 evaluation of `injectZStarCircuit n`: applies `Z_x` conditioned on `|x⟩`. -/
theorem injectZStarCircuit_eval_ket {n : ℕ} (x : Fin n) (φ : Fin n → Bool) :
    (injectZStarCircuit n).eval (ket (Fin.append (natToBits (Nat.clog 2 n) x.val) φ)) =
      (if φ x then (-1 : ℂ) else 1) • ket (Fin.append (natToBits (Nat.clog 2 n) x.val) φ) := by
  rw [LayeredCircuit.eval_eq_unitaryEquiv, injectZStarCircuit_matrix_eq,
    ← LayeredCircuit.eval_eq_unitaryEquiv]
  exact injectZCircuit_eval_ket x φ

/-- Singly-controlled `Inject*(Z)` on `1 + ⌈log₂ n⌉ + n` qubits (`0 = ctrl`, `1..d = x`,
`d+1..d+n = ψ`): replaces `Z` with `CZ` (`0` extra `T` gates!). -/
def ctrlInjectZStarCircuit (n : ℕ) : LayeredCircuit (1 + Nat.clog 2 n + n) :=
  injectMidStarCircuit 1 n (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide))

/-- Exact evaluation of `ctrlInjectZStarCircuit n`: applies `Z_x` iff `c = true`. -/
theorem ctrlInjectZStarCircuit_eval_ket {n : ℕ} (c : Bool) (x : Fin n) (φ : Fin n → Bool) :
    (ctrlInjectZStarCircuit n).eval
      (ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ c) (natToBits (Nat.clog 2 n) x.val)) φ)) =
      (if c && φ x then (-1 : ℂ) else 1) •
        ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ c) (natToBits (Nat.clog 2 n) x.val)) φ) := by
  rw [LayeredCircuit.eval_eq_unitaryEquiv, ctrlInjectZStarCircuit]
  rw [injectMidStarCircuit_matrix_eq (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide))
    (fun y x' hyx ↦ by
      have h := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp y) (eval_single2_cz (N := 2) 0 1 (by decide) x')
      rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply] at h
      rw [h, ite_eq_right hyx, mul_zero])]
  rw [← LayeredCircuit.eval_eq_unitaryEquiv]
  let U : (Fin 1 → Bool) → Gate 1 := fun a ↦ if a 0 then Gate.pauliZ else 1
  have hMid : ∀ (a : Fin 1 → Bool) (b : Bool),
      (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide)).eval
        (ket (Fin.append a (fun _ : Fin 1 ↦ b))) =
        (U a).1 (fun _ ↦ false) (fun _ ↦ b) • ket (Fin.append a (fun _ : Fin 1 ↦ false)) +
        (U a).1 (fun _ ↦ true) (fun _ ↦ b) • ket (Fin.append a (fun _ : Fin 1 ↦ true)) := by
    intro a b
    rw [eval_single2_cz]
    have h0 : Fin.append a (fun _ : Fin 1 ↦ b) 0 = a 0 := rfl
    have h1 : Fin.append a (fun _ : Fin 1 ↦ b) 1 = b := rfl
    rw [h0, h1]
    cases ha : a 0 <;> cases b <;> simp [U, ha, Gate.pauliZ_apply, funext_iff]
  rw [injectMidCircuit_eval_ket _ U hMid]
  cases c <;> cases hφx : φ x
  · have hupd : Function.update φ x false = φ := by rw [← hφx, Function.update_eq_self]
    simp [U, hupd, funext_iff]
  · have hupd : Function.update φ x true = φ := by rw [← hφx, Function.update_eq_self]
    simp [U, hupd, funext_iff]
  · have hupd : Function.update φ x false = φ := by rw [← hφx, Function.update_eq_self]
    simp [U, hupd, Gate.pauliZ_apply]
  · have hupd : Function.update φ x true = φ := by rw [← hφx, Function.update_eq_self]
    simp [U, hupd, Gate.pauliZ_apply]

/-- Doubly-controlled `Inject*(Z)` on `2 + ⌈log₂ n⌉ + n` qubits (`0, 1 = ctrls`, `2..d+1 = x`,
`d+2..d+n+1 = ψ`): uses `cczCircuit` (`+7` `T`-count, `+4` `T`-depth, `0` ancillae). -/
def ctrl2InjectZStarCircuit (n : ℕ) : LayeredCircuit (2 + Nat.clog 2 n + n) :=
  injectMidStarCircuit 2 n cczCircuit

/-- Exact evaluation of `ctrl2InjectZStarCircuit n`: applies `Z_x` iff `c₀ && c₁`. -/
theorem ctrl2InjectZStarCircuit_eval_ket {n : ℕ} (a : Fin 2 → Bool) (x : Fin n) (φ : Fin n → Bool) :
    (ctrl2InjectZStarCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val)) φ)) =
      (if a 0 && a 1 && φ x then (-1 : ℂ) else 1) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val)) φ) := by
  rw [LayeredCircuit.eval_eq_unitaryEquiv, ctrl2InjectZStarCircuit]
  rw [injectMidStarCircuit_matrix_eq cczCircuit (fun y x' hyx ↦ by
    rw [cczCircuit_matrix, cczGate_apply, ite_eq_right hyx])]
  rw [← LayeredCircuit.eval_eq_unitaryEquiv]
  let U : (Fin 2 → Bool) → Gate 1 := fun c ↦ if c 0 && c 1 then Gate.pauliZ else 1
  have hMid : ∀ (c : Fin 2 → Bool) (b : Bool),
      cczCircuit.eval (ket (Fin.append c (fun _ : Fin 1 ↦ b))) =
        (U c).1 (fun _ ↦ false) (fun _ ↦ b) • ket (Fin.append c (fun _ : Fin 1 ↦ false)) +
        (U c).1 (fun _ ↦ true) (fun _ ↦ b) • ket (Fin.append c (fun _ : Fin 1 ↦ true)) := by
    intro c b
    have hccz : cczCircuit.eval (ket (Fin.append c (fun _ : Fin 1 ↦ b))) =
        (if c 0 && c 1 && b then (-1 : ℂ) else 1) • ket (Fin.append c (fun _ : Fin 1 ↦ b)) := by
      ext y
      rw [LayeredCircuit.eval_ket_apply, cczCircuit_matrix, cczGate_apply]
      have h0 : Fin.append c (fun _ : Fin 1 ↦ b) 0 = c 0 := rfl
      have h1 : Fin.append c (fun _ : Fin 1 ↦ b) 1 = c 1 := rfl
      have h2 : Fin.append c (fun _ : Fin 1 ↦ b) 2 = b := rfl
      rw [h0, h1, h2]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      split_ifs <;> simp
    rw [hccz]
    cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases b <;>
      simp [U, hc0, hc1, Gate.pauliZ_apply, funext_iff]
  rw [injectMidCircuit_eval_ket _ U hMid]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hφx : φ x
  all_goals
    first
    | (have hupd : Function.update φ x false = φ := by rw [← hφx, Function.update_eq_self]
       simp [U, ha0, ha1, hupd, Gate.pauliZ_apply, funext_iff])
    | (have hupd : Function.update φ x true = φ := by rw [← hφx, Function.update_eq_self]
       simp [U, ha0, ha1, hupd, Gate.pauliZ_apply, funext_iff])

private def permC3zMid : Fin 5 ↪ Fin 5 :=
  ⟨fun i ↦ if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 4 else 3,
   fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- Triply-controlled dirty-wire-assisted `Inject*(Z)` on `4 + ⌈log₂ n⌉ + n` qubits
(`0, 1, 2 = ctrls`, `3 = dirty wire` restored unchanged, `4..d+3 = x`, `d+4..d+n+3 = ψ`):
uses `c3zDirtyCircuit` (`+28` `T`-count, `+16` `T`-depth, `0` clean ancillae). -/
def ctrl3DirtyInjectZStarCircuit (n : ℕ) : LayeredCircuit (4 + Nat.clog 2 n + n) :=
  injectMidStarCircuit 4 n (c3zDirtyCircuit.mapWires permC3zMid)

/-- Exact evaluation of `ctrl3DirtyInjectZStarCircuit n`: applies `Z_x` iff `a 0 && a 1 && a 2`,
restoring dirty wire `a 3` strictly unchanged. -/
theorem ctrl3DirtyInjectZStarCircuit_eval_ket {n : ℕ} (a : Fin 4 → Bool) (x : Fin n)
    (φ : Fin n → Bool) :
    (ctrl3DirtyInjectZStarCircuit n).eval
      (ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val)) φ)) =
      (if a 0 && a 1 && a 2 && φ x then (-1 : ℂ) else 1) •
        ket (Fin.append (Fin.append a (natToBits (Nat.clog 2 n) x.val)) φ) := by
  have heval_mid : ∀ z : Fin 5 → Bool,
      (c3zDirtyCircuit.mapWires permC3zMid).eval (ket z) =
        (if z 0 && z 1 && z 2 && z 4 then (-1 : ℂ) else 1) • ket z := by
    intro z; ext y
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
    have hA : AgreeOff permC3zMid y z := by
      intro j hj
      have hbij : ∃ i : Fin 5, permC3zMid i = j := by
        fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨3, rfl⟩
      rcases hbij with ⟨i, hi⟩; exact absurd hi (hj i)
    rw [ite_eq_left hA]
    have hc3 := congrArg (fun ψ : Qubits 5 ↦ ψ.ofLp (y ∘ permC3zMid))
      (c3zDirtyCircuit_eval_ket (z ∘ permC3zMid))
    rw [LayeredCircuit.eval_ket_apply] at hc3
    rw [hc3]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Function.comp_apply]
    have hiff : y ∘ permC3zMid = z ∘ permC3zMid ↔ y = z := by
      constructor
      · intro h; funext j; fin_cases j
        · exact congrFun h 0
        · exact congrFun h 1
        · exact congrFun h 2
        · exact congrFun h 4
        · exact congrFun h 3
      · intro h; subst h; rfl
    rw [if_congr hiff rfl rfl]
    have h0 : permC3zMid 0 = 0 := rfl
    have h1 : permC3zMid 1 = 1 := rfl
    have h2 : permC3zMid 2 = 2 := rfl
    have h3 : permC3zMid 3 = 4 := rfl
    simp only [h0, h1, h2, h3]
  rw [LayeredCircuit.eval_eq_unitaryEquiv, ctrl3DirtyInjectZStarCircuit]
  rw [injectMidStarCircuit_matrix_eq (c3zDirtyCircuit.mapWires permC3zMid) (fun y x' hyx ↦ by
    have h := congrArg (fun ψ : Qubits 5 ↦ ψ.ofLp y) (heval_mid x')
    rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply] at h
    rw [h, ite_eq_right hyx, mul_zero])]
  rw [← LayeredCircuit.eval_eq_unitaryEquiv]
  let U : (Fin 4 → Bool) → Gate 1 := fun c ↦ if c 0 && c 1 && c 2 then Gate.pauliZ else 1
  have hMid : ∀ (c : Fin 4 → Bool) (b : Bool),
      (c3zDirtyCircuit.mapWires permC3zMid).eval (ket (Fin.append c (fun _ : Fin 1 ↦ b))) =
        (U c).1 (fun _ ↦ false) (fun _ ↦ b) • ket (Fin.append c (fun _ : Fin 1 ↦ false)) +
        (U c).1 (fun _ ↦ true) (fun _ ↦ b) • ket (Fin.append c (fun _ : Fin 1 ↦ true)) := by
    intro c b
    rw [heval_mid]
    have h0 : Fin.append c (fun _ : Fin 1 ↦ b) 0 = c 0 := rfl
    have h1 : Fin.append c (fun _ : Fin 1 ↦ b) 1 = c 1 := rfl
    have h2 : Fin.append c (fun _ : Fin 1 ↦ b) 2 = c 2 := rfl
    have h4 : Fin.append c (fun _ : Fin 1 ↦ b) 4 = b := rfl
    rw [h0, h1, h2, h4]
    cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases b <;>
      simp [U, hc0, hc1, hc2, Gate.pauliZ_apply, funext_iff]
  rw [injectMidCircuit_eval_ket _ U hMid]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;> cases hφx : φ x
  all_goals
    first
    | (have hupd : Function.update φ x false = φ := by rw [← hφx, Function.update_eq_self]
       simp [U, ha0, ha1, ha2, hupd, Gate.pauliZ_apply, funext_iff])
    | (have hupd : Function.update φ x true = φ := by rw [← hφx, Function.update_eq_self]
       simp [U, ha0, ha1, ha2, hupd, Gate.pauliZ_apply, funext_iff])

/-! ### Table 1 Rows 1–2 and Controlled `Inject*(Z)` Resource Bounds -/

/-- Table 1, Row 1 (`Inject(Z)`): `T`-count `≤ 28(n - 1)`, `T`-depth `≤ 32 ⌈log₂ n⌉`,
Clifford-count `≤ 48(n - 1) + 1`, Clifford-depth `≤ (88 + 16 ⌈log₂ n⌉) ⌈log₂ n⌉ + 1`. -/
theorem table1_injectZ (n : ℕ) :
    (injectZCircuit n).tCount ≤ 28 * (n - 1) ∧
    (injectZCircuit n).tDepth ≤ 32 * Nat.clog 2 n ∧
    (injectZCircuit n).cliffordCount ≤ 48 * (n - 1) + 1 ∧
    (injectZCircuit n).cliffordDepth ≤ (88 + 16 * Nat.clog 2 n) * Nat.clog 2 n + 1 := by
  simp only [injectZCircuit, injectCircuit, LayeredCircuit.tCount_mapWires,
    LayeredCircuit.tDepth_mapWires, LayeredCircuit.cliffordCount_mapWires,
    LayeredCircuit.cliffordDepth_mapWires]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using injectMidCircuit_tCount_le (k_aux := 0)
      (LayeredCircuit.single1 .gZ rfl 0)
  · simpa using injectMidCircuit_tDepth_le (k_aux := 0)
      (LayeredCircuit.single1 .gZ rfl 0)
  · simpa using injectMidCircuit_cliffordCount_le (k_aux := 0)
      (LayeredCircuit.single1 .gZ rfl 0)
  · simpa using injectMidCircuit_cliffordDepth_le (k_aux := 0)
      (LayeredCircuit.single1 .gZ rfl 0)

/-- Table 1, Row 2 (`Inject*(Z)`): exact `T`-count `8(n - 1)`, exact `T`-depth `8 ⌈log₂ n⌉`,
Clifford-count `≤ 44(n - 1) + 1`, Clifford-depth `≤ (42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 1`. -/
theorem table1_injectZStar (n : ℕ) :
    (injectZStarCircuit n).tCount = 8 * (n - 1) ∧
    (injectZStarCircuit n).tDepth = 8 * Nat.clog 2 n ∧
    (injectZStarCircuit n).cliffordCount ≤ 44 * (n - 1) + 1 ∧
    (injectZStarCircuit n).cliffordDepth ≤ (42 + 4 * Nat.clog 2 n) * Nat.clog 2 n + 1 := by
  simp only [injectZStarCircuit, LayeredCircuit.tCount_mapWires, LayeredCircuit.tDepth_mapWires,
    LayeredCircuit.cliffordCount_mapWires, LayeredCircuit.cliffordDepth_mapWires]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hn : 0 < n
    · simpa using injectMidStarCircuit_tCount (k_aux := 0)
        (LayeredCircuit.single1 .gZ rfl 0) hn
    · have h0 : n = 0 := by omega
      subst h0; simp [injectMidStarCircuit]
  · by_cases hn : 0 < n
    · simpa using injectMidStarCircuit_tDepth (k_aux := 0)
        (LayeredCircuit.single1 .gZ rfl 0) hn
    · have h0 : n = 0 := by omega
      subst h0; simp [injectMidStarCircuit]
  · simpa using injectMidStarCircuit_cliffordCount_le (k_aux := 0)
      (LayeredCircuit.single1 .gZ rfl 0)
  · simpa using injectMidStarCircuit_cliffordDepth_le (k_aux := 0)
      (LayeredCircuit.single1 .gZ rfl 0)

/-- Complexity of `ctrlInjectZStarCircuit n`: exact `T`-count `8(n - 1)`, exact `T`-depth
`8 ⌈log₂ n⌉`, Clifford-count `≤ 44(n - 1) + 1`, Clifford-depth
`≤ (42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 1`. -/
theorem ctrlInjectZStarCircuit_costs (n : ℕ) :
    (ctrlInjectZStarCircuit n).tCount = 8 * (n - 1) ∧
    (ctrlInjectZStarCircuit n).tDepth = 8 * Nat.clog 2 n ∧
    (ctrlInjectZStarCircuit n).cliffordCount ≤ 44 * (n - 1) + 1 ∧
    (ctrlInjectZStarCircuit n).cliffordDepth ≤ (42 + 4 * Nat.clog 2 n) * Nat.clog 2 n + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hn : 0 < n
    · simpa [ctrlInjectZStarCircuit] using injectMidStarCircuit_tCount (k_aux := 1)
        (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide)) hn
    · have h0 : n = 0 := by omega
      subst h0; simp [ctrlInjectZStarCircuit, injectMidStarCircuit]
  · by_cases hn : 0 < n
    · simpa [ctrlInjectZStarCircuit] using injectMidStarCircuit_tDepth (k_aux := 1)
        (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide)) hn
    · have h0 : n = 0 := by omega
      subst h0; simp [ctrlInjectZStarCircuit, injectMidStarCircuit]
  · simpa [ctrlInjectZStarCircuit] using
      injectMidStarCircuit_cliffordCount_le (k_aux := 1)
        (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide))
  · simpa [ctrlInjectZStarCircuit] using
      injectMidStarCircuit_cliffordDepth_le (k_aux := 1)
        (LayeredCircuit.single2 .gCZ rfl 0 1 (by decide))

/-- Complexity of `ctrl2InjectZStarCircuit n` (`n ≥ 1`): exact `T`-count `8(n - 1) + 7`, exact
`T`-depth `8 ⌈log₂ n⌉ + 4`, Clifford-count `≤ 44(n - 1) + 6`, Clifford-depth
`≤ (42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 6`. -/
theorem ctrl2InjectZStarCircuit_costs (n : ℕ) :
    (0 < n → (ctrl2InjectZStarCircuit n).tCount = 8 * (n - 1) + 7) ∧
    (0 < n → (ctrl2InjectZStarCircuit n).tDepth = 8 * Nat.clog 2 n + 4) ∧
    (ctrl2InjectZStarCircuit n).cliffordCount ≤ 44 * (n - 1) + 6 ∧
    (ctrl2InjectZStarCircuit n).cliffordDepth ≤ (42 + 4 * Nat.clog 2 n) * Nat.clog 2 n + 6 := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simpa [ctrl2InjectZStarCircuit, cczCircuit_tCount] using
      injectMidStarCircuit_tCount (k_aux := 2) cczCircuit hn
  · simpa [ctrl2InjectZStarCircuit, cczCircuit_tDepth] using
      injectMidStarCircuit_tDepth (k_aux := 2) cczCircuit hn
  · simpa [ctrl2InjectZStarCircuit, cczCircuit_cliffordCount] using
      injectMidStarCircuit_cliffordCount_le (k_aux := 2) cczCircuit
  · simpa [ctrl2InjectZStarCircuit, cczCircuit_cliffordDepth] using
      injectMidStarCircuit_cliffordDepth_le (k_aux := 2) cczCircuit

/-- Complexity of `ctrl3DirtyInjectZStarCircuit n` (`n ≥ 1`): exact `T`-count `8(n - 1) + 28`,
exact `T`-depth `8 ⌈log₂ n⌉ + 16`, Clifford-count `≤ 44(n - 1) + 28`, Clifford-depth
`≤ (42 + 4 ⌈log₂ n⌉) ⌈log₂ n⌉ + 28`. -/
theorem ctrl3DirtyInjectZStarCircuit_costs (n : ℕ) :
    (0 < n → (ctrl3DirtyInjectZStarCircuit n).tCount = 8 * (n - 1) + 28) ∧
    (0 < n → (ctrl3DirtyInjectZStarCircuit n).tDepth = 8 * Nat.clog 2 n + 16) ∧
    (ctrl3DirtyInjectZStarCircuit n).cliffordCount ≤ 44 * (n - 1) + 28 ∧
    (ctrl3DirtyInjectZStarCircuit n).cliffordDepth ≤
      (42 + 4 * Nat.clog 2 n) * Nat.clog 2 n + 28 := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, ?_, ?_⟩
  · simpa [ctrl3DirtyInjectZStarCircuit, LayeredCircuit.tCount_mapWires, c3zDirtyCircuit_tCount]
      using injectMidStarCircuit_tCount (k_aux := 4) (c3zDirtyCircuit.mapWires permC3zMid) hn
  · simpa [ctrl3DirtyInjectZStarCircuit, LayeredCircuit.tDepth_mapWires, c3zDirtyCircuit_tDepth]
      using injectMidStarCircuit_tDepth (k_aux := 4) (c3zDirtyCircuit.mapWires permC3zMid) hn
  · simpa [ctrl3DirtyInjectZStarCircuit, LayeredCircuit.cliffordCount_mapWires,
      c3zDirtyCircuit_cliffordCount] using
      injectMidStarCircuit_cliffordCount_le (k_aux := 4) (c3zDirtyCircuit.mapWires permC3zMid)
  · simpa [ctrl3DirtyInjectZStarCircuit, LayeredCircuit.cliffordDepth_mapWires,
      c3zDirtyCircuit_cliffordDepth] using
      injectMidStarCircuit_cliffordDepth_le (k_aux := 4) (c3zDirtyCircuit.mapWires permC3zMid)

end Papers.arxiv_2004_04170
