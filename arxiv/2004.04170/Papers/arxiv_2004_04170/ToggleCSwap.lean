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

public import Papers.arxiv_2004_04170.FanoutCnot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Appendix A.1 Parallel Controlled-SWAP Toggle Gadget

This module implements and verifies the ancilla-free toggle gadget of Appendix A.1 (Eq. (16))
of `arXiv:2004.04170` for multi-target controlled-SWAP (`CSWAP`) on `m` disjoint qubit pairs.

## Main definitions

* `Papers.arxiv_2004_04170.cswapStep`, `applyCSwaps`, `swapPairsBit`: classical actions of
  embedded controlled-SWAP gates.
* `Papers.arxiv_2004_04170.toggleParallelCSwapCircuit`: ancilla-free Eq. (16) toggle gadget.

## Main results

* `Papers.arxiv_2004_04170.toggleParallelCSwapCircuit_eval_ket`: exact Eq. (16) action.
* `Papers.arxiv_2004_04170.toggleParallelCSwapCircuit_tCount_le`,
  `toggleParallelCSwapCircuit_tDepth_le`, `toggleParallelCSwapCircuit_cliffordCount_le`,
  `toggleParallelCSwapCircuit_cliffordDepth_le`: exact Appendix A.1 resource bounds.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### Disjoint parallel controlled-SWAP evaluation -/

/-- Classical action of a single controlled-SWAP embedded via `e : Fin 3 ↪ Fin N`. -/
@[expose] def cswapStep {N : ℕ} (e : Fin 3 ↪ Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  if x (e 0) then Function.update (Function.update x (e 1) (x (e 2))) (e 2) (x (e 1)) else x

/-- `cswapStep` acts as the identity when the control wire `e 0` is `false`. -/
theorem cswapStep_of_false {N : ℕ} (e : Fin 3 ↪ Fin N) (x : Fin N → Bool) (h : x (e 0) = false) :
    cswapStep e x = x := by
  simp [cswapStep, h]

/-- `cswapStep` swaps wires `e 1` and `e 2` when the control wire `e 0` is `true`. -/
theorem cswapStep_of_true {N : ℕ} (e : Fin 3 ↪ Fin N) (x : Fin N → Bool) (h : x (e 0) = true) :
    cswapStep e x = Function.update (Function.update x (e 1) (x (e 2))) (e 2) (x (e 1)) := by
  simp [cswapStep, h]

/-- Sequential classical action of a list of embedded controlled-SWAPs. -/
def applyCSwaps {N : ℕ} (es : List (Fin 3 ↪ Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  es.foldl (fun s e ↦ cswapStep e s) x

/-- `applyCSwaps` on the empty list is the identity. -/
@[simp]
theorem applyCSwaps_nil {N : ℕ} (x : Fin N → Bool) : applyCSwaps [] x = x := by rfl

/-- `applyCSwaps` on `e :: es`. -/
@[simp]
theorem applyCSwaps_cons {N : ℕ} (e : Fin 3 ↪ Fin N) (es : List (Fin 3 ↪ Fin N))
    (x : Fin N → Bool) :
    applyCSwaps (e :: es) x = applyCSwaps es (cswapStep e x) := by rfl

private lemma eval_cswap_mapWires {N : ℕ} (e : Fin 3 ↪ Fin N) (x : Fin N → Bool) :
    (cswapCircuit.mapWires e).eval (ket x) = ket (cswapStep e x) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, cswapCircuit_matrix,
    cswapGate_apply, ket_apply]
  have hiff : (AgreeOff e y x ∧
      y ∘ e = if x (e 0) then fun i : Fin 3 ↦
        if i = 1 then x (e 2) else if i = 2 then x (e 1) else x (e 0)
      else x ∘ e) ↔ y = cswapStep e x := by
    have h12 : e 1 ≠ e 2 := fun h ↦ by have := e.injective h; simp at this
    have h01 : e 0 ≠ e 1 := fun h ↦ by have := e.injective h; simp at this
    have h02 : e 0 ≠ e 2 := fun h ↦ by have := e.injective h; simp at this
    constructor
    · intro ⟨hA, hB⟩
      funext j
      by_cases hj0 : j = e 0
      · subst hj0
        have h := congrFun hB 0
        cases hx0 : x (e 0) <;> simpa [cswapStep, hx0, h01, h02] using h
      · by_cases hj1 : j = e 1
        · subst hj1
          have h := congrFun hB 1
          cases hx0 : x (e 0) <;> simpa [cswapStep, hx0, h12] using h
        · by_cases hj2 : j = e 2
          · subst hj2
            have h := congrFun hB 2
            cases hx0 : x (e 0) <;> simpa [cswapStep, hx0] using h
          · have hnot : ∀ i : Fin 3, e i ≠ j := by
              intro i hi; fin_cases i
              · exact hj0 hi.symm
              · exact hj1 hi.symm
              · exact hj2 hi.symm
            have h := hA j hnot
            cases hx0 : x (e 0) <;> simp [cswapStep, hx0, hj1, hj2, h]
    · intro h; subst h
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hj1 : j ≠ e 1 := (hj 1).symm
        have hj2 : j ≠ e 2 := (hj 2).symm
        cases hx0 : x (e 0) <;> simp [cswapStep, hx0, hj1, hj2]
      · fin_cases i <;> cases hx0 : x (e 0) <;>
          simp [cswapStep, hx0, h12, h01, h02]
  simp only [Function.comp_apply]
  rw [← ite_and, if_congr hiff rfl rfl]

private lemma eval_parCopies_cswap {N : ℕ} (es : List (Fin 3 ↪ Fin N))
    (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) (x : Fin N → Bool) :
    (LayeredCircuit.parCopies cswapCircuit es hpair).eval (ket x) = ket (applyCSwaps es x) := by
  rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_parCopies]
  induction es generalizing x with
  | nil => simp [applyCSwaps]
  | cons e es ih =>
    simp only [List.flatMap_cons, Circuit.matrix_append, applyCSwaps_cons]
    have hpair' : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := (List.pairwise_cons.mp hpair).2
    have hhead : unitaryEquiv (Circuit.matrix (Circuit.mapWires e cswapCircuit.toCircuit)) (ket x) =
        ket (cswapStep e x) := by
      rw [← LayeredCircuit.toCircuit_mapWires, ← LayeredCircuit.matrix_eq_circuit_matrix,
        ← LayeredCircuit.eval_eq_unitaryEquiv]
      exact eval_cswap_mapWires e x
    have hcomp : ∀ (U V : unitaryGroup (Fin N → Bool) ℂ) (ψ : Qubits N),
        unitaryEquiv (U * V) ψ = unitaryEquiv U (unitaryEquiv V ψ) := by
      intro U V ψ
      ext y
      simp only [unitaryEquiv_apply]
      change ((U.1 * V.1) *ᵥ ψ.ofLp) y = (U.1 *ᵥ (V.1 *ᵥ ψ.ofLp)) y
      rw [Matrix.mulVec_mulVec]
    rw [hcomp, hhead]
    exact ih hpair' (cswapStep e x)

/-- `cswapStep` fixes any wire outside its two target wires. -/
theorem cswapStep_of_not_target {N : ℕ} (e : Fin 3 ↪ Fin N) (x : Fin N → Bool)
    (j : Fin N) (hj1 : j ≠ e 1) (hj2 : j ≠ e 2) : cswapStep e x j = x j := by
  cases hx0 : x (e 0) <;> simp [cswapStep, hx0, hj1, hj2]

private lemma applyCSwaps_of_not_target {N : ℕ} (es : List (Fin 3 ↪ Fin N)) (x : Fin N → Bool)
    (j : Fin N) (hj : ∀ e ∈ es, j ≠ e 1 ∧ j ≠ e 2) : applyCSwaps es x j = x j := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [applyCSwaps_cons]
    rw [ih _ (fun e' he' ↦ hj e' (List.mem_cons_of_mem _ he'))]
    have h1 := hj e List.mem_cons_self
    exact cswapStep_of_not_target e x j h1.1 h1.2

private lemma applyCSwaps_of_mem_disjoint_1 {N : ℕ} (es : List (Fin 3 ↪ Fin N))
    (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) (x : Fin N → Bool)
    {e : Fin 3 ↪ Fin N} (he : e ∈ es) :
    applyCSwaps es x (e 1) = if x (e 0) then x (e 2) else x (e 1) := by
  induction es generalizing x with
  | nil => cases he
  | cons e₀ es ih =>
    rw [List.pairwise_cons] at hpair
    simp only [applyCSwaps_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [applyCSwaps_of_not_target es _ (e 1)
        (fun e' he' ↦ ⟨hpair.1 e' he' 1 1, hpair.1 e' he' 1 2⟩)]
      have h12 : e 1 ≠ e 2 := fun h ↦ by have := e.injective h; simp at this
      cases hx0 : x (e 0) <;> simp [cswapStep, hx0, h12]
    · rw [ih hpair.2 _ hmem]
      have h0 := hpair.1 e hmem
      rw [cswapStep_of_not_target e₀ x (e 0) (h0 1 0).symm (h0 2 0).symm,
        cswapStep_of_not_target e₀ x (e 1) (h0 1 1).symm (h0 2 1).symm,
        cswapStep_of_not_target e₀ x (e 2) (h0 1 2).symm (h0 2 2).symm]

private lemma applyCSwaps_of_mem_disjoint_2 {N : ℕ} (es : List (Fin 3 ↪ Fin N))
    (hpair : es.Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j) (x : Fin N → Bool)
    {e : Fin 3 ↪ Fin N} (he : e ∈ es) :
    applyCSwaps es x (e 2) = if x (e 0) then x (e 1) else x (e 2) := by
  induction es generalizing x with
  | nil => cases he
  | cons e₀ es ih =>
    rw [List.pairwise_cons] at hpair
    simp only [applyCSwaps_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [applyCSwaps_of_not_target es _ (e 2)
        (fun e' he' ↦ ⟨hpair.1 e' he' 2 1, hpair.1 e' he' 2 2⟩)]
      cases hx0 : x (e 0) <;> simp [cswapStep, hx0]
    · rw [ih hpair.2 _ hmem]
      have h0 := hpair.1 e hmem
      rw [cswapStep_of_not_target e₀ x (e 0) (h0 1 0).symm (h0 2 0).symm,
        cswapStep_of_not_target e₀ x (e 1) (h0 1 1).symm (h0 2 1).symm,
        cswapStep_of_not_target e₀ x (e 2) (h0 1 2).symm (h0 2 2).symm]

/-! ### Appendix A.1: Toggle gadget for parallel controlled-SWAP (Eq. (16)) -/

/-- Classical action of multi-target controlled-SWAP on `1 + 2m` wires: wire `0` is the control
and wires `(1 + 2i, 2 + 2i)` for `i < m` are swapped when wire `0` is `true`. -/
@[expose] def swapPairsBit (m : ℕ) (x : Fin (1 + 2 * m) → Bool) (j : Fin (1 + 2 * m)) : Bool :=
  if h : x 0 = true ∧ 0 < j.val then
    if hodd : j.val % 2 = 1 then
      x ⟨j.val + 1, by omega⟩
    else
      x ⟨j.val - 1, by omega⟩
  else x j

/-- `swapPairsBit` preserves the control wire `0`. -/
@[simp]
theorem swapPairsBit_zero (m : ℕ) (x : Fin (1 + 2 * m) → Bool) :
    swapPairsBit m x 0 = x 0 := by
  simp [swapPairsBit]

/-- `swapPairsBit` is the identity when control wire `0` is `false`. -/
theorem swapPairsBit_of_ctrl_false (m : ℕ) (x : Fin (1 + 2 * m) → Bool) (hx : x 0 = false)
    (j : Fin (1 + 2 * m)) :
    swapPairsBit m x j = x j := by
  simp [swapPairsBit, hx]

/-- `swapPairsBit` on an odd positive wire `j` when control wire `0` is `true`. -/
theorem swapPairsBit_of_ctrl_true_odd (m : ℕ) (x : Fin (1 + 2 * m) → Bool) (hx : x 0 = true)
    (j : Fin (1 + 2 * m)) (hodd : j.val % 2 = 1) :
    swapPairsBit m x j = x ⟨j.val + 1, by omega⟩ := by
  have hj : 0 < j.val := by omega
  simp [swapPairsBit, hx, hj, hodd]

/-- `swapPairsBit` on an even positive wire `j` when control wire `0` is `true`. -/
theorem swapPairsBit_of_ctrl_true_even (m : ℕ) (x : Fin (1 + 2 * m) → Bool) (hx : x 0 = true)
    (j : Fin (1 + 2 * m)) (hj : 0 < j.val) (heven : j.val % 2 ≠ 1) :
    swapPairsBit m x j = x ⟨j.val - 1, by omega⟩ := by
  simp [swapPairsBit, hx, hj, heven]

/-- `swapPairsBit` on a positive wire `j` when control wire `0` is `true`. -/
theorem swapPairsBit_of_ctrl_true (m : ℕ) (x : Fin (1 + 2 * m) → Bool) (hx : x 0 = true)
    (j : Fin (1 + 2 * m)) (hj : 0 < j.val) :
    swapPairsBit m x j =
      if hodd : j.val % 2 = 1 then x ⟨j.val + 1, by omega⟩ else x ⟨j.val - 1, by omega⟩ := by
  simp [swapPairsBit, hx, hj]

private def evenCtrlEmb (m : ℕ) (t : Fin (m / 2)) : Fin 3 ↪ Fin (1 + 2 * m) :=
  ⟨fun i ↦
    if i = 0 then ⟨1 + 4 * t.val, by omega⟩
    else if i = 1 then ⟨3 + 4 * t.val, by omega⟩
    else ⟨4 + 4 * t.val, by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp at hv ⊢⟩

private def oddCtrlEmb (m : ℕ) (t : Fin (m / 2)) : Fin 3 ↪ Fin (1 + 2 * m) :=
  ⟨fun i ↦
    if i = 0 then ⟨3 + 4 * t.val, by omega⟩
    else if i = 1 then ⟨1 + 4 * t.val, by omega⟩
    else ⟨2 + 4 * t.val, by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp at hv ⊢⟩

private def leftoverEmb (m : ℕ) (hodd : m % 2 = 1) : Fin 3 ↪ Fin (1 + 2 * m) :=
  ⟨fun i ↦
    if i = 0 then ⟨0, by omega⟩
    else if i = 1 then ⟨1 + 4 * (m / 2), by omega⟩
    else ⟨2 + 4 * (m / 2), by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp at hv ⊢ <;> omega⟩

private lemma evenCtrlEmb_0 (m : ℕ) (t : Fin (m / 2)) :
    evenCtrlEmb m t 0 = ⟨1 + 4 * t.val, by omega⟩ := rfl
private lemma evenCtrlEmb_1 (m : ℕ) (t : Fin (m / 2)) :
    evenCtrlEmb m t 1 = ⟨3 + 4 * t.val, by omega⟩ := rfl
private lemma evenCtrlEmb_2 (m : ℕ) (t : Fin (m / 2)) :
    evenCtrlEmb m t 2 = ⟨4 + 4 * t.val, by omega⟩ := rfl

private lemma oddCtrlEmb_0 (m : ℕ) (t : Fin (m / 2)) :
    oddCtrlEmb m t 0 = ⟨3 + 4 * t.val, by omega⟩ := rfl
private lemma oddCtrlEmb_1 (m : ℕ) (t : Fin (m / 2)) :
    oddCtrlEmb m t 1 = ⟨1 + 4 * t.val, by omega⟩ := rfl
private lemma oddCtrlEmb_2 (m : ℕ) (t : Fin (m / 2)) :
    oddCtrlEmb m t 2 = ⟨2 + 4 * t.val, by omega⟩ := rfl

private lemma leftoverEmb_0 (m : ℕ) (hodd : m % 2 = 1) :
    leftoverEmb m hodd 0 = ⟨0, by omega⟩ := rfl
private lemma leftoverEmb_1 (m : ℕ) (hodd : m % 2 = 1) :
    leftoverEmb m hodd 1 = ⟨1 + 4 * (m / 2), by omega⟩ := rfl
private lemma leftoverEmb_2 (m : ℕ) (hodd : m % 2 = 1) :
    leftoverEmb m hodd 2 = ⟨2 + 4 * (m / 2), by omega⟩ := rfl

private lemma evenCtrlEmb_val (m : ℕ) (t : Fin (m / 2)) (i : Fin 3) :
    (evenCtrlEmb m t i).val =
      if i = 0 then 1 + 4 * t.val else if i = 1 then 3 + 4 * t.val else 4 + 4 * t.val := by
  fin_cases i <;> rfl

private lemma oddCtrlEmb_val (m : ℕ) (t : Fin (m / 2)) (i : Fin 3) :
    (oddCtrlEmb m t i).val =
      if i = 0 then 3 + 4 * t.val else if i = 1 then 1 + 4 * t.val else 2 + 4 * t.val := by
  fin_cases i <;> rfl

private lemma leftoverEmb_val (m : ℕ) (hodd : m % 2 = 1) (i : Fin 3) :
    (leftoverEmb m hodd i).val =
      if i = 0 then 0 else if i = 1 then 1 + 4 * (m / 2) else 2 + 4 * (m / 2) := by
  fin_cases i <;> rfl

private def evenCtrlEmbs (m : ℕ) : List (Fin 3 ↪ Fin (1 + 2 * m)) :=
  (List.finRange (m / 2)).map (evenCtrlEmb m)

private def firstLayerEmbs (m : ℕ) : List (Fin 3 ↪ Fin (1 + 2 * m)) :=
  if h : m % 2 = 1 then leftoverEmb m h :: evenCtrlEmbs m else evenCtrlEmbs m

private def oddCtrlEmbs (m : ℕ) : List (Fin 3 ↪ Fin (1 + 2 * m)) :=
  (List.finRange (m / 2)).map (oddCtrlEmb m)

private lemma evenCtrlEmbs_disjoint (m : ℕ) :
    (evenCtrlEmbs m).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
  rw [evenCtrlEmbs, List.pairwise_map]
  refine (List.nodup_finRange (m / 2)).imp fun {t₁ t₂} hne i j heq ↦ ?_
  have hv := congrArg Fin.val heq
  have htv : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
  rw [evenCtrlEmb_val, evenCtrlEmb_val] at hv
  fin_cases i <;> fin_cases j <;> simp at hv <;> omega

private lemma firstLayerEmbs_disjoint (m : ℕ) :
    (firstLayerEmbs m).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
  by_cases hodd : m % 2 = 1
  · rw [firstLayerEmbs, dite_eq_left hodd, List.pairwise_cons]
    refine ⟨?_, evenCtrlEmbs_disjoint m⟩
    intro e he i j heq
    rw [evenCtrlEmbs, List.mem_map] at he
    rcases he with ⟨t, _, rfl⟩
    have hv := congrArg Fin.val heq
    have ht := t.isLt
    rw [leftoverEmb_val, evenCtrlEmb_val] at hv
    fin_cases i <;> fin_cases j <;> simp at hv <;> omega
  · rw [firstLayerEmbs, dite_eq_right hodd]
    exact evenCtrlEmbs_disjoint m

private lemma oddCtrlEmbs_disjoint (m : ℕ) :
    (oddCtrlEmbs m).Pairwise fun e₁ e₂ ↦ ∀ i j, e₁ i ≠ e₂ j := by
  rw [oddCtrlEmbs, List.pairwise_map]
  refine (List.nodup_finRange (m / 2)).imp fun {t₁ t₂} hne i j heq ↦ ?_
  have hv := congrArg Fin.val heq
  have htv : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
  rw [oddCtrlEmb_val, oddCtrlEmb_val] at hv
  fin_cases i <;> fin_cases j <;> simp at hv <;> omega

private def toggleEvenEmb (m : ℕ) : Fin (m / 2 + 1) ↪ Fin (1 + 2 * m) :=
  ⟨fun i ↦ if h : i.val = 0 then ⟨0, by omega⟩ else ⟨1 + 4 * (i.val - 1), by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp [hi, hj] at hv; omega
    · simp [hi, hj] at hv
    · simp [hi, hj] at hv; exact Fin.ext (by omega)⟩

private def toggleOddEmb (m : ℕ) : Fin (m / 2 + 1) ↪ Fin (1 + 2 * m) :=
  ⟨fun i ↦ if h : i.val = 0 then ⟨0, by omega⟩ else ⟨3 + 4 * (i.val - 1), by omega⟩,
   fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp [hi, hj] at hv; omega
    · simp [hi, hj] at hv
    · simp [hi, hj] at hv; exact Fin.ext (by omega)⟩

private lemma toggleEvenEmb_succ_val (m : ℕ) (i : Fin (m / 2)) :
    (toggleEvenEmb m i.succ).val = 1 + 4 * i.val := by
  simp [toggleEvenEmb]

private lemma toggleOddEmb_succ_val (m : ℕ) (i : Fin (m / 2)) :
    (toggleOddEmb m i.succ).val = 3 + 4 * i.val := by
  simp [toggleOddEmb]

/-- Appendix A.1 toggle gadget (Eq. (16)) implementing multi-target controlled-SWAP on `m`
disjoint pairs using zero ancilla qubits, at most `2m` CSWAPs in at most `4` layers, and
`O(log m)` Clifford-depth. -/
def toggleParallelCSwapCircuit : (m : ℕ) → LayeredCircuit (1 + 2 * m)
  | 0 => LayeredCircuit.empty
  | 1 => cswapCircuit
  | m + 2 =>
    let k := m + 2
    let togE := (fanoutCnotCircuit (k / 2)).mapWires (toggleEvenEmb k)
    let togO := (fanoutCnotCircuit (k / 2)).mapWires (toggleOddEmb k)
    LayeredCircuit.parCopies cswapCircuit (firstLayerEmbs k) (firstLayerEmbs_disjoint k) ++
      togE ++
      LayeredCircuit.parCopies cswapCircuit (evenCtrlEmbs k) (evenCtrlEmbs_disjoint k) ++
      togE ++
      LayeredCircuit.parCopies cswapCircuit (oddCtrlEmbs k) (oddCtrlEmbs_disjoint k) ++
      togO ++
      LayeredCircuit.parCopies cswapCircuit (oddCtrlEmbs k) (oddCtrlEmbs_disjoint k) ++
      togO

/-- `toggleParallelCSwapCircuit m` has `T`-count at most `14m`. -/
theorem toggleParallelCSwapCircuit_tCount_le (m : ℕ) :
    (toggleParallelCSwapCircuit m).tCount ≤ 14 * m := by
  match m with
  | 0 => simp [toggleParallelCSwapCircuit]
  | 1 => simp [toggleParallelCSwapCircuit, cswapCircuit_tCount]
  | k + 2 =>
    simp only [toggleParallelCSwapCircuit, LayeredCircuit.tCount_append,
      LayeredCircuit.tCount_parCopies, LayeredCircuit.tCount_mapWires,
      fanoutCnotCircuit_tCount, cswapCircuit_tCount, evenCtrlEmbs, oddCtrlEmbs,
      List.length_map, List.length_finRange]
    have h1 : (firstLayerEmbs (k + 2)).length ≤ (k + 2) / 2 + (k + 2) % 2 := by
      unfold firstLayerEmbs
      split_ifs with hodd
      · simp [evenCtrlEmbs, hodd]
      · simp [evenCtrlEmbs]
    omega

/-- `toggleParallelCSwapCircuit m` has `T`-depth at most `16` (and `0` for `m = 0`). -/
theorem toggleParallelCSwapCircuit_tDepth_le (m : ℕ) :
    (toggleParallelCSwapCircuit m).tDepth ≤ 16 := by
  match m with
  | 0 => simp [toggleParallelCSwapCircuit]
  | 1 => simp [toggleParallelCSwapCircuit, cswapCircuit_tDepth]
  | k + 2 =>
    simp only [toggleParallelCSwapCircuit, LayeredCircuit.tDepth_append,
      LayeredCircuit.tDepth_mapWires, fanoutCnotCircuit_tDepth]
    have h1 := LayeredCircuit.tDepth_parCopies_le cswapCircuit
      (firstLayerEmbs (k + 2)) (firstLayerEmbs_disjoint (k + 2))
    have h2 := LayeredCircuit.tDepth_parCopies_le cswapCircuit
      (evenCtrlEmbs (k + 2)) (evenCtrlEmbs_disjoint (k + 2))
    have h3 := LayeredCircuit.tDepth_parCopies_le cswapCircuit
      (oddCtrlEmbs (k + 2)) (oddCtrlEmbs_disjoint (k + 2))
    rw [cswapCircuit_tDepth] at h1 h2 h3
    omega

/-- `toggleParallelCSwapCircuit m` has Clifford-count at most `24m`. -/
theorem toggleParallelCSwapCircuit_cliffordCount_le (m : ℕ) :
    (toggleParallelCSwapCircuit m).cliffordCount ≤ 24 * m := by
  match m with
  | 0 => simp [toggleParallelCSwapCircuit]
  | 1 => simp [toggleParallelCSwapCircuit, cswapCircuit_cliffordCount]
  | k + 2 =>
    simp only [toggleParallelCSwapCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_parCopies, LayeredCircuit.cliffordCount_mapWires,
      fanoutCnotCircuit_cliffordCount, cswapCircuit_cliffordCount, evenCtrlEmbs, oddCtrlEmbs,
      List.length_map, List.length_finRange]
    have h1 : (firstLayerEmbs (k + 2)).length ≤ (k + 2) / 2 + (k + 2) % 2 := by
      unfold firstLayerEmbs
      split_ifs with hodd
      · simp [evenCtrlEmbs, hodd]
      · simp [evenCtrlEmbs]
    split_ifs <;> omega

/-- `toggleParallelCSwapCircuit m` has Clifford-depth at most `44 + 8 ⌈log₂ m⌉`. -/
theorem toggleParallelCSwapCircuit_cliffordDepth_le (m : ℕ) :
    (toggleParallelCSwapCircuit m).cliffordDepth ≤ 44 + 8 * Nat.clog 2 m := by
  match m with
  | 0 => simp [toggleParallelCSwapCircuit]
  | 1 => simp [toggleParallelCSwapCircuit, cswapCircuit_cliffordDepth]
  | k + 2 =>
    simp only [toggleParallelCSwapCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, fanoutCnotCircuit_cliffordDepth]
    have h1 := LayeredCircuit.cliffordDepth_parCopies_le cswapCircuit
      (firstLayerEmbs (k + 2)) (firstLayerEmbs_disjoint (k + 2))
    have h2 := LayeredCircuit.cliffordDepth_parCopies_le cswapCircuit
      (evenCtrlEmbs (k + 2)) (evenCtrlEmbs_disjoint (k + 2))
    have h3 := LayeredCircuit.cliffordDepth_parCopies_le cswapCircuit
      (oddCtrlEmbs (k + 2)) (oddCtrlEmbs_disjoint (k + 2))
    rw [cswapCircuit_cliffordDepth] at h1 h2 h3
    have hlog : Nat.clog 2 ((k + 2) / 2) ≤ Nat.clog 2 (k + 2) :=
      Nat.clog_mono_right 2 (Nat.div_le_self _ 2)
    split_ifs <;> omega

/-- Computational-basis action of `fanoutCnotCircuit` mapped along an embedding. -/
theorem eval_fanoutCnot_mapWires {m N : ℕ} (e : Fin (m + 1) ↪ Fin N) (x : Fin N → Bool) :
    ((fanoutCnotCircuit m).mapWires e).eval (ket x) =
      ket (fun j ↦ if ∃ i : Fin m, e i.succ = j then x j ^^ x (e 0) else x j) := by
  classical
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, ket_apply]
  have hmat : (fanoutCnotCircuit m).matrix.1 (y ∘ e) (x ∘ e) =
      if y ∘ e = fun k : Fin (m + 1) ↦ if k.val = 0 then x (e k) else x (e k) ^^ x (e 0)
      then 1 else 0 := by
    have h := congrArg (fun ψ : Qubits (m + 1) ↦ ψ.ofLp (y ∘ e))
      (fanoutCnotCircuit_eval_ket m (x ∘ e))
    rw [LayeredCircuit.eval_ket_apply, ket_apply] at h
    exact h
  rw [hmat]
  have hiff : (AgreeOff e y x ∧
      y ∘ e = fun k : Fin (m + 1) ↦ if k.val = 0 then x (e k) else x (e k) ^^ x (e 0)) ↔
      y = fun j ↦ if ∃ i : Fin m, e i.succ = j then x j ^^ x (e 0) else x j := by
    constructor
    · intro ⟨hA, hB⟩; funext j
      by_cases hex : ∃ i : Fin m, e i.succ = j
      · rcases hex with ⟨i, rfl⟩
        rw [ite_eq_left ⟨i, rfl⟩]
        have hi := congrFun hB i.succ
        simpa using hi
      · rw [ite_eq_right hex]
        by_cases hj0 : j = e 0
        · subst hj0
          have h0 := congrFun hB 0
          simpa using h0
        · refine hA j fun k ↦ ?_
          exact Fin.cases (fun hk ↦ hj0 hk.symm) (fun i hk ↦ hex ⟨i, hk⟩) k
    · intro h; subst h
      refine ⟨fun j hj ↦ ?_, funext fun k ↦ ?_⟩
      · exact ite_eq_right fun ⟨i, hi⟩ ↦ hj i.succ hi
      · refine Fin.cases ?_ (fun i ↦ ?_) k
        · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte]
          exact ite_eq_right fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i (e.injective hi)
        · simp only [Function.comp_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
          exact ite_eq_left ⟨i, rfl⟩
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Exact action of the Appendix A.1 toggle gadget (Eq. (16)): swaps every pair `(1 + 2i, 2 + 2i)`
when control wire `0` is `true`, and acts as identity when wire `0` is `false`. -/
theorem toggleParallelCSwapCircuit_eval_ket (m : ℕ) (x : Fin (1 + 2 * m) → Bool) :
    (toggleParallelCSwapCircuit m).eval (ket x) = ket (swapPairsBit m x) := by
  match m with
  | 0 =>
    simp only [toggleParallelCSwapCircuit, LayeredCircuit.eval_empty]
    congr 1; funext j; rw [Fin.eq_zero j]; simp [swapPairsBit]
  | 1 =>
    rw [toggleParallelCSwapCircuit, LayeredCircuit.eval_eq_unitaryEquiv, cswapCircuit_matrix]
    ext y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, cswapGate_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have heq : (if x 0 = true then
        fun i : Fin 3 ↦ if i = 1 then x 2 else if i = 2 then x 1 else x 0 else x) =
        swapPairsBit 1 x := by
      funext j; fin_cases j <;> cases hx0 : x 0 <;> simp [swapPairsBit, hx0]
    rw [heq]
  | k + 2 =>
    let n := k + 2
    simp only [toggleParallelCSwapCircuit, LayeredCircuit.eval_append]
    rw [eval_parCopies_cswap, eval_fanoutCnot_mapWires, eval_parCopies_cswap,
      eval_fanoutCnot_mapWires, eval_parCopies_cswap, eval_fanoutCnot_mapWires,
      eval_parCopies_cswap, eval_fanoutCnot_mapWires]
    congr 1
    let y₁ := applyCSwaps (firstLayerEmbs n) x
    let y₂ := fun j ↦ if ∃ i : Fin (n / 2), toggleEvenEmb n i.succ = j
      then y₁ j ^^ y₁ (toggleEvenEmb n 0) else y₁ j
    let y₃ := applyCSwaps (evenCtrlEmbs n) y₂
    let y₄ := fun j ↦ if ∃ i : Fin (n / 2), toggleEvenEmb n i.succ = j
      then y₃ j ^^ y₃ (toggleEvenEmb n 0) else y₃ j
    let y₅ := applyCSwaps (oddCtrlEmbs n) y₄
    let y₆ := fun j ↦ if ∃ i : Fin (n / 2), toggleOddEmb n i.succ = j
      then y₅ j ^^ y₅ (toggleOddEmb n 0) else y₅ j
    let y₇ := applyCSwaps (oddCtrlEmbs n) y₆
    let y₈ := fun j ↦ if ∃ i : Fin (n / 2), toggleOddEmb n i.succ = j
      then y₇ j ^^ y₇ (toggleOddEmb n 0) else y₇ j
    change y₈ = swapPairsBit n x
    have htE0 : toggleEvenEmb n 0 = 0 := rfl
    have htO0 : toggleOddEmb n 0 = 0 := rfl
    have hy1_0 : y₁ 0 = x 0 := by
      refine applyCSwaps_of_not_target _ x 0 fun e he ↦ ?_
      by_cases hodd : n % 2 = 1
      · rw [firstLayerEmbs, dite_eq_left hodd, List.mem_cons] at he
        rcases he with rfl | he'
        · constructor <;>
            (intro h; have := congrArg Fin.val h; rw [leftoverEmb_val] at this; simp at this; omega)
        · rw [evenCtrlEmbs, List.mem_map] at he'; rcases he' with ⟨t, _, rfl⟩
          constructor <;>
            (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this; simp at this; omega)
      · rw [firstLayerEmbs, dite_eq_right hodd, evenCtrlEmbs, List.mem_map] at he
        rcases he with ⟨t, _, rfl⟩
        constructor <;>
          (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this; simp at this; omega)
    have hy2_0 : y₂ 0 = x 0 := by
      have hnot : ¬∃ i : Fin (n / 2), toggleEvenEmb n i.succ = 0 := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        rw [toggleEvenEmb_succ_val, Fin.val_zero] at this; omega
      simp [y₂, hnot, hy1_0]
    have hy3_0 : y₃ 0 = x 0 := by
      rw [← hy2_0]
      refine applyCSwaps_of_not_target _ y₂ 0 fun e he ↦ ?_
      rw [evenCtrlEmbs, List.mem_map] at he; rcases he with ⟨t, _, rfl⟩
      constructor <;>
        (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this; simp at this; omega)
    have hy4_0 : y₄ 0 = x 0 := by
      have hnot : ¬∃ i : Fin (n / 2), toggleEvenEmb n i.succ = 0 := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        rw [toggleEvenEmb_succ_val, Fin.val_zero] at this; omega
      simp [y₄, hnot, hy3_0]
    have hy5_0 : y₅ 0 = x 0 := by
      rw [← hy4_0]
      refine applyCSwaps_of_not_target _ y₄ 0 fun e he ↦ ?_
      rw [oddCtrlEmbs, List.mem_map] at he; rcases he with ⟨t, _, rfl⟩
      constructor <;>
        (intro h; have := congrArg Fin.val h; rw [oddCtrlEmb_val] at this; simp at this; omega)
    have hy6_0 : y₆ 0 = x 0 := by
      have hnot : ¬∃ i : Fin (n / 2), toggleOddEmb n i.succ = 0 := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        rw [toggleOddEmb_succ_val, Fin.val_zero] at this; omega
      simp [y₆, hnot, hy5_0]
    have hy7_0 : y₇ 0 = x 0 := by
      rw [← hy6_0]
      refine applyCSwaps_of_not_target _ y₆ 0 fun e he ↦ ?_
      rw [oddCtrlEmbs, List.mem_map] at he; rcases he with ⟨t, _, rfl⟩
      constructor <;>
        (intro h; have := congrArg Fin.val h; rw [oddCtrlEmb_val] at this; simp at this; omega)
    have hy8_0 : y₈ 0 = x 0 := by
      have hnot : ¬∃ i : Fin (n / 2), toggleOddEmb n i.succ = 0 := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        rw [toggleOddEmb_succ_val, Fin.val_zero] at this; omega
      simp [y₈, hnot, hy7_0]
    -- Helper: y₄ matches swapPairsBit on odd registers (2t+1) and leftover (2r), and = x on even
    -- (2t)
    have hy4_even : ∀ (t : Fin (n / 2)),
        y₄ ⟨1 + 4 * t.val, by omega⟩ = x ⟨1 + 4 * t.val, by omega⟩ ∧
        y₄ ⟨2 + 4 * t.val, by omega⟩ = x ⟨2 + 4 * t.val, by omega⟩ := by
      intro t
      have hnt1 : ∀ w : Fin (1 + 2 * n), w.val = 1 + 4 * t.val ∨ w.val = 2 + 4 * t.val →
          y₁ w = x w := by
        intro w hw
        refine applyCSwaps_of_not_target _ x w fun e he ↦ ?_
        by_cases hodd : n % 2 = 1
        · rw [firstLayerEmbs, dite_eq_left hodd, List.mem_cons] at he
          rcases he with rfl | he'
          · constructor <;>
              (intro h; have := congrArg Fin.val h; rw [leftoverEmb_val] at this
               simp at this; have := t.isLt; omega)
          · rw [evenCtrlEmbs, List.mem_map] at he'; rcases he' with ⟨t', _, rfl⟩
            constructor <;>
              (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this
               simp at this; omega)
        · rw [firstLayerEmbs, dite_eq_right hodd, evenCtrlEmbs, List.mem_map] at he
          rcases he with ⟨t', _, rfl⟩
          constructor <;>
            (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this
             simp at this; omega)
      have hnt3 : ∀ w : Fin (1 + 2 * n), w.val = 1 + 4 * t.val ∨ w.val = 2 + 4 * t.val →
          y₃ w = y₂ w := by
        intro w hw
        refine applyCSwaps_of_not_target _ y₂ w fun e he ↦ ?_
        rw [evenCtrlEmbs, List.mem_map] at he; rcases he with ⟨t', _, rfl⟩
        constructor <;>
          (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this
           simp at this; omega)
      constructor
      · have hex : ∃ i : Fin (n / 2), toggleEvenEmb n i.succ = ⟨1 + 4 * t.val, by omega⟩ :=
          ⟨t, Fin.ext (toggleEvenEmb_succ_val n t)⟩
        have h3eq := hnt3 ⟨1 + 4 * t.val, by omega⟩ (Or.inl rfl)
        have h1eq := hnt1 ⟨1 + 4 * t.val, by omega⟩ (Or.inl rfl)
        simp only [y₄, ite_eq_left hex, htE0, hy3_0, h3eq, y₂, hy1_0, h1eq]
        cases x ⟨1 + 4 * t.val, by omega⟩ <;> cases x 0 <;> rfl
      · have hnot : ¬∃ i : Fin (n / 2), toggleEvenEmb n i.succ = ⟨2 + 4 * t.val, by omega⟩ := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          rw [toggleEvenEmb_succ_val] at this; dsimp only at this; omega
        have h3eq := hnt3 ⟨2 + 4 * t.val, by omega⟩ (Or.inr rfl)
        have h1eq := hnt1 ⟨2 + 4 * t.val, by omega⟩ (Or.inr rfl)
        simp only [y₄, ite_eq_right hnot, h3eq, y₂, h1eq]
    have hy4_odd : ∀ (t : Fin (n / 2)),
        y₄ ⟨3 + 4 * t.val, by omega⟩ =
          (if x 0 then x ⟨4 + 4 * t.val, by omega⟩ else x ⟨3 + 4 * t.val, by omega⟩) ∧
        y₄ ⟨4 + 4 * t.val, by omega⟩ =
          (if x 0 then x ⟨3 + 4 * t.val, by omega⟩ else x ⟨4 + 4 * t.val, by omega⟩) := by
      intro t
      have hmem1 : evenCtrlEmb n t ∈ firstLayerEmbs n := by
        by_cases hodd : n % 2 = 1
        · rw [firstLayerEmbs, dite_eq_left hodd]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)
        · rw [firstLayerEmbs, dite_eq_right hodd]
          exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
      have hmem2 : evenCtrlEmb n t ∈ evenCtrlEmbs n :=
        List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
      have h1a := applyCSwaps_of_mem_disjoint_1 _ (firstLayerEmbs_disjoint n) x hmem1
      have h1b := applyCSwaps_of_mem_disjoint_2 _ (firstLayerEmbs_disjoint n) x hmem1
      have h3a := applyCSwaps_of_mem_disjoint_1 _ (evenCtrlEmbs_disjoint n) y₂ hmem2
      have h3b := applyCSwaps_of_mem_disjoint_2 _ (evenCtrlEmbs_disjoint n) y₂ hmem2
      have hnot3 : ¬∃ i : Fin (n / 2), toggleEvenEmb n i.succ = ⟨3 + 4 * t.val, by omega⟩ := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        rw [toggleEvenEmb_succ_val] at this; dsimp only at this; omega
      have hnot4 : ¬∃ i : Fin (n / 2), toggleEvenEmb n i.succ = ⟨4 + 4 * t.val, by omega⟩ := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi
        rw [toggleEvenEmb_succ_val] at this; dsimp only at this; omega
      have hex1 : ∃ i : Fin (n / 2), toggleEvenEmb n i.succ = ⟨1 + 4 * t.val, by omega⟩ :=
        ⟨t, Fin.ext (toggleEvenEmb_succ_val n t)⟩
      have hy1_c : y₁ ⟨1 + 4 * t.val, by omega⟩ = x ⟨1 + 4 * t.val, by omega⟩ := by
        refine applyCSwaps_of_not_target _ x _ fun e he ↦ ?_
        by_cases hodd : n % 2 = 1
        · rw [firstLayerEmbs, dite_eq_left hodd, List.mem_cons] at he
          rcases he with rfl | he'
          · constructor <;>
              (intro h; have := congrArg Fin.val h; rw [leftoverEmb_val] at this
               simp at this; have := t.isLt; omega)
          · rw [evenCtrlEmbs, List.mem_map] at he'; rcases he' with ⟨t', _, rfl⟩
            constructor <;>
              (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this
               simp at this; omega)
        · rw [firstLayerEmbs, dite_eq_right hodd, evenCtrlEmbs, List.mem_map] at he
          rcases he with ⟨t', _, rfl⟩
          constructor <;>
            (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this
             simp at this; omega)
      have hy2_c : y₂ ⟨1 + 4 * t.val, by omega⟩ = (x ⟨1 + 4 * t.val, by omega⟩ ^^ x 0) := by
        simp [y₂, ite_eq_left hex1, htE0, hy1_0, hy1_c]
      have hy2_a : y₂ ⟨3 + 4 * t.val, by omega⟩ = y₁ ⟨3 + 4 * t.val, by omega⟩ := by
        simp [y₂, ite_eq_right hnot3]
      have hy2_b : y₂ ⟨4 + 4 * t.val, by omega⟩ = y₁ ⟨4 + 4 * t.val, by omega⟩ := by
        simp [y₂, ite_eq_right hnot4]
      rw [evenCtrlEmb_0, evenCtrlEmb_1, evenCtrlEmb_2] at h1a h1b h3a h3b
      constructor
      · simp only [y₄, ite_eq_right hnot3]
        change applyCSwaps (evenCtrlEmbs n) y₂ ⟨3 + 4 * t.val, by omega⟩ = _
        rw [h3a, hy2_c, hy2_a, hy2_b]
        change (if (x ⟨1 + 4 * t.val, by omega⟩ ^^ x 0) = true then
            applyCSwaps (firstLayerEmbs n) x ⟨4 + 4 * t.val, by omega⟩
          else applyCSwaps (firstLayerEmbs n) x ⟨3 + 4 * t.val, by omega⟩) = _
        rw [h1a, h1b]
        cases x ⟨1 + 4 * t.val, by omega⟩ <;> cases x 0 <;> simp
      · simp only [y₄, ite_eq_right hnot4]
        change applyCSwaps (evenCtrlEmbs n) y₂ ⟨4 + 4 * t.val, by omega⟩ = _
        rw [h3b, hy2_c, hy2_a, hy2_b]
        change (if (x ⟨1 + 4 * t.val, by omega⟩ ^^ x 0) = true then
            applyCSwaps (firstLayerEmbs n) x ⟨3 + 4 * t.val, by omega⟩
          else applyCSwaps (firstLayerEmbs n) x ⟨4 + 4 * t.val, by omega⟩) = _
        rw [h1a, h1b]
        cases x ⟨1 + 4 * t.val, by omega⟩ <;> cases x 0 <;> simp
    -- Now check all coordinates j of y₈
    funext j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      rw [hy8_0]; simp [swapPairsBit]
    · by_cases hrem : j.val ≤ 4 * (n / 2)
      · let t : Fin (n / 2) := ⟨(j.val - 1) / 4, by omega⟩
        have hmemO : oddCtrlEmb n t ∈ oddCtrlEmbs n :=
          List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
        have h5a := applyCSwaps_of_mem_disjoint_1 _ (oddCtrlEmbs_disjoint n) y₄ hmemO
        have h5b := applyCSwaps_of_mem_disjoint_2 _ (oddCtrlEmbs_disjoint n) y₄ hmemO
        have h7a := applyCSwaps_of_mem_disjoint_1 _ (oddCtrlEmbs_disjoint n) y₆ hmemO
        have h7b := applyCSwaps_of_mem_disjoint_2 _ (oddCtrlEmbs_disjoint n) y₆ hmemO
        rw [oddCtrlEmb_0, oddCtrlEmb_1, oddCtrlEmb_2] at h5a h5b h7a h7b
        have hnotO : ∀ w : Fin (1 + 2 * n), w.val = 3 + 4 * t.val ∨ w.val = 4 + 4 * t.val →
            y₅ w = y₄ w ∧ y₇ w = y₆ w := by
          intro w hw
          constructor <;>
          · refine applyCSwaps_of_not_target _ _ w fun e he ↦ ?_
            rw [oddCtrlEmbs, List.mem_map] at he; rcases he with ⟨t', _, rfl⟩
            constructor <;>
              (intro h; have := congrArg Fin.val h; rw [oddCtrlEmb_val] at this
               simp at this; omega)
        have hexO : ∃ i : Fin (n / 2), toggleOddEmb n i.succ = ⟨3 + 4 * t.val, by omega⟩ :=
          ⟨t, Fin.ext (toggleOddEmb_succ_val n t)⟩
        have hnot1 : ¬∃ i : Fin (n / 2), toggleOddEmb n i.succ = ⟨1 + 4 * t.val, by omega⟩ := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          rw [toggleOddEmb_succ_val] at this; dsimp only at this; omega
        have hnot2 : ¬∃ i : Fin (n / 2), toggleOddEmb n i.succ = ⟨2 + 4 * t.val, by omega⟩ := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          rw [toggleOddEmb_succ_val] at this; dsimp only at this; omega
        have hnot4 : ¬∃ i : Fin (n / 2), toggleOddEmb n i.succ = ⟨4 + 4 * t.val, by omega⟩ := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi
          rw [toggleOddEmb_succ_val] at this; dsimp only at this; omega
        have hy6_c : y₆ ⟨3 + 4 * t.val, by omega⟩ = (y₄ ⟨3 + 4 * t.val, by omega⟩ ^^ x 0) := by
          have h5eq := (hnotO ⟨3 + 4 * t.val, by omega⟩ (Or.inl rfl)).1
          simp [y₆, ite_eq_left hexO, htO0, hy5_0, h5eq]
        have hy6_a : y₆ ⟨1 + 4 * t.val, by omega⟩ = y₅ ⟨1 + 4 * t.val, by omega⟩ := by
          simp [y₆, ite_eq_right hnot1]
        have hy6_b : y₆ ⟨2 + 4 * t.val, by omega⟩ = y₅ ⟨2 + 4 * t.val, by omega⟩ := by
          simp [y₆, ite_eq_right hnot2]
        have hmod4 : (j.val - 1) % 4 = 0 ∨ (j.val - 1) % 4 = 1 ∨
            (j.val - 1) % 4 = 2 ∨ (j.val - 1) % 4 = 3 := by omega
        rcases hmod4 with hm | hm | hm | hm
        · have hj_eq : j = ⟨1 + 4 * t.val, by omega⟩ := Fin.ext (by simp [t]; omega)
          rw [hj_eq]
          simp only [y₈, ite_eq_right hnot1]
          change applyCSwaps (oddCtrlEmbs n) y₆ ⟨1 + 4 * t.val, by omega⟩ = _
          rw [h7a, hy6_c, hy6_a, hy6_b]
          change (if (y₄ ⟨3 + 4 * t.val, by omega⟩ ^^ x 0) = true then
              applyCSwaps (oddCtrlEmbs n) y₄ ⟨2 + 4 * t.val, by omega⟩
            else applyCSwaps (oddCtrlEmbs n) y₄ ⟨1 + 4 * t.val, by omega⟩) = _
          rw [h5a, h5b, (hy4_even t).1, (hy4_even t).2]
          simp only [swapPairsBit]
          have hpos : 0 < 1 + 4 * t.val := by omega
          have hoddj : (1 + 4 * t.val) % 2 = 1 := by omega
          by_cases hx0 : x 0 = true
          · rw [dite_eq_left ⟨hx0, hpos⟩, dite_eq_left hoddj]
            cases y₄ ⟨3 + 4 * t.val, by omega⟩ <;>
              (simp only [hx0, Bool.false_bne, Bool.true_bne, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right (fun h ↦ hx0 h.1)]
            cases y₄ ⟨3 + 4 * t.val, by omega⟩ <;> simp [hx0]
        · have hj_eq : j = ⟨2 + 4 * t.val, by omega⟩ := Fin.ext (by simp [t]; omega)
          rw [hj_eq]
          simp only [y₈, ite_eq_right hnot2]
          change applyCSwaps (oddCtrlEmbs n) y₆ ⟨2 + 4 * t.val, by omega⟩ = _
          rw [h7b, hy6_c, hy6_a, hy6_b]
          change (if (y₄ ⟨3 + 4 * t.val, by omega⟩ ^^ x 0) = true then
              applyCSwaps (oddCtrlEmbs n) y₄ ⟨1 + 4 * t.val, by omega⟩
            else applyCSwaps (oddCtrlEmbs n) y₄ ⟨2 + 4 * t.val, by omega⟩) = _
          rw [h5a, h5b, (hy4_even t).1, (hy4_even t).2]
          simp only [swapPairsBit]
          have hpos : 0 < 2 + 4 * t.val := by omega
          have hevenj : ¬(2 + 4 * t.val) % 2 = 1 := by omega
          by_cases hx0 : x 0 = true
          · rw [dite_eq_left ⟨hx0, hpos⟩, dite_eq_right hevenj]
            cases y₄ ⟨3 + 4 * t.val, by omega⟩ <;>
              (simp only [hx0, Bool.false_bne, Bool.true_bne, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right (fun h ↦ hx0 h.1)]
            cases y₄ ⟨3 + 4 * t.val, by omega⟩ <;> simp [hx0]
        · have hj_eq : j = ⟨3 + 4 * t.val, by omega⟩ := Fin.ext (by simp [t]; omega)
          rw [hj_eq]
          have h7eq := (hnotO ⟨3 + 4 * t.val, by omega⟩ (Or.inl rfl)).2
          simp only [y₈, ite_eq_left hexO, htO0, hy7_0, h7eq, hy6_c]
          have hcan : ((y₄ ⟨3 + 4 * t.val, by omega⟩ ^^ x 0) ^^ x 0) =
              y₄ ⟨3 + 4 * t.val, by omega⟩ := by
            cases y₄ ⟨3 + 4 * t.val, by omega⟩ <;> cases x 0 <;> rfl
          rw [hcan, (hy4_odd t).1]
          simp only [swapPairsBit]
          have hpos : 0 < 3 + 4 * t.val := by omega
          have hoddj : (3 + 4 * t.val) % 2 = 1 := by omega
          by_cases hx0 : x 0 = true
          · rw [ite_eq_left hx0, dite_eq_left ⟨hx0, hpos⟩, dite_eq_left hoddj]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right hx0, dite_eq_right (fun h ↦ hx0 h.1)]
        · have hj_eq : j = ⟨4 + 4 * t.val, by omega⟩ := Fin.ext (by simp [t]; omega)
          rw [hj_eq]
          have h7eq := (hnotO ⟨4 + 4 * t.val, by omega⟩ (Or.inr rfl)).2
          have h5eq := (hnotO ⟨4 + 4 * t.val, by omega⟩ (Or.inr rfl)).1
          simp only [y₈, ite_eq_right hnot4, h7eq, y₆, h5eq, (hy4_odd t).2]
          simp only [swapPairsBit]
          have hpos : 0 < 4 + 4 * t.val := by omega
          have hevenj : ¬(4 + 4 * t.val) % 2 = 1 := by omega
          by_cases hx0 : x 0 = true
          · rw [ite_eq_left hx0, dite_eq_left ⟨hx0, hpos⟩, dite_eq_right hevenj]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right hx0, dite_eq_right (fun h ↦ hx0 h.1)]
      · -- Leftover register 2r when n is odd: j.val ∈ {1 + 4*(n/2), 2 + 4*(n/2)}
        have hodd : n % 2 = 1 := by omega
        have hmemL : leftoverEmb n hodd ∈ firstLayerEmbs n := by
          rw [firstLayerEmbs, dite_eq_left hodd]; exact List.mem_cons_self
        have hstay : ∀ w : Fin (1 + 2 * n), 4 * (n / 2) < w.val → y₈ w = y₁ w := by
          intro w hw
          have hnE : ¬∃ i : Fin (n / 2), toggleEvenEmb n i.succ = w := by
            rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; have := i.isLt
            rw [toggleEvenEmb_succ_val] at hv; omega
          have hnO : ¬∃ i : Fin (n / 2), toggleOddEmb n i.succ = w := by
            rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; have := i.isLt
            rw [toggleOddEmb_succ_val] at hv; omega
          have hs3 : y₃ w = y₂ w := by
            refine applyCSwaps_of_not_target _ y₂ w fun e he ↦ ?_
            rw [evenCtrlEmbs, List.mem_map] at he; rcases he with ⟨t, _, rfl⟩
            have := t.isLt
            constructor <;>
              (intro h; have := congrArg Fin.val h; rw [evenCtrlEmb_val] at this
               simp at this; omega)
          have hs5 : y₅ w = y₄ w := by
            refine applyCSwaps_of_not_target _ y₄ w fun e he ↦ ?_
            rw [oddCtrlEmbs, List.mem_map] at he; rcases he with ⟨t, _, rfl⟩
            have := t.isLt
            constructor <;>
              (intro h; have := congrArg Fin.val h; rw [oddCtrlEmb_val] at this
               simp at this; omega)
          have hs7 : y₇ w = y₆ w := by
            refine applyCSwaps_of_not_target _ y₆ w fun e he ↦ ?_
            rw [oddCtrlEmbs, List.mem_map] at he; rcases he with ⟨t, _, rfl⟩
            have := t.isLt
            constructor <;>
              (intro h; have := congrArg Fin.val h; rw [oddCtrlEmb_val] at this
               simp at this; omega)
          simp only [y₈, y₆, y₄, y₂, ite_eq_right hnO, ite_eq_right hnE, hs7, hs5, hs3]
        rw [hstay j (by omega)]
        have hLa := applyCSwaps_of_mem_disjoint_1 _ (firstLayerEmbs_disjoint n) x hmemL
        have hLb := applyCSwaps_of_mem_disjoint_2 _ (firstLayerEmbs_disjoint n) x hmemL
        rw [leftoverEmb_0, leftoverEmb_1, leftoverEmb_2] at hLa hLb
        have hcases : j.val = 1 + 4 * (n / 2) ∨ j.val = 2 + 4 * (n / 2) := by omega
        rcases hcases with hj1 | hj2
        · have hj_eq : j = ⟨1 + 4 * (n / 2), by omega⟩ := Fin.ext hj1
          rw [hj_eq]
          change applyCSwaps (firstLayerEmbs n) x ⟨1 + 4 * (n / 2), by omega⟩ = _
          rw [hLa]
          simp only [swapPairsBit]
          have hpos : 0 < 1 + 4 * (n / 2) := by omega
          have hoddj : (1 + 4 * (n / 2)) % 2 = 1 := by omega
          change (if x 0 = true then _ else _) = _
          by_cases hx0 : x 0 = true
          · rw [ite_eq_left hx0, dite_eq_left ⟨hx0, hpos⟩, dite_eq_left hoddj]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right hx0, dite_eq_right (fun h ↦ hx0 h.1)]
        · have hj_eq : j = ⟨2 + 4 * (n / 2), by omega⟩ := Fin.ext hj2
          rw [hj_eq]
          change applyCSwaps (firstLayerEmbs n) x ⟨2 + 4 * (n / 2), by omega⟩ = _
          rw [hLb]
          simp only [swapPairsBit]
          have hpos : 0 < 2 + 4 * (n / 2) := by omega
          have hevenj : ¬(2 + 4 * (n / 2)) % 2 = 1 := by omega
          change (if x 0 = true then _ else _) = _
          by_cases hx0 : x 0 = true
          · rw [ite_eq_left hx0, dite_eq_left ⟨hx0, hpos⟩, dite_eq_right hevenj]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [ite_eq_right hx0, dite_eq_right (fun h ↦ hx0 h.1)]


end Papers.arxiv_2004_04170
