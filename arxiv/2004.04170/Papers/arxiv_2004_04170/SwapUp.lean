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

public import Papers.arxiv_2004_04170.ParallelCSwapStar
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ancilla-Free Logarithmic-Depth `SwapUp` and `SwapUp*` Circuits

This module builds and verifies `swapUpCircuit` (Eq. (8), Appendix A.1) and `swapUpStarCircuit`
(§2.2, Appendix A.2) of `arXiv:2004.04170` for arbitrary `n`.

## Main definitions

* `Papers.arxiv_2004_04170.natToBits`: `d`-bit LSB-first binary representation.
* `Papers.arxiv_2004_04170.swapUpPerm`: explicit `Fin n` permutation realized by `SwapUp`.
* `Papers.arxiv_2004_04170.swapUpCircuit`, `swapUpStarCircuit`: `SwapUp` and `SwapUp*`.

## Main results

* `Papers.arxiv_2004_04170.swapUpPerm_zero`: target wire `0` receives qubit `x < n`.
* `Papers.arxiv_2004_04170.swapUpCircuit_eval_ket`: exact Eq. (8) action.
* `Papers.arxiv_2004_04170.swapUpStarCircuit_eq_diag_mul_swapUp`: `SwapUp* = D · SwapUp`.
* `Papers.arxiv_2004_04170.swapUpStarCircuit_tCount`, `swapUpStarCircuit_tDepth`: exact
  `4(n - 1)` `T`-count and `4 ⌈log₂ n⌉` `T`-depth.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### `SwapUp` and `SwapUp*` for arbitrary `n` (Eq. (8), Appendices A.1–A.2) -/

/-- `d`-bit LSB-first binary representation of a natural number `x`: bit `j` is `x.testBit j`. -/
def natToBits (d x : ℕ) : Fin d → Bool :=
  fun j ↦ x.testBit j.val

/-- Number of controlled-SWAPs at level `j` of `SwapUp` on `n` qubits: `min (2^j) (n - 2^j)`. -/
def swapUpCount (n j : ℕ) : ℕ :=
  min (2 ^ j) (n - 2 ^ j)

/-- Sum of `swapUpCount n j` over `j ∈ {0, ..., ⌈log₂ n⌉ - 1}` equals `n - 1` identically
(Appendix A.1, line 402). -/
theorem sum_swapUpCount (n : ℕ) :
    (∑ j ∈ Finset.range (Nat.clog 2 n), swapUpCount n j) = n - 1 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp [swapUpCount]
  · have hge2 : 2 ≤ n := by omega
    have hd_pos : 1 ≤ Nat.clog 2 n := by
      have : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    have hsplit : Finset.range (Nat.clog 2 n) =
        insert (Nat.clog 2 n - 1) (Finset.range (Nat.clog 2 n - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel hd_pos]
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
    have htop : swapUpCount n (Nat.clog 2 n - 1) = n - 2 ^ (Nat.clog 2 n - 1) := by
      rw [swapUpCount]
      have hp2 : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) + 2 ^ (Nat.clog 2 n - 1) := by
        have := Nat.sub_add_cancel hd_pos
        conv_lhs => rw [← this, pow_succ, Nat.mul_two]
      exact min_eq_right (by omega)
    have hlow : ∑ j ∈ Finset.range (Nat.clog 2 n - 1), swapUpCount n j =
        ∑ j ∈ Finset.range (Nat.clog 2 n - 1), 2 ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [swapUpCount]
      have hpow : 2 ^ (j + 1) ≤ 2 ^ (Nat.clog 2 n - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, Nat.mul_two]
      exact min_eq_left (by omega)
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, 2 ^ j) + 1 = 2 ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    rw [htop, hlow]
    have hg := hgeom (Nat.clog 2 n - 1)
    omega

/-- Embedding of level `j < ⌈log₂ n⌉` of `SwapUp` into the `⌈log₂ n⌉ + n` wires:
wire `0` maps to control bit `j`; pairs `(1 + 2i, 2 + 2i)` map to target qubits
`(i, i + 2^j)`. -/
def swapLevelEmb (n j : ℕ) (hj : j < Nat.clog 2 n) :
    Fin (1 + 2 * swapUpCount n j) ↪ Fin (Nat.clog 2 n + n) :=
  ⟨fun w ↦
    if hw : w.val = 0 then ⟨j, by omega⟩
    else if hodd : w.val % 2 = 1 then
      ⟨Nat.clog 2 n + (w.val - 1) / 2, by
        have h1 : (w.val - 1) / 2 < swapUpCount n j := by omega
        have h2 : swapUpCount n j ≤ n - 2 ^ j := min_le_right _ _
        have h3 : swapUpCount n j ≤ n := le_trans h2 (Nat.sub_le n _)
        omega⟩
    else
      ⟨Nat.clog 2 n + (w.val - 1) / 2 + 2 ^ j, by
        have h1 : (w.val - 1) / 2 < swapUpCount n j := by omega
        have h2 : swapUpCount n j ≤ n - 2 ^ j := min_le_right _ _
        omega⟩,
   fun w₁ w₂ heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have hm1 : swapUpCount n j ≤ 2 ^ j := min_le_left _ _
    by_cases h1 : w₁.val = 0 <;> by_cases h2 : w₂.val = 0
    · exact Fin.ext (by omega)
    · by_cases o2 : w₂.val % 2 = 1 <;> simp [h1, h2, o2] at hv <;> omega
    · by_cases o1 : w₁.val % 2 = 1 <;> simp [h1, h2, o1] at hv <;> omega
    · by_cases o1 : w₁.val % 2 = 1 <;> by_cases o2 : w₂.val % 2 = 1
      · simp [h1, h2, o1, o2] at hv; exact Fin.ext (by omega)
      · simp [h1, h2, o1, o2] at hv; omega
      · simp [h1, h2, o1, o2] at hv; omega
      · simp [h1, h2, o1, o2] at hv; exact Fin.ext (by omega)⟩

private lemma swapLevelEmb_val {n j : ℕ} (hj : j < Nat.clog 2 n)
    (w : Fin (1 + 2 * swapUpCount n j)) :
    (swapLevelEmb n j hj w).val =
      if w.val = 0 then j
      else if w.val % 2 = 1 then Nat.clog 2 n + (w.val - 1) / 2
      else Nat.clog 2 n + (w.val - 1) / 2 + 2 ^ j := by
  change (if hw : w.val = 0 then (⟨j, _⟩ : Fin (Nat.clog 2 n + n))
    else if hodd : w.val % 2 = 1 then ⟨Nat.clog 2 n + (w.val - 1) / 2, _⟩
    else ⟨Nat.clog 2 n + (w.val - 1) / 2 + 2 ^ j, _⟩).val = _
  split_ifs <;> rfl

private lemma swapLevelEmb_0 {n j : ℕ} (hj : j < Nat.clog 2 n) :
    swapLevelEmb n j hj 0 = Fin.castAdd n ⟨j, hj⟩ := by
  apply Fin.ext; rw [swapLevelEmb_val]; rfl

/-- Levels `k - 1` down to `0` of `SwapUp` on `⌈log₂ n⌉ + n` qubits. -/
def swapUpPrefix (n : ℕ) : (k : ℕ) → k ≤ Nat.clog 2 n → LayeredCircuit (Nat.clog 2 n + n)
  | 0, _ => LayeredCircuit.empty
  | j + 1, hj =>
    (toggleParallelCSwapCircuit (swapUpCount n j)).mapWires (swapLevelEmb n j (by omega)) ++
      swapUpPrefix n j (by omega)

/-- Ancilla-free logarithmic-depth `SwapUp` circuit of Eq. (8) and Appendix A.1 on
`⌈log₂ n⌉ + n` qubits. -/
def swapUpCircuit (n : ℕ) : LayeredCircuit (Nat.clog 2 n + n) :=
  swapUpPrefix n (Nat.clog 2 n) le_rfl

/-- Levels `k - 1` down to `0` of `SwapUp*` on `⌈log₂ n⌉ + n` qubits. -/
def swapUpStarPrefix (n : ℕ) : (k : ℕ) → k ≤ Nat.clog 2 n → LayeredCircuit (Nat.clog 2 n + n)
  | 0, _ => LayeredCircuit.empty
  | j + 1, hj =>
    (parallelCSwapStarCircuit (swapUpCount n j)).mapWires (swapLevelEmb n j (by omega)) ++
      swapUpStarPrefix n j (by omega)

/-- Ancilla-free phase-incorrect `SwapUp*` circuit of §2.2 and Appendix A.2 on
`⌈log₂ n⌉ + n` qubits. -/
def swapUpStarCircuit (n : ℕ) : LayeredCircuit (Nat.clog 2 n + n) :=
  swapUpStarPrefix n (Nat.clog 2 n) le_rfl

/-- Target-register involution at level `j` of `SwapUp`: when `b = true`, swaps `i` with
`i + 2^j` for `i < swapUpCount n j`. -/
def swapLevelPerm (n j : ℕ) (b : Bool) : Equiv.Perm (Fin n) :=
  if b then
    Function.Involutive.toPerm
      (fun y : Fin n ↦
        if h1 : y.val < swapUpCount n j then
          ⟨y.val + 2 ^ j, by
            have := min_le_right (2 ^ j) (n - 2 ^ j)
            rw [swapUpCount] at h1; omega⟩
        else if h2 : 2 ^ j ≤ y.val ∧ y.val < swapUpCount n j + 2 ^ j then
          ⟨y.val - 2 ^ j, by omega⟩
        else y)
      (fun y ↦ by
        dsimp only
        have hm1 : swapUpCount n j ≤ 2 ^ j := min_le_left _ _
        by_cases h1 : y.val < swapUpCount n j
        · rw [dite_eq_left h1]
          have h1' : ¬y.val + 2 ^ j < swapUpCount n j := by omega
          have h2' : 2 ^ j ≤ y.val + 2 ^ j ∧ y.val + 2 ^ j < swapUpCount n j + 2 ^ j := by omega
          rw [dite_eq_right h1', dite_eq_left h2']
          exact Fin.ext (by dsimp only; omega)
        · rw [dite_eq_right h1]
          by_cases h2 : 2 ^ j ≤ y.val ∧ y.val < swapUpCount n j + 2 ^ j
          · rw [dite_eq_left h2]
            have h1' : y.val - 2 ^ j < swapUpCount n j := by omega
            rw [dite_eq_left h1']
            exact Fin.ext (by dsimp only; omega)
          · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2])
  else Equiv.refl (Fin n)

private lemma swapLevelPerm_true (n j : ℕ) (y : Fin n) :
    swapLevelPerm n j true y =
      if h1 : y.val < swapUpCount n j then
        ⟨y.val + 2 ^ j, by
          have := min_le_right (2 ^ j) (n - 2 ^ j)
          rw [swapUpCount] at h1; omega⟩
      else if h2 : 2 ^ j ≤ y.val ∧ y.val < swapUpCount n j + 2 ^ j then
        ⟨y.val - 2 ^ j, by omega⟩
      else y := rfl

private lemma swapLevelPerm_false (n j : ℕ) (y : Fin n) :
    swapLevelPerm n j false y = y := rfl

/-- Composite permutation on `Fin n` for levels `k - 1` down to `0` of `SwapUp`. -/
def swapUpPrefixPerm (n : ℕ) (ctrl : Fin (Nat.clog 2 n) → Bool) :
    (k : ℕ) → k ≤ Nat.clog 2 n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin n)
  | j + 1, hj =>
    (swapUpPrefixPerm n ctrl j (by omega)).trans (swapLevelPerm n j (ctrl ⟨j, by omega⟩))

/-- Explicit permutation `σ` of `Fin n` realized by `swapUpCircuit n` (Eq. (8)). -/
def swapUpPerm (n : ℕ) (ctrl : Fin (Nat.clog 2 n) → Bool) : Equiv.Perm (Fin n) :=
  swapUpPrefixPerm n ctrl (Nat.clog 2 n) le_rfl

private lemma swapUpPrefixPerm_zero (n x k : ℕ) (_hx : x < n) (hk : k ≤ Nat.clog 2 n)
    (hmod : x % 2 ^ k < n) :
    swapUpPrefixPerm n (natToBits (Nat.clog 2 n) x) k hk ⟨0, by omega⟩ =
      ⟨x % 2 ^ k, hmod⟩ := by
  induction k with
  | zero =>
    apply Fin.ext; simp [swapUpPrefixPerm, Nat.mod_one]
  | succ j ih =>
    have hmod_eq : x % 2 ^ (j + 1) = 2 ^ j * ((x / 2 ^ j) % 2) + x % 2 ^ j := by
      have hq := Nat.div_add_mod (x / 2 ^ j) 2
      have hdiv := Nat.div_add_mod x (2 ^ j)
      have hp2 : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
      have hx' : x = 2 ^ (j + 1) * ((x / 2 ^ j) / 2) +
          (2 ^ j * ((x / 2 ^ j) % 2) + x % 2 ^ j) := by
        rw [hp2, mul_assoc, ← add_assoc, ← mul_add, hq, hdiv]
      have hlt : 2 ^ j * ((x / 2 ^ j) % 2) + x % 2 ^ j < 2 ^ (j + 1) := by
        have h1 := Nat.mod_lt x (show 0 < 2 ^ j by positivity)
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h0 | h1'
        · rw [h0, hp2]; omega
        · rw [h1', hp2]; omega
      conv_lhs => rw [hx']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hlow : x % 2 ^ j < n := by omega
    rw [swapUpPrefixPerm, Equiv.trans_apply, ih (by omega) hlow]
    have hbit : natToBits (Nat.clog 2 n) x ⟨j, by omega⟩ = ((x / 2 ^ j) % 2 == 1) := by
      simp only [natToBits, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h0 | h1
    · rw [h0]
      change swapLevelPerm n j false ⟨x % 2 ^ j, hlow⟩ = ⟨x % 2 ^ (j + 1), hmod⟩
      rw [swapLevelPerm_false]
      exact Fin.ext (by dsimp only; rw [hmod_eq, h0]; omega)
    · rw [h1]
      change swapLevelPerm n j true ⟨x % 2 ^ j, hlow⟩ = ⟨x % 2 ^ (j + 1), hmod⟩
      rw [swapLevelPerm_true]
      have hlt_cnt : x % 2 ^ j < swapUpCount n j := by
        rw [swapUpCount]
        have hlt1 : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (by positivity)
        have hlt2 : x % 2 ^ j < n - 2 ^ j := by rw [hmod_eq, h1] at hmod; omega
        exact lt_min hlt1 hlt2
      rw [dite_eq_left hlt_cnt]
      exact Fin.ext (by dsimp only; rw [hmod_eq, h1]; omega)

/-- Key `SwapUp` property (Eq. (8)): for any `x < n`, `swapUpPerm n (natToBits ⌈log₂ n⌉ x)` maps
wire `0` to `x` (so target wire `0` receives the state of qubit `x`). -/
theorem swapUpPerm_zero {n x : ℕ} (hx : x < n) :
    swapUpPerm n (natToBits (Nat.clog 2 n) x) ⟨0, by omega⟩ = ⟨x, hx⟩ := by
  have hmod : x % 2 ^ Nat.clog 2 n = x :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le hx (Nat.le_pow_clog (by omega) n))
  have h := swapUpPrefixPerm_zero n x (Nat.clog 2 n) hx le_rfl (hmod.symm ▸ hx)
  rw [swapUpPerm, h]
  exact Fin.ext hmod

private lemma eval_swapLevel_toggle {n j : ℕ} (hj : j < Nat.clog 2 n)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) :
    ((toggleParallelCSwapCircuit (swapUpCount n j)).mapWires (swapLevelEmb n j hj)).eval
      (ket (Fin.append ctrl φ)) =
      ket (Fin.append ctrl (φ ∘ swapLevelPerm n j (ctrl ⟨j, hj⟩))) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, ket_apply]
  have hmat : (toggleParallelCSwapCircuit (swapUpCount n j)).matrix.1
      (y ∘ swapLevelEmb n j hj) (Fin.append ctrl φ ∘ swapLevelEmb n j hj) =
      if y ∘ swapLevelEmb n j hj =
          swapPairsBit (swapUpCount n j) (Fin.append ctrl φ ∘ swapLevelEmb n j hj)
      then 1 else 0 := by
    have h := congrArg (fun ψ : Qubits (1 + 2 * swapUpCount n j) ↦
        ψ.ofLp (y ∘ swapLevelEmb n j hj))
      (toggleParallelCSwapCircuit_eval_ket (swapUpCount n j)
        (Fin.append ctrl φ ∘ swapLevelEmb n j hj))
    rw [LayeredCircuit.eval_ket_apply, ket_apply] at h
    exact h
  rw [hmat]
  have hemb0 : Fin.append ctrl φ (swapLevelEmb n j hj 0) = ctrl ⟨j, hj⟩ := by
    rw [swapLevelEmb_0, Fin.append_left]
  have hm1 : swapUpCount n j ≤ 2 ^ j := min_le_left _ _
  have hm2 : swapUpCount n j ≤ n - 2 ^ j := min_le_right _ _
  have hiff : (AgreeOff (swapLevelEmb n j hj) y (Fin.append ctrl φ) ∧
      y ∘ swapLevelEmb n j hj =
        swapPairsBit (swapUpCount n j) (Fin.append ctrl φ ∘ swapLevelEmb n j hj)) ↔
      y = Fin.append ctrl (φ ∘ swapLevelPerm n j (ctrl ⟨j, hj⟩)) := by
    constructor
    · intro ⟨hA, hB⟩; funext w
      by_cases hw : w.val < Nat.clog 2 n
      · have hw_eq : w = Fin.castAdd n ⟨w.val, hw⟩ := Fin.ext rfl
        rw [hw_eq, Fin.append_left]
        by_cases hwj : w.val = j
        · have h0 := congrFun hB 0
          have hwf : (⟨w.val, hw⟩ : Fin (Nat.clog 2 n)) = ⟨j, hj⟩ := Fin.ext hwj
          have hw0 : Fin.castAdd n ⟨w.val, hw⟩ = swapLevelEmb n j hj 0 := by
            rw [hwf, swapLevelEmb_0]
          rw [hw0, hwf]
          simpa [Function.comp_apply, hemb0] using h0
        · have hnot : ∀ i, swapLevelEmb n j hj i ≠ Fin.castAdd n ⟨w.val, hw⟩ := by
            intro i hi; have hv := congrArg Fin.val hi
            rw [swapLevelEmb_val] at hv
            dsimp only [Fin.val_castAdd] at hv
            split_ifs at hv <;> omega
          have h := hA (Fin.castAdd n ⟨w.val, hw⟩) hnot
          rwa [Fin.append_left] at h
      · let y₀ : Fin n := ⟨w.val - Nat.clog 2 n, by omega⟩
        have hw_eq : w = Fin.natAdd (Nat.clog 2 n) y₀ := Fin.ext (by simp [y₀]; omega)
        rw [hw_eq, Fin.append_right]
        by_cases h1 : y₀.val < swapUpCount n j
        · let idx : Fin (1 + 2 * swapUpCount n j) := ⟨1 + 2 * y₀.val, by omega⟩
          have hidx_emb : swapLevelEmb n j hj idx = Fin.natAdd (Nat.clog 2 n) y₀ := by
            apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
            dsimp only [idx]
            have hne0 : ¬1 + 2 * y₀.val = 0 := by omega
            have hodd : (1 + 2 * y₀.val) % 2 = 1 := by omega
            rw [ite_eq_right hne0, ite_eq_left hodd]; omega
          have hi := congrFun hB idx
          rw [Function.comp_apply, hidx_emb] at hi
          have hodd : idx.val % 2 = 1 := by dsimp only [idx]; omega
          cases hc : ctrl ⟨j, hj⟩
          · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = false := by
              rw [Function.comp_apply, hemb0]; exact hc
            rw [hi, swapPairsBit_of_ctrl_false _ _ hc0, Function.comp_apply, hidx_emb,
              Fin.append_right]
            simp only [Function.comp_apply, swapLevelPerm_false]
          · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = true := by
              rw [Function.comp_apply, hemb0]; exact hc
            rw [hi, swapPairsBit_of_ctrl_true_odd _ _ hc0 idx hodd, Function.comp_apply]
            simp only [Function.comp_apply, swapLevelPerm_true]
            have hnxt : swapLevelEmb n j hj ⟨idx.val + 1, by omega⟩ =
                Fin.natAdd (Nat.clog 2 n) ⟨y₀.val + 2 ^ j, by omega⟩ := by
              apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
              dsimp only [idx]
              have hne0 : ¬1 + 2 * y₀.val + 1 = 0 := by omega
              have heven : ¬(1 + 2 * y₀.val + 1) % 2 = 1 := by omega
              rw [ite_eq_right hne0, ite_eq_right heven]; omega
            rw [hnxt, Fin.append_right, dite_eq_left h1]
        · by_cases h2 : 2 ^ j ≤ y₀.val ∧ y₀.val < swapUpCount n j + 2 ^ j
          · let idx : Fin (1 + 2 * swapUpCount n j) := ⟨2 + 2 * (y₀.val - 2 ^ j), by omega⟩
            have hidx_emb : swapLevelEmb n j hj idx = Fin.natAdd (Nat.clog 2 n) y₀ := by
              apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
              dsimp only [idx]
              have hne0 : ¬2 + 2 * (y₀.val - 2 ^ j) = 0 := by omega
              have heven : ¬(2 + 2 * (y₀.val - 2 ^ j)) % 2 = 1 := by omega
              rw [ite_eq_right hne0, ite_eq_right heven]; omega
            have hi := congrFun hB idx
            rw [Function.comp_apply, hidx_emb] at hi
            have hpos : 0 < idx.val := by dsimp only [idx]; omega
            have heven : idx.val % 2 ≠ 1 := by dsimp only [idx]; omega
            cases hc : ctrl ⟨j, hj⟩
            · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = false := by
                rw [Function.comp_apply, hemb0]; exact hc
              rw [hi, swapPairsBit_of_ctrl_false _ _ hc0, Function.comp_apply, hidx_emb,
                Fin.append_right]
              simp only [Function.comp_apply, swapLevelPerm_false]
            · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = true := by
                rw [Function.comp_apply, hemb0]; exact hc
              rw [hi, swapPairsBit_of_ctrl_true_even _ _ hc0 idx hpos heven, Function.comp_apply]
              simp only [Function.comp_apply, swapLevelPerm_true]
              have hprv : swapLevelEmb n j hj ⟨idx.val - 1, by omega⟩ =
                  Fin.natAdd (Nat.clog 2 n) ⟨y₀.val - 2 ^ j, by omega⟩ := by
                apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
                dsimp only [idx]
                have hne0 : ¬2 + 2 * (y₀.val - 2 ^ j) - 1 = 0 := by omega
                have hodd : (2 + 2 * (y₀.val - 2 ^ j) - 1) % 2 = 1 := by omega
                rw [ite_eq_right hne0, ite_eq_left hodd]; omega
              rw [hprv, Fin.append_right, dite_eq_right h1, dite_eq_left h2]
          · have hnot : ∀ i, swapLevelEmb n j hj i ≠ Fin.natAdd (Nat.clog 2 n) y₀ := by
              intro i hi; have hv := congrArg Fin.val hi
              rw [swapLevelEmb_val, Fin.val_natAdd] at hv
              split_ifs at hv <;> omega
            have h := hA (Fin.natAdd (Nat.clog 2 n) y₀) hnot
            rw [h, Fin.append_right]
            by_cases hc : ctrl ⟨j, hj⟩ = true
            · rw [hc, Function.comp_apply, swapLevelPerm_true, dite_eq_right h1, dite_eq_right h2]
            · have hcf : ctrl ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hc
              rw [hcf, Function.comp_apply, swapLevelPerm_false]
    · intro h; subst h
      refine ⟨fun w hw ↦ ?_, funext fun i ↦ ?_⟩
      · by_cases hlt : w.val < Nat.clog 2 n
        · have hw_eq : w = Fin.castAdd n ⟨w.val, hlt⟩ := Fin.ext rfl
          rw [hw_eq, Fin.append_left, Fin.append_left]
        · let y₀ : Fin n := ⟨w.val - Nat.clog 2 n, by omega⟩
          have hw_eq : w = Fin.natAdd (Nat.clog 2 n) y₀ := Fin.ext (by simp [y₀]; omega)
          rw [hw_eq, Fin.append_right, Fin.append_right]
          have h1 : ¬y₀.val < swapUpCount n j := by
            intro h1
            apply hw ⟨1 + 2 * y₀.val, by omega⟩
            apply Fin.ext; rw [swapLevelEmb_val]
            dsimp only [y₀]
            have hne0 : ¬1 + 2 * (w.val - Nat.clog 2 n) = 0 := by omega
            have hodd : (1 + 2 * (w.val - Nat.clog 2 n)) % 2 = 1 := by omega
            rw [ite_eq_right hne0, ite_eq_left hodd]; omega
          have h2 : ¬(2 ^ j ≤ y₀.val ∧ y₀.val < swapUpCount n j + 2 ^ j) := by
            intro h2
            apply hw ⟨2 + 2 * (y₀.val - 2 ^ j), by omega⟩
            apply Fin.ext; rw [swapLevelEmb_val]
            dsimp only [y₀] at h2 ⊢
            have hne0 : ¬2 + 2 * (w.val - Nat.clog 2 n - 2 ^ j) = 0 := by omega
            have heven : ¬(2 + 2 * (w.val - Nat.clog 2 n - 2 ^ j)) % 2 = 1 := by omega
            rw [ite_eq_right hne0, ite_eq_right heven]; omega
          by_cases hc : ctrl ⟨j, hj⟩ = true
          · rw [hc, Function.comp_apply, swapLevelPerm_true, dite_eq_right h1, dite_eq_right h2]
          · have hcf : ctrl ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hc
            rw [hcf, Function.comp_apply, swapLevelPerm_false]
      · by_cases hi0 : i.val = 0
        · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
          simp only [Function.comp_apply, swapLevelEmb_0, swapPairsBit_zero, Fin.append_left]
        · by_cases hio : i.val % 2 = 1
          · let k := (i.val - 1) / 2
            have hk : k < swapUpCount n j := by omega
            have he_i : swapLevelEmb n j hj i =
                Fin.natAdd (Nat.clog 2 n) ⟨k, by omega⟩ := by
              apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
              rw [ite_eq_right hi0, ite_eq_left hio]
            have he_nxt : swapLevelEmb n j hj ⟨i.val + 1, by omega⟩ =
                Fin.natAdd (Nat.clog 2 n) ⟨k + 2 ^ j, by omega⟩ := by
              apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
              dsimp only
              have hne0 : ¬i.val + 1 = 0 := by omega
              have heven : ¬(i.val + 1) % 2 = 1 := by omega
              rw [ite_eq_right hne0, ite_eq_right heven]; omega
            cases hc : ctrl ⟨j, hj⟩
            · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = false := by
                rw [Function.comp_apply, hemb0]; exact hc
              rw [swapPairsBit_of_ctrl_false _ _ hc0 i]
              simp only [Function.comp_apply, he_i, Fin.append_right, swapLevelPerm_false]
            · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = true := by
                rw [Function.comp_apply, hemb0]; exact hc
              rw [swapPairsBit_of_ctrl_true_odd _ _ hc0 i hio]
              simp only [Function.comp_apply, he_i, he_nxt, Fin.append_right, swapLevelPerm_true,
                dite_eq_left hk]
          · let k := (i.val - 1) / 2
            have hk : k < swapUpCount n j := by omega
            have he_i : swapLevelEmb n j hj i =
                Fin.natAdd (Nat.clog 2 n) ⟨k + 2 ^ j, by omega⟩ := by
              apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
              rw [ite_eq_right hi0, ite_eq_right hio]; dsimp only [k]; omega
            have he_prv : swapLevelEmb n j hj ⟨i.val - 1, by omega⟩ =
                Fin.natAdd (Nat.clog 2 n) ⟨k, by omega⟩ := by
              apply Fin.ext; rw [swapLevelEmb_val, Fin.val_natAdd]
              dsimp only
              have hne0 : ¬i.val - 1 = 0 := by omega
              have hodd : (i.val - 1) % 2 = 1 := by omega
              rw [ite_eq_right hne0, ite_eq_left hodd]; omega
            cases hc : ctrl ⟨j, hj⟩
            · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = false := by
                rw [Function.comp_apply, hemb0]; exact hc
              rw [swapPairsBit_of_ctrl_false _ _ hc0 i]
              simp only [Function.comp_apply, he_i, Fin.append_right, swapLevelPerm_false]
            · have hc0 : (Fin.append ctrl φ ∘ swapLevelEmb n j hj) 0 = true := by
                rw [Function.comp_apply, hemb0]; exact hc
              rw [swapPairsBit_of_ctrl_true_even _ _ hc0 i (by omega) hio]
              simp only [Function.comp_apply, he_i, he_prv, Fin.append_right, swapLevelPerm_true]
              have hnot1 : ¬k + 2 ^ j < swapUpCount n j := by omega
              have h2 : 2 ^ j ≤ k + 2 ^ j ∧ k + 2 ^ j < swapUpCount n j + 2 ^ j := by omega
              rw [dite_eq_right hnot1, dite_eq_left h2]
              congr 1; exact Fin.ext (by dsimp only; omega)
  rw [← ite_and, if_congr hiff rfl rfl]

private lemma swapUpPrefix_eval_ket (n k : ℕ) (hk : k ≤ Nat.clog 2 n)
    (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) :
    (swapUpPrefix n k hk).eval (ket (Fin.append ctrl φ)) =
      ket (Fin.append ctrl (φ ∘ swapUpPrefixPerm n ctrl k hk)) := by
  induction k generalizing φ with
  | zero =>
    simp [swapUpPrefix, swapUpPrefixPerm]
  | succ j ih =>
    rw [swapUpPrefix, LayeredCircuit.eval_append, eval_swapLevel_toggle, ih (by omega)]
    rfl

/-- Exact Eq. (8) evaluation theorem for `swapUpCircuit n`:
`|ctrl⟩ ⊗ |φ⟩ ↦ |ctrl⟩ ⊗ |φ ∘ swapUpPerm n ctrl⟩`, where for `ctrl = natToBits ⌈log₂ n⌉ x`
(`x < n`), wire `0` of the target register holds `φ x`. -/
theorem swapUpCircuit_eval_ket (n : ℕ) (ctrl : Fin (Nat.clog 2 n) → Bool) (φ : Fin n → Bool) :
    (swapUpCircuit n).eval (ket (Fin.append ctrl φ)) =
      ket (Fin.append ctrl (φ ∘ swapUpPerm n ctrl)) :=
  swapUpPrefix_eval_ket n (Nat.clog 2 n) le_rfl ctrl φ

private lemma eval_swapLevel_star {n j : ℕ} (hj : j < Nat.clog 2 n)
    (z : Fin (Nat.clog 2 n + n) → Bool) :
    ((parallelCSwapStarCircuit (swapUpCount n j)).mapWires (swapLevelEmb n j hj)).eval (ket z) =
      parallelCSwapStarPhase (swapUpCount n j) (z ∘ swapLevelEmb n j hj) •
        ((toggleParallelCSwapCircuit (swapUpCount n j)).mapWires (swapLevelEmb n j hj)).eval
          (ket z) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
  have h1 := congrArg (fun ψ : Qubits (1 + 2 * swapUpCount n j) ↦
      ψ.ofLp (y ∘ swapLevelEmb n j hj))
    (parallelCSwapStarCircuit_eval_ket (swapUpCount n j) (z ∘ swapLevelEmb n j hj))
  have h2 := congrArg (fun ψ : Qubits (1 + 2 * swapUpCount n j) ↦
      ψ.ofLp (y ∘ swapLevelEmb n j hj))
    (toggleParallelCSwapCircuit_eval_ket (swapUpCount n j) (z ∘ swapLevelEmb n j hj))
  rw [LayeredCircuit.eval_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [LayeredCircuit.eval_ket_apply] at h2
  rw [h1, h2]
  split_ifs <;> simp

/-- Exact §2.2 / Appendix A.2 sign relation: `swapUpStarCircuit n` differs from `swapUpCircuit n`
on every computational basis state solely by a `±1` sign. -/
theorem swapUpStarCircuit_eval_ket_sign (n : ℕ) :
    ∃ s : (Fin (Nat.clog 2 n + n) → Bool) → ℂ,
      (∀ z, s z = 1 ∨ s z = -1) ∧
      ∀ z, (swapUpStarCircuit n).eval (ket z) = s z • (swapUpCircuit n).eval (ket z) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ Nat.clog 2 n),
      ∃ s : (Fin (Nat.clog 2 n + n) → Bool) → ℂ,
        (∀ z, s z = 1 ∨ s z = -1) ∧
        ∀ z, (swapUpStarPrefix n k hk).eval (ket z) = s z • (swapUpPrefix n k hk).eval (ket z) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun z ↦ by simp [swapUpStarPrefix, swapUpPrefix]⟩
    | succ j ih =>
      intro hj
      obtain ⟨s', hs'_pm, hs'_eq⟩ := ih (by omega)
      let f : (Fin (Nat.clog 2 n + n) → Bool) → (Fin (Nat.clog 2 n + n) → Bool) :=
        fun z ↦
          let ctrl : Fin (Nat.clog 2 n) → Bool := fun i ↦ z (Fin.castAdd n i)
          let φ : Fin n → Bool := fun i ↦ z (Fin.natAdd (Nat.clog 2 n) i)
          Fin.append ctrl (φ ∘ swapLevelPerm n j (ctrl ⟨j, by omega⟩))
      have hf_eq : ∀ z,
          ((toggleParallelCSwapCircuit (swapUpCount n j)).mapWires
            (swapLevelEmb n j (by omega))).eval (ket z) = ket (f z) := by
        intro z
        have hz : z = Fin.append (fun i ↦ z (Fin.castAdd n i))
            (fun i ↦ z (Fin.natAdd (Nat.clog 2 n) i)) := by
          funext w
          by_cases hw : w.val < Nat.clog 2 n
          · have : w = Fin.castAdd n ⟨w.val, hw⟩ := Fin.ext rfl
            rw [this, Fin.append_left]
          · have : w = Fin.natAdd (Nat.clog 2 n) ⟨w.val - Nat.clog 2 n, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this, Fin.append_right]
        conv_lhs => rw [hz]
        exact eval_swapLevel_toggle (by omega) _ _
      refine ⟨fun z ↦
        s' (f z) * parallelCSwapStarPhase (swapUpCount n j) (z ∘ swapLevelEmb n j (by omega)),
        fun z ↦ ?_, fun z ↦ ?_⟩
      · rcases hs'_pm (f z) with h1 | h1 <;>
          rcases parallelCSwapStarPhase_eq_pm_one (swapUpCount n j)
            (z ∘ swapLevelEmb n j (by omega)) with h2 | h2 <;>
          simp [h1, h2]
      · rw [swapUpStarPrefix, swapUpPrefix, LayeredCircuit.eval_append, LayeredCircuit.eval_append,
          eval_swapLevel_star, map_smul, hf_eq, hs'_eq, smul_smul, mul_comm]
  exact haux (Nat.clog 2 n) le_rfl

/-- §2.2 matrix factorization `SwapUp* = D · SwapUp`, where `D` is a computational-basis diagonal
unitary with entries `±1`. -/
theorem swapUpStarCircuit_eq_diag_mul_swapUp (n : ℕ) :
    ∃ (d : (Fin (Nat.clog 2 n + n) → Bool) → ℂ)
      (D : unitaryGroup (Fin (Nat.clog 2 n + n) → Bool) ℂ),
      (∀ z, d z = 1 ∨ d z = -1) ∧
      (∀ y x, D.1 y x = if y = x then d x else 0) ∧
      (swapUpStarCircuit n).matrix = D * (swapUpCircuit n).matrix := by
  obtain ⟨s, hs_pm, hs_eq⟩ := swapUpStarCircuit_eval_ket_sign n
  let perm : (Fin (Nat.clog 2 n + n) → Bool) → (Fin (Nat.clog 2 n + n) → Bool) :=
    fun z ↦
      let ctrl : Fin (Nat.clog 2 n) → Bool := fun i ↦ z (Fin.castAdd n i)
      let φ : Fin n → Bool := fun i ↦ z (Fin.natAdd (Nat.clog 2 n) i)
      Fin.append ctrl (φ ∘ swapUpPerm n ctrl)
  have hperm : ∀ z, (swapUpCircuit n).eval (ket z) = ket (perm z) := by
    intro z
    have hz : z = Fin.append (fun i ↦ z (Fin.castAdd n i))
        (fun i ↦ z (Fin.natAdd (Nat.clog 2 n) i)) := by
      funext w
      by_cases hw : w.val < Nat.clog 2 n
      · have : w = Fin.castAdd n ⟨w.val, hw⟩ := Fin.ext rfl
        rw [this, Fin.append_left]
      · have : w = Fin.natAdd (Nat.clog 2 n) ⟨w.val - Nat.clog 2 n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.append_right]
    conv_lhs => rw [hz]
    exact swapUpCircuit_eval_ket n _ _
  have hsurj : Function.Surjective perm := surjective_of_eval_ket (swapUpCircuit n) perm hperm
  let invPerm := Function.surjInv hsurj
  let d : (Fin (Nat.clog 2 n + n) → Bool) → ℂ := fun y ↦ s (invPerm y)
  have hd_pm : ∀ y, d y = 1 ∨ d y = -1 := fun y ↦ hs_pm (invPerm y)
  have hD_unit : (Matrix.diagonal d) ∈ unitaryGroup (Fin (Nat.clog 2 n + n) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · subst hyx
        rcases hd_pm y with h | h <;> simp [h]
      · simp [hyx]
    · intro z _ hzx; simp [hzx.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  refine ⟨d, ⟨Matrix.diagonal d, hD_unit⟩, hd_pm, fun y x ↦ ?_, ?_⟩
  · by_cases h : y = x
    · subst h; simp
    · simp [h]
  apply LayeredCircuit.matrix_eq_of_eval_ket
  intro z
  rw [hs_eq, hperm]
  have hinv : invPerm (perm z) = z := by
    have hinj : Function.Injective perm := Finite.injective_iff_surjective.mpr hsurj
    exact hinj (Function.surjInv_eq hsurj (perm z))
  have hd_val : d (perm z) = s z := by simp only [d, hinv]
  ext y
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, unitaryEquiv_apply]
  change (s z * if y = perm z then 1 else 0) =
    ((Matrix.diagonal d * (swapUpCircuit n).matrix.1) *ᵥ (ket z).ofLp) y
  rw [← Matrix.mulVec_mulVec]
  have hstep : ((swapUpCircuit n).matrix.1 *ᵥ (ket z).ofLp) = (ket (perm z)).ofLp := by
    have h := hperm z
    rw [LayeredCircuit.eval_eq_unitaryEquiv] at h
    exact congrArg WithLp.ofLp h
  rw [hstep, Matrix.mulVec_diagonal]
  simp only [ket_apply, mul_ite, mul_one, mul_zero]
  by_cases hy : y = perm z
  · subst hy; simp [hd_val]
  · simp [hy]

/-! ### Complexity theorems for `SwapUp` and `SwapUp*` (Appendices A.1–A.2) -/

private lemma swapUpPrefix_tCount_le (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpPrefix n k hk).tCount ≤ 14 * ∑ j ∈ Finset.range k, swapUpCount n j := by
  induction k with
  | zero => simp [swapUpPrefix]
  | succ j ih =>
    simp only [swapUpPrefix, LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      Finset.sum_range_succ]
    have h1 := toggleParallelCSwapCircuit_tCount_le (swapUpCount n j)
    have h2 := ih (by omega)
    omega

/-- Appendix A.1: `swapUpCircuit n` has `T`-count at most `14(n - 1)`. -/
theorem swapUpCircuit_tCount_le (n : ℕ) : (swapUpCircuit n).tCount ≤ 14 * (n - 1) := by
  simpa [swapUpCircuit, sum_swapUpCount] using swapUpPrefix_tCount_le n (Nat.clog 2 n) le_rfl

private lemma swapUpPrefix_tDepth_le (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpPrefix n k hk).tDepth ≤ 16 * k := by
  induction k with
  | zero => simp [swapUpPrefix]
  | succ j ih =>
    simp only [swapUpPrefix, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_mapWires]
    have h1 := toggleParallelCSwapCircuit_tDepth_le (swapUpCount n j)
    have h2 := ih (by omega)
    omega

/-- Appendix A.1: `swapUpCircuit n` has `T`-depth at most `16 ⌈log₂ n⌉`. -/
theorem swapUpCircuit_tDepth_le (n : ℕ) : (swapUpCircuit n).tDepth ≤ 16 * Nat.clog 2 n :=
  swapUpPrefix_tDepth_le n (Nat.clog 2 n) le_rfl

private lemma swapUpPrefix_cliffordCount_le (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpPrefix n k hk).cliffordCount ≤ 24 * ∑ j ∈ Finset.range k, swapUpCount n j := by
  induction k with
  | zero => simp [swapUpPrefix]
  | succ j ih =>
    simp only [swapUpPrefix, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, Finset.sum_range_succ]
    have h1 := toggleParallelCSwapCircuit_cliffordCount_le (swapUpCount n j)
    have h2 := ih (by omega)
    omega

/-- Appendix A.1: `swapUpCircuit n` has Clifford-count at most `24(n - 1)`. -/
theorem swapUpCircuit_cliffordCount_le (n : ℕ) :
    (swapUpCircuit n).cliffordCount ≤ 24 * (n - 1) := by
  simpa [swapUpCircuit, sum_swapUpCount] using
    swapUpPrefix_cliffordCount_le n (Nat.clog 2 n) le_rfl

private lemma swapUpPrefix_cliffordDepth_le (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpPrefix n k hk).cliffordDepth ≤ (44 + 8 * Nat.clog 2 n) * k := by
  induction k with
  | zero => simp [swapUpPrefix]
  | succ j ih =>
    simp only [swapUpPrefix, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires]
    have h1 := toggleParallelCSwapCircuit_cliffordDepth_le (swapUpCount n j)
    have hlog : Nat.clog 2 (swapUpCount n j) ≤ Nat.clog 2 n := by
      refine Nat.clog_mono_right 2 ?_
      exact le_trans (min_le_right _ _) (Nat.sub_le n _)
    have h2 := ih (by omega)
    nlinarith

/-- Appendix A.1: `swapUpCircuit n` has Clifford-depth `O(log² n)`
(explicitly `≤ (44 + 8 ⌈log₂ n⌉) ⌈log₂ n⌉`). -/
theorem swapUpCircuit_cliffordDepth_le (n : ℕ) :
    (swapUpCircuit n).cliffordDepth ≤ (44 + 8 * Nat.clog 2 n) * Nat.clog 2 n :=
  swapUpPrefix_cliffordDepth_le n (Nat.clog 2 n) le_rfl

private lemma swapUpStarPrefix_tCount (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpStarPrefix n k hk).tCount = 4 * ∑ j ∈ Finset.range k, swapUpCount n j := by
  induction k with
  | zero => simp [swapUpStarPrefix]
  | succ j ih =>
    simp only [swapUpStarPrefix, LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires,
      parallelCSwapStarCircuit_tCount, ih (by omega), Finset.sum_range_succ]
    ring

/-- Appendix A.2 / §2.2: `swapUpStarCircuit n` has exact `T`-count `4(n - 1)`. -/
theorem swapUpStarCircuit_tCount (n : ℕ) : (swapUpStarCircuit n).tCount = 4 * (n - 1) := by
  simpa [swapUpStarCircuit, sum_swapUpCount] using
    swapUpStarPrefix_tCount n (Nat.clog 2 n) le_rfl

private lemma swapUpCount_pos {n j : ℕ} (hj : j < Nat.clog 2 n) : 0 < swapUpCount n j := by
  rw [swapUpCount]
  have h1 : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hgt : 1 < n := by
    by_contra hle
    have : Nat.clog 2 n = 0 := by
      have : n ≤ 1 := by omega
      interval_cases n <;> simp
    omega
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt
  have hpow : 2 ^ j ≤ 2 ^ (Nat.clog 2 n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_min h1 (by omega)

private lemma swapUpStarPrefix_tDepth (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpStarPrefix n k hk).tDepth = 4 * k := by
  induction k with
  | zero => simp [swapUpStarPrefix]
  | succ j ih =>
    simp only [swapUpStarPrefix, LayeredCircuit.tDepth_append, LayeredCircuit.tDepth_mapWires,
      parallelCSwapStarCircuit_tDepth, ih (by omega)]
    have hpos : swapUpCount n j ≠ 0 := Nat.ne_of_gt (swapUpCount_pos (by omega))
    simp [hpos]; ring

/-- Appendix A.2 / §2.2: `swapUpStarCircuit n` has exact `T`-depth `4 ⌈log₂ n⌉`. -/
theorem swapUpStarCircuit_tDepth (n : ℕ) : (swapUpStarCircuit n).tDepth = 4 * Nat.clog 2 n :=
  swapUpStarPrefix_tDepth n (Nat.clog 2 n) le_rfl

private lemma swapUpStarPrefix_cliffordCount_le (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpStarPrefix n k hk).cliffordCount ≤ 22 * ∑ j ∈ Finset.range k, swapUpCount n j := by
  induction k with
  | zero => simp [swapUpStarPrefix]
  | succ j ih =>
    simp only [swapUpStarPrefix, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, Finset.sum_range_succ]
    have h1 := parallelCSwapStarCircuit_cliffordCount_le (swapUpCount n j)
    have h2 := ih (by omega)
    omega

/-- Appendix A.2: `swapUpStarCircuit n` has Clifford-count at most `22(n - 1)`. -/
theorem swapUpStarCircuit_cliffordCount_le (n : ℕ) :
    (swapUpStarCircuit n).cliffordCount ≤ 22 * (n - 1) := by
  simpa [swapUpStarCircuit, sum_swapUpCount] using
    swapUpStarPrefix_cliffordCount_le n (Nat.clog 2 n) le_rfl

private lemma swapUpStarPrefix_cliffordDepth_le (n k : ℕ) (hk : k ≤ Nat.clog 2 n) :
    (swapUpStarPrefix n k hk).cliffordDepth ≤ (21 + 2 * Nat.clog 2 n) * k := by
  induction k with
  | zero => simp [swapUpStarPrefix]
  | succ j ih =>
    simp only [swapUpStarPrefix, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires]
    have h1 := parallelCSwapStarCircuit_cliffordDepth_le (swapUpCount n j)
    have hlog : Nat.clog 2 (swapUpCount n j) ≤ Nat.clog 2 n :=
      Nat.clog_mono_right 2 (le_trans (min_le_right _ _) (Nat.sub_le n _))
    have h2 := ih (by omega)
    nlinarith

/-- Appendix A.2: `swapUpStarCircuit n` has Clifford-depth `O(log² n)`
(explicitly `≤ (21 + 2 ⌈log₂ n⌉) ⌈log₂ n⌉`). -/
theorem swapUpStarCircuit_cliffordDepth_le (n : ℕ) :
    (swapUpStarCircuit n).cliffordDepth ≤ (21 + 2 * Nat.clog 2 n) * Nat.clog 2 n :=
  swapUpStarPrefix_cliffordDepth_le n (Nat.clog 2 n) le_rfl

end Papers.arxiv_2004_04170
