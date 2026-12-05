module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "Further Results on Pure
   Summing Registers and Complementary Ones", arXiv:2011.09939 (v1),
   https://arxiv.org/abs/2011.09939v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2011_09939.CycleJoining
public import Papers.arxiv_2011_09939.CycleStructure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Ring

/-!
# De Bruijn Sequence Generation Algorithm and Worked $\mathrm{CSR}_7$ Examples

This module formalizes the cycle-joining de Bruijn sequence generation algorithm from the $n$-stage
complementary summing register ($\mathrm{CSR}_n$), its full-period and order-$n$ de Bruijn
correctness theorems, the binomial count of valid inter-weight bridging state tuples, and the
worked $\mathrm{CSR}_7$ examples, proved under standard Lean axioms:

1. **Computable subroutines and state-parity-weight machine**: `nextBitStab`, `nextBitIntCha`,
   `csrAlgOut`, `csrAlgStep`, `csrAlgFeedback`, `csrAlgNext`, `csrAlgStream`, and the loop
   invariant (`csrAlgStep_invariant`, `csrAlgStep_iterate`) showing that iterating `csrAlgStep U`
   from `(S₁, stateParity S₁, hammingWeight S₁)` tracks `(csrAlgNext U)^[t] S₁` together with its
   exact modulo-$2$ parity and $\mathbb{N}$-valued Hamming weight without subtraction truncation.
2. **Inter-weight cycle-joining and de Bruijn sequence correctness**: the extended-weight state
   count `card_filter_stateExtendedWeight_csr` and main-cycle period formula
   `minimalPeriod_csrIntraNext_eq_choose`, the inductive inter-weight cycle-joining operator
   `csrInterJoinAux` and its exact agreement with `csrAlgNext U` (`csrInterJoinAux_eq_csrAlgNext`),
   nonsingularity (`isNonsingular_csrAlgFeedback`), full state-space period $2^n$
   (`minimalPeriod_csrAlgNext_eq_two_pow`), exact loop termination at step $2^n$
   (`csrAlgStep_terminates_at_two_pow`), order-$n$ de Bruijn correctness of `csrAlgStream U S₁`
   (`isDeBruijnSeq_csrAlgStream`) and of the emitted feedback bit stream
   (`isDeBruijnSeq_csrAlgFeedback_iterate`), and the product count
   $\prod_{k=1}^{\lfloor n/2 \rfloor} \binom{n-1}{2k-1}$ of valid bridging state tuples
   (`card_validBridgingTuples`).
3. **Shift invariance and worked $\mathrm{CSR}_7$ examples**: shift invariance of `IsDeBruijnSeq`
   (`IsDeBruijnSeq.seqShift`, `IsDeBruijnSeq.iterate_seqShift`), $1$-based decimal state encoding
   (`decimalStateCode`, `ofDecimalStateCode`), the $\mathrm{CSR}_7$ cycle distribution
   `(1, 7, 7, 1)` across extended weights `(1, 3, 5, 7)` (`csr7_cycle_distribution`),
   verification of the main cycles $MC_0$, $MC_2$, $MC_3$, the repaired 56-state cycle $MC_1$,
   and the repaired 128-state joined de Bruijn cycle (`errata_example1_mc1_and_joined_typo`), and
   verification that the 128-bit sequence of the second $\mathrm{CSR}_7$ example equals the
   $6$-step shift of `csrAlgStream (canonicalBridgingFamily 7) ![0, 1, 1, 1, 1, 1, 1]` and forms a
   binary de Bruijn sequence of order $7$ (`example2_matches_shifted_csrAlgStream`,
   `isDeBruijnSeq_example2Seq`).

## Main declarations

- `Papers.arxiv_2011_09939.nextBitStab`, `Papers.arxiv_2011_09939.nextBitIntCha`,
  `Papers.arxiv_2011_09939.csrAlgOut`, `Papers.arxiv_2011_09939.csrAlgStep`
- `Papers.arxiv_2011_09939.csrAlgFeedback`, `Papers.arxiv_2011_09939.csrAlgNext`,
  `Papers.arxiv_2011_09939.csrAlgStream`
- `Papers.arxiv_2011_09939.csrAlgStep_invariant`, `Papers.arxiv_2011_09939.csrAlgStep_iterate`
- `Papers.arxiv_2011_09939.card_filter_stateExtendedWeight_csr`,
  `Papers.arxiv_2011_09939.minimalPeriod_csrIntraNext_eq_choose`
- `Papers.arxiv_2011_09939.csrInterJoinAux`,
  `Papers.arxiv_2011_09939.csrInterJoinAux_eq_csrAlgNext`
- `Papers.arxiv_2011_09939.isNonsingular_csrAlgFeedback`,
  `Papers.arxiv_2011_09939.minimalPeriod_csrAlgNext_eq_two_pow`,
  `Papers.arxiv_2011_09939.csrAlgStep_terminates_at_two_pow`,
  `Papers.arxiv_2011_09939.isDeBruijnSeq_csrAlgStream`,
  `Papers.arxiv_2011_09939.card_validBridgingTuples`
- `Papers.arxiv_2011_09939.IsDeBruijnSeq.seqShift`,
  `Papers.arxiv_2011_09939.decimalStateCode`, `Papers.arxiv_2011_09939.csr7_cycle_distribution`,
  `Papers.arxiv_2011_09939.errata_example1_mc1_and_joined_typo`,
  `Papers.arxiv_2011_09939.example2_matches_shifted_csrAlgStream`,
  `Papers.arxiv_2011_09939.isDeBruijnSeq_example2Seq`

## Source correspondence

- `20180512els.tex` (`arXiv:2011.09939v1`), Section 3 (lines
  246–400): construction of $MC_k$ and inter-weight joining of $MC_k$ with $MC_{k-1}$ (lines
  246–248), Example 1 (, lines 250–293), Algorithm 1 (, lines
  314–365) and its correctness analysis (lines 367–382), Example 2 (lines 383–397), and the count
  of bridging state choices (line 399).

## Formalization Notes

- In `20180512els.tex` (`arXiv:2011.09939v1`), Example 1
  (, lines 261 and 290), the printed decimal list for $MC_1$ lists `16` at
  $0$-based index `8` (`... 113, 98, 67, 16, 12, ...`), and the printed 128-state joined cycle
  propagates the same entry `16` at $0$-based index `56` (`... 113, 98, 67, 16, 12, ...`) in
  addition to the genuine Extended-Weight-$5$ state `16` at $0$-based index `120` (`... 72, 16,
  32, ...`). In $\mathrm{CSR}_7$, state `67` (`1000010` in binary, Hamming weight $2$, feedback bit
  $1$) advances to `0000101` (decimal code `6`, extended weight $3$), whose successor is `0001011`
  (decimal code `12`), whereas decimal code `16` (`0001111`) has extended weight $5$ and belongs to
  $MC_2$. Replacing `16` by `6` at index `8` of $MC_1$ and index `56` of the joined list yields the
  exact 56-state cycle $MC_1$ of `csrIntraNext 7` and the exact 128-state de Bruijn orbit of
  `csrAlgNext (canonicalBridgingFamily 7)` starting at `64`, as proved in
  `errata_example1_mc1_and_joined_typo`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09939

private lemma zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod2_add_eq_zero_iff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
private lemma zmod2_ne_one_iff_eq_zero : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
private lemma zmod2_cancel_left : ∀ x y : ZMod 2, x + (x + y) = y := by decide

private lemma mem_cycle_toFinset_iff {α : Type*} [DecidableEq α] {C : Cycle α} {x : α} :
    x ∈ C.toFinset ↔ x ∈ C :=
  Quotient.inductionOn' C (by simp)

private lemma card_cycle_toFinset_of_nodup {α : Type*} [DecidableEq α] {C : Cycle α}
    (hC : C.Nodup) : C.toFinset.card = C.length :=
  Quotient.inductionOn' C (fun _ hl ↦ List.toFinset_card_of_nodup (Cycle.nodup_coe_iff.mp hl)) hC

/-! ### 1. Computable De Bruijn Generation Subroutines and State-Machine Loop Invariant -/

/-- Stable next-bit subroutine returning `(p + 1, a + 1, w - a.val + (p + 1).val)` when the
$\mathrm{CSR}_n$ successor of the current state is retained without companion interchange. -/
def nextBitStab (a p : ZMod 2) (w : ℕ) : ZMod 2 × ZMod 2 × ℕ :=
  (p + 1, a + 1, w - a.val + (p + 1).val)

theorem nextBitStab_def (a p : ZMod 2) (w : ℕ) :
    nextBitStab a p w = (p + 1, a + 1, w - a.val + (p + 1).val) := rfl

@[simp, grind =] theorem nextBitStab_fst (a p : ZMod 2) (w : ℕ) :
    (nextBitStab a p w).1 = p + 1 := rfl

@[simp, grind =] theorem nextBitStab_snd_fst (a p : ZMod 2) (w : ℕ) :
    (nextBitStab a p w).2.1 = a + 1 := rfl

@[simp, grind =] theorem nextBitStab_snd_snd (a p : ZMod 2) (w : ℕ) :
    (nextBitStab a p w).2.2 = w - a.val + (p + 1).val := rfl

/-- Interchange next-bit subroutine returning `(p, a, w - a.val + p.val)` when the $\mathrm{CSR}_n$
successor of the current state is replaced by its companion state. -/
def nextBitIntCha (a p : ZMod 2) (w : ℕ) : ZMod 2 × ZMod 2 × ℕ :=
  (p, a, w - a.val + p.val)

theorem nextBitIntCha_def (a p : ZMod 2) (w : ℕ) :
    nextBitIntCha a p w = (p, a, w - a.val + p.val) := rfl

@[simp, grind =] theorem nextBitIntCha_fst (a p : ZMod 2) (w : ℕ) :
    (nextBitIntCha a p w).1 = p := rfl

@[simp, grind =] theorem nextBitIntCha_snd_fst (a p : ZMod 2) (w : ℕ) :
    (nextBitIntCha a p w).2.1 = a := rfl

@[simp, grind =] theorem nextBitIntCha_snd_snd (a p : ZMod 2) (w : ℕ) :
    (nextBitIntCha a p w).2.2 = w - a.val + p.val := rfl

/-- Computable subroutine dispatcher returning `(b, p', w')` from state `S` (`1 ≤ n`), parity `p`,
and Hamming weight `w` under bridging family `U`. -/
def csrAlgOut {n : ℕ} (hn : 1 ≤ n) (U : ℕ → Fin n → ZMod 2)
    (S : Fin n → ZMod 2) (p : ZMod 2) (w : ℕ) : ZMod 2 × ZMod 2 × ℕ :=
  let a := S ⟨0, hn⟩
  let T₁ : Fin n → ZMod 2 := fsrNext (fun _ ↦ 1) S
  let S_star : Fin (n + 1) → ZMod 2 := Fin.snoc T₁ 0
  if p + a = 1 then
    if T₁ = U (w - a.val + 2) then nextBitIntCha a p w else nextBitStab a p w
  else if IsCyclicRunVec S_star then nextBitStab a p w
  else if preferredStateFromExtVec S_star = T₁ then nextBitIntCha a p w
  else nextBitStab a p w

theorem csrAlgOut_def {n : ℕ} (hn : 1 ≤ n) (U : ℕ → Fin n → ZMod 2)
    (S : Fin n → ZMod 2) (p : ZMod 2) (w : ℕ) :
    csrAlgOut hn U S p w =
      let a := S ⟨0, hn⟩
      let T₁ : Fin n → ZMod 2 := fsrNext (fun _ ↦ 1) S
      let S_star : Fin (n + 1) → ZMod 2 := Fin.snoc T₁ 0
      if p + a = 1 then
        if T₁ = U (w - a.val + 2) then nextBitIntCha a p w else nextBitStab a p w
      else if IsCyclicRunVec S_star then nextBitStab a p w
      else if preferredStateFromExtVec S_star = T₁ then nextBitIntCha a p w
      else nextBitStab a p w := rfl

/-- Computable one-step state, parity, and Hamming-weight transition `(S, p, w) ↦ (S', p', w')`
for generating binary de Bruijn sequences from $\mathrm{CSR}_n$ using bridging family `U`
(acting as the identity tuple map when `n = 0`). -/
def csrAlgStep {n : ℕ} (U : ℕ → Fin n → ZMod 2)
    (st : (Fin n → ZMod 2) × ZMod 2 × ℕ) : (Fin n → ZMod 2) × ZMod 2 × ℕ :=
  if hn : 1 ≤ n then
    let bpw := csrAlgOut hn U st.1 st.2.1 st.2.2
    (fsrNext (fun _ ↦ bpw.1) st.1, bpw.2.1, bpw.2.2)
  else
    (st.1, st.2.1, st.2.2)

theorem csrAlgStep_def {n : ℕ} (U : ℕ → Fin n → ZMod 2)
    (st : (Fin n → ZMod 2) × ZMod 2 × ℕ) :
    csrAlgStep U st =
      if hn : 1 ≤ n then
        let bpw := csrAlgOut hn U st.1 st.2.1 st.2.2
        (fsrNext (fun _ ↦ bpw.1) st.1, bpw.2.1, bpw.2.2)
      else (st.1, st.2.1, st.2.2) := rfl

/-- Computable nonlinear feedback function `(Fin n → ZMod 2) → ZMod 2` emitting the next bit `b`
selected by `csrAlgStep U` at `(S, stateParity S, hammingWeight S)`. -/
def csrAlgFeedback {n : ℕ} (U : ℕ → Fin n → ZMod 2) (S : Fin n → ZMod 2) : ZMod 2 :=
  if hn : 1 ≤ n then (csrAlgOut hn U S (stateParity S) (hammingWeight S)).1 else 1

theorem csrAlgFeedback_def {n : ℕ} (U : ℕ → Fin n → ZMod 2) (S : Fin n → ZMod 2) :
    csrAlgFeedback U S =
      if hn : 1 ≤ n then (csrAlgOut hn U S (stateParity S) (hammingWeight S)).1 else 1 := rfl

/-- Pure state-transition operator `fsrNext (csrAlgFeedback U)` on `Fin n → ZMod 2`. -/
def csrAlgNext {n : ℕ} (U : ℕ → Fin n → ZMod 2) (S : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fsrNext (csrAlgFeedback U) S

theorem csrAlgNext_def {n : ℕ} (U : ℕ → Fin n → ZMod 2) (S : Fin n → ZMod 2) :
    csrAlgNext U S = fsrNext (csrAlgFeedback U) S := rfl

@[simp, grind =] theorem csrAlgNext_apply {n : ℕ} (U : ℕ → Fin n → ZMod 2)
    (S : Fin n → ZMod 2) (i : Fin n) :
    csrAlgNext U S i = if h : (i : ℕ) + 1 < n then S ⟨(i : ℕ) + 1, h⟩ else csrAlgFeedback U S :=
  rfl

/-- Infinite output bit stream `fsrStream (csrAlgFeedback U) S₁` generated from initial state `S₁`
under bridging family `U`. -/
def csrAlgStream {n : ℕ} (U : ℕ → Fin n → ZMod 2) (S₁ : Fin n → ZMod 2) : ℕ → ZMod 2 :=
  fsrStream (csrAlgFeedback U) S₁

theorem csrAlgStream_def {n : ℕ} (U : ℕ → Fin n → ZMod 2) (S₁ : Fin n → ZMod 2) :
    csrAlgStream U S₁ = fsrStream (csrAlgFeedback U) S₁ := rfl

@[simp, grind =] theorem csrAlgStream_apply_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (U : ℕ → Fin n → ZMod 2) (S₁ : Fin n → ZMod 2) (k : ℕ) :
    csrAlgStream U S₁ k = ((csrAlgNext U)^[k] S₁) ⟨0, hn⟩ :=
  fsrStream_eq_of_one_le hn (csrAlgFeedback U) S₁ k

private lemma stateParity_and_hammingWeight_fsrNext_const {n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → ZMod 2) (b : ZMod 2) :
    (S ⟨0, hn⟩).val ≤ hammingWeight S ∧
      stateParity (fsrNext (fun _ ↦ b) S) = stateParity S + S ⟨0, hn⟩ + b ∧
      hammingWeight (fsrNext (fun _ ↦ b) S) = hammingWeight S - (S ⟨0, hn⟩).val + b.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hzero : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
  rw [hzero]
  have hwS : hammingWeight S = (S 0).val + ∑ j : Fin m, (S j.succ).val := by
    rw [hammingWeight_def, Fin.sum_univ_succ]
  have hpS : stateParity S = S 0 + ∑ j : Fin m, S j.succ := by
    rw [stateParity_def, Fin.sum_univ_succ]
  have hmid_w : (∑ j : Fin m, (fsrNext (fun _ ↦ b) S j.castSucc).val) =
      ∑ j : Fin m, (S j.succ).val := Finset.sum_congr rfl fun j _ ↦ by
    rw [fsrNext_apply, Fin.val_castSucc, dite_eq_left (by omega)]; rfl
  have hmid_p : (∑ j : Fin m, fsrNext (fun _ ↦ b) S j.castSucc) = ∑ j : Fin m, S j.succ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [fsrNext_apply, Fin.val_castSucc, dite_eq_left (by omega)]; rfl
  have hlast : fsrNext (fun _ ↦ b) S (Fin.last m) = b := by
    rw [fsrNext_apply, Fin.val_last, dite_eq_right (by omega)]
  have hwNext : hammingWeight (fsrNext (fun _ ↦ b) S) = (∑ j : Fin m, (S j.succ).val) + b.val := by
    rw [hammingWeight_def, Fin.sum_univ_castSucc, hmid_w, hlast]
  have hpNext : stateParity (fsrNext (fun _ ↦ b) S) = (∑ j : Fin m, S j.succ) + b := by
    rw [stateParity_def, Fin.sum_univ_castSucc, hmid_p, hlast]
  refine ⟨by omega, ?_, by omega⟩
  rw [hpNext, hpS]
  have hcancel : ∀ x y z : ZMod 2, y + z = (x + y) + x + z := by decide
  exact hcancel (S 0) (∑ j : Fin m, S j.succ) b

private lemma csrAlgOut_eq_intCha_or_stab {n : ℕ} (hn : 1 ≤ n) (U : ℕ → Fin n → ZMod 2)
    (S : Fin n → ZMod 2) (p : ZMod 2) (w : ℕ) :
    csrAlgOut hn U S p w = nextBitIntCha (S ⟨0, hn⟩) p w ∨
      csrAlgOut hn U S p w = nextBitStab (S ⟨0, hn⟩) p w := by
  dsimp only [csrAlgOut]; split_ifs <;> simp

/-- One-step invariant of `csrAlgStep`: for `1 ≤ n`, advancing `(S, stateParity S, hammingWeight S)`
by `csrAlgStep U` produces `(csrAlgNext U S, stateParity (csrAlgNext U S),
hammingWeight (csrAlgNext U S))`. -/
theorem csrAlgStep_invariant {n : ℕ} (hn : 1 ≤ n) (U : ℕ → Fin n → ZMod 2)
    (S : Fin n → ZMod 2) :
    csrAlgStep U (S, stateParity S, hammingWeight S) =
      (csrAlgNext U S, stateParity (csrAlgNext U S), hammingWeight (csrAlgNext U S)) := by
  let p := stateParity S
  let w := hammingWeight S
  let bpw := csrAlgOut hn U S p w
  have hnext : csrAlgNext U S = fsrNext (fun _ ↦ bpw.1) S := by
    ext i; simp [fsrNext_apply, csrAlgFeedback_def, dite_eq_left hn, bpw, p, w]
  rw [csrAlgStep_def, dite_eq_left hn, hnext]
  change (fsrNext (fun _ ↦ bpw.1) S, bpw.2.1, bpw.2.2) = _
  obtain ⟨_, hp_st, hw_st⟩ := stateParity_and_hammingWeight_fsrNext_const hn S bpw.1
  rcases csrAlgOut_eq_intCha_or_stab hn U S p w with h | h
  · have hb : bpw = nextBitIntCha (S ⟨0, hn⟩) p w := h
    rw [hb] at hp_st hw_st ⊢
    simp only [nextBitIntCha_fst, nextBitIntCha_snd_fst, nextBitIntCha_snd_snd] at hp_st hw_st ⊢
    have hid : ∀ x y : ZMod 2, x + y + x = y := by decide
    exact Prod.ext rfl (Prod.ext (hp_st.trans (hid p _)).symm hw_st.symm)
  · have hb : bpw = nextBitStab (S ⟨0, hn⟩) p w := h
    rw [hb] at hp_st hw_st ⊢
    simp only [nextBitStab_fst, nextBitStab_snd_fst, nextBitStab_snd_snd] at hp_st hw_st ⊢
    have hid : ∀ x y : ZMod 2, x + y + (x + 1) = y + 1 := by decide
    exact Prod.ext rfl (Prod.ext (hp_st.trans (hid p _)).symm hw_st.symm)

/-- Multi-step loop invariant of `csrAlgStep`: for `1 ≤ n` and every `t : ℕ`, the $t$-th iterate of
`csrAlgStep U` from `(S₁, stateParity S₁, hammingWeight S₁)` equals
`((csrAlgNext U)^[t] S₁, stateParity ((csrAlgNext U)^[t] S₁),
hammingWeight ((csrAlgNext U)^[t] S₁))`. -/
theorem csrAlgStep_iterate {n : ℕ} (hn : 1 ≤ n) (U : ℕ → Fin n → ZMod 2)
    (S₁ : Fin n → ZMod 2) (t : ℕ) :
    (csrAlgStep U)^[t] (S₁, stateParity S₁, hammingWeight S₁) =
      ((csrAlgNext U)^[t] S₁, stateParity ((csrAlgNext U)^[t] S₁),
        hammingWeight ((csrAlgNext U)^[t] S₁)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, csrAlgStep_invariant hn U ((csrAlgNext U)^[t] S₁),
      ← Function.iterate_succ_apply' (csrAlgNext U) t S₁]

/-! ### 2. Inter-Weight Cycle-Joining and De Bruijn Sequence Correctness -/

/-- Exact number of states in $\mathrm{CSR}_n$ of extended weight `2 * k + 1`: there are
$\binom{n + 1}{2k + 1}$ such states (for all `n k : ℕ`, vanishing when `n + 1 < 2 * k + 1`). -/
theorem card_filter_stateExtendedWeight_csr (n k : ℕ) :
    (Finset.univ.filter fun S : Fin n → ZMod 2 ↦
      stateExtendedWeight (csrFeedback n) S = 2 * k + 1).card =
      (n + 1).choose (2 * k + 1) := by
  let A := Finset.univ.filter fun S : Fin n → ZMod 2 ↦
    stateExtendedWeight (csrFeedback n) S = 2 * k + 1
  let B := (Finset.univ : Finset (Fin (n + 1))).powersetCard (2 * k + 1)
  have hbij : A.card = B.card := by
    refine Finset.card_bij
      (fun S _ ↦ Finset.univ.filter fun i : Fin (n + 1) ↦ extendedState (csrFeedback n) S i = 1)
      ?_ ?_ ?_
    · intro S hS
      have hw : stateExtendedWeight (csrFeedback n) S = 2 * k + 1 := (Finset.mem_filter.mp hS).2
      rw [stateExtendedWeight_def, hammingWeight_eq_card_support] at hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
    · intro S₁ _ S₂ _ hsupp
      apply extendedState_injective (csrFeedback n)
      ext i; have hmem := Finset.ext_iff.mp hsupp i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases zmod2_eq_zero_or_one (extendedState (csrFeedback n) S₁ i) with h10 | h11 <;>
        rcases zmod2_eq_zero_or_one (extendedState (csrFeedback n) S₂ i) with h20 | h21
      · rw [h10, h20]
      · exact absurd (hmem.mpr h21) (by rw [h10]; decide)
      · exact absurd (hmem.mp h11) (by rw [h20]; decide)
      · rw [h11, h21]
    · intro s hs
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      let e : Fin (n + 1) → ZMod 2 := fun i ↦ if i ∈ s then 1 else 0
      have hsupp_e : (Finset.univ.filter fun i : Fin (n + 1) ↦ e i = 1) = s := by ext i; simp [e]
      have hwe : hammingWeight e = 2 * k + 1 := by
        rw [hammingWeight_eq_card_support, hsupp_e, hcard]
      let S : Fin n → ZMod 2 := Fin.init e
      have he_snoc : Fin.snoc S (e (Fin.last n)) = e := Fin.snoc_init_self e
      have hcast : ((hammingWeight S + (e (Fin.last n)).val : ℕ) : ZMod 2) =
          ((2 * k + 1 : ℕ) : ZMod 2) := by rw [← hammingWeight_snoc, he_snoc, hwe]
      have hsum1 : (∑ i : Fin n, S i) + e (Fin.last n) = 1 := by
        have hodd_cast : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by push_cast; ring_nf; rfl
        rwa [Nat.cast_add, natCast_hammingWeight, ZMod.natCast_zmod_val, hodd_cast] at hcast
      have hlast_eq : e (Fin.last n) = csrFeedback n S := by
        have hid : ∀ x y : ZMod 2, x + y = 1 → y = x + 1 := by decide
        rw [csrFeedback_apply]; exact hid (∑ i : Fin n, S i) (e (Fin.last n)) hsum1
      have hext : extendedState (csrFeedback n) S = e := by
        rw [extendedState_def, ← hlast_eq, he_snoc]
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hext, hsupp_e]⟩
      rw [stateExtendedWeight_def, hext, hwe]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Each intra-weight main cycle $MC_k$ (`0 ≤ k ≤ n / 2`) of `csrIntraNext n` has exact minimal
period $\binom{n + 1}{2k + 1}$. -/
theorem minimalPeriod_csrIntraNext_eq_choose (n k : ℕ) (hk : k ≤ n / 2) :
    Function.minimalPeriod (csrIntraNext n) (canonicalWeightVec n (2 * k + 1)) =
      (n + 1).choose (2 * k + 1) := by
  obtain ⟨_, hmain⟩ := csrIntraNext_mainCycle n
  have hlen : (Function.periodicOrbit (csrIntraNext n)
      (canonicalWeightVec n (2 * k + 1))).toFinset.card =
      Function.minimalPeriod (csrIntraNext n) (canonicalWeightVec n (2 * k + 1)) := by
    rw [card_cycle_toFinset_of_nodup Function.nodup_periodicOrbit, Function.periodicOrbit_length]
  rw [← hlen, hmain k hk, card_filter_stateExtendedWeight_csr n k]

/-- Inductive inter-weight cycle-joining operator on `Fin n → ZMod 2`, starting from
`csrIntraNext n` at `m = 0` and composing with
`Equiv.swap (U (2 * k + 1)) (companionState (U (2 * k + 1)))` at each step `k = m + 1 ≤ n / 2`. -/
noncomputable def csrInterJoinAux {n : ℕ} (U : ℕ → Fin n → ZMod 2) :
    ℕ → (Fin n → ZMod 2) → Fin n → ZMod 2
  | 0 => csrIntraNext n
  | m + 1 =>
    if 1 ≤ m + 1 ∧ m + 1 ≤ n / 2 then
      fun S ↦
        Equiv.swap (U (2 * (m + 1) + 1)) (companionState (U (2 * (m + 1) + 1)))
          (csrInterJoinAux U m S)
    else
      csrInterJoinAux U m

@[simp, grind =] theorem csrInterJoinAux_zero {n : ℕ} (U : ℕ → Fin n → ZMod 2) :
    csrInterJoinAux U 0 = csrIntraNext n := rfl

/-- Step equation for `csrInterJoinAux U (m + 1)`. -/
theorem csrInterJoinAux_succ {n : ℕ} (U : ℕ → Fin n → ZMod 2) (m : ℕ) :
    csrInterJoinAux U (m + 1) =
      if 1 ≤ m + 1 ∧ m + 1 ≤ n / 2 then
        fun S ↦
          Equiv.swap (U (2 * (m + 1) + 1)) (companionState (U (2 * (m + 1) + 1)))
            (csrInterJoinAux U m S)
      else csrInterJoinAux U m := rfl

private lemma init_companionState_eq {m : ℕ} (X : Fin (m + 1) → ZMod 2) :
    Fin.init (companionState X) = Fin.init X := by
  ext j; simp [Fin.init, companionState_apply, Fin.val_castSucc, ne_of_lt j.isLt]

private lemma hammingWeight_init_of_isBridgingState {m k : ℕ} {V : Fin (m + 1) → ZMod 2}
    (hV : IsBridgingState k V) :
    hammingWeight (Fin.init V) = 2 * k - 1 := by
  obtain ⟨hlast, hw⟩ := (isBridgingState_iff_of_one_le (Nat.succ_pos m) k V).mp hV
  have hlast' : V (Fin.last m) = 1 := hlast
  have hsnoc : Fin.snoc (Fin.init V) 1 = V := by rw [← hlast', Fin.snoc_init_self]
  have hws := congr_arg hammingWeight hsnoc
  rw [hammingWeight_snoc, hw] at hws
  change hammingWeight (Fin.init V) + 1 = 2 * k at hws; omega

private lemma not_isNonRunPreferredOrCompanion_of_isBridgingState {n k : ℕ}
    {V : Fin n → ZMod 2} (hV : IsBridgingState k V) :
    ¬IsNonRunPreferredOrCompanion n V ∧ ¬IsNonRunPreferredOrCompanion n (companionState V) := by
  have hn : 1 ≤ n := hV.1.1
  obtain ⟨hVlast, hVw⟩ := (isBridgingState_iff_of_one_le hn k V).mp hV
  have hpV : stateParity V = 0 := (even_hammingWeight_iff_stateParity_eq_zero V).mp ⟨k, by omega⟩
  have hnotV : ¬IsNonRunPreferredOrCompanion n V := by
    rintro ⟨C, hC, hnrun, hVP | hVP'⟩
    · obtain ⟨_, ⟨_, _, _, _, _, _, he_n0⟩, _⟩ :=
        extendedState_preferredState_of_not_isRunCycle hC hnrun
      have hfP : csrFeedback n (preferredState n C) = 0 :=
        (extendedState_last (csrFeedback n) (preferredState n C)).symm.trans he_n0
      rw [← hVP, csrFeedback_apply, ← stateParity_def, hpV, zero_add] at hfP
      exact absurd hfP (by decide)
    · obtain ⟨_, ⟨_, _, _, _, _, he_n1, _⟩, _⟩ :=
        extendedState_preferredState_of_not_isRunCycle hC hnrun
      have hPlast : preferredState n C ⟨n - 1, by omega⟩ = 1 :=
        (extendedState_castSucc (csrFeedback n) (preferredState n C) ⟨n - 1, by omega⟩).symm.trans
          he_n1
      have hbit := congr_fun hVP' ⟨n - 1, by omega⟩
      rw [hVlast, companionState_apply, ite_eq_left (by dsimp only; omega), hPlast,
        zmod2_add_self] at hbit
      exact absurd hbit (by decide)
  exact ⟨hnotV, fun hcomp ↦ hnotV ((isNonRunPreferredOrCompanion_companionState n V).mp hcomp)⟩

private lemma init_eq_of_eq_or_companion {m : ℕ} {A B : Fin (m + 1) → ZMod 2}
    (h : A = B ∨ A = companionState B) : Fin.init A = Fin.init B :=
  h.elim (congr_arg Fin.init) fun h' ↦ (congr_arg Fin.init h').trans (init_companionState_eq B)

private lemma csrInterJoinAux_apply_cases {m : ℕ} {U : ℕ → Fin (m + 1) → ZMod 2}
    (hU : IsValidBridgingFamily U) :
    ∀ r ≤ (m + 1) / 2, ∀ S : Fin (m + 1) → ZMod 2,
      ((∃ k, (1 ≤ k ∧ k ≤ r) ∧
          (csrIntraNext (m + 1) S = U (2 * k + 1) ∨
            csrIntraNext (m + 1) S = companionState (U (2 * k + 1)))) →
        csrInterJoinAux U r S = companionState (csrIntraNext (m + 1) S)) ∧
      ((¬∃ k, (1 ≤ k ∧ k ≤ r) ∧
          (csrIntraNext (m + 1) S = U (2 * k + 1) ∨
            csrIntraNext (m + 1) S = companionState (U (2 * k + 1)))) →
        csrInterJoinAux U r S = csrIntraNext (m + 1) S)
  | 0, _, _ => ⟨fun ⟨_, ⟨hk1, hk0⟩, _⟩ ↦ absurd hk1 (by omega), fun _ ↦ rfl⟩
  | r + 1, hr, S => by
    obtain ⟨ih_yes, ih_no⟩ := csrInterJoinAux_apply_cases hU r (by omega) S
    rw [csrInterJoinAux_succ, ite_eq_left ⟨Nat.succ_pos r, hr⟩]
    let X := csrIntraNext (m + 1) S
    let V := U (2 * (r + 1) + 1)
    by_cases hXV : X = V ∨ X = companionState V
    · have hwX : hammingWeight (Fin.init X) = 2 * (r + 1) - 1 := by
        rw [init_eq_of_eq_or_companion hXV]
        exact hammingWeight_init_of_isBridgingState (hU (r + 1) (Nat.succ_pos r) hr)
      have hnot_prev : ¬∃ k, (1 ≤ k ∧ k ≤ r) ∧
          (X = U (2 * k + 1) ∨ X = companionState (U (2 * k + 1))) := by
        rintro ⟨k, ⟨hk1, _⟩, hXk⟩
        have hwX' : hammingWeight (Fin.init X) = 2 * k - 1 := by
          rw [init_eq_of_eq_or_companion hXk]
          exact hammingWeight_init_of_isBridgingState (hU k hk1 (by omega))
        omega
      rw [ih_no hnot_prev]
      refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd ⟨r + 1, ⟨Nat.succ_pos r, le_rfl⟩, hXV⟩ hnot⟩
      change Equiv.swap V (companionState V) X = companionState X
      rcases hXV with h1 | h2
      · rw [h1, Equiv.swap_apply_left]
      · rw [h2, Equiv.swap_apply_right, companionState_companionState]
    · push Not at hXV
      have hcomp_ne : companionState X ≠ V ∧ companionState X ≠ companionState V :=
        ⟨fun h ↦ hXV.2 (by simpa using congr_arg companionState h),
          fun h ↦ hXV.1 (by simpa using congr_arg companionState h)⟩
      refine ⟨fun ⟨k, ⟨hk1, hkr1⟩, hXk⟩ ↦ ?_, fun hnot ↦ ?_⟩
      · rcases eq_or_lt_of_le hkr1 with rfl | hlt
        · exact absurd hXk (not_or.mpr hXV)
        · rw [ih_yes ⟨k, ⟨hk1, by omega⟩, hXk⟩]
          exact Equiv.swap_apply_of_ne_of_ne hcomp_ne.1 hcomp_ne.2
      · rw [ih_no fun ⟨k, ⟨hk1, _⟩, hXk⟩ ↦ hnot ⟨k, ⟨hk1, by omega⟩, hXk⟩]
        exact Equiv.swap_apply_of_ne_of_ne hXV.1 hXV.2

private lemma fsrNext_stateParity_eq_companionState {n : ℕ} (S : Fin n → ZMod 2) :
    fsrNext (fun _ ↦ stateParity S + 1) S = fsrNext (csrFeedback n) S ∧
      fsrNext (fun _ ↦ stateParity S) S = companionState (fsrNext (csrFeedback n) S) := by
  refine ⟨by ext i; by_cases hi : (i : ℕ) + 1 < n <;> simp [hi, csrFeedback_apply, stateParity_def],
    ?_⟩
  ext i
  by_cases hi : (i : ℕ) + 1 < n
  · rw [fsrNext_apply, dite_eq_left hi, companionState_apply, ite_eq_right (by omega),
      fsrNext_apply, dite_eq_left hi]
  · rw [fsrNext_apply, dite_eq_right hi, companionState_apply,
      ite_eq_left (by have := i.isLt; omega), fsrNext_apply, dite_eq_right hi, csrFeedback_apply,
      ← stateParity_def, add_assoc, zmod2_add_self, add_zero]

/-- For every valid bridging family `U`, the inter-weight cycle-joining operator
`csrInterJoinAux U (n / 2)` coincides with the state-machine transition map `csrAlgNext U`. -/
theorem csrInterJoinAux_eq_csrAlgNext {n : ℕ} {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) :
    csrInterJoinAux U (n / 2) = csrAlgNext U := by
  classical
  cases n with
  | zero => funext S; ext i; exact Fin.elim0 i
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    funext S
    obtain ⟨hjoin_yes, hjoin_no⟩ := csrInterJoinAux_apply_cases hU ((m + 1) / 2) le_rfl S
    let p := stateParity S
    let w := hammingWeight S
    let a := S ⟨0, hn⟩
    let T := fsrNext (csrFeedback (m + 1)) S
    let T₁ : Fin (m + 1) → ZMod 2 := fsrNext (fun _ ↦ 1) S
    let S_star : Fin (m + 2) → ZMod 2 := Fin.snoc T₁ 0
    have hnrp_iff : IsNonRunPreferredOrCompanion (m + 1) T ↔
        p = a ∧ ¬IsCyclicRunVec S_star ∧ preferredStateFromExtVec S_star = T₁ :=
      isNonRunPreferredOrCompanion_fsrNext_iff hn S
    obtain ⟨hfsr_stab, hfsr_intcha⟩ := fsrNext_stateParity_eq_companionState S
    have hnext_of : ∀ b : ZMod 2, csrAlgFeedback U S = b →
        csrAlgNext U S = fsrNext (fun _ ↦ b) S := fun b hb ↦ by ext i; simp [fsrNext_apply, hb]
    by_cases hpa : p + a = 1
    · have hnot_pref : ¬IsNonRunPreferredOrCompanion (m + 1) T := by
        rw [hnrp_iff]; rintro ⟨hp_eq, _⟩; rw [hp_eq] at hpa
        exact absurd (hpa.symm.trans (zmod2_add_self a)) (by decide)
      have hIntra : csrIntraNext (m + 1) S = T := by
        rw [csrIntraNext_def, csrIntraSwap_of_not_isNonRunPreferredOrCompanion hnot_pref]
      have hinitT : Fin.init T = fun j : Fin m ↦ S j.succ := by
        ext j; change fsrNext (csrFeedback (m + 1)) S j.castSucc = S j.succ
        rw [fsrNext_apply, Fin.val_castSucc, dite_eq_left (by omega)]; rfl
      have hw_initT : hammingWeight (Fin.init T) = w - a.val := by
        have hwS : w = a.val + ∑ j : Fin m, (S j.succ).val := by
          dsimp only [w, a]; rw [hammingWeight_def, Fin.sum_univ_succ]; rfl
        rw [hinitT, hammingWeight_def]; omega
      have hp_initT : stateParity (Fin.init T) = 1 := by
        have hpS : p = a + ∑ j : Fin m, S j.succ := by
          dsimp only [p, a]; rw [stateParity_def, Fin.sum_univ_succ]; rfl
        rw [hinitT, stateParity_def, ← zmod2_cancel_left a (∑ j : Fin m, S j.succ), ← hpS, ← hpa,
          add_comm]
      obtain ⟨j, hj⟩ := (odd_hammingWeight_iff_stateParity_eq_one (Fin.init T)).mpr hp_initT
      let k₀ := j + 1
      have hk₀_lo : 1 ≤ k₀ := Nat.succ_pos j
      have hk₀_hi : k₀ ≤ (m + 1) / 2 := by
        have hle := hammingWeight_le (Fin.init T); dsimp only [k₀]; omega
      have hw_arg : w - a.val + 2 = 2 * k₀ + 1 := by dsimp only [k₀]; omega
      have hT₁_iff : (∃ k, (1 ≤ k ∧ k ≤ (m + 1) / 2) ∧
          (csrIntraNext (m + 1) S = U (2 * k + 1) ∨
            csrIntraNext (m + 1) S = companionState (U (2 * k + 1)))) ↔
          T₁ = U (w - a.val + 2) := by
        rw [hIntra, hw_arg]
        obtain ⟨hUlast, _⟩ := (isBridgingState_iff_of_one_le hn k₀ (U (2 * k₀ + 1))).mp
          (hU k₀ hk₀_lo hk₀_hi)
        have hUlast' : U (2 * k₀ + 1) (Fin.last m) = 1 := hUlast
        have hT₁_last : T₁ (Fin.last m) = 1 := by
          dsimp only [T₁]; rw [fsrNext_apply, Fin.val_last, dite_eq_right (by omega)]
        have hinit_T₁ : Fin.init T₁ = Fin.init T := by
          ext i; dsimp only [Fin.init, T₁, T]
          rw [fsrNext_apply, fsrNext_apply, Fin.val_castSucc, dite_eq_left (by omega),
            dite_eq_left (by omega)]
        refine ⟨fun ⟨k, ⟨hk1, hkr⟩, hTk⟩ ↦ ?_, fun hT₁U ↦ ⟨k₀, ⟨hk₀_lo, hk₀_hi⟩, ?_⟩⟩
        · have hwT_k : hammingWeight (Fin.init T) = 2 * k - 1 :=
            (congr_arg hammingWeight (init_eq_of_eq_or_companion hTk)).trans
              (hammingWeight_init_of_isBridgingState (hU k hk1 hkr))
          have hkk₀ : k = k₀ := by dsimp only [k₀] at *; omega
          rw [hkk₀] at hTk
          rw [← Fin.snoc_init_self T₁, ← Fin.snoc_init_self (U (2 * k₀ + 1)), hinit_T₁,
            init_eq_of_eq_or_companion hTk, hT₁_last, hUlast']
        · have hinit_eq : Fin.init T = Fin.init (U (2 * k₀ + 1)) := by rw [← hinit_T₁, hT₁U]
          rcases zmod2_eq_zero_or_one (T (Fin.last m)) with h0 | h1
          · right
            have hcomp_last : companionState (U (2 * k₀ + 1)) (Fin.last m) = 0 := by
              rw [companionState_apply, Fin.val_last, ite_eq_left rfl, hUlast', zmod2_add_self]
            rw [← Fin.snoc_init_self T, ← Fin.snoc_init_self (companionState (U (2 * k₀ + 1))),
              init_companionState_eq, hinit_eq, h0, hcomp_last]
          · left
            rw [← Fin.snoc_init_self T, ← Fin.snoc_init_self (U (2 * k₀ + 1)), hinit_eq, h1,
              hUlast']
      by_cases hTU : T₁ = U (w - a.val + 2)
      · rw [hjoin_yes (hT₁_iff.mpr hTU), hIntra, hnext_of p ?_, hfsr_intcha]
        rw [csrAlgFeedback_def, dite_eq_left hn, csrAlgOut_def]
        change (if p + a = 1 then if T₁ = U (w - a.val + 2) then _ else _ else _ :
          ZMod 2 × ZMod 2 × ℕ).1 = p
        rw [ite_eq_left hpa, ite_eq_left hTU, nextBitIntCha_fst]
      · rw [hjoin_no (mt hT₁_iff.mp hTU), hIntra, hnext_of (p + 1) ?_, hfsr_stab]
        rw [csrAlgFeedback_def, dite_eq_left hn, csrAlgOut_def]
        change (if p + a = 1 then if T₁ = U (w - a.val + 2) then _ else _ else _ :
          ZMod 2 × ZMod 2 × ℕ).1 = p + 1
        rw [ite_eq_left hpa, ite_eq_right hTU, nextBitStab_fst]
    · have hp_eq : p = a :=
        (zmod2_add_eq_zero_iff p a).mp ((zmod2_ne_one_iff_eq_zero _).mp hpa)
      have hnot_bridge : ¬∃ k, (1 ≤ k ∧ k ≤ (m + 1) / 2) ∧
          (csrIntraNext (m + 1) S = U (2 * k + 1) ∨
            csrIntraNext (m + 1) S = companionState (U (2 * k + 1))) := by
        rintro ⟨k, ⟨hk1, hkr⟩, hUk⟩
        have hbk := hU k hk1 hkr
        obtain ⟨hnr1, hnr2⟩ := not_isNonRunPreferredOrCompanion_of_isBridgingState hbk
        have hTk : T = U (2 * k + 1) ∨ T = companionState (U (2 * k + 1)) := by
          rcases hUk with h1 | h2
          · have hs := congr_arg (csrIntraSwap (m + 1)) h1
            rw [csrIntraNext_def, csrIntraSwap_csrIntraSwap,
              csrIntraSwap_of_not_isNonRunPreferredOrCompanion hnr1] at hs; exact Or.inl hs
          · have hs := congr_arg (csrIntraSwap (m + 1)) h2
            rw [csrIntraNext_def, csrIntraSwap_csrIntraSwap,
              csrIntraSwap_of_not_isNonRunPreferredOrCompanion hnr2] at hs; exact Or.inr hs
        obtain ⟨hlast_k, hwk⟩ := (isBridgingState_iff_of_one_le hn k (U (2 * k + 1))).mp hbk
        have hp1 : p = a + 1 := csr_lemma4 hn hlast_k hwk hTk
        rw [hp_eq] at hp1; exact (by decide : ∀ x : ZMod 2, x ≠ x + 1) a hp1
      rw [hjoin_no hnot_bridge, csrIntraNext_eq_ite]
      have hpref_iff : IsNonRunPreferredOrCompanion (m + 1) T ↔
          ¬IsCyclicRunVec S_star ∧ preferredStateFromExtVec S_star = T₁ := by
        rw [hnrp_iff]; exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hp_eq, h1, h2⟩⟩
      by_cases hnrp : IsNonRunPreferredOrCompanion (m + 1) T
      · obtain ⟨hnrun, hpref⟩ := hpref_iff.mp hnrp
        rw [ite_eq_left hnrp, hnext_of p ?_, hfsr_intcha]
        rw [csrAlgFeedback_def, dite_eq_left hn, csrAlgOut_def]
        change (if p + a = 1 then _ else if IsCyclicRunVec S_star then _
          else if preferredStateFromExtVec S_star = T₁ then _ else _ : ZMod 2 × ZMod 2 × ℕ).1 = p
        rw [ite_eq_right hpa, ite_eq_right hnrun, ite_eq_left hpref, nextBitIntCha_fst]
      · rw [ite_eq_right hnrp, hnext_of (p + 1) ?_, hfsr_stab]
        rw [csrAlgFeedback_def, dite_eq_left hn, csrAlgOut_def]
        change (if p + a = 1 then _ else if IsCyclicRunVec S_star then _
          else if preferredStateFromExtVec S_star = T₁ then _ else _ :
          ZMod 2 × ZMod 2 × ℕ).1 = p + 1
        rw [ite_eq_right hpa]
        by_cases hrun : IsCyclicRunVec S_star
        · rw [ite_eq_left hrun, nextBitStab_fst]
        · rw [ite_eq_right hrun,
            ite_eq_right (fun hp' ↦ hnrp (hpref_iff.mpr ⟨hrun, hp'⟩)), nextBitStab_fst]

private lemma csrInterJoinAux_orbits {n : ℕ} {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) :
    ∀ m ≤ n / 2,
      Function.Bijective (csrInterJoinAux U m) ∧
        (Function.periodicOrbit (csrInterJoinAux U m) (canonicalWeightVec n 1)).toFinset =
          (Finset.univ.filter fun S : Fin n → ZMod 2 ↦
            stateExtendedWeight (csrFeedback n) S ≤ 2 * m + 1) ∧
        ∀ k, m < k → k ≤ n / 2 →
          (Function.periodicOrbit (csrInterJoinAux U m)
            (canonicalWeightVec n (2 * k + 1))).toFinset =
            Finset.univ.filter fun S : Fin n → ZMod 2 ↦
              stateExtendedWeight (csrFeedback n) S = 2 * k + 1
  | 0, _ => by
    obtain ⟨hbij, hmain⟩ := csrIntraNext_mainCycle n
    rw [csrInterJoinAux_zero]
    refine ⟨hbij, ?_, fun k _ hk ↦ hmain k hk⟩
    rw [hmain 0 (Nat.zero_le _)]; ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨r, hr⟩ := odd_stateExtendedWeight_csr S; omega
  | m + 1, hm => by
    obtain ⟨hbij, hle_m, hgt_m⟩ := csrInterJoinAux_orbits hU m (by omega)
    let k₀ := m + 1
    have hk₀_lo : 1 ≤ k₀ := Nat.succ_pos m
    have hn : 1 ≤ n := by omega
    rw [csrInterJoinAux_succ, ite_eq_left ⟨hk₀_lo, hm⟩]
    let π := csrInterJoinAux U m
    let y := U (2 * k₀ + 1)
    let x := companionState y
    obtain ⟨hy_last, hy_w⟩ := (isBridgingState_iff_of_one_le hn k₀ y).mp (hU k₀ hk₀_lo hm)
    have hns := isNonsingular_csrFeedback hn
    let Cy := Function.periodicOrbit (fsrNext (csrFeedback n)) y
    have hCy : Cy ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles y
    have hyCy : y ∈ Cy := Function.self_mem_periodicOrbit (hns.mem_periodicPts y)
    obtain ⟨_, hwy_cyc, hCx, _, hwx_cyc⟩ := csr_lemma3 hn hk₀_lo hCy hyCy hy_last hy_w
    have hwy : stateExtendedWeight (csrFeedback n) y = 2 * k₀ + 1 := by
      rw [← (csr_hasConstExtendedWeight hCy).cycleExtendedWeight_eq hyCy, hwy_cyc]
    have hwx : stateExtendedWeight (csrFeedback n) x = 2 * m + 1 := by
      have hxCx : x ∈ Function.periodicOrbit (fsrNext (csrFeedback n)) x :=
        Function.self_mem_periodicOrbit (hns.mem_periodicPts x)
      rw [← (csr_hasConstExtendedWeight hCx).cycleExtendedWeight_eq hxCx, hwx_cyc]
      dsimp only [k₀]; omega
    let R₁ := canonicalWeightVec n 1
    let Rk₀ := canonicalWeightVec n (2 * k₀ + 1)
    have hx_mem : x ∈ Function.periodicOrbit π R₁ := by
      rw [← mem_cycle_toFinset_iff, hle_m, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
    have hy_mem : y ∈ Function.periodicOrbit π Rk₀ := by
      rw [← mem_cycle_toFinset_iff, hgt_m k₀ (by omega) hm, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwy⟩
    have horb_x : Function.periodicOrbit π x = Function.periodicOrbit π R₁ :=
      periodicOrbit_eq_of_mem hbij hx_mem
    have horb_y : Function.periodicOrbit π y = Function.periodicOrbit π Rk₀ :=
      periodicOrbit_eq_of_mem hbij hy_mem
    have hy_not_x : y ∉ Function.periodicOrbit π x := by
      rw [horb_x, ← mem_cycle_toFinset_iff, hle_m, Finset.mem_filter]
      rintro ⟨_, hle⟩; dsimp only [k₀] at hwy; omega
    have hswap_comm : (fun S ↦ Equiv.swap y x (π S)) = fun S ↦ Equiv.swap x y (π S) := by
      funext S; rw [Equiv.swap_comm]
    change Function.Bijective (fun S ↦ Equiv.swap y x (π S)) ∧ _
    rw [hswap_comm]
    let π' : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun S ↦ Equiv.swap x y (π S)
    have hbij' : Function.Bijective π' := bijective_swap_comp hbij x y
    obtain ⟨_, hfin_merged⟩ := toFinset_periodicOrbit_swap_comp hbij hy_not_x
    refine ⟨hbij', ?_, fun k hkm hk_hi ↦ ?_⟩
    · have hR₁_in_x : R₁ ∈ Function.periodicOrbit π' x := by
        rw [← mem_cycle_toFinset_iff]
        change R₁ ∈ (Function.periodicOrbit (fun w ↦ Equiv.swap x y (π w)) x).toFinset
        rw [hfin_merged, Finset.mem_union, horb_x, mem_cycle_toFinset_iff]
        exact Or.inl (Function.self_mem_periodicOrbit (hbij.injective.mem_periodicPts R₁))
      change (Function.periodicOrbit π' R₁).toFinset = _
      rw [periodicOrbit_eq_of_mem hbij' hR₁_in_x]
      change (Function.periodicOrbit (fun w ↦ Equiv.swap x y (π w)) x).toFinset = _
      rw [hfin_merged, horb_x, horb_y, hle_m, hgt_m k₀ (by omega) hm]
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨r, hr⟩ := odd_stateExtendedWeight_csr S; dsimp only [k₀]; omega
    · let Rk := canonicalWeightVec n (2 * k + 1)
      have hwRk : stateExtendedWeight (csrFeedback n) Rk = 2 * k + 1 := by
        rw [stateExtendedWeight_def, extendedState_csr_canonicalWeightVec_odd hk_hi,
          hammingWeight_canonicalWeightVec_of_le (by omega)]
      have hRk_not_x : Rk ∉ Function.periodicOrbit π x := by
        rw [horb_x, ← mem_cycle_toFinset_iff, hle_m, Finset.mem_filter, hwRk]
        rintro ⟨_, _⟩; omega
      have hRk_not_y : Rk ∉ Function.periodicOrbit π y := by
        rw [horb_y, ← mem_cycle_toFinset_iff, hgt_m k₀ (by omega) hm, Finset.mem_filter, hwRk]
        rintro ⟨_, heq⟩; dsimp only [k₀] at heq; omega
      change (Function.periodicOrbit (fun w ↦ Equiv.swap x y (π w)) Rk).toFinset = _
      rw [periodicOrbit_swap_comp_other hbij hRk_not_x hRk_not_y]
      exact hgt_m k (by omega) hk_hi

/-- For every valid bridging family `U`, the feedback function `csrAlgFeedback U` is nonsingular
(equivalently, `csrAlgNext U` is bijective on `Fin n → ZMod 2`). -/
theorem isNonsingular_csrAlgFeedback {n : ℕ} {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) :
    IsNonsingular (csrAlgFeedback U) := by
  rw [isNonsingular_def, ← funext (csrAlgNext_def U), ← csrInterJoinAux_eq_csrAlgNext hU]
  exact (csrInterJoinAux_orbits hU (n / 2) le_rfl).1

/-- For every valid bridging family `U`, `csrAlgNext U` is bijective on `Fin n → ZMod 2`. -/
theorem bijective_csrAlgNext {n : ℕ} {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) :
    Function.Bijective (csrAlgNext U) :=
  isNonsingular_csrAlgFeedback hU

/-- Full-period theorem: for every `n : ℕ`, every valid bridging family `U`, and every initial
state `S₁ : Fin n → ZMod 2`, `csrAlgNext U` has minimal period $2^n$ at `S₁`. -/
theorem minimalPeriod_csrAlgNext_eq_two_pow {n : ℕ} {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) (S₁ : Fin n → ZMod 2) :
    Function.minimalPeriod (csrAlgNext U) S₁ = 2 ^ n := by
  obtain ⟨hbij, hfull, _⟩ := csrInterJoinAux_orbits hU (n / 2) le_rfl
  rw [csrInterJoinAux_eq_csrAlgNext hU] at hbij hfull
  have huniv : (Function.periodicOrbit (csrAlgNext U) (canonicalWeightVec n 1)).toFinset =
      Finset.univ := by
    rw [hfull]; ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨r, hr⟩ := odd_stateExtendedWeight_csr S
    have hle := stateExtendedWeight_le (csrFeedback n) S; omega
  have hS₁_mem : S₁ ∈ Function.periodicOrbit (csrAlgNext U) (canonicalWeightVec n 1) := by
    rw [← mem_cycle_toFinset_iff, huniv]; exact Finset.mem_univ S₁
  have horb_S₁ : Function.periodicOrbit (csrAlgNext U) S₁ =
      Function.periodicOrbit (csrAlgNext U) (canonicalWeightVec n 1) :=
    periodicOrbit_eq_of_mem hbij hS₁_mem
  have hcard : (Function.periodicOrbit (csrAlgNext U) S₁).toFinset.card =
      Function.minimalPeriod (csrAlgNext U) S₁ := by
    rw [card_cycle_toFinset_of_nodup Function.nodup_periodicOrbit, Function.periodicOrbit_length]
  rw [← hcard, horb_S₁, huniv, Finset.card_univ, card_stateSpace]

/-- Exact termination and full-period specification of the `csrAlgStep` state-machine loop: for
`1 ≤ n`, valid bridging family `U`, and initial state `S₁`, iterating `csrAlgStep U` from
`(S₁, stateParity S₁, hammingWeight S₁)` returns to `S₁` at step $2^n$ and at no earlier step
`1 ≤ t < 2 ^ n`. -/
theorem csrAlgStep_terminates_at_two_pow {n : ℕ} (hn : 1 ≤ n) {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) (S₁ : Fin n → ZMod 2) :
    ((csrAlgStep U)^[2 ^ n] (S₁, stateParity S₁, hammingWeight S₁)).1 = S₁ ∧
      ∀ t, 1 ≤ t → t < 2 ^ n →
        ((csrAlgStep U)^[t] (S₁, stateParity S₁, hammingWeight S₁)).1 ≠ S₁ := by
  have hmin := minimalPeriod_csrAlgNext_eq_two_pow hU S₁
  refine ⟨?_, fun t ht1 htlt heq ↦ ?_⟩
  · rw [csrAlgStep_iterate hn U S₁ (2 ^ n), ← hmin]; exact Function.iterate_minimalPeriod
  · rw [csrAlgStep_iterate hn U S₁ t] at heq
    have hper : Function.IsPeriodicPt (csrAlgNext U) t S₁ := heq
    have hle := hper.minimalPeriod_le (by omega); omega

/-- De Bruijn sequence correctness theorem: for every `1 ≤ n`, every valid bridging family `U`, and
every initial state `S₁ : Fin n → ZMod 2`, `csrAlgStream U S₁` is a binary de Bruijn sequence of
order `n`. -/
theorem isDeBruijnSeq_csrAlgStream {n : ℕ} (hn : 1 ≤ n) {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) (S₁ : Fin n → ZMod 2) :
    IsDeBruijnSeq n (csrAlgStream U S₁) :=
  isDeBruijnSeq_fsrStream_of_minimalPeriod_eq_two_pow hn
    (minimalPeriod_csrAlgNext_eq_two_pow hU S₁)

/-- Exact count of valid bridging state tuples `(U_3, U_5, …, U_{2⌊n/2⌋+1})`: for `1 ≤ n`, there
are $\prod_{k=1}^{\lfloor n/2 \rfloor} \binom{n - 1}{2k - 1}$ tuples
`V : Fin (n / 2) → (Fin n → ZMod 2)` satisfying `IsBridgingState (j.val + 1) (V j)` for all
`j : Fin (n / 2)`. -/
theorem card_validBridgingTuples {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun V : Fin (n / 2) → (Fin n → ZMod 2) ↦
      ∀ j : Fin (n / 2), IsBridgingState (j.val + 1) (V j)).card =
      ∏ k ∈ Finset.Icc 1 (n / 2), (n - 1).choose (2 * k - 1) := by
  let t : Fin (n / 2) → Finset (Fin n → ZMod 2) :=
    fun j ↦ Finset.univ.filter (IsBridgingState (n := n) (j.val + 1))
  have hfeq : (Finset.univ.filter fun V : Fin (n / 2) → (Fin n → ZMod 2) ↦
      ∀ j : Fin (n / 2), IsBridgingState (j.val + 1) (V j)) = Fintype.piFinset t := by
    ext V; simp [t, Fintype.mem_piFinset]
  rw [hfeq, Fintype.card_piFinset,
    Finset.prod_congr rfl fun j _ ↦ card_bridgingStates hn (Nat.succ_pos j.val)]
  refine Finset.prod_bij (fun (j : Fin (n / 2)) _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j.val, by have := j.isLt; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### 3. Shift Invariance and Worked $\mathrm{CSR}_7$ Examples -/

private lemma periodic_mod_eq {a : ℕ → ZMod 2} {p : ℕ} (hp : ∀ i, a (i + p) = a i) (m : ℕ) :
    a (m % p) = a m := by
  have hmul : ∀ r q : ℕ, a (r + q * p) = a r := fun r q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, hp, ih]
  conv_rhs => rw [← Nat.div_add_mod m p, mul_comm, add_comm]
  exact (hmul (m % p) (m / p)).symm

/-- Left-shifting a binary de Bruijn sequence of order `n` by one position preserves
`IsDeBruijnSeq n`. -/
theorem IsDeBruijnSeq.seqShift {n : ℕ} {a : ℕ → ZMod 2} (ha : IsDeBruijnSeq n a) :
    IsDeBruijnSeq n (Papers.arxiv_2011_09939.seqShift a) := by
  obtain ⟨hper, hinj⟩ := (isDeBruijnSeq_def n a).mp ha
  have hmod_eq := periodic_mod_eq hper
  rw [isDeBruijnSeq_def]
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hwin ↦ ?_⟩
  · rw [seqShift_apply, seqShift_apply, show i + 2 ^ n + 1 = (i + 1) + 2 ^ n by omega, hper]
  · have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let k₁ : Fin (2 ^ n) := ⟨(i₁.val + 1) % 2 ^ n, Nat.mod_lt _ hpos⟩
    let k₂ : Fin (2 ^ n) := ⟨(i₂.val + 1) % 2 ^ n, Nat.mod_lt _ hpos⟩
    have hwin' : (fun j : Fin n ↦ a (k₁.val + j.val)) = fun j : Fin n ↦ a (k₂.val + j.val) := by
      ext j
      have hj : a (i₁.val + j.val + 1) = a (i₂.val + j.val + 1) := congr_fun hwin j
      rw [← hmod_eq (k₁.val + j.val), Nat.mod_add_mod, hmod_eq,
        show i₁.val + 1 + j.val = i₁.val + j.val + 1 by omega, hj,
        ← show i₂.val + 1 + j.val = i₂.val + j.val + 1 by omega, ← hmod_eq, ← Nat.mod_add_mod,
        hmod_eq]
    have hk_eq : (i₁.val + 1) % 2 ^ n = (i₂.val + 1) % 2 ^ n := congr_arg Fin.val (hinj hwin')
    have hm : ∀ x < 2 ^ n, (x + 1) % 2 ^ n = if x + 1 = 2 ^ n then 0 else x + 1 := fun x hx ↦ by
      split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]
    rw [hm i₁.val i₁.isLt, hm i₂.val i₂.isLt] at hk_eq
    apply Fin.ext; split_ifs at hk_eq <;> omega

/-- Shifting a binary de Bruijn sequence of order `n` left by `r` positions preserves
`IsDeBruijnSeq n`. -/
theorem IsDeBruijnSeq.iterate_seqShift {n : ℕ} {a : ℕ → ZMod 2} (ha : IsDeBruijnSeq n a)
    (r : ℕ) : IsDeBruijnSeq n (Papers.arxiv_2011_09939.seqShift^[r] a) := by
  induction r with
  | zero => exact ha
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.seqShift

/-- For every `1 ≤ n`, valid bridging family `U`, and initial state `S₁`, the sequence of emitted
feedback bits `fun k ↦ csrAlgFeedback U ((csrAlgNext U)^[k] S₁)` equals
`seqShift^[n] (csrAlgStream U S₁)` and is a binary de Bruijn sequence of order `n`. -/
theorem isDeBruijnSeq_csrAlgFeedback_iterate {n : ℕ} (hn : 1 ≤ n) {U : ℕ → Fin n → ZMod 2}
    (hU : IsValidBridgingFamily U) (S₁ : Fin n → ZMod 2) :
    (fun k ↦ csrAlgFeedback U ((csrAlgNext U)^[k] S₁)) =
      seqShift^[n] (csrAlgStream U S₁) ∧
      IsDeBruijnSeq n (fun k ↦ csrAlgFeedback U ((csrAlgNext U)^[k] S₁)) := by
  have heq : (fun k ↦ csrAlgFeedback U ((csrAlgNext U)^[k] S₁)) =
      seqShift^[n] (csrAlgStream U S₁) := by
    ext k; rw [iterate_seqShift_apply, csrAlgStream_def, funext (csrAlgNext_def U)]
    exact apply_iterate_fsrNext_eq_fsrStream hn (csrAlgFeedback U) S₁ k
  exact ⟨heq, heq.symm ▸ (isDeBruijnSeq_csrAlgStream hn hU S₁).iterate_seqShift n⟩

/-- $1$-based decimal state encoding `base2Val S + 1`, mapping `(0, …, 0)` to `1` and
`(1, …, 1)` to `2 ^ n`. -/
def decimalStateCode {n : ℕ} (S : Fin n → ZMod 2) : ℕ := base2Val S + 1

theorem decimalStateCode_def {n : ℕ} (S : Fin n → ZMod 2) :
    decimalStateCode S = base2Val S + 1 := rfl

/-- Decoding a $1$-based decimal state code `d` into `Fin n → ZMod 2` via `ofBase2Val n (d - 1)`. -/
def ofDecimalStateCode (n d : ℕ) : Fin n → ZMod 2 := ofBase2Val n (d - 1)

theorem ofDecimalStateCode_def (n d : ℕ) : ofDecimalStateCode n d = ofBase2Val n (d - 1) := rfl

@[simp, grind =] theorem ofDecimalStateCode_decimalStateCode {n : ℕ} (S : Fin n → ZMod 2) :
    ofDecimalStateCode n (decimalStateCode S) = S := by simp [ofDecimalStateCode, decimalStateCode]

/-- `decimalStateCode` takes values in `[1, 2 ^ n]`. -/
theorem decimalStateCode_bounds {n : ℕ} (S : Fin n → ZMod 2) :
    1 ≤ decimalStateCode S ∧ decimalStateCode S ≤ 2 ^ n := by
  have hlt := base2Val_lt_two_pow S; rw [decimalStateCode_def]; omega

/-- `decimalStateCode` is injective on `Fin n → ZMod 2`. -/
theorem decimalStateCode_injective {n : ℕ} : Function.Injective (@decimalStateCode n) :=
  fun S₁ S₂ h ↦ by
    rw [← ofDecimalStateCode_decimalStateCode S₁, ← ofDecimalStateCode_decimalStateCode S₂, h]

/-- Round-trip identity `decimalStateCode (ofDecimalStateCode n d) = d` for `1 ≤ d ≤ 2 ^ n`. -/
theorem decimalStateCode_ofDecimalStateCode {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ n) :
    decimalStateCode (ofDecimalStateCode n d) = d := by
  have hlt : d - 1 < 2 ^ n := by omega
  have hb : base2Val (ofBase2Val n (d - 1)) = d - 1 := by
    rw [base2Val_def]; conv_rhs => rw [eq_sum_two_adic_of_lt_two_pow hlt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofBase2Val_apply]; cases (d - 1).testBit (n - 1 - (i : ℕ)) <;> rfl
  rw [decimalStateCode_def, ofDecimalStateCode_def, hb]; omega

/-- Complete cycle distribution of $\mathrm{CSR}_7$: there are $16$ cycles in total, every cycle has
length $8$, and the numbers of cycles of extended weights $1, 3, 5, 7$ are $1, 7, 7, 1$,
respectively. -/
theorem csr7_cycle_distribution :
    (fsrCycles (csrFeedback 7)).card = 16 ∧
      (∀ C ∈ fsrCycles (csrFeedback 7), C.length = 8) ∧
      ((fsrCycles (csrFeedback 7)).filter fun C ↦
        cycleExtendedWeight (csrFeedback 7) C = 1).card = 1 ∧
      ((fsrCycles (csrFeedback 7)).filter fun C ↦
        cycleExtendedWeight (csrFeedback 7) C = 3).card = 7 ∧
      ((fsrCycles (csrFeedback 7)).filter fun C ↦
        cycleExtendedWeight (csrFeedback 7) C = 5).card = 7 ∧
      ((fsrCycles (csrFeedback 7)).filter fun C ↦
        cycleExtendedWeight (csrFeedback 7) C = 7).card = 1 := by
  have hns := isNonsingular_csrFeedback (by omega : 1 ≤ 7)
  have hmul : ∀ w : ℕ, 8 * ((fsrCycles (csrFeedback 7)).filter fun C ↦
      cycleExtendedWeight (csrFeedback 7) C = w).card =
      (Finset.univ.filter fun S : Fin 7 → ZMod 2 ↦
        stateExtendedWeight (csrFeedback 7) S = w).card := fun w ↦ by
    let P := Finset.univ.filter fun S : Fin 7 → ZMod 2 ↦ stateExtendedWeight (csrFeedback 7) S = w
    let Cs := (fsrCycles (csrFeedback 7)).filter fun C ↦ cycleExtendedWeight (csrFeedback 7) C = w
    have hmaps : ∀ S ∈ P, Function.periodicOrbit (fsrNext (csrFeedback 7)) S ∈ Cs := fun S hS ↦ by
      have hwS : stateExtendedWeight (csrFeedback 7) S = w := (Finset.mem_filter.mp hS).2
      have hC := hns.periodicOrbit_mem_fsrCycles S
      have hSC := Function.self_mem_periodicOrbit (hns.mem_periodicPts S)
      exact Finset.mem_filter.mpr
        ⟨hC, ((csr_hasConstExtendedWeight hC).cycleExtendedWeight_eq hSC).trans hwS⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ C ∈ Cs,
        (P.filter fun S ↦ Function.periodicOrbit (fsrNext (csrFeedback 7)) S = C).card = 8 := by
      intro C hC; obtain ⟨hC_mem, hC_w⟩ := Finset.mem_filter.mp hC
      have hfeq : (P.filter fun S ↦ Function.periodicOrbit (fsrNext (csrFeedback 7)) S = C) =
          C.toFinset := by
        ext S; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, mem_cycle_toFinset_iff]
        refine ⟨fun ⟨_, horb⟩ ↦ horb ▸ Function.self_mem_periodicOrbit (hns.mem_periodicPts S),
          fun hSC ↦ ⟨?_, (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC_mem hSC).2.1⟩⟩
        rw [← (csr_hasConstExtendedWeight hC_mem).cycleExtendedWeight_eq hSC, hC_w]
      rw [hfeq, card_cycle_toFinset_of_nodup (nodup_of_mem_fsrCycles hC_mem),
        length_eq_eight_of_mem_csrCycles_seven hC_mem]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hw0 := (hmul 1).trans (card_filter_stateExtendedWeight_csr 7 0)
  have hw1 := (hmul 3).trans (card_filter_stateExtendedWeight_csr 7 1)
  have hw2 := (hmul 5).trans (card_filter_stateExtendedWeight_csr 7 2)
  have hw3 := (hmul 7).trans (card_filter_stateExtendedWeight_csr 7 3)
  rw [show Nat.choose 8 1 = 8 by decide] at hw0; rw [show Nat.choose 8 3 = 56 by decide] at hw1
  rw [show Nat.choose 8 5 = 56 by decide] at hw2; rw [show Nat.choose 8 7 = 8 by decide] at hw3
  exact ⟨card_csrCycles_seven, fun _ hC ↦ length_eq_eight_of_mem_csrCycles_seven hC,
    by omega, by omega, by omega, by omega⟩

private lemma forall_fin128_iff (P : Fin 128 → Prop) :
    (∀ i : Fin 128, P i) ↔
      ∀ q : Fin 8, ∀ r : Fin 16,
        P ⟨16 * q.val + r.val, by have := q.isLt; have := r.isLt; omega⟩ := by
  refine ⟨fun h q r ↦ h _, fun h i ↦ ?_⟩
  have h1 := h ⟨i.val / 16, by have := i.isLt; omega⟩ ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have heq : (⟨16 * (i.val / 16) + i.val % 16, by omega⟩ : Fin 128) = i :=
    Fin.ext (Nat.div_add_mod i.val 16)
  rwa [heq] at h1

private def list4x32 {α : Type*} (f : Fin 128 → α) : List α :=
  ((List.finRange 32).map fun j ↦ f ⟨j.val, by omega⟩) ++
    (((List.finRange 32).map fun j ↦ f ⟨32 + j.val, by omega⟩) ++
      (((List.finRange 32).map fun j ↦ f ⟨64 + j.val, by omega⟩) ++
        ((List.finRange 32).map fun j ↦ f ⟨96 + j.val, by omega⟩)))

private lemma list4x32_eq_map_finRange {α : Type*} (f : Fin 128 → α) :
    list4x32 f = (List.finRange 128).map f := by
  refine List.ext_getElem (by simp [list4x32]) fun i h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_finRange]
  have hi : i < 128 := by simpa using h2
  dsimp only [list4x32] at h1 ⊢
  by_cases h32 : i < 32
  · rw [List.getElem_append_left (by simp [h32])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_finRange]
    by_cases h64 : i - 32 < 32
    · rw [List.getElem_append_left (by simp [h64]), List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext; simp only [Fin.val_cast]; omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      by_cases h96 : i - 32 - 32 < 32
      · rw [List.getElem_append_left (by simp [h96]), List.getElem_map, List.getElem_finRange]
        congr 1; apply Fin.ext; simp only [Fin.val_cast]; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        congr 1; apply Fin.ext; simp only [Fin.val_cast]; omega

private def fastCode7 (S : Fin 7 → ZMod 2) : ℕ :=
  (S 0).val * 64 + (S 1).val * 32 + (S 2).val * 16 + (S 3).val * 8 +
    (S 4).val * 4 + (S 5).val * 2 + (S 6).val + 1

private lemma fastCode7_eq (S : Fin 7 → ZMod 2) : fastCode7 S = decimalStateCode S := by
  rw [decimalStateCode_def, base2Val_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  change fastCode7 S = ((S 0).val * 64 + ((S 1).val * 32 + ((S 2).val * 16 + ((S 3).val * 8 +
    ((S 4).val * 4 + ((S 5).val * 2 + (S 6).val * 1)))))) + 1
  dsimp only [fastCode7]; ring

private def fastCsrNext7 (S : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 :=
  ![S 1, S 2, S 3, S 4, S 5, S 6, S 0 + S 1 + S 2 + S 3 + S 4 + S 5 + S 6 + 1]

private lemma fastCsrNext7_eq (S : Fin 7 → ZMod 2) :
    fastCsrNext7 S = fsrNext (csrFeedback 7) S := by
  ext ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> try rfl
  · change S 0 + S 1 + S 2 + S 3 + S 4 + S 5 + S 6 + 1 = fsrNext (csrFeedback 7) S (Fin.last 6)
    rw [fsrNext_apply, Fin.val_last, dite_eq_right (by omega), csrFeedback_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change _ = (S 0 + (S 1 + (S 2 + (S 3 + (S 4 + (S 5 + S 6)))))) + 1; ring
  · omega

private def fastCompanion7 (S : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 :=
  ![S 0, S 1, S 2, S 3, S 4, S 5, S 6 + 1]

private lemma fastCompanion7_eq (S : Fin 7 → ZMod 2) : fastCompanion7 S = companionState S := by
  ext ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> [rfl; rfl; rfl; rfl; rfl; rfl; rfl;
    omega]

private def fastExtState7 (S : Fin 7 → ZMod 2) : Fin 8 → ZMod 2 :=
  ![S 0, S 1, S 2, S 3, S 4, S 5, S 6, S 0 + S 1 + S 2 + S 3 + S 4 + S 5 + S 6 + 1]

private lemma fastExtState7_eq (S : Fin 7 → ZMod 2) :
    fastExtState7 S = extendedState (csrFeedback 7) S := by
  ext ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> try rfl
  · change S 0 + S 1 + S 2 + S 3 + S 4 + S 5 + S 6 + 1 =
      extendedState (csrFeedback 7) S (Fin.last 7)
    rw [extendedState_last, csrFeedback_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change _ = (S 0 + (S 1 + (S 2 + (S 3 + (S 4 + (S 5 + S 6)))))) + 1; ring
  · omega

private def fastBase2Val8 (e : Fin 8 → ZMod 2) : ℕ :=
  (e 0).val * 128 + (e 1).val * 64 + (e 2).val * 32 + (e 3).val * 16 +
    (e 4).val * 8 + (e 5).val * 4 + (e 6).val * 2 + (e 7).val

private lemma fastBase2Val8_eq (e : Fin 8 → ZMod 2) : fastBase2Val8 e = base2Val e := by
  rw [base2Val_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  change fastBase2Val8 e = (e 0).val * 128 + ((e 1).val * 64 + ((e 2).val * 32 +
    ((e 3).val * 16 + ((e 4).val * 8 + ((e 5).val * 4 + ((e 6).val * 2 + (e 7).val * 1))))))
  dsimp only [fastBase2Val8]; ring

private lemma preferredState_of_canonical_no_longer_run {n t : ℕ} (ht1 : 1 ≤ t)
    {P : Fin n → ZMod 2}
    (hcan : IsCanonicalExtForm t (extendedState (csrFeedback n) P))
    (hnolong : ¬HasCyclicOnesRun (t + 1) (extendedState (csrFeedback n) P))
    (hmax : ∀ s : Fin (n + 1),
      IsCanonicalExtForm t (cyclicShiftVec s.val (extendedState (csrFeedback n) P)) →
        base2Val (cyclicShiftVec s.val (extendedState (csrFeedback n) P)) ≤
          base2Val (extendedState (csrFeedback n) P)) :
    let C := Function.periodicOrbit (fsrNext (csrFeedback n)) P
    C ∈ fsrCycles (csrFeedback n) ∧ ¬IsRunCycle n C ∧ preferredState n C = P := by
  let e := extendedState (csrFeedback n) P
  obtain ⟨r, hrt3, _, he_o, _, he_n1, _⟩ := id hcan
  have hn : 1 ≤ n := by omega
  have hlead_r : HasLeadingOnes t (cyclicShiftVec r e) := ⟨by omega, fun j hj ↦ by
    rw [cyclicShiftVec_apply]
    have hmod : ((j : ℕ) + r) % (n + 1) = r + (j : ℕ) := by
      rw [add_comm, Nat.mod_eq_of_lt (by omega)]
    exact (congr_arg e (Fin.ext hmod)).trans
      (he_o ⟨r + (j : ℕ), by omega⟩ (by dsimp only; omega) (by dsimp only; omega))⟩
  have ht_eq : maxCyclicOnesRun e = t := by
    refine le_antisymm ?_ (le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨r, hlead_r⟩)
    by_contra hgt; obtain ⟨s, _, hones⟩ := hasCyclicOnesRun_maxCyclicOnesRun e
    exact hnolong ⟨s, by omega, fun j hj ↦ hones j (by omega)⟩
  have hwt_gt : t + 1 ≤ hammingWeight e := by
    by_contra hle
    have hwe_eq : hammingWeight (cyclicShiftVec r e) = t := by
      have h1 := le_hammingWeight_of_hasLeadingOnes hlead_r
      rw [hammingWeight_cyclicShiftVec] at h1 ⊢; omega
    have heq_can := eq_canonicalWeightVec_of_hasLeadingOnes_hammingWeight (hwe_eq.symm ▸ hlead_r)
    rw [hwe_eq] at heq_can
    have hk := congr_fun heq_can ⟨n - 1 - r, by omega⟩
    rw [cyclicShiftVec_apply, canonicalWeightVec_apply, ite_eq_right (by dsimp only; omega)] at hk
    have hmod : (n - 1 - r + r) % (n + 1) = n - 1 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [(congr_arg e (Fin.ext hmod)).trans he_n1] at hk; exact absurd hk (by decide)
  have hnrun_e : ¬IsCyclicRunVec e := fun hrun ↦ by
    have := maxCyclicOnesRun_eq_hammingWeight_of_isCyclicRunVec hrun; omega
  obtain ⟨⟨s₀, hs₀⟩, hspec_can, hspec_max⟩ :=
    canonicalExtFromVec_spec (by omega : 2 ≤ hammingWeight e) hnrun_e
  have he_star : canonicalExtFromVec e = e := by
    apply base2Val_injective
    refine le_antisymm ?_ (hspec_max e ⟨0, cyclicShiftVec_zero e⟩ (ht_eq ▸ hcan))
    have hs_mod : cyclicShiftVec (s₀ % (n + 1)) e = canonicalExtFromVec e := by
      rw [cyclicShiftVec_mod, hs₀]
    rw [← hs_mod]
    exact hmax ⟨s₀ % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ (hs_mod.symm ▸ ht_eq ▸ hspec_can)
  have hns := isNonsingular_csrFeedback hn
  let C := Function.periodicOrbit (fsrNext (csrFeedback n)) P
  have hC : C ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles P
  have hPC : P ∈ C := Function.self_mem_periodicOrbit (hns.mem_periodicPts P)
  refine ⟨hC, fun hrun ↦ hnrun_e (hrun e (mem_extendedReps_iff.mpr ⟨P, hPC, rfl⟩)), ?_⟩
  rw [preferredState_eq_preferredStateFromExtVec hC hPC, preferredStateFromExtVec_def,
    ite_eq_right hnrun_e, he_star, init_extendedState]

private def example1PreferredCodes : Fin 12 → ℕ :=
  ![98, 50, 26, 14, 82, 74, 122, 62, 116, 118, 60, 110]

private def example1PreferredRuns : Fin 12 → ℕ := ![2, 2, 2, 2, 1, 1, 4, 4, 3, 3, 3, 2]

private def isIntraSwapCode7 (c : ℕ) : Bool :=
  decide (∃ j : Fin 12, c = example1PreferredCodes j ∨ c = example1PreferredCodes j - 1)

private lemma isNonRunPreferredOrCompanion_seven_iff (T : Fin 7 → ZMod 2) :
    IsNonRunPreferredOrCompanion 7 T ↔ isIntraSwapCode7 (fastCode7 T) = true := by
  classical
  have hc_ok : ∀ j : Fin 12,
      let P := ofDecimalStateCode 7 (example1PreferredCodes j)
      let e := fastExtState7 P
      let t := example1PreferredRuns j
      1 ≤ t ∧ IsCanonicalExtForm t e ∧ ¬HasCyclicOnesRun (t + 1) e ∧
        (∀ s : Fin 8, IsCanonicalExtForm t (cyclicShiftVec s.val e) →
          fastBase2Val8 (cyclicShiftVec s.val e) ≤ fastBase2Val8 e) ∧
        fastCode7 P = example1PreferredCodes j ∧
        fastCode7 (fastCompanion7 P) = example1PreferredCodes j - 1 := by decide
  have hinj_codes : Function.Injective example1PreferredCodes := by decide
  let cycOf : Fin 12 → Cycle (Fin 7 → ZMod 2) := fun j ↦
    Function.periodicOrbit (fsrNext (csrFeedback 7))
      (ofDecimalStateCode 7 (example1PreferredCodes j))
  have hcyc_props : ∀ j : Fin 12,
      cycOf j ∈ fsrCycles (csrFeedback 7) ∧ ¬IsRunCycle 7 (cycOf j) ∧
        preferredState 7 (cycOf j) = ofDecimalStateCode 7 (example1PreferredCodes j) := fun j ↦ by
    obtain ⟨ht1, hcan, hnolong, hmax, _, _⟩ := hc_ok j
    rw [fastExtState7_eq] at hcan hnolong hmax
    exact preferredState_of_canonical_no_longer_run ht1 hcan hnolong fun s hs ↦ by
      simpa [fastBase2Val8_eq] using hmax s hs
  have hinj_cyc : Function.Injective cycOf := fun j₁ j₂ h ↦ by
    have hc := congr_arg fastCode7 (congr_arg (preferredState 7) h)
    rw [(hcyc_props j₁).2.2, (hcyc_props j₂).2.2, (hc_ok j₁).2.2.2.2.1, (hc_ok j₂).2.2.2.2.1] at hc
    exact hinj_codes hc
  let nonRuns := (fsrCycles (csrFeedback 7)).filter fun C ↦ ¬IsRunCycle 7 C
  let runs := (fsrCycles (csrFeedback 7)).filter (IsRunCycle 7)
  have himg_sub : Finset.univ.image cycOf ⊆ nonRuns := fun C hC ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_filter.mpr ⟨(hcyc_props j).1, (hcyc_props j).2.1⟩
  let runCyc : Fin 4 → Cycle (Fin 7 → ZMod 2) := fun k ↦
    Function.periodicOrbit (fsrNext (csrFeedback 7)) (canonicalWeightVec 7 (2 * k.val + 1))
  have hrun_props : ∀ k : Fin 4, runCyc k ∈ runs ∧
      cycleExtendedWeight (csrFeedback 7) (runCyc k) = 2 * k.val + 1 := fun k ↦ by
    have hk : k.val ≤ 7 / 2 := by have := k.isLt; omega
    have hns := isNonsingular_csrFeedback (by omega : 1 ≤ 7)
    let R := canonicalWeightVec 7 (2 * k.val + 1)
    have hC : runCyc k ∈ fsrCycles (csrFeedback 7) := hns.periodicOrbit_mem_fsrCycles R
    have hRC : R ∈ runCyc k := Function.self_mem_periodicOrbit (hns.mem_periodicPts R)
    have hrun : IsRunCycle 7 (runCyc k) := (isRunCycle_iff_exists hC).mpr
      ⟨_, mem_extendedReps_iff.mpr ⟨R, hRC, rfl⟩,
        extendedState_csr_canonicalWeightVec_odd hk ▸
          isCyclicRunVec_canonicalWeightVec 8 (2 * k.val + 1)⟩
    have hw : cycleExtendedWeight (csrFeedback 7) (runCyc k) = 2 * k.val + 1 := by
      rw [(csr_hasConstExtendedWeight hC).cycleExtendedWeight_eq hRC, stateExtendedWeight_def,
        extendedState_csr_canonicalWeightVec_odd hk,
        hammingWeight_canonicalWeightVec_of_le (by omega)]
    exact ⟨Finset.mem_filter.mpr ⟨hC, hrun⟩, hw⟩
  have hinj_run : Function.Injective runCyc := fun k₁ k₂ h ↦ by
    have hw := congr_arg (cycleExtendedWeight (csrFeedback 7)) h
    rw [(hrun_props k₁).2, (hrun_props k₂).2] at hw; exact Fin.ext (by omega)
  have hcard_runs : 4 ≤ runs.card := by
    have hsub : Finset.univ.image runCyc ⊆ runs := fun C hC ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC; exact (hrun_props k).1
    simpa [Finset.card_image_of_injective _ hinj_run] using Finset.card_le_card hsub
  have hpart : runs.card + nonRuns.card = 16 := by
    rw [Finset.card_filter_add_card_filter_not, card_csrCycles_seven]
  have hnonRuns_eq : nonRuns = Finset.univ.image cycOf := by
    refine (Finset.eq_of_subset_of_card_le himg_sub ?_).symm
    rw [Finset.card_image_of_injective _ hinj_cyc, Finset.card_univ, Fintype.card_fin]; omega
  rw [isIntraSwapCode7, decide_eq_true_eq, isNonRunPreferredOrCompanion_def]
  refine ⟨fun ⟨C, hC, hnrun, hTP⟩ ↦ ?_, fun ⟨j, hcode⟩ ↦ ?_⟩
  · have hC_mem : C ∈ Finset.univ.image cycOf := by
      rw [← hnonRuns_eq]; exact Finset.mem_filter.mpr ⟨hC, hnrun⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC_mem
    rw [(hcyc_props j).2.2] at hTP
    rcases hTP with rfl | rfl
    · exact ⟨j, Or.inl (hc_ok j).2.2.2.2.1⟩
    · rw [← fastCompanion7_eq]; exact ⟨j, Or.inr (hc_ok j).2.2.2.2.2⟩
  · refine ⟨cycOf j, (hcyc_props j).1, (hcyc_props j).2.1, ?_⟩
    rw [(hcyc_props j).2.2]
    rcases hcode with h1 | h2
    · left; apply decimalStateCode_injective
      rw [← fastCode7_eq, ← fastCode7_eq, h1, (hc_ok j).2.2.2.2.1]
    · right; apply decimalStateCode_injective
      rw [← fastCode7_eq, ← fastCompanion7_eq, ← fastCode7_eq, h2, (hc_ok j).2.2.2.2.2]

private def fastIntraNext7 (S : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 :=
  let T := fastCsrNext7 S
  if isIntraSwapCode7 (fastCode7 T) then fastCompanion7 T else T

private lemma fastIntraNext7_eq : fastIntraNext7 = csrIntraNext 7 := by
  classical
  funext S; rw [csrIntraNext_eq_ite]; dsimp only [fastIntraNext7]
  rw [fastCsrNext7_eq, fastCompanion7_eq]
  have hiff := isNonRunPreferredOrCompanion_seven_iff (fsrNext (csrFeedback 7) S)
  by_cases h : IsNonRunPreferredOrCompanion 7 (fsrNext (csrFeedback 7) S)
  · rw [ite_eq_left h, hiff.mp h]; rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt hiff.mpr h)]; rfl

private def fastBridgeSwap7 (k : ℕ) (X : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 :=
  let V := canonicalBridgingFamily 7 (2 * k + 1)
  if X = V ∨ X = fastCompanion7 V then fastCompanion7 X else X

private lemma fastBridgeSwap7_eq (k : ℕ) (X : Fin 7 → ZMod 2) :
    fastBridgeSwap7 k X =
      Equiv.swap (canonicalBridgingFamily 7 (2 * k + 1))
        (companionState (canonicalBridgingFamily 7 (2 * k + 1))) X := by
  dsimp only [fastBridgeSwap7]; rw [fastCompanion7_eq, fastCompanion7_eq]
  let V := canonicalBridgingFamily 7 (2 * k + 1)
  by_cases h : X = V ∨ X = companionState V
  · rw [ite_eq_left h]
    rcases h with rfl | rfl
    · exact (Equiv.swap_apply_left V (companionState V)).symm
    · rw [companionState_companionState]; exact (Equiv.swap_apply_right V (companionState V)).symm
  · rw [ite_eq_right h]; push Not at h; exact (Equiv.swap_apply_of_ne_of_ne h.1 h.2).symm

private def fastAlgNext7 (S : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 :=
  fastBridgeSwap7 3 (fastBridgeSwap7 2 (fastBridgeSwap7 1 (fastIntraNext7 S)))

private lemma fastAlgNext7_eq : fastAlgNext7 = csrAlgNext (canonicalBridgingFamily 7) := by
  rw [← csrInterJoinAux_eq_csrAlgNext (isValidBridgingFamily_canonicalBridgingFamily 7)]
  funext S
  change fastBridgeSwap7 3 (fastBridgeSwap7 2 (fastBridgeSwap7 1 (fastIntraNext7 S))) =
    csrInterJoinAux (canonicalBridgingFamily 7) (7 / 2) S
  rw [show 7 / 2 = 3 from rfl, csrInterJoinAux_succ, ite_eq_left (by decide),
    csrInterJoinAux_succ, ite_eq_left (by decide), csrInterJoinAux_succ, ite_eq_left (by decide),
    csrInterJoinAux_zero, ← fastIntraNext7_eq, ← fastBridgeSwap7_eq 1, ← fastBridgeSwap7_eq 2,
    ← fastBridgeSwap7_eq 3]

private lemma iterate_decimalStateCode_of_step_table {n L : ℕ} (hL : 0 < L)
    {g : (Fin n → ZMod 2) → Fin n → ZMod 2} {tab : Fin L → ℕ}
    (hbds : ∀ i : Fin L, 1 ≤ tab i ∧ tab i ≤ 2 ^ n)
    (hstep : ∀ i : Fin L,
      g (ofDecimalStateCode n (tab i)) =
        ofDecimalStateCode n (tab ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∀ k : ℕ,
      g^[k] (ofDecimalStateCode n (tab ⟨0, hL⟩)) =
        ofDecimalStateCode n (tab ⟨k % L, Nat.mod_lt k hL⟩) ∧
      decimalStateCode (g^[k] (ofDecimalStateCode n (tab ⟨0, hL⟩))) =
        tab ⟨k % L, Nat.mod_lt k hL⟩ := by
  have hit : ∀ k : ℕ,
      g^[k] (ofDecimalStateCode n (tab ⟨0, hL⟩)) =
        ofDecimalStateCode n (tab ⟨k % L, Nat.mod_lt k hL⟩) := fun k ↦ by
    induction k with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.zero_mod]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep ⟨k % L, Nat.mod_lt k hL⟩]
      congr 2; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
  intro k; refine ⟨hit k, ?_⟩; rw [hit k]
  obtain ⟨h1, h2⟩ := hbds ⟨k % L, Nat.mod_lt k hL⟩
  exact decimalStateCode_ofDecimalStateCode h1 h2

/-- Decimal state codes of the 8-state Extended-Weight-$1$ main cycle $MC_0$ of $\mathrm{CSR}_7$. -/
def example1MC0 : Fin 8 → ℕ := ![1, 2, 3, 5, 9, 17, 33, 65]

/-- Verbatim printed 56-element decimal list for $MC_1$ in $\mathrm{CSR}_7$ (containing `16` at
$0$-based index `8`). -/
def example1MC1Literal : Fin 56 → ℕ :=
  ![4, 8, 15, 29, 57, 113, 98, 67, 16, 12, 23, 45, 89, 50,
    99, 69, 10, 20, 39, 77, 26, 51, 101, 74, 19, 38, 75, 21,
    42, 83, 37, 73, 18, 36, 71, 14, 27, 53, 105, 82, 35, 70,
    11, 22, 43, 85, 41, 81, 34, 68, 7, 13, 25, 49, 97, 66]

/-- Repaired 56-element decimal state cycle $MC_1$ of $\mathrm{CSR}_7$, replacing index `8` from
`16` to `6`. -/
def example1MC1Repaired : Fin 56 → ℕ := Function.update example1MC1Literal ⟨8, by decide⟩ 6

/-- Decimal state codes of the 56-state Extended-Weight-$5$ main cycle $MC_2$ of
$\mathrm{CSR}_7$. -/
def example1MC2 : Fin 56 → ℕ :=
  ![16, 32, 63, 125, 122, 116, 103, 78, 28, 56, 111, 93, 58, 115,
    102, 76, 24, 48, 95, 62, 123, 118, 107, 86, 44, 88, 47, 94,
    60, 119, 110, 91, 54, 108, 87, 46, 92, 55, 109, 90, 52, 104,
    79, 30, 59, 117, 106, 84, 40, 80, 31, 61, 121, 114, 100, 72]

/-- Decimal state codes of the 8-state Extended-Weight-$7$ main cycle $MC_3$ of $\mathrm{CSR}_7$. -/
def example1MC3 : Fin 8 → ℕ := ![64, 128, 127, 126, 124, 120, 112, 96]

/-- Verbatim 128-element decimal list printed for the joined $\mathrm{CSR}_7$ cycle (containing `16`
at both $0$-based index `56` and $0$-based index `120`). -/
def example1LiteralFull : List ℕ :=
  [64, 128, 127, 125, 122, 116, 103, 78, 28, 56, 111, 93, 58, 115, 102, 76,
   24, 48, 95, 62, 123, 118, 107, 86, 44, 88, 47, 94, 60, 119, 110, 91] ++
  ([54, 108, 87, 46, 92, 55, 109, 90, 52, 104, 79, 30, 59, 117, 106, 84,
    40, 80, 31, 61, 121, 113, 98, 67, 16, 12, 23, 45, 89, 50, 99, 69] ++
   ([10, 20, 39, 77, 26, 51, 101, 74, 19, 38, 75, 21, 42, 83, 37, 73,
     18, 36, 71, 14, 27, 53, 105, 82, 35, 70, 11, 22, 43, 85, 41, 81] ++
    [34, 68, 7, 13, 25, 49, 97, 65, 1, 2, 3, 5, 9, 17, 33, 66,
     4, 8, 15, 29, 57, 114, 100, 72, 16, 32, 63, 126, 124, 120, 112, 96]))

/-- Repaired 128-element decimal list for the joined $\mathrm{CSR}_7$ de Bruijn cycle, replacing
$0$-based index `56` from `16` to `6`. -/
def example1RepairedFull : List ℕ := example1LiteralFull.set 56 6

private def example1RepairedBlocks : Fin 8 → Fin 16 → ℕ :=
  ![![64, 128, 127, 125, 122, 116, 103, 78, 28, 56, 111, 93, 58, 115, 102, 76],
    ![24, 48, 95, 62, 123, 118, 107, 86, 44, 88, 47, 94, 60, 119, 110, 91],
    ![54, 108, 87, 46, 92, 55, 109, 90, 52, 104, 79, 30, 59, 117, 106, 84],
    ![40, 80, 31, 61, 121, 113, 98, 67, 6, 12, 23, 45, 89, 50, 99, 69],
    ![10, 20, 39, 77, 26, 51, 101, 74, 19, 38, 75, 21, 42, 83, 37, 73],
    ![18, 36, 71, 14, 27, 53, 105, 82, 35, 70, 11, 22, 43, 85, 41, 81],
    ![34, 68, 7, 13, 25, 49, 97, 65, 1, 2, 3, 5, 9, 17, 33, 66],
    ![4, 8, 15, 29, 57, 114, 100, 72, 16, 32, 63, 126, 124, 120, 112, 96]]

private def example1RepairedVec (i : Fin 128) : ℕ :=
  example1RepairedBlocks ⟨i.val / 16, (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩
    ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩

/-- Verification of $MC_0$, $MC_2$, $MC_3$, and the bridging state pairs `(126, 125)`, `(114, 113)`,
and `(66, 65)` in $\mathrm{CSR}_7$. -/
theorem example1_mc0_mc2_mc3_and_bridgingPairs :
    (∀ i : Fin 8,
      decimalStateCode ((csrIntraNext 7)^[i.val] (ofDecimalStateCode 7 1)) = example1MC0 i) ∧
    (∀ i : Fin 56,
      decimalStateCode ((csrIntraNext 7)^[i.val] (ofDecimalStateCode 7 16)) = example1MC2 i) ∧
    (∀ i : Fin 8,
      decimalStateCode ((csrIntraNext 7)^[i.val] (ofDecimalStateCode 7 64)) = example1MC3 i) ∧
    (decimalStateCode (canonicalBridgingFamily 7 7),
      decimalStateCode (companionState (canonicalBridgingFamily 7 7))) = (126, 125) ∧
    (decimalStateCode (canonicalBridgingFamily 7 5),
      decimalStateCode (companionState (canonicalBridgingFamily 7 5))) = (114, 113) ∧
    (decimalStateCode (canonicalBridgingFamily 7 3),
      decimalStateCode (companionState (canonicalBridgingFamily 7 3))) = (66, 65) := by
  have hb0 : ∀ i : Fin 8, 1 ≤ example1MC0 i ∧ example1MC0 i ≤ 2 ^ 7 := by decide
  have hs0 : ∀ i : Fin 8, fastIntraNext7 (ofDecimalStateCode 7 (example1MC0 i)) =
      ofDecimalStateCode 7 (example1MC0 ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) := by decide
  have hb2 : ∀ i : Fin 56, 1 ≤ example1MC2 i ∧ example1MC2 i ≤ 2 ^ 7 := by decide
  have hs2 : ∀ i : Fin 56, fastIntraNext7 (ofDecimalStateCode 7 (example1MC2 i)) =
      ofDecimalStateCode 7 (example1MC2 ⟨(i.val + 1) % 56, Nat.mod_lt _ (by decide)⟩) := by decide
  have hb3 : ∀ i : Fin 8, 1 ≤ example1MC3 i ∧ example1MC3 i ≤ 2 ^ 7 := by decide
  have hs3 : ∀ i : Fin 8, fastIntraNext7 (ofDecimalStateCode 7 (example1MC3 i)) =
      ofDecimalStateCode 7 (example1MC3 ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩) := by decide
  have hit0 := iterate_decimalStateCode_of_step_table (by decide : 0 < 8) hb0 hs0
  have hit2 := iterate_decimalStateCode_of_step_table (by decide : 0 < 56) hb2 hs2
  have hit3 := iterate_decimalStateCode_of_step_table (by decide : 0 < 8) hb3 hs3
  rw [show example1MC0 ⟨0, by decide⟩ = 1 from rfl] at hit0
  rw [show example1MC2 ⟨0, by decide⟩ = 16 from rfl] at hit2
  rw [show example1MC3 ⟨0, by decide⟩ = 64 from rfl] at hit3
  rw [← fastIntraNext7_eq]
  exact ⟨fun i ↦ by simpa [Nat.mod_eq_of_lt i.isLt] using (hit0 i.val).2,
    fun i ↦ by simpa [Nat.mod_eq_of_lt i.isLt] using (hit2 i.val).2,
    fun i ↦ by simpa [Nat.mod_eq_of_lt i.isLt] using (hit3 i.val).2,
    by decide, by decide, by decide⟩

private lemma csrAlgNext_example1RepairedVec_iterate (k : ℕ) :
    (csrAlgNext (canonicalBridgingFamily 7))^[k] (ofDecimalStateCode 7 64) =
      ofDecimalStateCode 7 (example1RepairedVec ⟨k % 128, Nat.mod_lt k (by decide)⟩) ∧
    decimalStateCode ((csrAlgNext (canonicalBridgingFamily 7))^[k] (ofDecimalStateCode 7 64)) =
      example1RepairedVec ⟨k % 128, Nat.mod_lt k (by decide)⟩ := by
  have hb : ∀ i : Fin 128, 1 ≤ example1RepairedVec i ∧ example1RepairedVec i ≤ 2 ^ 7 := by
    rw [forall_fin128_iff]; decide
  have hs : ∀ i : Fin 128, fastAlgNext7 (ofDecimalStateCode 7 (example1RepairedVec i)) =
      ofDecimalStateCode 7 (example1RepairedVec ⟨(i.val + 1) % 128, Nat.mod_lt _ (by decide)⟩) := by
    rw [forall_fin128_iff]; decide
  have hit := iterate_decimalStateCode_of_step_table (by decide : 0 < 128) hb hs k
  rw [show example1RepairedVec ⟨0, by decide⟩ = 64 from rfl, fastAlgNext7_eq] at hit; exact hit

/-- Verification of the $\mathrm{CSR}_7$ state-`6` vs state-`16` typographical discrepancy and its
single-entry repair in both $MC_1$ and the 128-state joined de Bruijn cycle:
1. Advancing decimal state `67` in $\mathrm{CSR}_7$ yields decimal state `6` (extended weight `3`),
   whereas decimal state `16` has extended weight `5`.
2. In `example1LiteralFull`, `16` appears twice (at $0$-based indices `56` and `120`), so
   `¬example1LiteralFull.Nodup` and `6 ∉ example1LiteralFull`.
3. Replacing index `8` of `example1MC1Literal` (and index `56` of `example1LiteralFull`) from `16`
   to `6` produces the exact 56-state orbit `MC_1` of `csrIntraNext 7` from `4` and the exact
   128-state de Bruijn orbit of `csrAlgNext (canonicalBridgingFamily 7)` from `64`. -/
theorem errata_example1_mc1_and_joined_typo :
    decimalStateCode (fsrNext (csrFeedback 7) (ofDecimalStateCode 7 67)) = 6 ∧
    stateExtendedWeight (csrFeedback 7) (ofDecimalStateCode 7 6) = 3 ∧
    stateExtendedWeight (csrFeedback 7) (ofDecimalStateCode 7 16) = 5 ∧
    example1LiteralFull.length = 128 ∧
    example1LiteralFull[56]? = some 16 ∧
    example1LiteralFull[120]? = some 16 ∧
    ¬example1LiteralFull.Nodup ∧
    6 ∉ example1LiteralFull ∧
    (∀ i : Fin 56,
      decimalStateCode ((csrIntraNext 7)^[i.val] (ofDecimalStateCode 7 4)) =
        example1MC1Repaired i) ∧
    example1RepairedFull =
      (List.finRange 128).map fun i ↦
        decimalStateCode
          ((csrAlgNext (canonicalBridgingFamily 7))^[i.val] (ofDecimalStateCode 7 64)) := by
  have hlen : example1LiteralFull.length = 128 := by
    dsimp only [example1LiteralFull]; simp only [List.length_append]; decide
  have h56 : example1LiteralFull[56]? = some 16 := by
    dsimp only [example1LiteralFull]
    rw [List.getElem?_append_right (by decide), List.getElem?_append_left (by decide)]; decide
  have h120 : example1LiteralFull[120]? = some 16 := by
    dsimp only [example1LiteralFull]
    rw [List.getElem?_append_right (by decide), List.getElem?_append_right (by decide),
      List.getElem?_append_right (by decide)]; decide
  have hnot_nodup : ¬example1LiteralFull.Nodup := fun hnd ↦ by
    have hg56 : example1LiteralFull[56]'(by omega) = 16 :=
      Option.some_injective _ ((List.getElem?_eq_getElem (by omega)).symm.trans h56)
    have hg120 : example1LiteralFull[120]'(by omega) = 16 :=
      Option.some_injective _ ((List.getElem?_eq_getElem (by omega)).symm.trans h120)
    have hinj := (List.nodup_iff_injective_get.mp hnd)
      (a₁ := ⟨56, by omega⟩) (a₂ := ⟨120, by omega⟩) (hg56.trans hg120.symm)
    have hval : (56 : ℕ) = 120 := congr_arg Fin.val hinj; omega
  have hno6 : 6 ∉ example1LiteralFull := by
    dsimp only [example1LiteralFull]; simp only [List.mem_append, not_or]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have hb1 : ∀ i : Fin 56, 1 ≤ example1MC1Repaired i ∧ example1MC1Repaired i ≤ 2 ^ 7 := by decide
  have hs1 : ∀ i : Fin 56, fastIntraNext7 (ofDecimalStateCode 7 (example1MC1Repaired i)) =
      ofDecimalStateCode 7
        (example1MC1Repaired ⟨(i.val + 1) % 56, Nat.mod_lt _ (by decide)⟩) := by decide
  have hit1 := iterate_decimalStateCode_of_step_table (by decide : 0 < 56) hb1 hs1
  rw [show example1MC1Repaired ⟨0, by decide⟩ = 4 by decide] at hit1
  have hmc1 : ∀ i : Fin 56,
      decimalStateCode ((csrIntraNext 7)^[i.val] (ofDecimalStateCode 7 4)) =
        example1MC1Repaired i := fun i ↦ by
    rw [← fastIntraNext7_eq]; simpa [Nat.mod_eq_of_lt i.isLt] using (hit1 i.val).2
  have hrep_eq : example1RepairedFull = (List.finRange 128).map example1RepairedVec := by
    rw [← list4x32_eq_map_finRange]
    dsimp only [example1RepairedFull, example1LiteralFull, list4x32]
    rw [List.set_append_right _ _ (by decide), List.set_append_left _ _ (by decide)]
    exact congrArg₂ (· ++ ·) (by decide) (congrArg₂ (· ++ ·) (by decide)
      (congrArg₂ (· ++ ·) (by decide) (by decide)))
  have hmap_eq : (List.finRange 128).map example1RepairedVec = (List.finRange 128).map fun i ↦
      decimalStateCode
        ((csrAlgNext (canonicalBridgingFamily 7))^[i.val] (ofDecimalStateCode 7 64)) :=
    List.map_congr_left fun i _ ↦ by
      simpa [Nat.mod_eq_of_lt i.isLt] using (csrAlgNext_example1RepairedVec_iterate i.val).2.symm
  exact ⟨by decide, by decide, by decide, hlen, h56, h120, hnot_nodup, hno6, hmc1,
    hrep_eq.trans hmap_eq⟩

/-- Initial 7-bit register state `(0, 1, 1, 1, 1, 1, 1)` (decimal code `64`) for the worked
$\mathrm{CSR}_7$ execution. -/
def example2Init : Fin 7 → ZMod 2 := ![0, 1, 1, 1, 1, 1, 1]

/-- Explicit 7-bit tuple values of `example2Init` and of the canonical bridging states
`canonicalBridgingFamily 7` at `3, 5, 7`. -/
theorem example2_init_and_bridgingStates :
    decimalStateCode example2Init = 64 ∧
    example2Init = ofDecimalStateCode 7 64 ∧
    canonicalBridgingFamily 7 3 = ![1, 0, 0, 0, 0, 0, 1] ∧
    canonicalBridgingFamily 7 5 = ![1, 1, 1, 0, 0, 0, 1] ∧
    canonicalBridgingFamily 7 7 = ![1, 1, 1, 1, 1, 0, 1] :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Verbatim 128-bit binary output block of the worked $\mathrm{CSR}_7$ execution from initial
state `(0, 1, 1, 1, 1, 1, 1)`. -/
def example2Bits (i : Fin 128) : ZMod 2 :=
  let blocks : Fin 8 → Fin 16 → ZMod 2 :=
    ![![1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1],
      ![1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0],
      ![1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1],
      ![1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0],
      ![1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0],
      ![1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
      ![1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]]
  blocks ⟨i.val / 16, (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩
    ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩

/-- Periodic extension `ℕ → ZMod 2` of the 128-bit output block `example2Bits`. -/
def example2Seq (k : ℕ) : ZMod 2 := example2Bits ⟨k % 128, Nat.mod_lt k (by decide)⟩

theorem example2Seq_def (k : ℕ) :
    example2Seq k = example2Bits ⟨k % 128, Nat.mod_lt k (by decide)⟩ := rfl

/-- Every bit of `example2Bits` agrees with bit `i.val + 6` of
`csrAlgStream (canonicalBridgingFamily 7) example2Init`, and its periodic extension `example2Seq`
equals `seqShift^[6] (csrAlgStream (canonicalBridgingFamily 7) example2Init)`. -/
theorem example2_matches_shifted_csrAlgStream :
    (∀ i : Fin 128,
      example2Bits i = csrAlgStream (canonicalBridgingFamily 7) example2Init (i.val + 6)) ∧
    example2Seq = seqShift^[6] (csrAlgStream (canonicalBridgingFamily 7) example2Init) := by
  have hbits_tab : ∀ i : Fin 128, example2Bits i =
      ofDecimalStateCode 7 (example1RepairedVec ⟨(i.val + 6) % 128, Nat.mod_lt _ (by decide)⟩) 0 :=
    by rw [forall_fin128_iff]; decide
  have hinit_eq : example2Init = ofDecimalStateCode 7 64 := by decide
  have h128 : ∀ i : Fin 128,
      example2Bits i = csrAlgStream (canonicalBridgingFamily 7) example2Init (i.val + 6) := fun i ↦
    by rw [csrAlgStream_apply_of_one_le (by omega : 1 ≤ 7), hinit_eq,
      (csrAlgNext_example1RepairedVec_iterate (i.val + 6)).1]; exact hbits_tab i
  refine ⟨h128, ?_⟩
  have hdeBruijn := (isDeBruijnSeq_csrAlgStream (by omega : 1 ≤ 7)
    (isValidBridgingFamily_canonicalBridgingFamily 7) example2Init).iterate_seqShift 6
  obtain ⟨hper, _⟩ := (isDeBruijnSeq_def 7 _).mp hdeBruijn
  ext k
  rw [example2Seq_def, h128 ⟨k % 128, Nat.mod_lt k (by decide)⟩,
    (iterate_seqShift_apply 6 (csrAlgStream (canonicalBridgingFamily 7) example2Init)
      (k % 128)).symm]
  exact periodic_mod_eq hper k

/-- The periodic extension `example2Seq` of `example2Bits` is a binary de Bruijn sequence of order
`7`. -/
theorem isDeBruijnSeq_example2Seq : IsDeBruijnSeq 7 example2Seq := by
  rw [example2_matches_shifted_csrAlgStream.2]
  exact (isDeBruijnSeq_csrAlgStream (by omega : 1 ≤ 7)
    (isValidBridgingFamily_canonicalBridgingFamily 7) example2Init).iterate_seqShift 6

end Papers.arxiv_2011_09939
