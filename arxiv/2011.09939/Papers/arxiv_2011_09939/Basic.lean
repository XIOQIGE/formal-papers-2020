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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Restrict
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Feedback Shift Registers, Cycle Adjacency, Extended Weights, and Symmetric Boolean ANFs

This module formalizes the foundational objects and structural identities for $n$-stage binary
feedback shift registers (FSRs) over $\mathbb{F}_2^n$ (`Fin n → ZMod 2`), proved under standard
Lean axioms:

1. **States, Hamming weight, parity, conjugate, and companion states**: `hammingWeight`,
   `stateParity`, `conjugateState`, and `companionState` on `Fin n → ZMod 2`.
2. **Shift-register dynamics, de Bruijn sequences, nonsingularity, and Golomb's criterion**:
   `fsrNext`, `fsrStream`, `stateDiagram`, `card_stateSpace`, `seqShift`, `IsDeBruijnSeq`,
   `IsNonsingular`, `tailVars`, `ofTailFun`, `isNonsingular_iff_exists_tailFun`, `psrFeedback`,
   `csrFeedback`, `psrPrev`, and `csrPrev`.
3. **Periodic cycles, cycle-length counting, and connectivity of the cycle adjacency graph**:
   `fsrCycles`, `cycleCount`, `mul_cycleCount_eq_card_minimalPeriod`,
   `sum_divisors_mul_cycleCount_eq_card_isPeriodicPt`, `CyclesAdjacent`, `cycleAdjGraph`, and
   `connected_cycleAdjGraph`.
4. **Extended representations and extended weights**: `extendedState`, `stateExtendedWeight`,
   `extendedReps`, `HasConstExtendedWeight`, and `cycleExtendedWeight`.
5. **Symmetric Boolean functions, simplified value vectors, bitwise order, and simplified ANF**:
   `weightSlice`, `restrictWeight`, `canonicalWeightVec`, `IsSymmetricBoolFun`,
   `simplifiedValueVec`, `elemSymmBool`, `BitwiseLe`, `natCast_choose_eq_ite_bitwiseLe`,
   `simplifiedANFVec`, `IsSymmetricBoolFun.eq_sum_simplifiedANFVec_mul_elemSymmBool`, and
   `eq_simplifiedANFVec_of_forall_eq_sum`.

## Main declarations

- `Papers.arxiv_2011_09939.hammingWeight`, `Papers.arxiv_2011_09939.stateParity`,
  `Papers.arxiv_2011_09939.conjugateState`, `Papers.arxiv_2011_09939.companionState`
- `Papers.arxiv_2011_09939.fsrNext`, `Papers.arxiv_2011_09939.fsrStream`,
  `Papers.arxiv_2011_09939.stateDiagram`, `Papers.arxiv_2011_09939.card_stateSpace`
- `Papers.arxiv_2011_09939.IsDeBruijnSeq`,
  `Papers.arxiv_2011_09939.isDeBruijnSeq_of_minimalPeriod_eq_two_pow`
- `Papers.arxiv_2011_09939.IsNonsingular`,
  `Papers.arxiv_2011_09939.isNonsingular_iff_exists_tailFun`,
  `Papers.arxiv_2011_09939.psrFeedback`, `Papers.arxiv_2011_09939.csrFeedback`
- `Papers.arxiv_2011_09939.fsrCycles`, `Papers.arxiv_2011_09939.cycleCount`,
  `Papers.arxiv_2011_09939.CyclesAdjacent`, `Papers.arxiv_2011_09939.cycleAdjGraph`,
  `Papers.arxiv_2011_09939.connected_cycleAdjGraph`
- `Papers.arxiv_2011_09939.extendedState`, `Papers.arxiv_2011_09939.stateExtendedWeight`,
  `Papers.arxiv_2011_09939.extendedReps`, `Papers.arxiv_2011_09939.HasConstExtendedWeight`,
  `Papers.arxiv_2011_09939.cycleExtendedWeight`
- `Papers.arxiv_2011_09939.IsSymmetricBoolFun`, `Papers.arxiv_2011_09939.simplifiedValueVec`,
  `Papers.arxiv_2011_09939.elemSymmBool`, `Papers.arxiv_2011_09939.BitwiseLe`,
  `Papers.arxiv_2011_09939.simplifiedANFVec`,
  `Papers.arxiv_2011_09939.IsSymmetricBoolFun.eq_sum_simplifiedANFVec_mul_elemSymmBool`,
  `Papers.arxiv_2011_09939.eq_simplifiedANFVec_of_forall_eq_sum`

## Source correspondence

- `20180512els.tex` (`arXiv:2011.09939v1`), introductory
  definitions on binary de Bruijn sequences, FSR states, conjugate/companion states, next-state
  operator $\rho$, Golomb's nonsingularity criterion, extended representations $E(C)$ and extended
  weights $W_E(C)$, weight restrictions $f_k$, symmetric Boolean functions, simplified value
  vectors $v(f)$, elementary symmetric polynomials $X_{i,n}$, simplified ANF vectors $\lambda_f$,
  PSR/CSR feedback functions $f_P$ and $f_C$, state parity $p_i$, the cycle adjacency graph
  $\Delta$, bitwise dominance $\preceq$, and the Canteaut–Videau ANF relation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_09939

/-! ### 1. States, Hamming Weight, Parity, Conjugate, and Companion -/

private lemma zmod_two_val_eq_ite : ∀ z : ZMod 2, z.val = if z = 1 then 1 else 0 := by decide
private lemma zmod_two_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod_two_add_one_ne_self : ∀ z : ZMod 2, z + 1 ≠ z := by decide
private lemma zmod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod_two_eq_one_iff_ne_zero : ∀ z : ZMod 2, z = 1 ↔ z ≠ 0 := by decide
private lemma zmod_two_eq_zero_iff_ne_one : ∀ z : ZMod 2, z = 0 ↔ z ≠ 1 := by decide
private lemma zmod_two_eq_or_eq_add_one : ∀ x y : ZMod 2, x = y ∨ x + 1 = y := by decide
private lemma zmod_two_ne_iff_eq_add_one : ∀ x y : ZMod 2, x ≠ y ↔ x = y + 1 := by decide

/-- Hamming weight $\mathrm{wt}(x) = \sum_{i=0}^{m-1} x_i$ of a binary vector
`x : Fin m → ZMod 2`, valued in `ℕ`. -/
def hammingWeight {m : ℕ} (x : Fin m → ZMod 2) : ℕ := ∑ i : Fin m, (x i).val

theorem hammingWeight_def {m : ℕ} (x : Fin m → ZMod 2) :
    hammingWeight x = ∑ i : Fin m, (x i).val := rfl

@[simp, grind =] theorem hammingWeight_zero {m : ℕ} :
    hammingWeight (0 : Fin m → ZMod 2) = 0 := by simp [hammingWeight]

@[simp, grind =] theorem hammingWeight_snoc {m : ℕ} (x : Fin m → ZMod 2) (b : ZMod 2) :
    hammingWeight (Fin.snoc x b) = hammingWeight x + b.val := by
  simp [hammingWeight, Fin.sum_univ_castSucc]

@[simp, grind =] theorem hammingWeight_cons {m : ℕ} (b : ZMod 2) (x : Fin m → ZMod 2) :
    hammingWeight (Fin.cons b x) = b.val + hammingWeight x := by
  simp [hammingWeight, Fin.sum_univ_succ]

/-- The Hamming weight of an $m$-bit binary vector is at most $m$. -/
theorem hammingWeight_le {m : ℕ} (x : Fin m → ZMod 2) : hammingWeight x ≤ m := by
  calc
    hammingWeight x = ∑ i : Fin m, (x i).val := rfl
    _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (ZMod.val_lt (x i))
    _ = m := by simp

/-- The Hamming weight of `x` equals the cardinality of `{i | x i = 1}`. -/
theorem hammingWeight_eq_card_support {m : ℕ} (x : Fin m → ZMod 2) :
    hammingWeight x = (Finset.univ.filter fun i ↦ x i = 1).card := by
  rw [hammingWeight, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ zmod_two_val_eq_ite (x i)

/-- Permuting coordinates preserves Hamming weight. -/
theorem hammingWeight_comp_perm {m : ℕ} (P : Equiv.Perm (Fin m)) (x : Fin m → ZMod 2) :
    hammingWeight (x ∘ P) = hammingWeight x := by
  simpa [hammingWeight] using Equiv.sum_comp P fun i ↦ (x i).val

@[simp, grind =] theorem natCast_hammingWeight {m : ℕ} (x : Fin m → ZMod 2) :
    ((hammingWeight x : ℕ) : ZMod 2) = ∑ i : Fin m, x i := by
  rw [hammingWeight, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ZMod.natCast_zmod_val (x i)

/-- Modulo-$2$ parity $\bigoplus_{i=0}^{n-1} S_i$ of an $n$-stage register state `S`. -/
def stateParity {n : ℕ} (S : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, S i

theorem stateParity_def {n : ℕ} (S : Fin n → ZMod 2) : stateParity S = ∑ i : Fin n, S i := rfl

/-- State parity equals the modulo-$2$ reduction of the Hamming weight. -/
theorem stateParity_eq_natCast_hammingWeight {n : ℕ} (S : Fin n → ZMod 2) :
    stateParity S = (hammingWeight S : ZMod 2) := (natCast_hammingWeight S).symm

/-- An $n$-stage state has even Hamming weight if and only if its parity in `ZMod 2` is `0`. -/
theorem even_hammingWeight_iff_stateParity_eq_zero {n : ℕ} (S : Fin n → ZMod 2) :
    Even (hammingWeight S) ↔ stateParity S = 0 := by
  rw [stateParity_eq_natCast_hammingWeight, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- An $n$-stage state has odd Hamming weight if and only if its parity in `ZMod 2` is `1`. -/
theorem odd_hammingWeight_iff_stateParity_eq_one {n : ℕ} (S : Fin n → ZMod 2) :
    Odd (hammingWeight S) ↔ stateParity S = 1 := by
  rw [← Nat.not_even_iff_odd, even_hammingWeight_iff_stateParity_eq_zero,
    zmod_two_eq_one_iff_ne_zero]

/-- The conjugate state $\hat{S} = (S_0 \oplus 1, S_1, \dots, S_{n-1})$ obtained by complementing
the first coordinate of `S`. -/
def conjugateState {n : ℕ} (S : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if (i : ℕ) = 0 then S i + 1 else S i

theorem conjugateState_def {n : ℕ} (S : Fin n → ZMod 2) :
    conjugateState S = fun i : Fin n ↦ if (i : ℕ) = 0 then S i + 1 else S i := rfl

@[simp, grind =] theorem conjugateState_apply {n : ℕ} (S : Fin n → ZMod 2) (i : Fin n) :
    conjugateState S i = if (i : ℕ) = 0 then S i + 1 else S i := rfl

@[simp, grind =] theorem conjugateState_conjugateState {n : ℕ} (S : Fin n → ZMod 2) :
    conjugateState (conjugateState S) = S := by
  ext i; simp only [conjugateState_apply]; split_ifs
  · rw [add_assoc, zmod_two_add_self 1, add_zero]
  · rfl

/-- For `1 ≤ n`, the conjugate state $\hat{S}$ is distinct from $S$. -/
theorem conjugateState_ne_self {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    conjugateState S ≠ S := by
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  simp only [conjugateState_apply, ↓reduceIte] at h0
  exact zmod_two_add_one_ne_self _ h0

/-- Complementing the first coordinate flips the state parity when `1 ≤ n`. -/
theorem stateParity_conjugateState {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    stateParity (conjugateState S) = stateParity S + 1 := by
  have heq : ∀ i : Fin n, conjugateState S i = S i + if i = ⟨0, hn⟩ then 1 else 0 := by
    intro i; simp only [conjugateState_apply, Fin.ext_iff]; split_ifs <;> simp
  simp_rw [stateParity_def, heq, Finset.sum_add_distrib]
  simp

/-- The companion state $S' = (S_0, \dots, S_{n-2}, S_{n-1} \oplus 1)$ obtained by complementing
the last coordinate of `S`. -/
def companionState {n : ℕ} (S : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if (i : ℕ) + 1 = n then S i + 1 else S i

theorem companionState_def {n : ℕ} (S : Fin n → ZMod 2) :
    companionState S = fun i : Fin n ↦ if (i : ℕ) + 1 = n then S i + 1 else S i := rfl

@[simp, grind =] theorem companionState_apply {n : ℕ} (S : Fin n → ZMod 2) (i : Fin n) :
    companionState S i = if (i : ℕ) + 1 = n then S i + 1 else S i := rfl

@[simp, grind =] theorem companionState_companionState {n : ℕ} (S : Fin n → ZMod 2) :
    companionState (companionState S) = S := by
  ext i; simp only [companionState_apply]; split_ifs
  · rw [add_assoc, zmod_two_add_self 1, add_zero]
  · rfl

/-- For `1 ≤ n`, the companion state $S'$ is distinct from $S$. -/
theorem companionState_ne_self {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    companionState S ≠ S := by
  intro h
  have hlast := congr_fun h ⟨n - 1, by omega⟩
  simp only [companionState_apply, show n - 1 + 1 = n by omega, ↓reduceIte] at hlast
  exact zmod_two_add_one_ne_self _ hlast

/-- Complementing the last coordinate flips the state parity when `1 ≤ n`. -/
theorem stateParity_companionState {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    stateParity (companionState S) = stateParity S + 1 := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have heq : ∀ i : Fin n, companionState S i = S i + if i = iLast then 1 else 0 := by
    intro i
    have hiff : (i : ℕ) + 1 = n ↔ i = iLast := by
      rw [Fin.ext_iff]; have := i.isLt; change (i : ℕ) + 1 = n ↔ (i : ℕ) = n - 1; omega
    simp only [companionState_apply, hiff]; split_ifs <;> simp
  simp_rw [stateParity_def, heq, Finset.sum_add_distrib]
  simp

/-! ### 2. FSR Next-State Operator, State Diagram, De Bruijn Sequences, and Nonsingularity -/

/-- The next-state operator $\rho_f : \mathbb{F}_2^n \to \mathbb{F}_2^n$ of an $n$-stage feedback
shift register with feedback function `f`, mapping $(a_0, a_1, \dots, a_{n-1})$ to
$(a_1, \dots, a_{n-1}, f(a_0, \dots, a_{n-1}))$. -/
def fsrNext {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) + 1 < n then S ⟨(i : ℕ) + 1, h⟩ else f S

theorem fsrNext_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    fsrNext f S = fun i : Fin n ↦ if h : (i : ℕ) + 1 < n then S ⟨(i : ℕ) + 1, h⟩ else f S := rfl

@[simp, grind =]
theorem fsrNext_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) (i : Fin n) :
    fsrNext f S i = if h : (i : ℕ) + 1 < n then S ⟨(i : ℕ) + 1, h⟩ else f S := rfl

private lemma iterate_apply_of_shift {n : ℕ} {g : (Fin n → ZMod 2) → Fin n → ZMod 2}
    (hshift : ∀ (S : Fin n → ZMod 2) (j : Fin n) (hj : (j : ℕ) + 1 < n),
      g S j = S ⟨(j : ℕ) + 1, hj⟩)
    (S : Fin n → ZMod 2) :
    ∀ (m : ℕ) (hm : m < n) (k : ℕ),
      (g^[k] S) ⟨m, hm⟩ = (g^[k + m] S) ⟨0, Nat.zero_lt_of_lt hm⟩
  | 0, _, _ => by simp
  | m + 1, hm, k => by
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hstep : (g^[k + 1] S) ⟨m, hm'⟩ = (g^[k] S) ⟨m + 1, hm⟩ := by
      rw [Function.iterate_succ_apply', hshift (g^[k] S) ⟨m, hm'⟩ hm]
    rw [← hstep, iterate_apply_of_shift hshift S m hm' (k + 1)]
    simp [show k + 1 + m = k + (m + 1) by omega]

/-- Coordinate `j` of the $k$-th iterate `(fsrNext f)^[k] S` equals coordinate `0` of
`(fsrNext f)^[k + j] S`. -/
theorem iterate_fsrNext_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2)
    (k : ℕ) (j : Fin n) :
    ((fsrNext f)^[k] S) j = ((fsrNext f)^[k + j.val] S) ⟨0, j.pos⟩ :=
  iterate_apply_of_shift (fun _ _ hi ↦ by simp [hi]) S j.val j.isLt k

/-- Applying the feedback function `f` to `(fsrNext f)^[k] S` yields coordinate `0` of
`(fsrNext f)^[k + n] S` whenever `1 ≤ n`. -/
theorem apply_iterate_fsrNext {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) (k : ℕ) :
    f ((fsrNext f)^[k] S) = ((fsrNext f)^[k + n] S) ⟨0, hn⟩ := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hlast : fsrNext f ((fsrNext f)^[k] S) iLast = f ((fsrNext f)^[k] S) := by
    simp [show ¬((iLast : ℕ) + 1 < n) by change ¬(n - 1 + 1 < n); omega]
  rw [← hlast, ← Function.iterate_succ_apply' (fsrNext f) k S,
    iterate_fsrNext_apply f S (k + 1) iLast]
  simp [iLast, show k + 1 + (n - 1) = k + n by omega]

/-- The infinite output bit stream generated by an $n$-stage FSR with feedback function `f` from
initial state `S`, extracting the leading coordinate of `(fsrNext f)^[k] S` when `1 ≤ n`. -/
def fsrStream {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) (k : ℕ) : ZMod 2 :=
  if hn : 1 ≤ n then ((fsrNext f)^[k] S) ⟨0, hn⟩ else 0

theorem fsrStream_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) (k : ℕ) :
    fsrStream f S k = if hn : 1 ≤ n then ((fsrNext f)^[k] S) ⟨0, hn⟩ else 0 := rfl

/-- For `1 ≤ n`, `fsrStream f S k` is coordinate `0` of `(fsrNext f)^[k] S`. -/
theorem fsrStream_eq_of_one_le {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) (k : ℕ) :
    fsrStream f S k = ((fsrNext f)^[k] S) ⟨0, hn⟩ := by simp [fsrStream, hn]

/-- Each state coordinate of `(fsrNext f)^[k] S` is a window entry of `fsrStream f S`. -/
theorem iterate_fsrNext_apply_eq_fsrStream {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) (k : ℕ) (j : Fin n) :
    ((fsrNext f)^[k] S) j = fsrStream f S (k + j.val) := by
  rw [fsrStream_eq_of_one_le j.pos, iterate_fsrNext_apply]

/-- For `k < n`, the $k$-th bit of `fsrStream f S` is the initial coordinate `S ⟨k, hk⟩`. -/
theorem fsrStream_of_lt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2)
    {k : ℕ} (hk : k < n) : fsrStream f S k = S ⟨k, hk⟩ := by
  simpa using (iterate_fsrNext_apply_eq_fsrStream f S 0 ⟨k, hk⟩).symm

/-- For `1 ≤ n`, `f ((fsrNext f)^[k] S)` equals the `(k + n)`-th bit of `fsrStream f S`. -/
theorem apply_iterate_fsrNext_eq_fsrStream {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) (k : ℕ) :
    f ((fsrNext f)^[k] S) = fsrStream f S (k + n) := by
  rw [fsrStream_eq_of_one_le hn, apply_iterate_fsrNext hn f S k]

/-- The state diagram $G_{f(n)}$ of an $n$-stage FSR with feedback function `f`, whose directed
edges connect each state `u` to its successor `fsrNext f u`. -/
def stateDiagram {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Digraph (Fin n → ZMod 2) where
  Adj u v := fsrNext f u = v

theorem stateDiagram_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    stateDiagram f = ⟨fun u v ↦ fsrNext f u = v⟩ := rfl

@[simp, grind =] theorem stateDiagram_adj {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) : (stateDiagram f).Adj u v ↔ fsrNext f u = v := Iff.rfl

/-- The state space $\mathbb{F}_2^n$ (`Fin n → ZMod 2`) of $G_{f(n)}$ has $2^n$ vertices. -/
theorem card_stateSpace (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp

/-- Left-shift operator on infinite sequences `ℕ → α`, mapping `a` to `fun i ↦ a (i + 1)`. -/
def seqShift {α : Type*} (a : ℕ → α) : ℕ → α := fun i ↦ a (i + 1)

theorem seqShift_def {α : Type*} (a : ℕ → α) : seqShift a = fun i ↦ a (i + 1) := rfl

@[simp, grind =] theorem seqShift_apply {α : Type*} (a : ℕ → α) (i : ℕ) :
    seqShift a i = a (i + 1) := rfl

@[simp, grind =] theorem iterate_seqShift_apply {α : Type*} (k : ℕ) (a : ℕ → α) (i : ℕ) :
    (seqShift^[k] a) i = a (i + k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, seqShift_apply]; ac_rfl

/-- A binary sequence `a : ℕ → ZMod 2` is a de Bruijn sequence of order `n` if it has period
$2^n$ and its $2^n$ length-`n` consecutive windows are pairwise distinct. -/
def IsDeBruijnSeq (n : ℕ) (a : ℕ → ZMod 2) : Prop :=
  (∀ i, a (i + 2 ^ n) = a i) ∧
    Function.Injective (fun i : Fin (2 ^ n) ↦ fun j : Fin n ↦ a ((i : ℕ) + (j : ℕ)))

theorem isDeBruijnSeq_def (n : ℕ) (a : ℕ → ZMod 2) :
    IsDeBruijnSeq n a ↔
      (∀ i, a (i + 2 ^ n) = a i) ∧
        Function.Injective (fun i : Fin (2 ^ n) ↦ fun j : Fin n ↦ a ((i : ℕ) + (j : ℕ))) :=
  Iff.rfl

/-- For a binary de Bruijn sequence of order `n`, the $n$-bit window map from `Fin (2 ^ n)` to
`Fin n → ZMod 2` is bijective. -/
theorem IsDeBruijnSeq.window_bijective {n : ℕ} {a : ℕ → ZMod 2} (ha : IsDeBruijnSeq n a) :
    Function.Bijective (fun i : Fin (2 ^ n) ↦ fun j : Fin n ↦ a ((i : ℕ) + (j : ℕ))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨ha.2, by simp⟩

/-- A binary de Bruijn sequence of order `n` has minimal shift period $2^n$. -/
theorem IsDeBruijnSeq.minimalPeriod_eq {n : ℕ} {a : ℕ → ZMod 2} (ha : IsDeBruijnSeq n a) :
    Function.minimalPeriod seqShift a = 2 ^ n := by
  have hper : Function.IsPeriodicPt seqShift (2 ^ n) a := by ext i; simp [ha.1]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hle : Function.minimalPeriod seqShift a ≤ 2 ^ n := hper.minimalPeriod_le hpos
  have hdpos : 0 < Function.minimalPeriod seqShift a := hper.minimalPeriod_pos hpos
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    let d := Function.minimalPeriod seqShift a
    have hd_per : seqShift^[d] a = a := Function.iterate_minimalPeriod
    have hwin : (fun j : Fin n ↦ a (d + (j : ℕ))) = fun j : Fin n ↦ a (0 + (j : ℕ)) := by
      ext j; simpa [iterate_seqShift_apply, add_comm] using congr_fun hd_per (j : ℕ)
    have hd0 : d = 0 := congr_arg Fin.val (ha.2 hwin : (⟨d, hlt⟩ : Fin (2 ^ n)) = ⟨0, hpos⟩)
    omega
  · exact heq

/-- If a shift-compatible state transition map `g` on `Fin n → ZMod 2` (`1 ≤ n`) has an orbit of
minimal period $2^n$ starting at `S₁`, then the leading-bit sequence `fun k ↦ (g^[k] S₁) ⟨0, hn⟩`
is a binary de Bruijn sequence of order `n`. -/
theorem isDeBruijnSeq_of_minimalPeriod_eq_two_pow {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → ZMod 2) → Fin n → ZMod 2}
    (hshift : ∀ (S : Fin n → ZMod 2) (j : Fin n) (hj : (j : ℕ) + 1 < n),
      g S j = S ⟨(j : ℕ) + 1, hj⟩)
    {S₁ : Fin n → ZMod 2} (hper : Function.minimalPeriod g S₁ = 2 ^ n) :
    IsDeBruijnSeq n (fun k ↦ (g^[k] S₁) ⟨0, hn⟩) := by
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hwin ↦ ?_⟩
  · dsimp only; rw [← hper, Function.iterate_add_minimalPeriod_eq]
  · have hstate : g^[i₁.val] S₁ = g^[i₂.val] S₁ := by
      ext j
      have hj := congr_fun hwin j
      dsimp only at hj
      rwa [← iterate_apply_of_shift hshift S₁ j.val j.isLt i₁.val,
        ← iterate_apply_of_shift hshift S₁ j.val j.isLt i₂.val] at hj
    have hi₁ : i₁.val < Function.minimalPeriod g S₁ := i₁.isLt.trans_eq hper.symm
    have hi₂ : i₂.val < Function.minimalPeriod g S₁ := i₂.isLt.trans_eq hper.symm
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi₁ hi₂).mp hstate)

/-- If `fsrNext f` (`1 ≤ n`) has minimal period $2^n$ at `S₁`, then `fsrStream f S₁` is a binary
de Bruijn sequence of order `n`. -/
theorem isDeBruijnSeq_fsrStream_of_minimalPeriod_eq_two_pow {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} {S₁ : Fin n → ZMod 2}
    (hper : Function.minimalPeriod (fsrNext f) S₁ = 2 ^ n) :
    IsDeBruijnSeq n (fsrStream f S₁) := by
  rw [funext (fsrStream_eq_of_one_le hn f S₁)]
  exact isDeBruijnSeq_of_minimalPeriod_eq_two_pow hn (fun S j hj ↦ by simp [hj]) hper

/-- An $n$-stage feedback function `f` is nonsingular if its next-state operator `fsrNext f` is
bijective on `Fin n → ZMod 2` (equivalently, produces pure cycles without branch trees). -/
def IsNonsingular {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  Function.Bijective (fsrNext f)

theorem isNonsingular_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsNonsingular f ↔ Function.Bijective (fsrNext f) := Iff.rfl

/-- On the finite state space `Fin n → ZMod 2`, nonsingularity is equivalent to injectivity of
`fsrNext f`. -/
theorem isNonsingular_iff_injective {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsNonsingular f ↔ Function.Injective (fsrNext f) :=
  (Fintype.bijective_iff_injective_and_card (fsrNext f)).trans (and_iff_left rfl)

/-- Projection onto the last `n - 1` coordinates `(S_1, ..., S_{n-1})` of an $n$-stage state `S`. -/
def tailVars {n : ℕ} (S : Fin n → ZMod 2) : Fin (n - 1) → ZMod 2 :=
  fun j ↦ S ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩

theorem tailVars_def {n : ℕ} (S : Fin n → ZMod 2) :
    tailVars S = fun j : Fin (n - 1) ↦ S ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := rfl

@[simp, grind =] theorem tailVars_apply {n : ℕ} (S : Fin n → ZMod 2) (j : Fin (n - 1)) :
    tailVars S j = S ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := rfl

@[simp, grind =] theorem tailVars_conjugateState {n : ℕ} (S : Fin n → ZMod 2) :
    tailVars (conjugateState S) = tailVars S := by ext j; simp

/-- Feedback function $f(x_0, x_1, \dots, x_{n-1}) = x_0 \oplus g(x_1, \dots, x_{n-1})$ built from
an $(n - 1)$-variable Boolean function `g` (defaulting to `0` when `n = 0`). -/
def ofTailFun {n : ℕ} (g : (Fin (n - 1) → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) : ZMod 2 :=
  if h : 1 ≤ n then S ⟨0, h⟩ + g (tailVars S) else 0

theorem ofTailFun_def {n : ℕ} (g : (Fin (n - 1) → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    ofTailFun g S = if h : 1 ≤ n then S ⟨0, h⟩ + g (tailVars S) else 0 := rfl

/-- Evaluation of `ofTailFun g` when `1 ≤ n`. -/
theorem ofTailFun_apply_of_one_le {n : ℕ} (hn : 1 ≤ n) (g : (Fin (n - 1) → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) : ofTailFun g S = S ⟨0, hn⟩ + g (tailVars S) := by simp [ofTailFun, hn]

/-- For `1 ≤ n`, `ofTailFun` is injective in the $(n - 1)$-variable tail function `g`. -/
theorem ofTailFun_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (ofTailFun (n := n)) := by
  intro g₁ g₂ h; ext y
  let S : Fin n → ZMod 2 := fun i ↦
    if _ : (i : ℕ) = 0 then 0 else y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  have htail : tailVars S = y := by ext j; simp [S]
  simpa [ofTailFun_apply_of_one_le hn, S, htail] using congr_fun h S

/-- Every feedback function of the form $x_0 \oplus g(x_1, \dots, x_{n-1})$ is nonsingular. -/
theorem isNonsingular_ofTailFun {n : ℕ} (hn : 1 ≤ n) (g : (Fin (n - 1) → ZMod 2) → ZMod 2) :
    IsNonsingular (ofTailFun g) := by
  rw [isNonsingular_iff_injective]
  intro S₁ S₂ h
  have htail : tailVars S₁ = tailVars S₂ := by
    ext j
    have hj : (j : ℕ) + 1 < n := Nat.add_lt_of_lt_sub j.isLt
    simpa [hj] using congr_fun h ⟨(j : ℕ), by omega⟩
  have hlast := congr_fun h ⟨n - 1, by omega⟩
  simp only [fsrNext_apply, show ¬(n - 1 + 1 < n) by omega, ↓reduceDIte,
    ofTailFun_apply_of_one_le hn, htail, add_left_inj] at hlast
  ext ⟨i, hi⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · exact hlast
  · simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)] using
      congr_fun htail ⟨i - 1, by omega⟩

/-- Golomb's nonsingularity criterion: for `1 ≤ n`, an $n$-stage feedback function `f` is
nonsingular if and only if $f(x_0, \dots, x_{n-1}) = x_0 \oplus g(x_1, \dots, x_{n-1})$ for some
$(n - 1)$-variable Boolean function `g`. -/
theorem isNonsingular_iff_exists_tailFun {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} :
    IsNonsingular f ↔ ∃ g : (Fin (n - 1) → ZMod 2) → ZMod 2, f = ofTailFun g := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ isNonsingular_ofTailFun hn g⟩
  let zExt : (Fin (n - 1) → ZMod 2) → Fin n → ZMod 2 := fun y i ↦
    if _ : (i : ℕ) = 0 then 0 else y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  refine ⟨fun y ↦ f (zExt y), ?_⟩
  ext S
  have hconj_ne : ∀ T : Fin n → ZMod 2, f (conjugateState T) ≠ f T := by
    intro T hfeq
    have hnext : fsrNext f (conjugateState T) = fsrNext f T := by
      ext i; by_cases hi : (i : ℕ) + 1 < n <;> simp [hi, hfeq]
    exact conjugateState_ne_self hn T (hf.injective hnext)
  let T₀ := zExt (tailVars S)
  rw [ofTailFun_apply_of_one_le hn]
  rcases zmod_two_eq_zero_or_one (S ⟨0, hn⟩) with h0 | h1
  · have hS : S = T₀ := by
      ext ⟨i, hi⟩
      rcases eq_or_ne i 0 with rfl | hi0
      · simpa [T₀, zExt] using h0
      · simp [T₀, zExt, hi0, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]
    calc
      f S = f T₀ := congr_arg f hS
      _ = S ⟨0, hn⟩ + f (zExt (tailVars S)) := by rw [h0, zero_add]
  · have hS : S = conjugateState T₀ := by
      ext ⟨i, hi⟩
      rcases eq_or_ne i 0 with rfl | hi0
      · simpa [T₀, zExt] using h1
      · simp [T₀, zExt, hi0, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]
    calc
      f S = f (conjugateState T₀) := congr_arg f hS
      _ = f T₀ + 1 := (zmod_two_ne_iff_eq_add_one _ _).mp (hconj_ne T₀)
      _ = S ⟨0, hn⟩ + f (zExt (tailVars S)) := by rw [h1, add_comm]

/-- For `ofTailFun g` (`1 ≤ n`), advancing the conjugate state $\hat{S}$ yields the companion of
the successor of $S$: $\rho(\hat{S}) = (\rho(S))'$. -/
theorem fsrNext_conjugateState_of_ofTailFun {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin (n - 1) → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    fsrNext (ofTailFun g) (conjugateState S) = companionState (fsrNext (ofTailFun g) S) := by
  ext i
  by_cases hi : (i : ℕ) + 1 < n
  · simp [hi, show (i : ℕ) + 1 ≠ n by omega]
  · have heq : (i : ℕ) + 1 = n := by have := i.isLt; omega
    have hfsr : ∀ S' : Fin n → ZMod 2, fsrNext (ofTailFun g) S' i = ofTailFun g S' :=
      fun S' ↦ by simp [fsrNext_apply, hi]
    rw [hfsr, companionState_apply, ite_eq_left heq, hfsr, ofTailFun_apply_of_one_le hn,
      ofTailFun_apply_of_one_le hn, conjugateState_apply, tailVars_conjugateState]
    simp only [↓reduceIte]
    ac_rfl

/-- For any nonsingular feedback function `f` (`1 ≤ n`), $\rho_f(\hat{S}) = (\rho_f(S))'$. -/
theorem IsNonsingular.fsrNext_conjugateState {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsNonsingular f) (S : Fin n → ZMod 2) :
    fsrNext f (conjugateState S) = companionState (fsrNext f S) := by
  obtain ⟨g, rfl⟩ := (isNonsingular_iff_exists_tailFun hn).mp hf
  exact fsrNext_conjugateState_of_ofTailFun hn g S

/-- Feedback function $f_P(x_0, \dots, x_{n-1}) = \bigoplus_{i=0}^{n-1} x_i$ of the $n$-stage pure
summing register ($\mathrm{PSR}_n$). -/
def psrFeedback (n : ℕ) : (Fin n → ZMod 2) → ZMod 2 := fun S ↦ ∑ i : Fin n, S i

theorem psrFeedback_def (n : ℕ) : psrFeedback n = fun S ↦ ∑ i : Fin n, S i := rfl

@[simp, grind =] theorem psrFeedback_apply (n : ℕ) (S : Fin n → ZMod 2) :
    psrFeedback n S = ∑ i : Fin n, S i := rfl

/-- Feedback function $f_C(x_0, \dots, x_{n-1}) = (\bigoplus_{i=0}^{n-1} x_i) \oplus 1$ of the
$n$-stage complementary summing register ($\mathrm{CSR}_n$). -/
def csrFeedback (n : ℕ) : (Fin n → ZMod 2) → ZMod 2 := fun S ↦ (∑ i : Fin n, S i) + 1

theorem csrFeedback_def (n : ℕ) : csrFeedback n = fun S ↦ (∑ i : Fin n, S i) + 1 := rfl

@[simp, grind =] theorem csrFeedback_apply (n : ℕ) (S : Fin n → ZMod 2) :
    csrFeedback n S = (∑ i : Fin n, S i) + 1 := rfl

/-- For `1 ≤ n`, `psrFeedback n` equals `ofTailFun (psrFeedback (n - 1))`. -/
theorem psrFeedback_eq_ofTailFun {n : ℕ} (hn : 1 ≤ n) :
    psrFeedback n = ofTailFun (psrFeedback (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext S; rw [psrFeedback_apply, ofTailFun_apply_of_one_le (by omega), Fin.sum_univ_succ]; rfl

/-- For `1 ≤ n`, `csrFeedback n` equals `ofTailFun (csrFeedback (n - 1))`. -/
theorem csrFeedback_eq_ofTailFun {n : ℕ} (hn : 1 ≤ n) :
    csrFeedback n = ofTailFun (csrFeedback (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext S; rw [csrFeedback_apply, ofTailFun_apply_of_one_le (by omega), Fin.sum_univ_succ]
  simp only [csrFeedback_apply, tailVars_apply]; ac_rfl

/-- Explicit inverse operator for `fsrNext (psrFeedback n)` on `Fin n → ZMod 2`. -/
def psrPrev {n : ℕ} (T : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if (i : ℕ) = 0 then ∑ j : Fin n, T j else T ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

theorem psrPrev_def {n : ℕ} (T : Fin n → ZMod 2) :
    psrPrev T = fun i : Fin n ↦
      if (i : ℕ) = 0 then ∑ j : Fin n, T j else T ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := rfl

@[simp, grind =] theorem psrPrev_apply {n : ℕ} (T : Fin n → ZMod 2) (i : Fin n) :
    psrPrev T i =
      if (i : ℕ) = 0 then ∑ j : Fin n, T j else T ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := rfl

@[simp, grind =] theorem psrPrev_fsrNext {n : ℕ} (S : Fin n → ZMod 2) :
    psrPrev (fsrNext (psrFeedback n) S) = S := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext ⟨i, hi⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [psrPrev_apply, ↓reduceIte, Fin.sum_univ_castSucc]
      have hinit : (∑ x : Fin m, fsrNext (psrFeedback (m + 1)) S x.castSucc) =
          ∑ x : Fin m, S x.succ :=
        Finset.sum_congr rfl fun x _ ↦ by simp [Fin.val_castSucc]; rfl
      have hlast : fsrNext (psrFeedback (m + 1)) S (Fin.last m) =
          S 0 + ∑ x : Fin m, S x.succ := by simp [psrFeedback_apply, Fin.sum_univ_succ]
      rw [hinit, hlast, ← add_assoc, add_comm _ (S 0), add_assoc, zmod_two_add_self, add_zero]
      rfl
    · have hlt : (⟨i - 1, by omega⟩ : Fin (m + 1)).val + 1 < m + 1 := by
        dsimp only; omega
      rw [psrPrev_apply]
      simp only [hi0, ↓reduceIte, fsrNext_apply, hlt, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

@[simp, grind =] theorem fsrNext_psrPrev {n : ℕ} (T : Fin n → ZMod 2) :
    fsrNext (psrFeedback n) (psrPrev T) = T := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i
    by_cases hi : (i : ℕ) + 1 < m + 1
    · simp [hi]
    · have hilast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      subst hilast
      simp only [fsrNext_apply, show ¬((Fin.last m : ℕ) + 1 < m + 1) by simp, ↓reduceDIte,
        psrFeedback_apply, Fin.sum_univ_succ, psrPrev_apply, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have htail : (∑ x : Fin m, T ⟨(x : ℕ), by omega⟩) = ∑ x : Fin m, T x.castSucc := rfl
      rw [htail, ← Fin.sum_univ_succ (f := T), Fin.sum_univ_castSucc (f := T), add_right_comm,
        zmod_two_add_self, zero_add]

/-- For `1 ≤ n`, the pure summing register feedback function `psrFeedback n` is nonsingular. -/
theorem isNonsingular_psrFeedback {n : ℕ} (hn : 1 ≤ n) : IsNonsingular (psrFeedback n) := by
  rw [psrFeedback_eq_ofTailFun hn]
  exact isNonsingular_ofTailFun hn (psrFeedback (n - 1))

/-- Explicit inverse operator for `fsrNext (csrFeedback n)` on `Fin n → ZMod 2`. -/
def csrPrev {n : ℕ} (T : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦
    if (i : ℕ) = 0 then (∑ j : Fin n, T j) + 1 else T ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

theorem csrPrev_def {n : ℕ} (T : Fin n → ZMod 2) :
    csrPrev T = fun i : Fin n ↦
      if (i : ℕ) = 0 then (∑ j : Fin n, T j) + 1 else T ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
  rfl

@[simp, grind =] theorem csrPrev_apply {n : ℕ} (T : Fin n → ZMod 2) (i : Fin n) :
    csrPrev T i =
      if (i : ℕ) = 0 then (∑ j : Fin n, T j) + 1 else T ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
  rfl

private lemma fsrNext_csrFeedback_eq_companionState {n : ℕ} (S : Fin n → ZMod 2) :
    fsrNext (csrFeedback n) S = companionState (fsrNext (psrFeedback n) S) := by
  ext i
  by_cases hi : (i : ℕ) + 1 < n
  · simp [hi, show (i : ℕ) + 1 ≠ n by omega]
  · have heq : (i : ℕ) + 1 = n := by have := i.isLt; omega
    simp [heq]

private lemma csrPrev_companionState {m : ℕ} (T : Fin (m + 1) → ZMod 2) :
    csrPrev (companionState T) = psrPrev T := by
  ext ⟨i, hi⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · have hsum : (∑ j : Fin (m + 1), companionState T j) = (∑ j : Fin (m + 1), T j) + 1 :=
      stateParity_companionState (by omega) T
    change (∑ j : Fin (m + 1), companionState T j) + 1 = ∑ j : Fin (m + 1), T j
    rw [hsum, add_assoc, zmod_two_add_self 1, add_zero]
  · simp only [csrPrev_apply, psrPrev_apply, hi0, ↓reduceIte, companionState_apply]
    split_ifs with hlast
    · omega
    · rfl

@[simp, grind =] theorem csrPrev_fsrNext {n : ℕ} (S : Fin n → ZMod 2) :
    csrPrev (fsrNext (csrFeedback n) S) = S := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    rw [fsrNext_csrFeedback_eq_companionState, csrPrev_companionState, psrPrev_fsrNext]

@[simp, grind =] theorem fsrNext_csrPrev {n : ℕ} (T : Fin n → ZMod 2) :
    fsrNext (csrFeedback n) (csrPrev T) = T := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    have hcomp : csrPrev T = psrPrev (companionState T) := by
      rw [← csrPrev_companionState (companionState T), companionState_companionState]
    rw [hcomp, fsrNext_csrFeedback_eq_companionState, fsrNext_psrPrev,
      companionState_companionState]

/-- For `1 ≤ n`, the complementary summing register feedback function `csrFeedback n` is
nonsingular. -/
theorem isNonsingular_csrFeedback {n : ℕ} (hn : 1 ≤ n) : IsNonsingular (csrFeedback n) := by
  rw [csrFeedback_eq_ofTailFun hn]
  exact isNonsingular_ofTailFun hn (csrFeedback (n - 1))

/-! ### 3. Cycles, Cycle Counts, Cycle Adjacency, and Connectivity of $\Delta$ -/

private lemma mem_cycle_toFinset {α : Type*} [DecidableEq α] {C : Cycle α} {x : α} :
    x ∈ C.toFinset ↔ x ∈ C :=
  Quotient.inductionOn' C (by simp)

private lemma card_toFinset_of_nodup {α : Type*} [DecidableEq α] {C : Cycle α} (hC : C.Nodup) :
    C.toFinset.card = C.length :=
  Quotient.inductionOn' C (fun _ hl ↦ List.toFinset_card_of_nodup (Cycle.nodup_coe_iff.mp hl)) hC

/-- The finite set of directed cycles (`Function.periodicOrbit (fsrNext f)`) in the state diagram
$G_{f(n)}$. -/
noncomputable def fsrCycles {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Finset (Cycle (Fin n → ZMod 2)) := by
  classical
  exact (Finset.univ.filter fun S ↦ S ∈ Function.periodicPts (fsrNext f)).image
    (Function.periodicOrbit (fsrNext f))

/-- Membership in `fsrCycles f` is witnessed by a periodic state whose periodic orbit is `C`. -/
theorem mem_fsrCycles_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} :
    C ∈ fsrCycles f ↔
      ∃ S ∈ Function.periodicPts (fsrNext f), Function.periodicOrbit (fsrNext f) S = C := by
  classical simp [fsrCycles]

/-- Under a nonsingular feedback function, every state in `Fin n → ZMod 2` is periodic. -/
theorem IsNonsingular.mem_periodicPts {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) (S : Fin n → ZMod 2) :
    S ∈ Function.periodicPts (fsrNext f) := hf.injective.mem_periodicPts S

/-- Under a nonsingular feedback function, the periodic orbit of every state belongs to
`fsrCycles f`. -/
theorem IsNonsingular.periodicOrbit_mem_fsrCycles {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) (S : Fin n → ZMod 2) :
    Function.periodicOrbit (fsrNext f) S ∈ fsrCycles f :=
  mem_fsrCycles_iff.mpr ⟨S, hf.mem_periodicPts S, rfl⟩

/-- Every cycle in `fsrCycles f` has positive length. -/
theorem length_pos_of_mem_fsrCycles {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) : 0 < C.length := by
  obtain ⟨S, hS, rfl⟩ := mem_fsrCycles_iff.mp hC
  rw [Function.periodicOrbit_length]
  exact Function.minimalPeriod_pos_of_mem_periodicPts hS

/-- Every cycle in `fsrCycles f` has no duplicate states. -/
theorem nodup_of_mem_fsrCycles {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) : C.Nodup := by
  obtain ⟨_, _, rfl⟩ := mem_fsrCycles_iff.mp hC
  exact Function.nodup_periodicOrbit

/-- If `C ∈ fsrCycles f` and `S ∈ C`, then `S` is a periodic point of `fsrNext f`, `C` is the
periodic orbit of `S`, and `C.length` equals `Function.minimalPeriod (fsrNext f) S`. -/
theorem eq_periodicOrbit_of_mem_fsrCycles_of_mem {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) {S : Fin n → ZMod 2} (hS : S ∈ C) :
    S ∈ Function.periodicPts (fsrNext f) ∧
      Function.periodicOrbit (fsrNext f) S = C ∧
      C.length = Function.minimalPeriod (fsrNext f) S := by
  obtain ⟨S₀, hS₀, rfl⟩ := mem_fsrCycles_iff.mp hC
  obtain ⟨k, rfl⟩ := (Function.mem_periodicOrbit_iff hS₀).mp hS
  have hSk : (fsrNext f)^[k] S₀ ∈ Function.periodicPts (fsrNext f) := by
    obtain ⟨m, hm, hper⟩ := hS₀
    exact Function.mk_mem_periodicPts hm (hper.apply_iterate k)
  refine ⟨hSk, Function.periodicOrbit_apply_iterate_eq hS₀ k, ?_⟩
  rw [Function.periodicOrbit_length, Function.minimalPeriod_apply_iterate hS₀ k]

/-- Cycles in `fsrCycles f` are closed under `fsrNext f`. -/
theorem fsrNext_mem_of_mem_fsrCycles {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) {S : Fin n → ZMod 2} (hS : S ∈ C) :
    fsrNext f S ∈ C := by
  obtain ⟨hSp, hOrb, _⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS
  rw [← hOrb]; exact Function.iterate_mem_periodicOrbit hSp 1

/-- Cycles in `fsrCycles f` are closed under arbitrary iterates `(fsrNext f)^[k]`. -/
theorem iterate_fsrNext_mem_of_mem_fsrCycles {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f) {S : Fin n → ZMod 2} (hS : S ∈ C)
    (k : ℕ) : (fsrNext f)^[k] S ∈ C := by
  obtain ⟨hSp, hOrb, _⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS
  rw [← hOrb]; exact Function.iterate_mem_periodicOrbit hSp k

/-- Under a nonsingular feedback function, `S ∈ C ↔ fsrNext f S ∈ C` for every cycle
`C ∈ fsrCycles f`. -/
theorem IsNonsingular.mem_cycle_iff_fsrNext_mem {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles f)
    (S : Fin n → ZMod 2) : S ∈ C ↔ fsrNext f S ∈ C := by
  refine ⟨fsrNext_mem_of_mem_fsrCycles hC, fun hnext ↦ ?_⟩
  obtain ⟨_, hOrb, _⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hnext
  have hSp := hf.mem_periodicPts S
  rw [← hOrb, Function.periodicOrbit_apply_eq hSp]
  exact Function.self_mem_periodicOrbit hSp

/-- Number of cycles of length `d` in the state diagram $G_{f(n)}$. -/
noncomputable def cycleCount {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (d : ℕ) : ℕ :=
  ((fsrCycles f).filter fun C ↦ C.length = d).card

theorem cycleCount_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (d : ℕ) :
    cycleCount f d = ((fsrCycles f).filter fun C ↦ C.length = d).card := rfl

/-- For `1 ≤ d`, `d * cycleCount f d` equals the number of states in `Fin n → ZMod 2` of minimal
period `d` under `fsrNext f`. -/
theorem mul_cycleCount_eq_card_minimalPeriod {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    {d : ℕ} (hd : 1 ≤ d) :
    d * cycleCount f d =
      (Finset.univ.filter fun S : Fin n → ZMod 2 ↦
        Function.minimalPeriod (fsrNext f) S = d).card := by
  classical
  let P := Finset.univ.filter fun S : Fin n → ZMod 2 ↦ Function.minimalPeriod (fsrNext f) S = d
  let Cs := (fsrCycles f).filter fun C ↦ C.length = d
  have hmaps : ∀ S ∈ P, Function.periodicOrbit (fsrNext f) S ∈ Cs := by
    intro S hS
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hSp : S ∈ Function.periodicPts (fsrNext f) :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
    exact Finset.mem_filter.mpr ⟨mem_fsrCycles_iff.mpr ⟨S, hSp, rfl⟩, by simp [hS]⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ C ∈ Cs,
      (P.filter fun S ↦ Function.periodicOrbit (fsrNext f) S = C).card = d := by
    intro C hC
    obtain ⟨hC_mem, hC_len⟩ := Finset.mem_filter.mp hC
    have hfeq : (P.filter fun S ↦ Function.periodicOrbit (fsrNext f) S = C) = C.toFinset := by
      ext S
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, mem_cycle_toFinset]
      refine ⟨fun ⟨hper, horb⟩ ↦ ?_, fun hSC ↦ ?_⟩
      · have hSp : S ∈ Function.periodicPts (fsrNext f) :=
          Function.minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
        rw [← horb]; exact Function.self_mem_periodicOrbit hSp
      · obtain ⟨_, horb, hlen⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC_mem hSC
        exact ⟨hlen.symm.trans hC_len, horb⟩
    rw [hfeq, card_toFinset_of_nodup (nodup_of_mem_fsrCycles hC_mem), hC_len]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]; rfl

/-- Divisor-sum formula for periodic points: for `1 ≤ d`, $\sum_{d' \mid d} d' M(d')$ equals the
number of states fixed by `(fsrNext f)^[d]`. -/
theorem sum_divisors_mul_cycleCount_eq_card_isPeriodicPt {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) {d : ℕ} (hd : 1 ≤ d) :
    ∑ d' ∈ d.divisors, d' * cycleCount f d' =
      (Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext f)^[d] S = S).card := by
  let Q := Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext f)^[d] S = S
  have hmaps : ∀ S ∈ Q, Function.minimalPeriod (fsrNext f) S ∈ d.divisors := by
    intro S hS
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Nat.mem_divisors.mpr ⟨Function.IsPeriodicPt.minimalPeriod_dvd hS, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d' hd' ↦ ?_
  rw [mul_cycleCount_eq_card_minimalPeriod f (Nat.pos_of_mem_divisors hd')]
  congr 1; ext S
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  change Function.IsPeriodicPt (fsrNext f) d S
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, h]
  exact Nat.dvd_of_mem_divisors hd'

/-- Two distinct cycles `C₁` and `C₂` are adjacent if some state `S ∈ C₁` has its conjugate
$\hat{S}$ or its companion $S'$ in `C₂`. -/
def CyclesAdjacent {n : ℕ} (C₁ C₂ : Cycle (Fin n → ZMod 2)) : Prop :=
  C₁ ≠ C₂ ∧ ∃ S ∈ C₁, conjugateState S ∈ C₂ ∨ companionState S ∈ C₂

theorem cyclesAdjacent_def {n : ℕ} (C₁ C₂ : Cycle (Fin n → ZMod 2)) :
    CyclesAdjacent C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ S ∈ C₁, conjugateState S ∈ C₂ ∨ companionState S ∈ C₂ := Iff.rfl

/-- Cycle adjacency is symmetric. -/
theorem CyclesAdjacent.symm {n : ℕ} {C₁ C₂ : Cycle (Fin n → ZMod 2)}
    (h : CyclesAdjacent C₁ C₂) : CyclesAdjacent C₂ C₁ := by
  obtain ⟨hne, S, hS₁, hconj | hcomp⟩ := h
  · exact ⟨hne.symm, conjugateState S, hconj, Or.inl (by simpa using hS₁)⟩
  · exact ⟨hne.symm, companionState S, hcomp, Or.inr (by simpa using hS₁)⟩

/-- Cycle adjacency is irreflexive. -/
theorem cyclesAdjacent_irrefl {n : ℕ} (C : Cycle (Fin n → ZMod 2)) : ¬CyclesAdjacent C C :=
  fun h ↦ h.1 rfl

/-- For nonsingular `f` (`1 ≤ n`) and `C₁, C₂ ∈ fsrCycles f`, cycle adjacency is equivalently
witnessed solely by a conjugate pair `(S, conjugateState S)`. -/
theorem cyclesAdjacent_iff_exists_conjugate {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsNonsingular f)
    {C₁ C₂ : Cycle (Fin n → ZMod 2)} (hC₁ : C₁ ∈ fsrCycles f) (hC₂ : C₂ ∈ fsrCycles f) :
    CyclesAdjacent C₁ C₂ ↔ C₁ ≠ C₂ ∧ ∃ S ∈ C₁, conjugateState S ∈ C₂ := by
  refine ⟨fun ⟨hne, T, hT₁, hpair⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, S, hS₁, hS₂⟩ ↦ ⟨hne, S, hS₁, Or.inl hS₂⟩⟩
  rcases hpair with hconj | hcomp
  · exact ⟨T, hT₁, hconj⟩
  · obtain ⟨S, rfl⟩ := hf.surjective T
    have hS₁ : S ∈ C₁ := (hf.mem_cycle_iff_fsrNext_mem hC₁ S).mpr hT₁
    have hnext₂ : fsrNext f (conjugateState S) ∈ C₂ := by rwa [hf.fsrNext_conjugateState hn S]
    exact ⟨S, hS₁, (hf.mem_cycle_iff_fsrNext_mem hC₂ (conjugateState S)).mpr hnext₂⟩

/-- The cycle adjacency graph $\Delta$ whose vertices are the cycles in `fsrCycles f` and whose
edges join adjacent cycles. -/
def cycleAdjGraph {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    SimpleGraph {C // C ∈ fsrCycles f} where
  Adj u v := CyclesAdjacent u.1 v.1
  symm := by exact ⟨fun _ _ h ↦ h.symm⟩
  loopless := by exact ⟨fun u h ↦ cyclesAdjacent_irrefl u.1 h⟩

@[simp, grind =] theorem cycleAdjGraph_adj {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : {C // C ∈ fsrCycles f}) :
    (cycleAdjGraph f).Adj u v ↔ CyclesAdjacent u.1 v.1 := Iff.rfl

private noncomputable def orbitVertex {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) (S : Fin n → ZMod 2) : {C // C ∈ fsrCycles f} :=
  ⟨Function.periodicOrbit (fsrNext f) S, hf.periodicOrbit_mem_fsrCycles S⟩

private lemma reachable_orbitVertex_conjugateState {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) (S : Fin n → ZMod 2) :
    (cycleAdjGraph f).Reachable (orbitVertex hf S) (orbitVertex hf (conjugateState S)) := by
  classical
  by_cases heq : orbitVertex hf S = orbitVertex hf (conjugateState S)
  · rw [heq]
  · refine SimpleGraph.Adj.reachable ?_
    rw [cycleAdjGraph_adj]
    exact ⟨fun hval ↦ heq (Subtype.ext hval), S,
      Function.self_mem_periodicOrbit (hf.mem_periodicPts S),
      Or.inl (Function.self_mem_periodicOrbit (hf.mem_periodicPts (conjugateState S)))⟩

private lemma orbitVertex_fsrNext {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) (S : Fin n → ZMod 2) :
    orbitVertex hf (fsrNext f S) = orbitVertex hf S :=
  Subtype.ext (Function.periodicOrbit_apply_eq (hf.mem_periodicPts S))

/-- For any nonsingular $n$-stage feedback function `f` (`1 ≤ n`), the cycle adjacency graph
$\Delta$ (`cycleAdjGraph f`) is connected. -/
theorem connected_cycleAdjGraph {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsNonsingular f) : (cycleAdjGraph f).Connected := by
  obtain ⟨g, rfl⟩ := (isNonsingular_iff_exists_tailFun hn).mp hf
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨orbitVertex hf 0, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨T, _, rfl⟩ := mem_fsrCycles_iff.mp hC
  change (cycleAdjGraph (ofTailFun g)).Reachable (orbitVertex hf 0) (orbitVertex hf T)
  have hstep : ∀ (S : Fin n → ZMod 2) (b : ZMod 2),
      ∃ S₁ : Fin n → ZMod 2,
        (cycleAdjGraph (ofTailFun g)).Reachable (orbitVertex hf S) (orbitVertex hf S₁) ∧
        (∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), S₁ i = S ⟨(i : ℕ) + 1, hi⟩) ∧
        S₁ ⟨n - 1, by omega⟩ = b := by
    intro S b
    have hchoice : ofTailFun g S = b ∨ ofTailFun g (conjugateState S) = b := by
      have hconj : ofTailFun g (conjugateState S) = ofTailFun g S + 1 := by
        simp only [ofTailFun_apply_of_one_le hn, conjugateState_apply, ↓reduceIte,
          tailVars_conjugateState]; ac_rfl
      rw [hconj]; exact zmod_two_eq_or_eq_add_one (ofTailFun g S) b
    rcases hchoice with hb | hb
    · refine ⟨fsrNext (ofTailFun g) S, ?_, fun i hi ↦ by simp [hi], ?_⟩
      · rw [orbitVertex_fsrNext hf S]
      · simp [show ¬(n - 1 + 1 < n) by omega, hb]
    · refine ⟨fsrNext (ofTailFun g) (conjugateState S), ?_, fun i hi ↦ by simp [hi], ?_⟩
      · rw [orbitVertex_fsrNext hf (conjugateState S)]
        exact reachable_orbitVertex_conjugateState hf S
      · simp [show ¬(n - 1 + 1 < n) by omega, hb]
  have hind : ∀ m : ℕ, m ≤ n →
      ∃ S : Fin n → ZMod 2,
        (cycleAdjGraph (ofTailFun g)).Reachable (orbitVertex hf 0) (orbitVertex hf S) ∧
        ∀ (i : Fin n) (hi : n - m ≤ (i : ℕ)),
          S i = T ⟨(i : ℕ) - (n - m), by have := i.isLt; omega⟩ := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨0, SimpleGraph.Reachable.refl _, fun i hi ↦ ?_⟩
      have := i.isLt; omega
    | succ m ih =>
      intro hm
      obtain ⟨S, hreach, hS⟩ := ih (by omega)
      obtain ⟨S₁, hreach₁, hshift₁, hlast₁⟩ := hstep S (T ⟨m, by omega⟩)
      refine ⟨S₁, hreach.trans hreach₁, fun i hi ↦ ?_⟩
      have hi_lt := i.isLt
      by_cases hilt : (i : ℕ) + 1 < n
      · have hle' : n - m ≤ (⟨(i : ℕ) + 1, hilt⟩ : Fin n).val := by
          change n - m ≤ (i : ℕ) + 1; omega
        rw [hshift₁ i hilt, hS ⟨(i : ℕ) + 1, hilt⟩ hle']
        congr 1; apply Fin.ext; dsimp only; omega
      · have hilast : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        have hval : S₁ i = T ⟨m, hm⟩ := (congr_arg S₁ hilast).trans hlast₁
        rw [hval]; congr 1; apply Fin.ext; dsimp only; omega
  obtain ⟨S, hreach, hS⟩ := hind n le_rfl
  have hST : S = T := by ext i; simpa using hS i (by omega)
  rwa [← hST]

/-! ### 4. Extended Representation $E(C)$ and Extended Weight $W_E(C)$ -/

/-- The $(n + 1)$-bit extended state $(S_0, \dots, S_{n-1}, f(S))$ associated with state `S` under
feedback function `f`. -/
def extendedState {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    Fin (n + 1) → ZMod 2 := Fin.snoc S (f S)

theorem extendedState_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    extendedState f S = Fin.snoc S (f S) := rfl

@[simp, grind =] theorem extendedState_castSucc {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) (i : Fin n) : extendedState f S i.castSucc = S i := by simp [extendedState]

@[simp, grind =] theorem extendedState_last {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) : extendedState f S (Fin.last n) = f S := by simp [extendedState]

/-- For `1 ≤ n`, coordinate `j` of `extendedState f ((fsrNext f)^[k] S)` equals coordinate `0` of
`(fsrNext f)^[k + j] S`. -/
theorem extendedState_iterate_fsrNext_apply {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) (k : ℕ) (j : Fin (n + 1)) :
    extendedState f ((fsrNext f)^[k] S) j = ((fsrNext f)^[k + j.val] S) ⟨0, hn⟩ := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [apply_iterate_fsrNext hn]
  · rw [extendedState_castSucc, Fin.val_castSucc, iterate_fsrNext_apply]

/-- Extended Hamming weight $\mathrm{wt}(S_0, \dots, S_{n-1}, f(S))$ of an individual state `S`. -/
def stateExtendedWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) : ℕ :=
  hammingWeight (extendedState f S)

theorem stateExtendedWeight_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    stateExtendedWeight f S = hammingWeight (extendedState f S) := rfl

@[simp, grind =] theorem stateExtendedWeight_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) : stateExtendedWeight f S = hammingWeight S + (f S).val := by
  simp [stateExtendedWeight, extendedState]

/-- The extended weight of any state in `Fin n → ZMod 2` is at most `n + 1`. -/
theorem stateExtendedWeight_le {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (S : Fin n → ZMod 2) :
    stateExtendedWeight f S ≤ n + 1 := hammingWeight_le (extendedState f S)

/-- Finite set of $(n + 1)$-bit extended representations $E(C)$ arising from states on cycle `C`. -/
noncomputable def extendedReps {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (C : Cycle (Fin n → ZMod 2)) : Finset (Fin (n + 1) → ZMod 2) :=
  C.toFinset.image (extendedState f)

theorem extendedReps_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (C : Cycle (Fin n → ZMod 2)) :
    extendedReps f C = C.toFinset.image (extendedState f) := rfl

@[simp, grind =] theorem mem_extendedReps_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} {E : Fin (n + 1) → ZMod 2} :
    E ∈ extendedReps f C ↔ ∃ S ∈ C, extendedState f S = E := by
  simp [extendedReps, mem_cycle_toFinset]

/-- A cycle `C` of length `l` admits at most `l` distinct extended representations. -/
theorem card_extendedReps_le_length {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (C : Cycle (Fin n → ZMod 2)) : (extendedReps f C).card ≤ C.length :=
  Finset.card_image_le.trans (Quotient.inductionOn' C fun l ↦ List.toFinset_card_le l)

/-- Predicate asserting that `stateExtendedWeight f` is constant across all states on cycle `C`. -/
def HasConstExtendedWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (C : Cycle (Fin n → ZMod 2)) : Prop :=
  ∀ S ∈ C, ∀ T ∈ C, stateExtendedWeight f S = stateExtendedWeight f T

theorem hasConstExtendedWeight_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (C : Cycle (Fin n → ZMod 2)) :
    HasConstExtendedWeight f C ↔
      ∀ S ∈ C, ∀ T ∈ C, stateExtendedWeight f S = stateExtendedWeight f T := Iff.rfl

/-- Extended weight $W_E(C)$ of a cycle `C`, defined as the supremum of `stateExtendedWeight f S`
over `S ∈ C` (which coincides with `stateExtendedWeight f S` for every `S ∈ C` whenever
`HasConstExtendedWeight f C` holds). -/
noncomputable def cycleExtendedWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (C : Cycle (Fin n → ZMod 2)) : ℕ := C.toFinset.sup (stateExtendedWeight f)

theorem cycleExtendedWeight_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (C : Cycle (Fin n → ZMod 2)) :
    cycleExtendedWeight f C = C.toFinset.sup (stateExtendedWeight f) := rfl

/-- When `C` has constant extended weight, `cycleExtendedWeight f C` equals
`stateExtendedWeight f S` for every state `S ∈ C`. -/
theorem HasConstExtendedWeight.cycleExtendedWeight_eq {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {C : Cycle (Fin n → ZMod 2)} (hC : HasConstExtendedWeight f C)
    {S : Fin n → ZMod 2} (hS : S ∈ C) :
    cycleExtendedWeight f C = stateExtendedWeight f S := by
  refine le_antisymm ?_ (Finset.le_sup (f := stateExtendedWeight f) (mem_cycle_toFinset.mpr hS))
  exact Finset.sup_le fun T hT ↦ le_of_eq (hC T (mem_cycle_toFinset.mp hT) S hS)

/-! ### 5. Weight Slices, Symmetric Boolean Functions, Bitwise Order, and Simplified ANF -/

/-- Set of $n$-bit vectors $\{x \in \mathbb{F}_2^n \mid \mathrm{wt}(x) = k\}$ of Hamming weight `k`.
-/
def weightSlice (n k : ℕ) : Set (Fin n → ZMod 2) := {x | hammingWeight x = k}

theorem weightSlice_def (n k : ℕ) : weightSlice n k = {x | hammingWeight x = k} := rfl

@[simp, grind =] theorem mem_weightSlice_iff {n k : ℕ} {x : Fin n → ZMod 2} :
    x ∈ weightSlice n k ↔ hammingWeight x = k := Iff.rfl

/-- Restriction $f_k$ of an $n$-variable Boolean function `f` to `weightSlice n k`. -/
def restrictWeight {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) :
    weightSlice n k → ZMod 2 := Set.domRestrict (weightSlice n k) f

theorem restrictWeight_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) :
    restrictWeight f k = Set.domRestrict (weightSlice n k) f := rfl

@[simp, grind =] theorem restrictWeight_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ)
    (x : weightSlice n k) : restrictWeight f k x = f x.1 := rfl

/-- Canonical $n$-bit vector $(1^k 0^{n-k})$ with `1` in the first `min k n` positions and `0`
elsewhere. -/
def canonicalWeightVec (n k : ℕ) : Fin n → ZMod 2 := fun j ↦ if (j : ℕ) < k then 1 else 0

theorem canonicalWeightVec_def (n k : ℕ) :
    canonicalWeightVec n k = fun j : Fin n ↦ if (j : ℕ) < k then 1 else 0 := rfl

@[simp, grind =] theorem canonicalWeightVec_apply (n k : ℕ) (j : Fin n) :
    canonicalWeightVec n k j = if (j : ℕ) < k then 1 else 0 := rfl

/-- The Hamming weight of `canonicalWeightVec n k` is `min k n`. -/
theorem hammingWeight_canonicalWeightVec (n k : ℕ) :
    hammingWeight (canonicalWeightVec n k) = min k n := by
  rw [hammingWeight_eq_card_support]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ canonicalWeightVec n k j = 1) =
      Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < min k n := by
    ext j; by_cases hj : (j : ℕ) < k <;> simp [hj, lt_min_iff]
  rw [hfilt]
  have hbij : Finset.card (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < min k n) =
      (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨⟨m, (lt_min_iff.mp hm).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- For `k ≤ n`, `canonicalWeightVec n k` has Hamming weight `k`. -/
theorem hammingWeight_canonicalWeightVec_of_le {n k : ℕ} (hk : k ≤ n) :
    hammingWeight (canonicalWeightVec n k) = k := by
  rw [hammingWeight_canonicalWeightVec, Nat.min_eq_left hk]

/-- For `k ≤ n`, `weightSlice n k` is nonempty. -/
theorem nonempty_weightSlice_of_le {n k : ℕ} (hk : k ≤ n) : Nonempty (weightSlice n k) :=
  ⟨⟨canonicalWeightVec n k, hammingWeight_canonicalWeightVec_of_le hk⟩⟩

/-- An $n$-variable Boolean function `f` is symmetric if it is invariant under all coordinate
permutations `P : Equiv.Perm (Fin n)`. -/
def IsSymmetricBoolFun {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (P : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2), f (x ∘ P) = f x

theorem isSymmetricBoolFun_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsSymmetricBoolFun f ↔ ∀ (P : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2), f (x ∘ P) = f x :=
  Iff.rfl

private lemma exists_perm_of_hammingWeight_eq {n : ℕ} {x y : Fin n → ZMod 2}
    (hw : hammingWeight x = hammingWeight y) :
    ∃ P : Equiv.Perm (Fin n), x ∘ P = y := by
  classical
  let Sx : Set (Fin n) := {i | x i = 1}
  let Sy : Set (Fin n) := {i | y i = 1}
  have hcardS : Fintype.card Sx = Fintype.card Sy := by
    rw [Fintype.card_ofFinset (Finset.univ.filter fun i ↦ x i = 1) (by simp [Sx]),
      Fintype.card_ofFinset (Finset.univ.filter fun i ↦ y i = 1) (by simp [Sy]),
      ← hammingWeight_eq_card_support, ← hammingWeight_eq_card_support, hw]
  have hcardC : Fintype.card (Sxᶜ : Set (Fin n)) = Fintype.card (Syᶜ : Set (Fin n)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcardS]
  let e₁ : Sy ≃ Sx := Fintype.equivOfCardEq hcardS.symm
  let e₂ : (Syᶜ : Set (Fin n)) ≃ (Sxᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcardC.symm
  let P : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl Sy).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl Sx))
  refine ⟨P, ?_⟩
  ext i
  by_cases hi : i ∈ Sy
  · have hP : P i = (e₁ ⟨i, hi⟩).1 := by simp [P, Equiv.Set.sumCompl_symm_apply_of_mem hi]
    have hx1 : x (P i) = 1 := hP ▸ (e₁ ⟨i, hi⟩).2
    have hy1 : y i = 1 := hi
    simp [hx1, hy1]
  · have hP : P i = (e₂ ⟨i, hi⟩).1 := by simp [P, Equiv.Set.sumCompl_symm_apply_of_notMem hi]
    have hx0 : x (P i) = 0 := (zmod_two_eq_zero_iff_ne_one _).mpr (hP ▸ (e₂ ⟨i, hi⟩).2)
    have hy0 : y i = 0 := (zmod_two_eq_zero_iff_ne_one _).mpr hi
    simp [hx0, hy0]

/-- A Boolean function on `Fin n → ZMod 2` is symmetric if and only if its value depends solely on
the Hamming weight of its input. -/
theorem isSymmetricBoolFun_iff_hammingWeight_eq {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsSymmetricBoolFun f ↔
      ∀ x y : Fin n → ZMod 2, hammingWeight x = hammingWeight y → f x = f y := by
  refine ⟨fun hf x y hxy ↦ ?_, fun h P x ↦ h (x ∘ P) x (hammingWeight_comp_perm P x)⟩
  obtain ⟨P, rfl⟩ := exists_perm_of_hammingWeight_eq hxy
  exact (hf P x).symm

/-- Simplified value vector $v(f) = (v_f(0), \dots, v_f(n)) \in \mathbb{F}_2^{n+1}$ of an
$n$-variable Boolean function `f`, evaluated on `canonicalWeightVec n k`. -/
def simplifiedValueVec {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun k ↦ f (canonicalWeightVec n k.val)

theorem simplifiedValueVec_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    simplifiedValueVec f = fun k : Fin (n + 1) ↦ f (canonicalWeightVec n k.val) := rfl

@[simp, grind =] theorem simplifiedValueVec_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (k : Fin (n + 1)) : simplifiedValueVec f k = f (canonicalWeightVec n k.val) := rfl

/-- For a symmetric Boolean function `f`, $f(x) = v_f(\mathrm{wt}(x))$ for every
`x : Fin n → ZMod 2`. -/
theorem IsSymmetricBoolFun.apply_eq_simplifiedValueVec {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsSymmetricBoolFun f) (x : Fin n → ZMod 2) :
    f x = simplifiedValueVec f ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ := by
  rw [simplifiedValueVec_apply]
  exact isSymmetricBoolFun_iff_hammingWeight_eq.mp hf x (canonicalWeightVec n (hammingWeight x))
    (hammingWeight_canonicalWeightVec_of_le (hammingWeight_le x)).symm

/-- Elementary symmetric Boolean function $X_{i,n}(x) = \bigoplus_{|s| = i} \prod_{j \in s} x_j$
of degree `i` in `n` variables over `ZMod 2`. -/
def elemSymmBool (n i : ℕ) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i, ∏ j ∈ s, x j

theorem elemSymmBool_def (n i : ℕ) (x : Fin n → ZMod 2) :
    elemSymmBool n i x = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard i, ∏ j ∈ s, x j := rfl

@[simp, grind =] theorem elemSymmBool_zero (n : ℕ) (x : Fin n → ZMod 2) :
    elemSymmBool n 0 x = 1 := by simp [elemSymmBool]

/-- The degree-$1$ elementary symmetric Boolean function $X_{1,n}(x)$ equals $\bigoplus_j x_j$. -/
theorem elemSymmBool_one (n : ℕ) (x : Fin n → ZMod 2) :
    elemSymmBool n 1 x = ∑ j : Fin n, x j := by simp [elemSymmBool, Finset.powersetCard_one]

/-- On `Fin n → ZMod 2`, $X_{i,n}(x) = \binom{\mathrm{wt}(x)}{i} \bmod 2$. -/
theorem elemSymmBool_eq_choose_natCast (n i : ℕ) (x : Fin n → ZMod 2) :
    elemSymmBool n i x = (Nat.choose (hammingWeight x) i : ZMod 2) := by
  let supp := Finset.univ.filter fun j : Fin n ↦ x j = 1
  have hprod : ∀ s : Finset (Fin n), (∏ j ∈ s, x j) = if s ⊆ supp then 1 else 0 := by
    intro s; split_ifs with hs
    · exact Finset.prod_eq_one fun j hj ↦ (Finset.mem_filter.mp (hs hj)).2
    · obtain ⟨j, hj, hnot⟩ := Finset.not_subset.mp hs
      have hx_ne : x j ≠ 1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
      exact Finset.prod_eq_zero hj ((zmod_two_eq_zero_iff_ne_one _).mpr hx_ne)
  rw [elemSymmBool, Finset.sum_congr rfl (fun s _ ↦ hprod s), ← Finset.sum_filter]
  have hfilt : (((Finset.univ : Finset (Fin n)).powersetCard i).filter fun s ↦ s ⊆ supp) =
      supp.powersetCard i := by ext s; simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.sum_const, nsmul_one, Finset.card_powersetCard,
    ← hammingWeight_eq_card_support]

/-- Every elementary symmetric Boolean function $X_{i,n}$ is symmetric. -/
theorem isSymmetricBoolFun_elemSymmBool (n i : ℕ) : IsSymmetricBoolFun (elemSymmBool n i) := by
  rw [isSymmetricBoolFun_iff_hammingWeight_eq]
  intro x y hxy; rw [elemSymmBool_eq_choose_natCast, elemSymmBool_eq_choose_natCast, hxy]

/-- Bitwise dominance relation $a \preceq b$ on natural numbers: every $1$-bit of $a$ is also a
$1$-bit of $b$. -/
def BitwiseLe (a b : ℕ) : Prop := ∀ j : ℕ, a.testBit j = true → b.testBit j = true

theorem bitwiseLe_def (a b : ℕ) :
    BitwiseLe a b ↔ ∀ j : ℕ, a.testBit j = true → b.testBit j = true := Iff.rfl

/-- `BitwiseLe a b` holds if and only if `a &&& b = a`. -/
theorem bitwiseLe_iff_and_eq_left (a b : ℕ) : BitwiseLe a b ↔ a &&& b = a := by
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun j ↦ ?_, fun h j ha ↦ ?_⟩
  · rw [Nat.testBit_and]; cases hja : a.testBit j
    · simp
    · simp [h j hja]
  · rw [← h, Nat.testBit_and] at ha; exact (Bool.and_eq_true _ _).mp ha |>.2

/-- Computable decidability instance for `BitwiseLe`. -/
instance instDecidableRelBitwiseLe : DecidableRel BitwiseLe :=
  fun a b ↦ decidable_of_iff (a &&& b = a) (bitwiseLe_iff_and_eq_left a b).symm

@[simp, grind =] theorem bitwiseLe_refl (a : ℕ) : BitwiseLe a a := fun _ h ↦ h

/-- Transitivity of `BitwiseLe`. -/
theorem BitwiseLe.trans {a b c : ℕ} (hab : BitwiseLe a b) (hbc : BitwiseLe b c) :
    BitwiseLe a c := fun j h ↦ hbc j (hab j h)

/-- Antisymmetry of `BitwiseLe`. -/
theorem BitwiseLe.antisymm {a b : ℕ} (hab : BitwiseLe a b) (hba : BitwiseLe b a) : a = b := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  cases ha : a.testBit j <;> cases hb : b.testBit j
  · rfl
  · exact absurd (hba j hb) (by simp [ha])
  · exact absurd (hab j ha) (by simp [hb])
  · rfl

/-- If `BitwiseLe a b`, then `a ≤ b` as natural numbers. -/
theorem BitwiseLe.le {a b : ℕ} (h : BitwiseLe a b) : a ≤ b := by
  rw [← (bitwiseLe_iff_and_eq_left a b).mp h]; exact Nat.and_le_right

@[simp, grind =] theorem zero_bitwiseLe (b : ℕ) : BitwiseLe 0 b := by intro j hj; simp at hj

private lemma bitwiseLe_iff_mod_and_div (a b : ℕ) :
    BitwiseLe a b ↔ a % 2 ≤ b % 2 ∧ BitwiseLe (a / 2) (b / 2) := by
  refine ⟨fun h ↦ ⟨?_, fun k hk ↦ ?_⟩, fun ⟨h0, hdiv⟩ j hj ↦ ?_⟩
  · have h0 := h 0; rw [Nat.testBit_zero, Nat.testBit_zero] at h0
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
  · have hk' := h (k + 1); rw [Nat.testBit_succ, Nat.testBit_succ] at hk'; exact hk' hk
  · cases j with
    | zero =>
      rw [Nat.testBit_zero] at hj ⊢
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
    | succ k => rw [Nat.testBit_succ] at hj ⊢; exact hdiv k hj

private lemma testBit_two_mul_add {m r : ℕ} (hr : r ≤ 1) (j : ℕ) :
    (2 * m + r).testBit j = match j with
      | 0 => decide (r = 1)
      | k + 1 => m.testBit k := by
  cases j with
  | zero => rw [Nat.testBit_zero, decide_eq_decide]; omega
  | succ k => rw [Nat.testBit_succ, show (2 * m + r) / 2 = m by omega]

private lemma testBit_sum_two_adic {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, α i ≤ 1) (j : ℕ) :
    (∑ i : Fin n, α i * 2 ^ (n - 1 - (i : ℕ))).testBit j =
      if hj : j < n then decide (α ⟨n - 1 - j, by omega⟩ = 1) else false := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    have hsplit : (∑ i : Fin (n + 1), α i * 2 ^ (n - (i : ℕ))) =
        2 * (∑ i : Fin n, α i.castSucc * 2 ^ (n - 1 - (i : ℕ))) + α (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hexp : n - (i.castSucc : ℕ) = (n - 1 - (i : ℕ)) + 1 := by
          have := i.isLt; simp [Fin.val_castSucc]; omega
        rw [hexp, pow_succ]; ring
      · simp
    rw [hsplit, testBit_two_mul_add (hα (Fin.last n)) j]
    cases j with
    | zero => simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero]; rfl
    | succ k =>
      dsimp only; rw [ih (fun i ↦ hα i.castSucc) k]
      by_cases hk : k < n
      · have hk1 : k + 1 < n + 1 := by omega
        simp only [hk, hk1, ↓reduceDIte]
        congr 1; refine congr_arg (fun idx : Fin (n + 1) ↦ α idx = 1) ?_
        apply Fin.ext; change n - 1 - k = n - (k + 1); omega
      · simp [hk, show ¬(k + 1 < n + 1) by omega]

/-- Equivalence between `BitwiseLe a b` and coordinatewise dominance of $n$-bit $2$-adic
representations $a = \sum_{i=0}^{n-1} \alpha_i 2^{n-1-i}$ and
$b = \sum_{i=0}^{n-1} \beta_i 2^{n-1-i}$ ($\alpha_i, \beta_i \in \{0, 1\}$). -/
theorem bitwiseLe_iff_two_adic_le {n : ℕ} {a b : ℕ} {α β : Fin n → ℕ}
    (hα : ∀ i : Fin n, α i ≤ 1) (hβ : ∀ i : Fin n, β i ≤ 1)
    (ha : a = ∑ i : Fin n, α i * 2 ^ (n - 1 - (i : ℕ)))
    (hb : b = ∑ i : Fin n, β i * 2 ^ (n - 1 - (i : ℕ))) :
    BitwiseLe a b ↔ ∀ i : Fin n, α i ≤ β i := by
  subst ha hb; rw [BitwiseLe]
  refine ⟨fun h i ↦ ?_, fun h j hj ↦ ?_⟩
  · have hαi := hα i; have hβi := hβ i
    have h01 : α i = 0 ∨ α i = 1 := by omega
    rcases h01 with h0 | h1
    · omega
    · have hj := h (n - 1 - (i : ℕ))
      have hi_lt := i.isLt
      have hjlt : n - 1 - (i : ℕ) < n := by omega
      have hidx : (⟨n - 1 - (n - 1 - (i : ℕ)), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      simp only [testBit_sum_two_adic hα, testBit_sum_two_adic hβ, hjlt, ↓reduceDIte, hidx,
        decide_eq_true_eq] at hj
      have hb1 := hj h1; omega
  · rw [testBit_sum_two_adic hα] at hj; rw [testBit_sum_two_adic hβ]
    split_ifs at hj ⊢ with hjlt
    simp only [decide_eq_true_eq] at hj ⊢
    have hle := h ⟨n - 1 - j, by omega⟩; have hβle := hβ ⟨n - 1 - j, by omega⟩; omega

/-- Every `a < 2 ^ n` has the $n$-bit $2$-adic representation
$a = \sum_{i=0}^{n-1} \mathrm{bit}_{n-1-i}(a) \cdot 2^{n-1-i}$. -/
theorem eq_sum_two_adic_of_lt_two_pow {n a : ℕ} (ha : a < 2 ^ n) :
    a = ∑ i : Fin n, (a.testBit (n - 1 - (i : ℕ))).toNat * 2 ^ (n - 1 - (i : ℕ)) := by
  have hbit : ∀ i : Fin n, (a.testBit (n - 1 - (i : ℕ))).toNat ≤ 1 := fun _ ↦ Bool.toNat_le _
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [testBit_sum_two_adic hbit j]
  split_ifs with hj
  · rw [show n - 1 - (n - 1 - j) = j by omega]; cases a.testBit j <;> rfl
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Lucas's binomial theorem modulo $2$: $\binom{b}{a} \bmod 2 = 1$ if $a \preceq b$, and $0$
otherwise. -/
theorem natCast_choose_eq_ite_bitwiseLe (a b : ℕ) :
    (Nat.choose b a : ZMod 2) = if BitwiseLe a b then 1 else 0 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := b) (k := a)
      have hcast : (Nat.choose b a : ZMod 2) =
          ((Nat.choose (b % 2) (a % 2) * Nat.choose (b / 2) (a / 2) : ℕ) : ZMod 2) :=
        (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hmod
      have hrem : (Nat.choose (b % 2) (a % 2) : ZMod 2) = if a % 2 ≤ b % 2 then 1 else 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
      rw [hcast, Nat.cast_mul, ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by omega))
        (b / 2), hrem, if_congr (bitwiseLe_iff_mod_and_div a b) rfl rfl]
      by_cases h0 : a % 2 ≤ b % 2 <;> by_cases h1 : BitwiseLe (a / 2) (b / 2) <;> simp [h0, h1]

private lemma sum_bitwiseLe_orthog {n : ℕ} (a b : Fin (n + 1)) :
    (∑ i : Fin (n + 1),
      (if BitwiseLe a.val i.val then (1 : ZMod 2) else 0) *
        (if BitwiseLe i.val b.val then 1 else 0)) =
      if a = b then 1 else 0 := by
  have hterm : ∀ i : Fin (n + 1),
      (if BitwiseLe a.val i.val then (1 : ZMod 2) else 0) *
          (if BitwiseLe i.val b.val then 1 else 0) =
        ((b.val.choose i.val * i.val.choose a.val : ℕ) : ZMod 2) := by
    intro i
    rw [Nat.cast_mul, natCast_choose_eq_ite_bitwiseLe i.val b.val,
      natCast_choose_eq_ite_bitwiseLe a.val i.val, mul_comm]
  simp_rw [hterm, ← Nat.cast_sum]
  by_cases hab : a.val ≤ b.val
  · have hsum_fin : (∑ i : Fin (n + 1), b.val.choose i.val * i.val.choose a.val) =
        ∑ i ∈ Finset.Icc a.val b.val, b.val.choose i * i.choose a.val := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ b.val.choose i * i.choose a.val) (n + 1)]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro i hi; rw [Finset.mem_Icc] at hi; have := b.isLt; exact Finset.mem_range.mpr (by omega)
      · intro i _ hnot
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt <;> simp [Nat.choose_eq_zero_of_lt, *]
    have hvand : (∑ i ∈ Finset.Icc a.val b.val, b.val.choose i * i.choose a.val) =
        b.val.choose a.val * 2 ^ (b.val - a.val) := by
      have hcongr : (∑ i ∈ Finset.Icc a.val b.val, b.val.choose i * i.choose a.val) =
          ∑ i ∈ Finset.Icc a.val b.val, b.val.choose a.val * (b.val - a.val).choose (i - a.val) :=
        Finset.sum_congr rfl fun i hi ↦ Nat.choose_mul (Finset.mem_Icc.mp hi).1
      rw [hcongr, ← Finset.mul_sum]; congr 1
      rw [← Nat.sum_range_choose (b.val - a.val)]
      refine Finset.sum_bij (fun i _ ↦ i - a.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨a.val + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hsum_fin, hvand, Nat.cast_mul, Nat.cast_pow]
    rcases eq_or_lt_of_le hab with heq | hlt
    · simp [Fin.ext heq]
    · have hab_ne : a ≠ b := fun h ↦ by simp [h] at hlt
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h20, zero_pow (show b.val - a.val ≠ 0 by omega), mul_zero]; simp [hab_ne]
  · have hab_ne : a ≠ b := fun h ↦ hab (by simp [h])
    have hzero : (∑ i : Fin (n + 1), b.val.choose i.val * i.val.choose a.val) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hai : a.val ≤ i.val
      · simp [Nat.choose_eq_zero_of_lt (show b.val < i.val by omega)]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hai)]
    rw [hzero, Nat.cast_zero]; simp [hab_ne]

/-- Simplified algebraic normal form (ANF) vector $\lambda_f \in \mathbb{F}_2^{n+1}$ of an
$n$-variable Boolean function `f`, defined via Canteaut–Videau's relation
$\lambda_f(i) = \bigoplus_{k \preceq i} v_f(k)$. -/
def simplifiedANFVec {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ BitwiseLe k.val i.val),
    simplifiedValueVec f k

theorem simplifiedANFVec_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    simplifiedANFVec f =
      fun i ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ BitwiseLe k.val i.val),
        simplifiedValueVec f k := rfl

@[simp, grind =] theorem simplifiedANFVec_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (i : Fin (n + 1)) :
    simplifiedANFVec f i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ BitwiseLe k.val i.val),
        simplifiedValueVec f k := rfl

/-- Every symmetric Boolean function `f` on `Fin n → ZMod 2` expands in the elementary symmetric
basis as $f(x) = \bigoplus_{i=0}^n \lambda_f(i) X_{i,n}(x)$. -/
theorem IsSymmetricBoolFun.eq_sum_simplifiedANFVec_mul_elemSymmBool {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsSymmetricBoolFun f) (x : Fin n → ZMod 2) :
    f x = ∑ i : Fin (n + 1), simplifiedANFVec f i * elemSymmBool n i.val x := by
  let m : Fin (n + 1) := ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩
  have hfx : f x = simplifiedValueVec f m := hf.apply_eq_simplifiedValueVec x
  have hterm : ∀ i : Fin (n + 1),
      simplifiedANFVec f i * elemSymmBool n i.val x =
        ∑ k : Fin (n + 1),
          simplifiedValueVec f k *
            ((if BitwiseLe k.val i.val then (1 : ZMod 2) else 0) *
              (if BitwiseLe i.val m.val then 1 else 0)) := by
    intro i
    rw [simplifiedANFVec_apply, Finset.sum_filter, elemSymmBool_eq_choose_natCast,
      natCast_choose_eq_ite_bitwiseLe i.val (hammingWeight x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (if BitwiseLe k.val i.val then simplifiedValueVec f k else 0) *
        (if BitwiseLe i.val m.val then 1 else 0) = _
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_bitwiseLe_orthog]
  simp [hfx]

/-- Uniqueness of the simplified ANF vector: if $f(x) = \bigoplus_{i=0}^n \lambda(i) X_{i,n}(x)$
for all `x : Fin n → ZMod 2`, then $\lambda = \lambda_f$ (`simplifiedANFVec f`). -/
theorem eq_simplifiedANFVec_of_forall_eq_sum {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (lam : Fin (n + 1) → ZMod 2)
    (h : ∀ x : Fin n → ZMod 2, f x = ∑ i : Fin (n + 1), lam i * elemSymmBool n i.val x) :
    lam = simplifiedANFVec f := by
  ext j
  have hv : ∀ k : Fin (n + 1),
      simplifiedValueVec f k =
        ∑ i : Fin (n + 1), lam i * (if BitwiseLe i.val k.val then 1 else 0) := by
    intro k
    rw [simplifiedValueVec_apply, h (canonicalWeightVec n k.val)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [elemSymmBool_eq_choose_natCast,
      hammingWeight_canonicalWeightVec_of_le (Nat.le_of_lt_succ k.isLt),
      natCast_choose_eq_ite_bitwiseLe]
  rw [simplifiedANFVec_apply, Finset.sum_filter]
  simp_rw [hv]
  have hrew : (∑ k : Fin (n + 1),
      if BitwiseLe k.val j.val then
        ∑ i : Fin (n + 1), lam i * (if BitwiseLe i.val k.val then 1 else 0)
      else 0) =
      ∑ k : Fin (n + 1), ∑ i : Fin (n + 1),
        lam i * ((if BitwiseLe i.val k.val then (1 : ZMod 2) else 0) *
          (if BitwiseLe k.val j.val then 1 else 0)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hkj
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · simp
  rw [hrew, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_bitwiseLe_orthog]
  simp

end Papers.arxiv_2011_09939
