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
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential and Logarithmic-Depth `Ladder` Circuits

This module formalizes the `Ladder` operator of `arXiv:2004.04170`:

* Interval and suffix XOR parity maps `rangeXor` and `suffixXor`;
* The sequential cascade `ladderCircuit` (Eq. (12));
* The exact ancilla-free logarithmic-depth Blelloch suffix-sum `logDepthLadderCircuit`
  (Appendix A.3) using at most `2(n - 1)` CNOTs in at most `2 ⌈log₂ n⌉` Clifford layers;
* The `Ladder` conjugation identities (Eqs. (5) and (13)) turning pairs of `Z` gates into
  Jordan–Wigner `Z`-strings `Z_p ⋯ Z_{q-1}`.

## Main definitions

* `Papers.arxiv_2004_04170.rangeXor`, `suffixXor`: interval and suffix XOR parity maps.
* `Papers.arxiv_2004_04170.ladderCircuit`: direct cascade `Ladder` circuit (Eq. (12)).
* `Papers.arxiv_2004_04170.logDepthLadderCircuit`: Blelloch tree `Ladder` circuit (Appendix A.3).

## Main results

* `Papers.arxiv_2004_04170.logDepthLadderCircuit_matrix_eq_ladderCircuit`: exact unitary
  equivalence of `logDepthLadderCircuit n` and `ladderCircuit n` for all `n`.
* `Papers.arxiv_2004_04170.ladder_conj_z_pair`, `ladder_conj_z_pairs`: Eqs. (5) and (13).
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### Interval/suffix XOR parity and sequential `Ladder` (Eq. (12)) -/

/-- Parity (XOR) of bits `x j` over `a ≤ j < b`. -/
def rangeXor {n : ℕ} (x : Fin n → Bool) (a b : ℕ) : Bool :=
  ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < b ∧ x j).card % 2 == 1

/-- Suffix XOR parity `x i ⊕ x (i + 1) ⊕ ⋯ ⊕ x (n - 1)`. -/
def suffixXor {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Bool :=
  rangeXor x i.val n

/-- `rangeXor` over an empty interval is `false`. -/
@[simp]
theorem rangeXor_self {n : ℕ} (x : Fin n → Bool) (a : ℕ) : rangeXor x a a = false := by
  have h : ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < a ∧ x j) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; omega
  simp [rangeXor, h]

/-- `rangeXor` over a singleton interval `[a, a + 1)` equals `x ⟨a, h⟩` (or `false` if `a ≥ n`). -/
theorem rangeXor_succ {n : ℕ} (x : Fin n → Bool) (a : ℕ) :
    rangeXor x a (a + 1) = if h : a < n then x ⟨a, h⟩ else false := by
  by_cases ha : a < n
  · rw [dite_eq_left ha]
    cases hx : x ⟨a, ha⟩
    · have h : ((Finset.univ : Finset (Fin n)).filter
          fun j ↦ a ≤ j.val ∧ j.val < a + 1 ∧ x j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2
        have hj : j = ⟨a, ha⟩ := Fin.ext (show j.val = a by omega)
        subst hj; simp [hx]
      simp only [rangeXor, h, Finset.card_empty]; rfl
    · have h : ((Finset.univ : Finset (Fin n)).filter
          fun j ↦ a ≤ j.val ∧ j.val < a + 1 ∧ x j) = {⟨a, ha⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨h1, h2, _⟩; exact Fin.ext (show j.val = a by omega)
        · intro hj; subst hj; exact ⟨le_rfl, Nat.lt_succ_self a, hx⟩
      simp only [rangeXor, h, Finset.card_singleton]; rfl
  · rw [dite_eq_right ha]
    have h : ((Finset.univ : Finset (Fin n)).filter
        fun j ↦ a ≤ j.val ∧ j.val < a + 1 ∧ x j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h1; have := j.isLt; omega
    simp only [rangeXor, h, Finset.card_empty]; rfl

/-- Splitting an interval `[a, c)` at `a ≤ b ≤ c` XORs the two `rangeXor` parities. -/
theorem rangeXor_split {n : ℕ} (x : Fin n → Bool) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    rangeXor x a c = (rangeXor x a b ^^ rangeXor x b c) := by
  have hunion :
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < c ∧ x j) =
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < b ∧ x j) ∪
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ b ≤ j.val ∧ j.val < c ∧ x j) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxj : x j
    · simp [hxj]; omega
    · simp [hxj]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < b ∧ x j)
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ b ≤ j.val ∧ j.val < c ∧ x j) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  simp only [rangeXor, hunion, Finset.card_union_of_disjoint hdisj]
  generalize ((Finset.univ : Finset (Fin n)).filter
    fun j ↦ a ≤ j.val ∧ j.val < b ∧ x j).card = c1
  generalize ((Finset.univ : Finset (Fin n)).filter
    fun j ↦ b ≤ j.val ∧ j.val < c ∧ x j).card = c2
  have h1 : c1 % 2 = 0 ∨ c1 % 2 = 1 := Nat.mod_two_eq_zero_or_one c1
  have h2 : c2 % 2 = 0 ∨ c2 % 2 = 1 := Nat.mod_two_eq_zero_or_one c2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Nat.add_mod, h1, h2]

/-- XOR of two suffix parities `suffixXor x p ^^ suffixXor x q` (for `p ≤ q`) equals
`rangeXor x p q` (the parity of `x p, ..., x (q - 1)`). -/
theorem suffixXor_xor_suffixXor {n : ℕ} (x : Fin n → Bool) {p q : Fin n} (hpq : p.val ≤ q.val) :
    (suffixXor x p ^^ suffixXor x q) = rangeXor x p.val q.val := by
  rw [suffixXor, suffixXor, rangeXor_split x hpq (le_of_lt q.isLt)]
  cases rangeXor x p.val q.val <;> cases rangeXor x q.val n <;> rfl

/-- `rangeXor` past `n` agrees with `rangeXor` clamped at `n`. -/
theorem rangeXor_eq_of_ge {n : ℕ} (x : Fin n → Bool) (a b : ℕ) (hb : n ≤ b) :
    rangeXor x a b = rangeXor x a n := by
  have hset : ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < b ∧ x j) =
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.val ∧ j.val < n ∧ x j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := j.isLt
    by_cases hxj : x j
    · simp [hxj]; omega
    · simp [hxj]
  simp only [rangeXor, hset]

private def ladderCascade (n : ℕ) : (k : ℕ) → k < n → LayeredCircuit n
  | 0, _ => LayeredCircuit.empty
  | j + 1, hj =>
    LayeredCircuit.single2 .gCNOT rfl ⟨j + 1, hj⟩ ⟨j, by omega⟩
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv) ++
      ladderCascade n j (by omega)

/-- Sequential `Ladder` circuit of Eq. (12): cascade `CNOT(n-1 → n-2), ..., CNOT(1 → 0)`. -/
def ladderCircuit : (n : ℕ) → LayeredCircuit n
  | 0 => LayeredCircuit.empty
  | n + 1 => ladderCascade (n + 1) n (Nat.lt_succ_self n)

private lemma ladderCascade_tCount (n k : ℕ) (hk : k < n) :
    (ladderCascade n k hk).tCount = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [ladderCascade, ih (by omega)]

private lemma ladderCascade_tDepth (n k : ℕ) (hk : k < n) :
    (ladderCascade n k hk).tDepth = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [ladderCascade, ih (by omega)]

private lemma ladderCascade_cliffordCount (n k : ℕ) (hk : k < n) :
    (ladderCascade n k hk).cliffordCount = k := by
  induction k with
  | zero => rfl
  | succ j ih => simp [ladderCascade, ih (by omega), Nat.add_comm]

private lemma ladderCascade_cliffordDepth (n k : ℕ) (hk : k < n) :
    (ladderCascade n k hk).cliffordDepth = k := by
  induction k with
  | zero => rfl
  | succ j ih => simp [ladderCascade, ih (by omega), Nat.add_comm]

/-- `ladderCircuit n` has `T`-count `0`. -/
@[simp]
theorem ladderCircuit_tCount (n : ℕ) : (ladderCircuit n).tCount = 0 := by
  cases n with
  | zero => rfl
  | succ k => exact ladderCascade_tCount (k + 1) k (Nat.lt_succ_self k)

/-- `ladderCircuit n` has `T`-depth `0`. -/
@[simp]
theorem ladderCircuit_tDepth (n : ℕ) : (ladderCircuit n).tDepth = 0 := by
  cases n with
  | zero => rfl
  | succ k => exact ladderCascade_tDepth (k + 1) k (Nat.lt_succ_self k)

/-- `ladderCircuit n` uses `n - 1` CNOT gates. -/
theorem ladderCircuit_cliffordCount (n : ℕ) : (ladderCircuit n).cliffordCount = n - 1 := by
  cases n with
  | zero => rfl
  | succ k => exact ladderCascade_cliffordCount (k + 1) k (Nat.lt_succ_self k)

/-- `ladderCircuit n` has Clifford-depth `n - 1`. -/
theorem ladderCircuit_cliffordDepth (n : ℕ) : (ladderCircuit n).cliffordDepth = n - 1 := by
  cases n with
  | zero => rfl
  | succ k => exact ladderCascade_cliffordDepth (k + 1) k (Nat.lt_succ_self k)

private lemma ladderCascade_eval_ket (n k : ℕ) (hk : k < n) (x : Fin n → Bool) :
    (ladderCascade n k hk).eval (ket x) =
      ket (fun i : Fin n ↦ if i.val ≤ k then rangeXor x i.val (k + 1) else x i) := by
  induction k generalizing x with
  | zero =>
    simp only [ladderCascade, LayeredCircuit.eval_empty]
    congr 1; funext i
    by_cases hi : i.val ≤ 0
    · have hi0 : i = ⟨0, hk⟩ := Fin.ext (show i.val = 0 by omega)
      subst hi0
      simp [rangeXor_succ, hk]
    · simp [hi]
  | succ j ih =>
    simp only [ladderCascade, LayeredCircuit.eval_append, eval_single2_cnot]
    rw [ih (by omega)]
    congr 1; funext i
    by_cases hij : i.val ≤ j
    · rw [ite_eq_left hij, ite_eq_left (show i.val ≤ j + 1 by omega)]
      have hsplit1 : rangeXor (Function.update x ⟨j, by omega⟩
          (x ⟨j, by omega⟩ ^^ x ⟨j + 1, hk⟩)) i.val (j + 1) =
          (rangeXor (Function.update x ⟨j, by omega⟩
            (x ⟨j, by omega⟩ ^^ x ⟨j + 1, hk⟩)) i.val j ^^
           rangeXor (Function.update x ⟨j, by omega⟩
            (x ⟨j, by omega⟩ ^^ x ⟨j + 1, hk⟩)) j (j + 1)) :=
        rangeXor_split _ hij (Nat.le_succ j)
      have hsplit2 : rangeXor x i.val (j + 2) =
          (rangeXor x i.val j ^^ rangeXor x j (j + 2)) :=
        rangeXor_split _ hij (by omega)
      have hsplit3 : rangeXor x j (j + 2) =
          (rangeXor x j (j + 1) ^^ rangeXor x (j + 1) (j + 2)) :=
        rangeXor_split _ (Nat.le_succ j) (Nat.le_succ (j + 1))
      have hsame : rangeXor (Function.update x ⟨j, by omega⟩
          (x ⟨j, by omega⟩ ^^ x ⟨j + 1, hk⟩)) i.val j = rangeXor x i.val j := by
        have hset : ((Finset.univ : Finset (Fin n)).filter fun t ↦
            i.val ≤ t.val ∧ t.val < j ∧
            Function.update x ⟨j, by omega⟩ (x ⟨j, by omega⟩ ^^ x ⟨j + 1, hk⟩) t) =
            ((Finset.univ : Finset (Fin n)).filter fun t ↦ i.val ≤ t.val ∧ t.val < j ∧ x t) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ht : t.val < j
          · have hne : t ≠ ⟨j, by omega⟩ := fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only at hv; omega
            simp [ht, hne]
          · simp [ht]
        simp only [rangeXor, hset]
      rw [hsplit1, hsame, hsplit2, hsplit3, rangeXor_succ, rangeXor_succ, rangeXor_succ]
      simp [show j < n by omega, hk]
    · by_cases hi1 : i.val = j + 1
      · have hle : i.val ≤ j + 1 := le_of_eq hi1
        rw [ite_eq_right hij, ite_eq_left hle]
        have hi_eq : i = ⟨j + 1, hk⟩ := Fin.ext hi1
        subst hi_eq
        have hne : (⟨j + 1, hk⟩ : Fin n) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        rw [Function.update_of_ne hne, rangeXor_succ, dite_eq_left hk]
      · have hgt : ¬i.val ≤ j + 1 := by omega
        rw [ite_eq_right hij, ite_eq_right hgt]
        have hne : i ≠ ⟨j, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        exact Function.update_of_ne hne _ _

/-- Exact computational-basis action of `ladderCircuit n` (Appendix A.3):
`|z_0, ..., z_{n-1}⟩ ↦ |z_0 ⊕ ⋯ ⊕ z_{n-1}, z_1 ⊕ ⋯ ⊕ z_{n-1}, ..., z_{n-1}⟩`. -/
theorem ladderCircuit_eval_ket (n : ℕ) (x : Fin n → Bool) :
    (ladderCircuit n).eval (ket x) = ket (suffixXor x) := by
  cases n with
  | zero =>
    simp only [ladderCircuit, LayeredCircuit.eval_empty]
    congr 1; funext i; exact Fin.elim0 i
  | succ k =>
    rw [ladderCircuit, ladderCascade_eval_ket]
    congr 1; funext i
    have hle : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    rw [ite_eq_left hle]; rfl

/-! ### Logarithmic-depth Blelloch `Ladder` circuit (Appendix A.3) -/

/-- Up-sweep CNOT pairs at level `r` on `n` wires: `CNOT(c → c - 2^r)` for `c % 2^(r+1) = 2^r`. -/
def blellochUpPairs (n r : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun c ↦
    if h : c.val % 2 ^ (r + 1) = 2 ^ r then
      some (c, ⟨c.val - 2 ^ r, by omega⟩)
    else none

/-- Down-sweep CNOT pairs at level `r` on `n` wires: `CNOT(c → c - 2^r)` for
`0 < c` and `c % 2^(r+1) = 0`. -/
def blellochDownPairs (n r : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun c ↦
    if h : 0 < c.val ∧ c.val % 2 ^ (r + 1) = 0 then
      some (c, ⟨c.val - 2 ^ r, by
        have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (r + 1) ≤ c.val := Nat.le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)
        omega⟩)
    else none

private lemma blellochUpPairs_ne (n r : ℕ) : ∀ p ∈ blellochUpPairs n r, p.1 ≠ p.2 := by
  intro p hp
  simp only [blellochUpPairs, List.mem_filterMap] at hp
  rcases hp with ⟨c, _, hc⟩
  split_ifs at hc with h
  · injection hc with hp'
    subst hp'
    intro heq
    have hv := congrArg Fin.val heq
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have hge : 2 ^ r ≤ c.val := by
      have := Nat.mod_le c.val (2 ^ (r + 1)); omega
    dsimp only at hv; omega

private lemma blellochUpPairs_disjoint (n r : ℕ) :
    (blellochUpPairs n r).Pairwise PairDisjoint := by
  have hnd : (List.finRange n).Pairwise (· ≠ ·) := List.nodup_finRange n
  rw [blellochUpPairs, List.pairwise_filterMap]
  refine hnd.imp fun {c₁ c₂} hne p hp q hq ↦ ?_
  split_ifs at hp with h₁
  cases hp
  split_ifs at hq with h₂
  cases hq
  have hcval : c₁.val ≠ c₂.val := fun h ↦ hne (Fin.ext h)
  have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hge₁ : 2 ^ r ≤ c₁.val := by have := Nat.mod_le c₁.val (2 ^ (r + 1)); omega
  have hge₂ : 2 ^ r ≤ c₂.val := by have := Nat.mod_le c₂.val (2 ^ (r + 1)); omega
  have hm₁ : (c₁.val - 2 ^ r) % 2 ^ (r + 1) = 0 := by
    have hdiv := Nat.div_add_mod c₁.val (2 ^ (r + 1))
    rw [h₁] at hdiv
    have hsub : c₁.val - 2 ^ r = 2 ^ (r + 1) * (c₁.val / 2 ^ (r + 1)) := by omega
    rw [hsub, Nat.mul_mod_right]
  have hm₂ : (c₂.val - 2 ^ r) % 2 ^ (r + 1) = 0 := by
    have hdiv := Nat.div_add_mod c₂.val (2 ^ (r + 1))
    rw [h₂] at hdiv
    have hsub : c₂.val - 2 ^ r = 2 ^ (r + 1) * (c₂.val / 2 ^ (r + 1)) := by omega
    rw [hsub, Nat.mul_mod_right]
  refine ⟨hne, ?_, ?_, ?_⟩
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; rw [hv] at h₁; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; rw [hv] at hm₁; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega

private lemma blellochDownPairs_ne (n r : ℕ) : ∀ p ∈ blellochDownPairs n r, p.1 ≠ p.2 := by
  intro p hp
  simp only [blellochDownPairs, List.mem_filterMap] at hp
  rcases hp with ⟨c, _, hc⟩
  split_ifs at hc with h
  · injection hc with hp'
    subst hp'
    intro heq
    have hv := congrArg Fin.val heq
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (r + 1) ≤ c.val := Nat.le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)
    dsimp only at hv; omega

private lemma mod_sub_pow_eq (c r : ℕ) (hpos : 0 < c) (hmod : c % 2 ^ (r + 1) = 0) :
    (c - 2 ^ r) % 2 ^ (r + 1) = 2 ^ r := by
  have hpr : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
  have hge : 2 ^ (r + 1) ≤ c := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
  have hdiv := Nat.div_add_mod c (2 ^ (r + 1))
  rw [hmod, Nat.add_zero] at hdiv
  have hq1 : 1 ≤ c / 2 ^ (r + 1) := by
    have : 0 < c / 2 ^ (r + 1) := Nat.div_pos hge (by positivity)
    omega
  have hsub : c - 2 ^ r = 2 ^ (r + 1) * (c / 2 ^ (r + 1) - 1) + 2 ^ r := by
    have hmul : 2 ^ (r + 1) * (c / 2 ^ (r + 1) - 1) + 2 ^ (r + 1) =
        2 ^ (r + 1) * (c / 2 ^ (r + 1)) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
    omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma blellochDownPairs_disjoint (n r : ℕ) :
    (blellochDownPairs n r).Pairwise PairDisjoint := by
  have hnd : (List.finRange n).Pairwise (· ≠ ·) := List.nodup_finRange n
  rw [blellochDownPairs, List.pairwise_filterMap]
  refine hnd.imp fun {c₁ c₂} hne p hp q hq ↦ ?_
  split_ifs at hp with h₁
  cases hp
  split_ifs at hq with h₂
  cases hq
  have hcval : c₁.val ≠ c₂.val := fun h ↦ hne (Fin.ext h)
  have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
  have hge₁ : 2 ^ (r + 1) ≤ c₁.val := Nat.le_of_dvd h₁.1 (Nat.dvd_of_mod_eq_zero h₁.2)
  have hge₂ : 2 ^ (r + 1) ≤ c₂.val := Nat.le_of_dvd h₂.1 (Nat.dvd_of_mod_eq_zero h₂.2)
  have hm₁ := mod_sub_pow_eq c₁.val r h₁.1 h₁.2
  have hm₂ := mod_sub_pow_eq c₂.val r h₂.1 h₂.2
  refine ⟨hne, ?_, ?_, ?_⟩
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := h₁.2; rw [hv] at this; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := h₂.2; rw [← hv] at this; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega

private def blellochUpLayer (n r : ℕ) : Layer n :=
  cnotLayer (blellochUpPairs n r) (blellochUpPairs_ne n r) (blellochUpPairs_disjoint n r)

private def blellochDownLayer (n r : ℕ) : Layer n :=
  cnotLayer (blellochDownPairs n r) (blellochDownPairs_ne n r) (blellochDownPairs_disjoint n r)

private def blellochUpCircuit (n : ℕ) : ℕ → LayeredCircuit n
  | 0 => LayeredCircuit.empty
  | d + 1 => blellochUpCircuit n d ++ ⟨[blellochUpLayer n d]⟩

private def blellochDownCircuit (n : ℕ) : ℕ → LayeredCircuit n
  | 0 => LayeredCircuit.empty
  | d + 1 => ⟨[blellochDownLayer n d]⟩ ++ blellochDownCircuit n d

/-- Logarithmic-depth ancilla-free Blelloch suffix-sum `Ladder` circuit on `n` qubits
(Appendix A.3): up-sweep layers `0 .. d - 1` followed by down-sweep layers `d - 2 .. 0`,
where `d = ⌈log₂ n⌉`. -/
def logDepthLadderCircuit (n : ℕ) : LayeredCircuit n :=
  let d := Nat.clog 2 n
  blellochUpCircuit n d ++ blellochDownCircuit n (d - 1)

private lemma blellochUpCircuit_tCount (n d : ℕ) : (blellochUpCircuit n d).tCount = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blellochUpCircuit, blellochUpLayer, ih]

private lemma blellochDownCircuit_tCount (n d : ℕ) : (blellochDownCircuit n d).tCount = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blellochDownCircuit, blellochDownLayer, ih]

private lemma blellochUpCircuit_tDepth (n d : ℕ) : (blellochUpCircuit n d).tDepth = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blellochUpCircuit, blellochUpLayer, ih]

private lemma blellochDownCircuit_tDepth (n d : ℕ) : (blellochDownCircuit n d).tDepth = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blellochDownCircuit, blellochDownLayer, ih]

private lemma blellochUpCircuit_cliffordDepth (n d : ℕ) :
    (blellochUpCircuit n d).cliffordDepth = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blellochUpCircuit, blellochUpLayer, ih]

private lemma blellochDownCircuit_cliffordDepth (n d : ℕ) :
    (blellochDownCircuit n d).cliffordDepth = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blellochDownCircuit, blellochDownLayer, ih, Nat.add_comm]

/-- `logDepthLadderCircuit n` uses zero `T` gates. -/
@[simp]
theorem logDepthLadderCircuit_tCount (n : ℕ) : (logDepthLadderCircuit n).tCount = 0 := by
  simp [logDepthLadderCircuit, blellochUpCircuit_tCount, blellochDownCircuit_tCount]

/-- `logDepthLadderCircuit n` has `T`-depth `0`. -/
@[simp]
theorem logDepthLadderCircuit_tDepth (n : ℕ) : (logDepthLadderCircuit n).tDepth = 0 := by
  simp [logDepthLadderCircuit, blellochUpCircuit_tDepth, blellochDownCircuit_tDepth]

/-- `logDepthLadderCircuit n` has Clifford-depth at most `2 ⌈log₂ n⌉`. -/
theorem logDepthLadderCircuit_cliffordDepth_le (n : ℕ) :
    (logDepthLadderCircuit n).cliffordDepth ≤ 2 * Nat.clog 2 n := by
  simp only [logDepthLadderCircuit, LayeredCircuit.cliffordDepth_append,
    blellochUpCircuit_cliffordDepth, blellochDownCircuit_cliffordDepth]
  omega

private lemma blellochUpPairs_length (n r : ℕ) :
    (blellochUpPairs n r).length =
      ((Finset.univ : Finset (Fin n)).filter fun c ↦ c.val % 2 ^ (r + 1) = 2 ^ r).card := by
  rw [blellochUpPairs]
  have haux : ∀ (l : List (Fin n)),
      (l.filterMap fun c ↦
        if h : c.val % 2 ^ (r + 1) = 2 ^ r then
          some (c, (⟨c.val - 2 ^ r, by omega⟩ : Fin n))
        else none).length =
      (l.filter fun c ↦ decide (c.val % 2 ^ (r + 1) = 2 ^ r)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      by_cases h : a.val % 2 ^ (r + 1) = 2 ^ r <;> simp [h, ih]
  rw [haux]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext c; simp

private lemma blellochDownPairs_length_le (n r : ℕ) :
    (blellochDownPairs n r).length ≤
      ((Finset.univ : Finset (Fin n)).filter fun t ↦ t.val % 2 ^ (r + 1) = 2 ^ r).card := by
  rw [blellochDownPairs]
  have haux : ∀ (l : List (Fin n)),
      (l.filterMap fun c ↦
        if h : 0 < c.val ∧ c.val % 2 ^ (r + 1) = 0 then
          some (c, (⟨c.val - 2 ^ r, by
            have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (r + 1) ≤ c.val := Nat.le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)
            omega⟩ : Fin n))
        else none).length =
      (l.filter fun c ↦ decide (0 < c.val ∧ c.val % 2 ^ (r + 1) = 0)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      by_cases h : 0 < a.val ∧ a.val % 2 ^ (r + 1) = 0 <;> simp [h, ih]
  rw [haux, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hS : ((List.finRange n).filter fun c ↦ decide (0 < c.val ∧ c.val % 2 ^ (r + 1) = 0)).toFinset
      = (Finset.univ : Finset (Fin n)).filter fun c ↦ 0 < c.val ∧ c.val % 2 ^ (r + 1) = 0 := by
    ext c; simp
  rw [hS]
  refine Finset.card_le_card_of_injOn
    (fun c : Fin n ↦ ⟨c.val - 2 ^ r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩) ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact mod_sub_pow_eq c.val r hc.1 hc.2
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hge₁ : 2 ^ (r + 1) ≤ c₁.val := Nat.le_of_dvd hc₁.1 (Nat.dvd_of_mod_eq_zero hc₁.2)
    have hge₂ : 2 ^ (r + 1) ≤ c₂.val := Nat.le_of_dvd hc₂.1 (Nat.dvd_of_mod_eq_zero hc₂.2)
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)

private lemma sum_mod_pow_card_le (n d : ℕ) :
    (∑ r ∈ Finset.range d,
      ((Finset.univ : Finset (Fin n)).filter fun c ↦ c.val % 2 ^ (r + 1) = 2 ^ r).card) ≤
      n - 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ)
      (fun r ↦ (Finset.univ : Finset (Fin n)).filter fun c ↦ c.val % 2 ^ (r + 1) = 2 ^ r) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro c _ h1 h2
    have hlt_case : ∀ a b, a < b → c.val % 2 ^ (a + 1) = 2 ^ a →
        c.val % 2 ^ (b + 1) = 2 ^ b → False := by
      intro a b hlt ha hb
      have hdvd : 2 ^ (a + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
      have hmod : c.val % 2 ^ (a + 1) = 0 := by
        have hdiv := Nat.div_add_mod c.val (2 ^ (b + 1))
        rw [hb] at hdiv
        have hdvd2 : 2 ^ (a + 1) ∣ 2 ^ (b + 1) := Nat.pow_dvd_pow 2 (by omega)
        have htot : 2 ^ (a + 1) ∣ c.val := by
          rw [← hdiv]
          exact dvd_add (dvd_mul_of_dvd_left hdvd2 _) hdvd
        exact Nat.mod_eq_zero_of_dvd htot
      have hpos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_case r₁ r₂ hlt h1 h2
    · exact hlt_case r₂ r₁ hlt h2 h1
  rw [← Finset.card_biUnion hdisj]
  cases n with
  | zero =>
    have h : (Finset.range d).biUnion
        (fun r ↦ (Finset.univ : Finset (Fin 0)).filter
          fun c ↦ c.val % 2 ^ (r + 1) = 2 ^ r) = ∅ := by
      ext c; exact c.elim0
    rw [h]; simp
  | succ k =>
    have hsub : (Finset.range d).biUnion
        (fun r ↦ (Finset.univ : Finset (Fin (k + 1))).filter
          fun c ↦ c.val % 2 ^ (r + 1) = 2 ^ r) ⊆
        (Finset.univ : Finset (Fin (k + 1))).erase 0 := by
      intro c hc
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and] at hc
      rcases hc with ⟨r, _, hr⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h0; rw [h0] at hr
      have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      simp at hr; omega
    calc
      _ ≤ ((Finset.univ : Finset (Fin (k + 1))).erase 0).card := Finset.card_le_card hsub
      _ = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp

private lemma blellochUpCircuit_cliffordCount_le (n d : ℕ) :
    (blellochUpCircuit n d).cliffordCount ≤ n - 1 := by
  have heq : (blellochUpCircuit n d).cliffordCount =
      ∑ r ∈ Finset.range d,
        ((Finset.univ : Finset (Fin n)).filter fun c ↦ c.val % 2 ^ (r + 1) = 2 ^ r).card := by
    induction d with
    | zero => simp [blellochUpCircuit]
    | succ d ih =>
      rw [blellochUpCircuit, LayeredCircuit.cliffordCount_append, ih, blellochUpLayer,
        cliffordCount_cnotLayer_circuit, blellochUpPairs_length, Finset.sum_range_succ]
  rw [heq]
  exact sum_mod_pow_card_le n d

private lemma blellochDownCircuit_cliffordCount_le (n d : ℕ) :
    (blellochDownCircuit n d).cliffordCount ≤ n - 1 := by
  have hle : (blellochDownCircuit n d).cliffordCount ≤
      ∑ r ∈ Finset.range d,
        ((Finset.univ : Finset (Fin n)).filter fun t ↦ t.val % 2 ^ (r + 1) = 2 ^ r).card := by
    induction d with
    | zero => simp [blellochDownCircuit]
    | succ d ih =>
      rw [blellochDownCircuit, LayeredCircuit.cliffordCount_append, blellochDownLayer,
        cliffordCount_cnotLayer_circuit, Finset.sum_range_succ]
      have h1 := blellochDownPairs_length_le n d
      omega
  exact le_trans hle (sum_mod_pow_card_le n d)

/-- `logDepthLadderCircuit n` uses at most `2(n - 1)` CNOT gates. -/
theorem logDepthLadderCircuit_cliffordCount_le (n : ℕ) :
    (logDepthLadderCircuit n).cliffordCount ≤ 2 * (n - 1) := by
  simp only [logDepthLadderCircuit, LayeredCircuit.cliffordCount_append]
  have h1 := blellochUpCircuit_cliffordCount_le n (Nat.clog 2 n)
  have h2 := blellochDownCircuit_cliffordCount_le n (Nat.clog 2 n - 1)
  omega

private def blellochUpState {N : ℕ} (z : Fin N → Bool) (r : ℕ) (j : Fin N) : Bool :=
  rangeXor z j.val (j.val + Nat.gcd j.val (2 ^ r))

private lemma gcd_pow_two_succ (a r : ℕ) :
    Nat.gcd a (2 ^ (r + 1)) =
      if a % 2 ^ (r + 1) = 0 then 2 ^ (r + 1) else Nat.gcd a (2 ^ r) := by
  split_ifs with h0
  · exact Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h0)
  · apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left a _) ?_
      obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (Nat.gcd_dvd_right a (2 ^ (r + 1)))
      rw [hk]
      have hne : k ≠ r + 1 := by
        intro hkr; subst hkr
        have hdvd : 2 ^ (r + 1) ∣ a := hk ▸ Nat.gcd_dvd_left a (2 ^ (r + 1))
        exact h0 (Nat.mod_eq_zero_of_dvd hdvd)
      exact Nat.pow_dvd_pow 2 (by omega)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left a _)
        (dvd_trans (Nat.gcd_dvd_right a _) (Nat.pow_dvd_pow 2 (Nat.le_succ r)))

private lemma gcd_odd_multiple_pow_two (c r : ℕ) (h : c % 2 ^ (r + 1) = 2 ^ r) :
    Nat.gcd c (2 ^ r) = 2 ^ r := by
  refine Nat.gcd_eq_right ?_
  have hdiv := Nat.div_add_mod c (2 ^ (r + 1))
  rw [h] at hdiv
  rw [← hdiv]
  exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_succ r)) _) (dvd_refl _)

private lemma blellochUpCircuit_eval_pow2 (d r : ℕ) (hr : r ≤ d) (z : Fin (2 ^ d) → Bool) :
    (blellochUpCircuit (2 ^ d) r).eval (ket z) = ket (blellochUpState z r) := by
  induction r with
  | zero =>
    simp only [blellochUpCircuit, LayeredCircuit.eval_empty]
    congr 1; funext j
    simp [blellochUpState, rangeXor_succ, j.isLt]
  | succ r ih =>
    rw [blellochUpCircuit, LayeredCircuit.eval_append, ih (by omega), blellochUpLayer,
      eval_cnotLayer_ket]
    congr 1; funext j
    by_cases hdiv : j.val % 2 ^ (r + 1) = 0
    · have hlt_c : j.val + 2 ^ r < 2 ^ d := by
        have hstep : 2 ^ (r + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 hr
        have hdj : 2 ^ (r + 1) ∣ j.val := Nat.dvd_of_mod_eq_zero hdiv
        obtain ⟨q, hq⟩ := hdj
        obtain ⟨Q, hQ⟩ := hstep
        have hltQ : q < Q := by
          have : 2 ^ (r + 1) * q < 2 ^ (r + 1) * Q := by rw [← hq, ← hQ]; exact j.isLt
          exact Nat.lt_of_mul_lt_mul_left this
        have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
        have hleQ : q + 1 ≤ Q := hltQ
        have hmul : 2 ^ (r + 1) * (q + 1) ≤ 2 ^ (r + 1) * Q := Nat.mul_le_mul_left _ hleQ
        rw [Nat.mul_add, Nat.mul_one, ← hq, ← hQ] at hmul
        omega
      let c : Fin (2 ^ d) := ⟨j.val + 2 ^ r, hlt_c⟩
      have hcmod : c.val % 2 ^ (r + 1) = 2 ^ r := by
        have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
        have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
        have hq := Nat.div_add_mod j.val (2 ^ (r + 1))
        rw [hdiv, Nat.add_zero] at hq
        change (j.val + 2 ^ r) % 2 ^ (r + 1) = 2 ^ r
        rw [← hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmem : (c, j) ∈ blellochUpPairs (2 ^ d) r := by
        simp only [blellochUpPairs, List.mem_filterMap]
        refine ⟨c, List.mem_finRange c, ?_⟩
        simp only [hcmod, ↓reduceDIte]
        congr 2; exact Fin.ext (by change j.val + 2 ^ r - 2 ^ r = j.val; omega)
      rw [applyCnotPairs_of_mem_disjoint _ (blellochUpPairs_disjoint (2 ^ d) r) _ hmem]
      simp only [blellochUpState]
      have hgj : Nat.gcd j.val (2 ^ r) = 2 ^ r :=
        Nat.gcd_eq_right (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r))
          (Nat.dvd_of_mod_eq_zero hdiv))
      have hgc : Nat.gcd c.val (2 ^ r) = 2 ^ r := gcd_odd_multiple_pow_two c.val r hcmod
      have hgj1 : Nat.gcd j.val (2 ^ (r + 1)) = 2 ^ (r + 1) := by
        rw [gcd_pow_two_succ, ite_eq_left hdiv]
      rw [hgj, hgc, hgj1]
      have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
      change (rangeXor z j.val (j.val + 2 ^ r) ^^
          rangeXor z (j.val + 2 ^ r) (j.val + 2 ^ r + 2 ^ r)) =
        rangeXor z j.val (j.val + 2 ^ (r + 1))
      rw [← rangeXor_split z (by omega) (by omega), hp2, Nat.add_assoc]
    · rw [applyCnotPairs_of_not_target]
      · simp only [blellochUpState, gcd_pow_two_succ, ite_eq_right hdiv]
      · intro p hp
        simp only [blellochUpPairs, List.mem_filterMap] at hp
        rcases hp with ⟨c, _, hc⟩
        split_ifs at hc with hcmod
        · injection hc with hp'; subst hp'
          intro heq; subst heq
          have hdiv' := Nat.div_add_mod c.val (2 ^ (r + 1))
          rw [hcmod] at hdiv'
          have hsub : c.val - 2 ^ r = 2 ^ (r + 1) * (c.val / 2 ^ (r + 1)) := by omega
          apply hdiv
          change (c.val - 2 ^ r) % 2 ^ (r + 1) = 0
          rw [hsub, Nat.mul_mod_right]

private def blellochDownState {d : ℕ} (z : Fin (2 ^ d) → Bool) (L : ℕ) (j : Fin (2 ^ d)) : Bool :=
  if j.val % 2 ^ L = 0 then rangeXor z j.val (2 ^ d)
  else rangeXor z j.val (j.val + Nat.gcd j.val (2 ^ d))

private lemma blellochDownCircuit_eval_pow2 (d L : ℕ) (hL : L ≤ d) (z : Fin (2 ^ d) → Bool) :
    (blellochDownCircuit (2 ^ d) L).eval (ket (blellochDownState z L)) =
      ket (blellochDownState z 0) := by
  induction L with
  | zero => simp [blellochDownCircuit]
  | succ r ih =>
    rw [blellochDownCircuit, LayeredCircuit.eval_append, blellochDownLayer, eval_cnotLayer_ket]
    have hstep : applyCnotPairs (blellochDownPairs (2 ^ d) r) (blellochDownState z (r + 1)) =
        blellochDownState z r := by
      funext j
      by_cases hmod : j.val % 2 ^ (r + 1) = 2 ^ r
      · by_cases htop : j.val + 2 ^ r < 2 ^ d
        · let c : Fin (2 ^ d) := ⟨j.val + 2 ^ r, htop⟩
          have hc0 : 0 < c.val := by
            have : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
            change 0 < j.val + 2 ^ r; omega
          have hcmod : c.val % 2 ^ (r + 1) = 0 := by
            have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
            have hq := Nat.div_add_mod j.val (2 ^ (r + 1))
            rw [hmod] at hq
            have hsum : j.val + 2 ^ r = 2 ^ (r + 1) * (j.val / 2 ^ (r + 1) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            change (j.val + 2 ^ r) % 2 ^ (r + 1) = 0
            rw [hsum, Nat.mul_mod_right]
          have hmem : (c, j) ∈ blellochDownPairs (2 ^ d) r := by
            simp only [blellochDownPairs, List.mem_filterMap]
            refine ⟨c, List.mem_finRange c, ?_⟩
            have hcond : 0 < c.val ∧ c.val % 2 ^ (r + 1) = 0 := ⟨hc0, hcmod⟩
            simp only [hcond, and_self, ↓reduceDIte]
            congr 2; exact Fin.ext (by change j.val + 2 ^ r - 2 ^ r = j.val; omega)
          rw [applyCnotPairs_of_mem_disjoint _ (blellochDownPairs_disjoint (2 ^ d) r) _ hmem]
          have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
          have hj_not : j.val % 2 ^ (r + 1) ≠ 0 := by omega
          have hj_div : j.val % 2 ^ r = 0 := by
            have hq := Nat.div_add_mod j.val (2 ^ (r + 1))
            rw [hmod] at hq
            have hdvd : 2 ^ r ∣ j.val := by
              rw [← hq]
              exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_succ r)) _) (dvd_refl _)
            exact Nat.mod_eq_zero_of_dvd hdvd
          have hgcd_j : Nat.gcd j.val (2 ^ d) = 2 ^ r := by
            apply Nat.dvd_antisymm
            · obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
                (Nat.gcd_dvd_right j.val (2 ^ d))
              rw [hk]
              have hk_le : k ≤ r := by
                by_contra hgt
                have hdvd : 2 ^ (r + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
                have hdvdj : 2 ^ (r + 1) ∣ j.val :=
                  dvd_trans hdvd (hk ▸ Nat.gcd_dvd_left j.val (2 ^ d))
                exact hj_not (Nat.mod_eq_zero_of_dvd hdvdj)
              exact Nat.pow_dvd_pow 2 hk_le
            · exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hj_div) (Nat.pow_dvd_pow 2 (by omega))
          simp only [blellochDownState, ite_eq_right hj_not, ite_eq_left hcmod, ite_eq_left hj_div,
            hgcd_j]
          change (rangeXor z j.val (j.val + 2 ^ r) ^^ rangeXor z (j.val + 2 ^ r) (2 ^ d)) =
            rangeXor z j.val (2 ^ d)
          exact (rangeXor_split z (by omega) (le_of_lt htop)).symm
        · rw [applyCnotPairs_of_not_target]
          · have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
            have hj_not : j.val % 2 ^ (r + 1) ≠ 0 := by omega
            have hj_div : j.val % 2 ^ r = 0 := by
              have hq := Nat.div_add_mod j.val (2 ^ (r + 1))
              rw [hmod] at hq
              have hdvd : 2 ^ r ∣ j.val := by
                rw [← hq]
                exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_succ r)) _)
                  (dvd_refl _)
              exact Nat.mod_eq_zero_of_dvd hdvd
            have hgcd_j : Nat.gcd j.val (2 ^ d) = 2 ^ r := by
              apply Nat.dvd_antisymm
              · obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
                  (Nat.gcd_dvd_right j.val (2 ^ d))
                rw [hk]
                have hk_le : k ≤ r := by
                  by_contra hgt
                  have hdvd : 2 ^ (r + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
                  have hdvdj : 2 ^ (r + 1) ∣ j.val :=
                    dvd_trans hdvd (hk ▸ Nat.gcd_dvd_left j.val (2 ^ d))
                  exact hj_not (Nat.mod_eq_zero_of_dvd hdvdj)
                exact Nat.pow_dvd_pow 2 hk_le
              · exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hj_div) (Nat.pow_dvd_pow 2 (by omega))
            simp only [blellochDownState, ite_eq_right hj_not, ite_eq_left hj_div, hgcd_j]
            exact rangeXor_eq_of_ge z j.val (j.val + 2 ^ r) (by omega)
          · intro p hp
            simp only [blellochDownPairs, List.mem_filterMap] at hp
            rcases hp with ⟨c, _, hc⟩
            split_ifs at hc with h
            · injection hc with hp'; subst hp'
              intro heq
              have hv := congrArg Fin.val heq; dsimp only at hv
              have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ (r + 1) ≤ c.val := Nat.le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)
              have hc_lt := c.isLt
              omega
      · rw [applyCnotPairs_of_not_target]
        · have hiff : j.val % 2 ^ (r + 1) = 0 ↔ j.val % 2 ^ r = 0 := by
            have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
            constructor
            · intro h0
              exact Nat.mod_eq_zero_of_dvd
                (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) (Nat.dvd_of_mod_eq_zero h0))
            · intro h0
              have hq := Nat.div_add_mod j.val (2 ^ r)
              rw [h0, Nat.add_zero] at hq
              have hpar := Nat.mod_two_eq_zero_or_one (j.val / 2 ^ r)
              rcases hpar with hpe | hpo
              · have hdvd : 2 ^ (r + 1) ∣ j.val := by
                  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hpe
                  refine ⟨m, ?_⟩
                  rw [← hq, hm, pow_succ]; ring
                exact Nat.mod_eq_zero_of_dvd hdvd
              · exfalso; apply hmod
                have hq2 := Nat.div_add_mod (j.val / 2 ^ r) 2
                rw [hpo] at hq2
                have hj' : j.val = 2 ^ (r + 1) * ((j.val / 2 ^ r) / 2) + 2 ^ r := by
                  calc
                    j.val = 2 ^ r * (j.val / 2 ^ r) := hq.symm
                    _ = 2 ^ r * (2 * ((j.val / 2 ^ r) / 2) + 1) := by rw [hq2]
                    _ = 2 ^ (r + 1) * ((j.val / 2 ^ r) / 2) + 2 ^ r := by rw [pow_succ]; ring
                rw [hj', Nat.mul_add_mod, Nat.mod_eq_of_lt (by
                  have : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity); omega)]
          simp only [blellochDownState, if_congr hiff rfl rfl]
        · intro p hp
          simp only [blellochDownPairs, List.mem_filterMap] at hp
          rcases hp with ⟨c, _, hc⟩
          split_ifs at hc with h
          · injection hc with hp'; subst hp'
            intro heq; subst heq
            exact hmod (mod_sub_pow_eq c.val r h.1 h.2)
    rw [hstep]
    exact ih (by omega)

private lemma blelloch_pow2_eval (d : ℕ) (z : Fin (2 ^ d) → Bool) :
    (blellochUpCircuit (2 ^ d) d ++ blellochDownCircuit (2 ^ d) (d - 1)).eval (ket z) =
      ket (suffixXor z) := by
  rw [LayeredCircuit.eval_append, blellochUpCircuit_eval_pow2 d d le_rfl]
  have hmatch : blellochUpState z d = blellochDownState z (d - 1) := by
    funext j
    simp only [blellochUpState, blellochDownState]
    by_cases hdiv : j.val % 2 ^ (d - 1) = 0
    · rw [ite_eq_left hdiv]
      cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.add_sub_cancel] at hdiv ⊢
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · have hge : 2 ^ d' ≤ j.val := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
          have hlt : j.val < 2 ^ (d' + 1) := j.isLt
          have hp2 : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [pow_succ, Nat.mul_two]
          have hq := Nat.div_add_mod j.val (2 ^ d')
          rw [hdiv, Nat.add_zero] at hq
          have hj_eq : j.val = 2 ^ d' := by
            have hq1 : j.val / 2 ^ d' = 1 := by
              have h1 : 1 ≤ j.val / 2 ^ d' := by
                have : 0 < j.val / 2 ^ d' := Nat.div_pos hge (by positivity)
                omega
              have h2 : j.val / 2 ^ d' < 2 := by
                by_contra hge2
                have : 2 ^ d' * 2 ≤ 2 ^ d' * (j.val / 2 ^ d') := Nat.mul_le_mul_left _ (by omega)
                omega
              omega
            rw [hq1, Nat.mul_one] at hq; exact hq.symm
          have hgcd : Nat.gcd j.val (2 ^ (d' + 1)) = 2 ^ d' := by
            rw [hj_eq]
            exact Nat.gcd_eq_left (Nat.pow_dvd_pow 2 (Nat.le_succ d'))
          rw [hgcd, hj_eq, ← hp2]
    · rw [ite_eq_right hdiv]
  rw [hmatch, blellochDownCircuit_eval_pow2 d (d - 1) (Nat.sub_le d 1)]
  congr 1; funext j
  simp [blellochDownState, suffixXor, Nat.mod_one]

private def zeroPad {n N : ℕ} (x : Fin n → Bool) : Fin N → Bool :=
  fun j ↦ if h : j.val < n then x ⟨j.val, h⟩ else false

private lemma rangeXor_zeroPad {n N : ℕ} (h : n ≤ N) (x : Fin n → Bool) (i : Fin n) :
    rangeXor (zeroPad (N := N) x) i.val N = suffixXor x i := by
  have hcard :
      ((Finset.univ : Finset (Fin N)).filter fun j ↦
          i.val ≤ j.val ∧ j.val < N ∧ zeroPad (N := N) x j).card =
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ i.val ≤ j.val ∧ j.val < n ∧ x j).card := by
    refine Finset.card_bij (fun j hj ↦ (⟨j.val, by
        by_contra hge
        simp [zeroPad, hge] at hj⟩ : Fin n)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hjn : j.val < n
      · rw [zeroPad, dite_eq_left hjn] at hj
        exact ⟨hj.1, hjn, hj.2.2⟩
      · rw [zeroPad, dite_eq_right hjn] at hj; simp at hj
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (congrArg (Fin.val (n := n)) heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [zeroPad, dite_eq_left j.isLt]
      exact ⟨hj.1, lt_of_lt_of_le j.isLt h, hj.2.2⟩
  simp only [rangeXor, suffixXor, hcard]

private lemma pairwise_mem_or {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction hl with
  | nil => cases ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hx b hb')
    · exact Or.inr (hx a ha')
    · exact ih ha' hb'

private lemma applyCnotPairs_zeroPad_prune {n N : ℕ} (hle : n ≤ N)
    (pairsN : List (Fin N × Fin N)) (pairsn : List (Fin n × Fin n))
    (hupper : ∀ p ∈ pairsN, p.2.val < p.1.val)
    (hdisjN : pairsN.Pairwise PairDisjoint)
    (hdisjn : pairsn.Pairwise PairDisjoint)
    (hmatch : ∀ (c t : Fin n),
      (c, t) ∈ pairsn ↔ (⟨c.val, lt_of_lt_of_le c.isLt hle⟩,
        ⟨t.val, lt_of_lt_of_le t.isLt hle⟩) ∈ pairsN)
    (x : Fin n → Bool) :
    applyCnotPairs pairsN (zeroPad x) = zeroPad (applyCnotPairs pairsn x) := by
  funext j
  by_cases hjn : j.val < n
  · let j' : Fin n := ⟨j.val, hjn⟩
    rw [zeroPad, dite_eq_left hjn]
    by_cases hex : ∃ p ∈ pairsN, p.2 = j
    · rcases hex with ⟨p, hp, rfl⟩
      rw [applyCnotPairs_of_mem_disjoint pairsN hdisjN _ hp]
      by_cases hcn : p.1.val < n
      · let c' : Fin n := ⟨p.1.val, hcn⟩
        have hp' : (c', j') ∈ pairsn := (hmatch c' j').mpr (by convert hp using 1)
        rw [applyCnotPairs_of_mem_disjoint pairsn hdisjn _ hp']
        simp [zeroPad, hjn, hcn, j', c']
      · have hnot : ∀ q ∈ pairsn, q.2 ≠ j' := by
          intro q hq heq
          have hqN : (⟨q.1.val, lt_of_lt_of_le q.1.isLt hle⟩,
              ⟨q.2.val, lt_of_lt_of_le q.2.isLt hle⟩) ∈ pairsN := (hmatch q.1 q.2).mp hq
          have hsame : (⟨q.1.val, lt_of_lt_of_le q.1.isLt hle⟩,
              ⟨q.2.val, lt_of_lt_of_le q.2.isLt hle⟩) = p := by
            by_contra hneq
            have hpq := pairwise_mem_or hdisjN hqN hp hneq
            have ht2 : (⟨q.2.val, lt_of_lt_of_le q.2.isLt hle⟩ : Fin N) = p.2 :=
              Fin.ext (congrArg (Fin.val (n := n)) heq)
            rcases hpq with h1 | h2
            · exact h1.2.2.2 ht2
            · exact h2.2.2.2 ht2.symm
          have hv := congrArg (fun r : Fin N × Fin N ↦ r.1.val) hsame
          dsimp only at hv
          exact hcn (hv ▸ q.1.isLt)
        rw [applyCnotPairs_of_not_target pairsn x j' hnot]
        simp [zeroPad, hjn, hcn, j']
    · push Not at hex
      rw [applyCnotPairs_of_not_target pairsN _ j hex]
      have hnot : ∀ q ∈ pairsn, q.2 ≠ j' := by
        intro q hq heq
        have hqN := (hmatch q.1 q.2).mp hq
        exact hex _ hqN (Fin.ext (congrArg (Fin.val (n := n)) heq))
      rw [applyCnotPairs_of_not_target pairsn x j' hnot]
      simp [zeroPad, hjn, j']
  · rw [zeroPad, dite_eq_right hjn]
    by_cases hex : ∃ p ∈ pairsN, p.2 = j
    · rcases hex with ⟨p, hp, rfl⟩
      rw [applyCnotPairs_of_mem_disjoint pairsN hdisjN _ hp]
      have hc : ¬p.1.val < n := by have := hupper p hp; omega
      simp [zeroPad, hjn, hc]
    · push Not at hex
      rw [applyCnotPairs_of_not_target pairsN _ j hex]
      simp [zeroPad, hjn]

private lemma blellochUpPairs_zeroPad {n N : ℕ} (hle : n ≤ N) (r : ℕ) (x : Fin n → Bool) :
    applyCnotPairs (blellochUpPairs N r) (zeroPad x) =
      zeroPad (applyCnotPairs (blellochUpPairs n r) x) := by
  refine applyCnotPairs_zeroPad_prune hle (blellochUpPairs N r) (blellochUpPairs n r)
    ?_ (blellochUpPairs_disjoint N r) (blellochUpPairs_disjoint n r) ?_ x
  · intro p hp
    simp only [blellochUpPairs, List.mem_filterMap] at hp
    rcases hp with ⟨c, _, hc⟩
    split_ifs at hc with h
    · injection hc with hp'; subst hp'
      have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      have hge : 2 ^ r ≤ c.val := by have := Nat.mod_le c.val (2 ^ (r + 1)); omega
      dsimp only; omega
  · intro c t
    simp only [blellochUpPairs, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c₀, hc₀⟩
      split_ifs at hc₀ with h
      · injection hc₀ with hpair
        have hc_eq : c₀ = c := congrArg Prod.fst hpair
        have ht_eq : (⟨c₀.val - 2 ^ r, by omega⟩ : Fin n) = t := congrArg Prod.snd hpair
        subst c₀
        refine ⟨⟨c.val, lt_of_lt_of_le c.isLt hle⟩, ?_⟩
        rw [dite_eq_left h]
        congr 2; exact Fin.ext (congrArg (Fin.val (n := n)) ht_eq)
    · rintro ⟨c₀, hc₀⟩
      split_ifs at hc₀ with h
      · injection hc₀ with hpair
        have hc_eq : c₀.val = c.val := congrArg (fun p : Fin N × Fin N ↦ p.1.val) hpair
        have ht_eq : c₀.val - 2 ^ r = t.val := congrArg (fun p : Fin N × Fin N ↦ p.2.val) hpair
        refine ⟨c, ?_⟩
        have h' : c.val % 2 ^ (r + 1) = 2 ^ r := hc_eq ▸ h
        rw [dite_eq_left h']
        congr 2; exact Fin.ext (show c.val - 2 ^ r = t.val by omega)

private lemma blellochDownPairs_zeroPad {n N : ℕ} (hle : n ≤ N) (r : ℕ) (x : Fin n → Bool) :
    applyCnotPairs (blellochDownPairs N r) (zeroPad x) =
      zeroPad (applyCnotPairs (blellochDownPairs n r) x) := by
  refine applyCnotPairs_zeroPad_prune hle (blellochDownPairs N r) (blellochDownPairs n r)
    ?_ (blellochDownPairs_disjoint N r) (blellochDownPairs_disjoint n r) ?_ x
  · intro p hp
    simp only [blellochDownPairs, List.mem_filterMap] at hp
    rcases hp with ⟨c, _, hc⟩
    split_ifs at hc with h
    · injection hc with hp'; subst hp'
      have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (r + 1) ≤ c.val := Nat.le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)
      dsimp only; omega
  · intro c t
    simp only [blellochDownPairs, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c₀, hc₀⟩
      split_ifs at hc₀ with h
      · injection hc₀ with hpair
        have hc_eq : c₀ = c := congrArg Prod.fst hpair
        have ht_eq : (⟨c₀.val - 2 ^ r, by
            have h1 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (r + 1) ≤ c₀.val := Nat.le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero h.2)
            omega⟩ : Fin n) = t := congrArg Prod.snd hpair
        subst c₀
        refine ⟨⟨c.val, lt_of_lt_of_le c.isLt hle⟩, ?_⟩
        rw [dite_eq_left h]
        congr 2; exact Fin.ext (congrArg (Fin.val (n := n)) ht_eq)
    · rintro ⟨c₀, hc₀⟩
      split_ifs at hc₀ with h
      · injection hc₀ with hpair
        have hc_eq : c₀.val = c.val := congrArg (fun p : Fin N × Fin N ↦ p.1.val) hpair
        have ht_eq : c₀.val - 2 ^ r = t.val := congrArg (fun p : Fin N × Fin N ↦ p.2.val) hpair
        refine ⟨c, ?_⟩
        have h' : 0 < c.val ∧ c.val % 2 ^ (r + 1) = 0 := hc_eq ▸ h
        rw [dite_eq_left h']
        congr 2; exact Fin.ext (show c.val - 2 ^ r = t.val by omega)

private def blellochUpMap (n : ℕ) : ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, x => x
  | d + 1, x => applyCnotPairs (blellochUpPairs n d) (blellochUpMap n d x)

private def blellochDownMap (n : ℕ) : ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, x => x
  | d + 1, x => blellochDownMap n d (applyCnotPairs (blellochDownPairs n d) x)

private lemma blellochUpCircuit_eval_map (n d : ℕ) (x : Fin n → Bool) :
    (blellochUpCircuit n d).eval (ket x) = ket (blellochUpMap n d x) := by
  induction d with
  | zero => simp [blellochUpCircuit, blellochUpMap]
  | succ d ih =>
    rw [blellochUpCircuit, LayeredCircuit.eval_append, ih, blellochUpLayer, eval_cnotLayer_ket]
    rfl

private lemma blellochDownCircuit_eval_map (n d : ℕ) (x : Fin n → Bool) :
    (blellochDownCircuit n d).eval (ket x) = ket (blellochDownMap n d x) := by
  induction d generalizing x with
  | zero => simp [blellochDownCircuit, blellochDownMap]
  | succ d ih =>
    rw [blellochDownCircuit, LayeredCircuit.eval_append, blellochDownLayer, eval_cnotLayer_ket, ih]
    rfl

private lemma blellochUpMap_zeroPad {n N : ℕ} (hle : n ≤ N) (d : ℕ) (x : Fin n → Bool) :
    blellochUpMap N d (zeroPad x) = zeroPad (blellochUpMap n d x) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [blellochUpMap, ih, blellochUpPairs_zeroPad hle]

private lemma blellochDownMap_zeroPad {n N : ℕ} (hle : n ≤ N) (d : ℕ) (x : Fin n → Bool) :
    blellochDownMap N d (zeroPad x) = zeroPad (blellochDownMap n d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [blellochDownMap, blellochDownPairs_zeroPad hle, ih]

/-- Exact computational-basis evaluation of `logDepthLadderCircuit n` for all `n` (Appendix A.3). -/
theorem logDepthLadderCircuit_eval_ket (n : ℕ) (x : Fin n → Bool) :
    (logDepthLadderCircuit n).eval (ket x) = ket (suffixXor x) := by
  let d := Nat.clog 2 n
  have hle : n ≤ 2 ^ d := Nat.le_pow_clog (by omega) n
  have hpow := blelloch_pow2_eval d (zeroPad (N := 2 ^ d) x)
  rw [LayeredCircuit.eval_append, blellochUpCircuit_eval_map, blellochDownCircuit_eval_map] at hpow
  have hpad : blellochDownMap (2 ^ d) (d - 1) (blellochUpMap (2 ^ d) d (zeroPad x)) =
      zeroPad (blellochDownMap n (d - 1) (blellochUpMap n d x)) := by
    rw [blellochUpMap_zeroPad hle, blellochDownMap_zeroPad hle]
  rw [hpad] at hpow
  have hfun : zeroPad (N := 2 ^ d) (blellochDownMap n (d - 1) (blellochUpMap n d x)) =
      suffixXor (zeroPad (N := 2 ^ d) x) := by
    have h1 := congrArg (fun ψ : Qubits (2 ^ d) ↦
      ψ.ofLp (zeroPad (N := 2 ^ d) (blellochDownMap n (d - 1) (blellochUpMap n d x)))) hpow
    simp only [ket_apply, ↓reduceIte] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact one_ne_zero h1
  rw [logDepthLadderCircuit, LayeredCircuit.eval_append, blellochUpCircuit_eval_map,
    blellochDownCircuit_eval_map]
  congr 1; funext i
  have hi := congrFun hfun ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  simp only [zeroPad, dite_eq_left i.isLt, suffixXor] at hi
  rw [hi]
  exact rangeXor_zeroPad hle x i

/-- Appendix A.3 theorem: `logDepthLadderCircuit n` implements the exact same unitary operator as
the sequential `ladderCircuit n` for every `n : ℕ`. -/
theorem logDepthLadderCircuit_matrix_eq_ladderCircuit (n : ℕ) :
    (logDepthLadderCircuit n).matrix = (ladderCircuit n).matrix := by
  apply LayeredCircuit.matrix_eq_of_eval_ket
  intro x
  rw [logDepthLadderCircuit_eval_ket, ← LayeredCircuit.eval_eq_unitaryEquiv, ladderCircuit_eval_ket]

/-! ### `Ladder` conjugation identities (Eqs. (5) and (13)) -/

/-- Single-pair `Ladder` conjugation identity (Eq. (5)):
`Ladder† · Z_q · Z_p · Ladder = Z_p · Z_{p+1} ⋯ Z_{q-1}` for `p < q`. -/
theorem ladder_conj_z_pair {n : ℕ} (p q : Fin n) (hpq : p < q) (x : Fin n → Bool) :
    (logDepthLadderCircuit n ++
      LayeredCircuit.single1 .gZ rfl p ++
      LayeredCircuit.single1 .gZ rfl q ++
      (logDepthLadderCircuit n).dagger).eval (ket x) =
      (if rangeXor x p.val q.val then (-1 : ℂ) else 1) • ket x := by
  simp only [LayeredCircuit.eval_append]
  rw [logDepthLadderCircuit_eval_ket, eval_single1_pauliZ, map_smul, eval_single1_pauliZ,
    smul_smul, map_smul,
    eval_dagger_ket_of_eval_ket (logDepthLadderCircuit n) (suffixXor (n := n))
      (logDepthLadderCircuit_eval_ket n) x]
  congr 1
  rw [← suffixXor_xor_suffixXor x (le_of_lt hpq)]
  cases suffixXor x p <;> cases suffixXor x q <;> norm_num

/-- Multi-pair `Ladder` conjugation identity (Eq. (13)): conjugating any list of pairs `(p, q)`
of `Z` gates (`p < q`) by `Ladder` applies the product of `Z_p ⋯ Z_{q-1}` strings. -/
theorem ladder_conj_z_pairs {n : ℕ} (pairs : List (Fin n × Fin n))
    (hord : ∀ pq ∈ pairs, pq.1 < pq.2) (x : Fin n → Bool) :
    (logDepthLadderCircuit n ++
      LayeredCircuit.concat
        (pairs.map fun pq ↦
          LayeredCircuit.single1 .gZ rfl pq.1 ++ LayeredCircuit.single1 .gZ rfl pq.2) ++
      (logDepthLadderCircuit n).dagger).eval (ket x) =
      (pairs.map fun pq ↦ if rangeXor x pq.1.val pq.2.val then (-1 : ℂ) else 1).prod •
        ket x := by
  have hmid : ∀ (ps : List (Fin n × Fin n)) (z : Fin n → Bool),
      (LayeredCircuit.concat
        (ps.map fun pq ↦
          LayeredCircuit.single1 .gZ rfl pq.1 ++ LayeredCircuit.single1 .gZ rfl pq.2)).eval
        (ket z) =
        (ps.map fun pq ↦ if z pq.1 ^^ z pq.2 then (-1 : ℂ) else 1).prod • ket z := by
    intro ps z
    induction ps with
    | nil => simp
    | cons pq ps ih =>
      simp only [List.map_cons, LayeredCircuit.eval_concat_cons, LayeredCircuit.eval_append,
        eval_single1_pauliZ, map_smul, smul_smul, ih, List.prod_cons]
      congr 1
      cases z pq.1 <;> cases z pq.2 <;> simp
  simp only [LayeredCircuit.eval_append]
  rw [logDepthLadderCircuit_eval_ket, hmid, map_smul,
    eval_dagger_ket_of_eval_ket (logDepthLadderCircuit n) (suffixXor (n := n))
      (logDepthLadderCircuit_eval_ket n) x]
  congr 1
  congr 1
  refine List.map_congr_left fun pq hpq ↦ ?_
  rw [suffixXor_xor_suffixXor x (le_of_lt (hord pq hpq))]

end Papers.arxiv_2004_04170
