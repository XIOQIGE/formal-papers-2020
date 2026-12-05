module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh V. Pham, Thang V. Nguyen, Anh T.
   Pham, "A General Conditional BER Expression of Rectangular QAM in the Presence of Phase
   Noise", arXiv:2012.03422 (v1), https://arxiv.org/abs/2012.03422v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Reflected Gray Code Sequences and Bit-Position Projections

This module formalizes the standard binary reflected Gray code (BRGC) sequence $\mathcal{G}_n$
constructed recursively by reflection and prefixing (`\mathcal{G}_1 = (1, 0)`, prefixing `'1'` to
`\mathcal{G}_{n-1}` and `'0'` to `\overline{\mathcal{G}}_{n-1}`) together with the bit-position
projection `\mathcal{B}_{K, k}` (Definition 1) and its block-alternating characterization
(Proposition 1).

## Main declarations

- `brgcCodeword`, `brgcSequence`: the $n$-bit standard BRGC sequence $\mathcal{G}_n$ of length
  $2^n$, where `true` represents bit `'1'` and `false` represents bit `'0'`.
- `brgcCodeword_zero`, `brgcCodeword_succ_left`, `brgcCodeword_succ_right`: recursive prefix
  and reflection equations for `brgcCodeword`.
- `bitSequence`, `bitSequenceList`: the binary $2^K$-tuple $\mathcal{B}_{K, k}$ of $k$-th bits
  ($1 \le k \le K$) across all $2^K$ codewords of $\mathcal{G}_K$ (Definition 1).
- `bitSequence_one`, `bitSequence_succ_left`, `bitSequence_succ_right`,
  `bitSequence_apply_of_two_le`, `bitSequenceList_eq`: exact block structure of
  $\mathcal{B}_{K, k}$ (Proposition 1, Eq. (4)).

## Source correspondence

- `2020.08.14.thanh-working-first-draft-pham-DONE.tex`
  (`arXiv:2012.03422v1`, Section II.B.1–II.B.2, Figures 1–2):
  - Section II.B.1: `brgcCodeword`, `brgcSequence`.
  - Definition 1: `bitSequence`, `bitSequenceList`.
  - Proposition 1 (Eq. (4)): `bitSequence_one`, `bitSequence_apply_of_two_le`,
    `bitSequenceList_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_03422

/-- Reflection index bound: if `2 ^ n ≤ i < 2 ^ (n + 1)`, then `2 ^ (n + 1) - 1 - i < 2 ^ n`. -/
theorem reflect_lt_two_pow {n i : ℕ} (hi_lo : 2 ^ n ≤ i) (hi_hi : i < 2 ^ (n + 1)) :
    2 ^ (n + 1) - 1 - i < 2 ^ n := by
  rw [pow_succ'] at hi_hi
  omega

/-- The `i`-th codeword of the standard `n`-bit binary reflected Gray code (BRGC) sequence
$\mathcal{G}_n$, represented as a function `Fin n → Bool` (`true` = `'1'`, `false` = `'0'`).
For `n = 1`, codeword `0` is `1` (`true`) and codeword `1` is `0` (`false`); for `n + 1`, the first
`2 ^ n` codewords prefix `'1'` to $\mathcal{G}_n$ and the remaining `2 ^ n` codewords prefix `'0'`
to the reflected sequence $\overline{\mathcal{G}}_n$. -/
def brgcCodeword : (n : ℕ) → Fin (2 ^ n) → Fin n → Bool
  | 0, _, j => Fin.elim0 j
  | n + 1, i, j =>
    Fin.cases
      (decide (i.val < 2 ^ n))
      (fun j' ↦
        if h : i.val < 2 ^ n then
          brgcCodeword n ⟨i.val, h⟩ j'
        else
          brgcCodeword n
            ⟨2 ^ (n + 1) - 1 - i.val, reflect_lt_two_pow (Nat.not_lt.mp h) i.isLt⟩ j')
      j

/-- Defining equation for `brgcCodeword` at `n = 0`. -/
theorem brgcCodeword_zero (i : Fin (2 ^ 0)) (j : Fin 0) :
    brgcCodeword 0 i j = Fin.elim0 j := rfl

/-- Leftmost bit (`j = 0`) of the `i`-th codeword in $\mathcal{G}_{n+1}$. -/
@[simp, grind =]
theorem brgcCodeword_succ_zero (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    brgcCodeword (n + 1) i 0 = decide (i.val < 2 ^ n) := rfl

/-- Tail bits (`j.succ`) in the first half (`i.val < 2 ^ n`) of $\mathcal{G}_{n+1}$. -/
@[simp, grind =]
theorem brgcCodeword_succ_left (n : ℕ) (i : Fin (2 ^ (n + 1))) (hi : i.val < 2 ^ n) (j : Fin n) :
    brgcCodeword (n + 1) i j.succ = brgcCodeword n ⟨i.val, hi⟩ j := by
  simp [brgcCodeword, hi]

/-- Tail bits (`j.succ`) in the reflected second half (`2 ^ n ≤ i.val`) of $\mathcal{G}_{n+1}$. -/
@[simp, grind =]
theorem brgcCodeword_succ_right (n : ℕ) (i : Fin (2 ^ (n + 1))) (hi : 2 ^ n ≤ i.val) (j : Fin n) :
    brgcCodeword (n + 1) i j.succ =
      brgcCodeword n ⟨2 ^ (n + 1) - 1 - i.val, reflect_lt_two_pow hi i.isLt⟩ j := by
  have hnot : ¬ i.val < 2 ^ n := Nat.not_lt.mpr hi
  simp [brgcCodeword, hnot]

/-- The full list of `2 ^ n` codewords in the standard `n`-bit BRGC sequence $\mathcal{G}_n$. -/
def brgcSequence (n : ℕ) : List (List Bool) :=
  (List.finRange (2 ^ n)).map fun i ↦ List.ofFn (brgcCodeword n i)

/-- Defining formula for `brgcSequence`. -/
theorem brgcSequence_def (n : ℕ) :
    brgcSequence n = (List.finRange (2 ^ n)).map fun i ↦ List.ofFn (brgcCodeword n i) := rfl

/-- Standard 1-bit BRGC sequence $\mathcal{G}_1 = (1, 0)$. -/
theorem brgcSequence_one : brgcSequence 1 = [[true], [false]] := by decide

/-- Standard 2-bit BRGC sequence $\mathcal{G}_2 = (11, 10, 00, 01)$. -/
theorem brgcSequence_two :
    brgcSequence 2 = [[true, true], [true, false], [false, false], [false, true]] := by decide

/-- Standard 3-bit BRGC sequence $\mathcal{G}_3 = (111, 110, 100, 101, 001, 000, 010, 011)$
(Figure 1). -/
theorem brgcSequence_three :
    brgcSequence 3 =
      [[true, true, true], [true, true, false], [true, false, false], [true, false, true],
       [false, false, true], [false, false, false], [false, true, false], [false, true, true]] := by
  decide

/-- **Definition 1**: For `1 ≤ k ≤ K`, `bitSequence K k hk1 hkK` is the binary $2^K$-tuple
$\mathcal{B}_{K, k} = (b^1_{K, k}, \dots, b^{2^K}_{K, k})$ whose `i`-th entry (`0 ≤ i < 2 ^ K`)
is the `k`-th bit from the left of the `i`-th codeword of $\mathcal{G}_K$. -/
def bitSequence (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (i : Fin (2 ^ K)) : Bool :=
  brgcCodeword K i ⟨k - 1, by omega⟩

/-- Defining formula for `bitSequence`. -/
theorem bitSequence_def (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (i : Fin (2 ^ K)) :
    bitSequence K k hk1 hkK i = brgcCodeword K i ⟨k - 1, by omega⟩ := rfl

/-- List representation of $\mathcal{B}_{K, k}$ of length $2^K$. -/
def bitSequenceList (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : List Bool :=
  List.ofFn (bitSequence K k hk1 hkK)

/-- Defining formula for `bitSequenceList`. -/
theorem bitSequenceList_def (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    bitSequenceList K k hk1 hkK = List.ofFn (bitSequence K k hk1 hkK) := rfl

/-- **Proposition 1 (`k = 1` case)**: $\mathcal{B}_{K, 1}$ consists of $2^{K-1}$ ones followed by
$2^{K-1}$ zeros. -/
@[simp, grind =]
theorem bitSequence_one (K : ℕ) (hK : 1 ≤ K) (i : Fin (2 ^ K)) :
    bitSequence K 1 (Nat.le_refl 1) hK i = decide (i.val < 2 ^ (K - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  simp [bitSequence_def]

/-- Recursive first-half identity $\mathcal{B}_{K, k}(i) = \mathcal{B}_{K-1, k-1}(i)$ for
$2 \le k \le K$ and $i < 2^{K-1}$. -/
theorem bitSequence_left_of_two_le {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (i : Fin (2 ^ K)) (hi : i.val < 2 ^ (K - 1)) :
    bitSequence K k (by omega) hkK i =
      bitSequence (K - 1) (k - 1) (by omega) (by omega) ⟨i.val, hi⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hidx : (⟨k - 1, by omega⟩ : Fin (m + 1)) = (⟨k - 2, by omega⟩ : Fin m).succ := by
    ext; simp; omega
  rw [bitSequence_def, hidx, brgcCodeword_succ_left m i hi, bitSequence_def]
  rfl

/-- Recursive reflected second-half identity
$\mathcal{B}_{K, k}(i) = \mathcal{B}_{K-1, k-1}(2^K - 1 - i)$ for $2 \le k \le K$ and
$2^{K-1} \le i < 2^K$ (Eq. (4)). -/
theorem bitSequence_right_of_two_le {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (i : Fin (2 ^ K)) (hi : 2 ^ (K - 1) ≤ i.val) :
    bitSequence K k (by omega) hkK i =
      bitSequence (K - 1) (k - 1) (by omega) (by omega)
        ⟨2 ^ K - 1 - i.val, by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
          exact reflect_lt_two_pow hi i.isLt⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hidx : (⟨k - 1, by omega⟩ : Fin (m + 1)) = (⟨k - 2, by omega⟩ : Fin m).succ := by
    ext; simp; omega
  rw [bitSequence_def, hidx, brgcCodeword_succ_right m i hi, bitSequence_def]
  rfl

private lemma reflect_div_two_pow_add_one {K k i : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (_hi_lo : 2 ^ (K - 1) ≤ i) (hi_hi : i < 2 ^ K) :
    ((2 ^ K - 1 - i) / 2 ^ (K - k) + 1) / 2 % 2 = (i / 2 ^ (K - k) + 1) / 2 % 2 := by
  set B : ℕ := 2 ^ (K - k)
  have hB : 0 < B := Nat.two_pow_pos _
  have h2K : 2 ^ K = 2 ^ k * B := by
    calc
      2 ^ K = 2 ^ (k + (K - k)) := by congr 1; omega
      _ = 2 ^ k * B := pow_add 2 k (K - k)
  have h2k_ge : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  set q : ℕ := i / B
  set r : ℕ := i % B
  have hi_eq : i = q * B + r := by rw [mul_comm]; exact (Nat.div_add_mod i B).symm
  have hr_lt : r < B := Nat.mod_lt i hB
  have hq_lt : q < 2 ^ k := by
    rw [hi_eq, h2K] at hi_hi
    nlinarith
  have href_eq : 2 ^ K - 1 - i = (2 ^ k - 1 - q) * B + (B - 1 - r) := by
    have h1 : 2 ^ K = (2 ^ k - 1) * B + B := by
      rw [h2K, Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    have h2 : (2 ^ k - 1) * B = q * B + (2 ^ k - 1 - q) * B := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : q ≤ 2 ^ k - 1)]
    omega
  have hdiv_ref : (2 ^ K - 1 - i) / B = 2 ^ k - 1 - q := by
    rw [href_eq, mul_comm _ B, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (by omega : B - 1 - r < B), add_zero]
  rw [hdiv_ref]
  have heven : 2 ^ k % 4 = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    rw [pow_add]
    norm_num
  omega

/-- **Proposition 1 (`k ≥ 2` arithmetic block characterization)**: For `2 ≤ k ≤ K` and
`0 ≤ i < 2 ^ K`, the `i`-th entry of $\mathcal{B}_{K, k}$ alternates in blocks of size
$2^{K-k}, 2^{K-k+1}, \dots, 2^{K-k+1}, 2^{K-k}$ starting with `'1'`, equivalently
`((i / 2 ^ (K - k) + 1) / 2) % 2 = 0`. -/
theorem bitSequence_apply_of_two_le {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K) (i : Fin (2 ^ K)) :
    bitSequence K k (by omega) hkK i =
      decide (((i.val / 2 ^ (K - k) + 1) / 2) % 2 = 0) := by
  induction k generalizing K i with
  | zero => omega
  | succ k' ih =>
    by_cases hk2' : k' = 1
    · subst hk2'
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      have hK1 : m + 1 - 1 = m := by omega
      have hK2 : m + 1 - 2 = m - 1 := by omega
      rw [hK2]
      by_cases hi : i.val < 2 ^ m
      · have hleft := bitSequence_left_of_two_le (Nat.le_refl 2) hkK i (by simpa [hK1] using hi)
        rw [hleft]
        have hstep : bitSequence (m + 1 - 1) (2 - 1) (by omega) (by omega)
            ⟨i.val, by simpa [hK1] using hi⟩ = decide (i.val < 2 ^ (m - 1)) :=
          bitSequence_one m (by omega) ⟨i.val, hi⟩
        rw [hstep]
        by_cases hm : m = 0
        · subst hm; omega
        · have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          set B := 2 ^ (m - 1)
          have hB : 0 < B := Nat.two_pow_pos _
          rcases lt_or_ge i.val B with h1 | h1
          · have hq : i.val / B = 0 := Nat.div_eq_of_lt h1
            simp [hq, h1]
          · have hq : i.val / B = 1 := by
              apply Nat.div_eq_of_lt_le <;> omega
            have hnot : ¬ i.val < B := Nat.not_lt.mpr h1
            simp [hq, hnot]
      · have hi' : 2 ^ m ≤ i.val := Nat.not_lt.mp hi
        have href_lt : 2 ^ (m + 1) - 1 - i.val < 2 ^ m := reflect_lt_two_pow hi' i.isLt
        have hright := bitSequence_right_of_two_le (Nat.le_refl 2) hkK i (by simpa [hK1] using hi')
        rw [hright]
        have hstep : bitSequence (m + 1 - 1) (2 - 1) (by omega) (by omega)
            ⟨2 ^ (m + 1) - 1 - i.val, by simpa [hK1] using href_lt⟩ =
            decide (2 ^ (m + 1) - 1 - i.val < 2 ^ (m - 1)) :=
          bitSequence_one m (by omega) ⟨2 ^ (m + 1) - 1 - i.val, href_lt⟩
        rw [hstep]
        by_cases hm : m = 0
        · subst hm; omega
        · have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          have h2m1 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
            rw [pow_succ', h2m]; ring
          set B := 2 ^ (m - 1)
          have hB : 0 < B := Nat.two_pow_pos _
          rcases lt_or_ge i.val (3 * B) with h1 | h1
          · have hq : i.val / B = 2 := by
              apply Nat.div_eq_of_lt_le <;> omega
            have href_ge : B ≤ 2 ^ (m + 1) - 1 - i.val := by omega
            have hnot : ¬ 2 ^ (m + 1) - 1 - i.val < B := Nat.not_lt.mpr href_ge
            simp [hq, hnot]
          · have hq : i.val / B = 3 := by
              apply Nat.div_eq_of_lt_le <;> omega
            have href_lt' : 2 ^ (m + 1) - 1 - i.val < B := by omega
            simp [hq, href_lt']
    · have hk'_ge : 2 ≤ k' := by omega
      have hK_ge : 1 ≤ K := by omega
      have hsub : K - (k' + 1) = K - 1 - k' := by omega
      by_cases hi : i.val < 2 ^ (K - 1)
      · rw [bitSequence_left_of_two_le (by omega) hkK i hi]
        have hih := ih hk'_ge (by omega) ⟨i.val, hi⟩
        simpa only [Nat.add_sub_cancel_right, hsub] using hih
      · have hi' : 2 ^ (K - 1) ≤ i.val := Nat.not_lt.mp hi
        have href_lt : 2 ^ K - 1 - i.val < 2 ^ (K - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
          exact reflect_lt_two_pow hi' i.isLt
        rw [bitSequence_right_of_two_le (by omega) hkK i hi']
        have hih := ih hk'_ge (by omega) ⟨2 ^ K - 1 - i.val, href_lt⟩
        rw [← hsub, reflect_div_two_pow_add_one (by omega) hkK hi' i.isLt] at hih
        simpa only [Nat.add_sub_cancel_right, hsub] using hih

private lemma flatMap_range_replicate_getElem {α : Type*} (N L m r : ℕ) (f : ℕ → α)
    (hm : m < N) (hr : r < L) (hidx : m * L + r < ((List.range N).flatMap fun j ↦
      List.replicate L (f j)).length) :
    ((List.range N).flatMap fun j ↦ List.replicate L (f j))[m * L + r]'hidx = f m := by
  induction N generalizing m with
  | zero => omega
  | succ N' ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range N').flatMap fun j ↦ List.replicate L (f j)).length = N' * L := by
      rw [List.length_flatMap]
      simp [Nat.mul_comm]
    rcases lt_or_ge m N' with hm' | hm'
    · have hlt : m * L + r < N' * L := by
        have : (m + 1) * L ≤ N' * L := Nat.mul_le_mul_right L hm'
        linarith
      rw [List.getElem_append_left (by omega)]
      exact ih m hm' _
    · have hm_eq : m = N' := by omega
      subst hm_eq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- **Proposition 1 (Explicit block-concatenation form)**: $\mathcal{B}_{K, 1}$ is the
concatenation of $2^{K-1}$ ones and $2^{K-1}$ zeros, while for $2 \le k \le K$,
$\mathcal{B}_{K, k}$ starts with $2^{K-k}$ ones, followed by $2^{k-1} - 1$ alternating blocks
of length $2^{K-k+1}$ (zeros, ones, ..., zeros), and ends with $2^{K-k}$ ones. -/
theorem bitSequenceList_eq {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    bitSequenceList K k hk1 hkK =
      if k = 1 then
        List.replicate (2 ^ (K - 1)) true ++ List.replicate (2 ^ (K - 1)) false
      else
        List.replicate (2 ^ (K - k)) true ++
          ((List.range (2 ^ (k - 1) - 1)).flatMap fun m ↦
            List.replicate (2 ^ (K - k + 1)) (decide (m % 2 = 1))) ++
          List.replicate (2 ^ (K - k)) true := by
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte, bitSequenceList_def]
    apply List.ext_getElem
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      simp [pow_succ']
      omega
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, bitSequence_one]
      rcases lt_or_ge n (2 ^ (K - 1)) with hlt | hge
      · rw [List.getElem_append_left (by simp [hlt])]
        simp [hlt]
      · have hlen : (List.replicate (2 ^ (K - 1)) true).length ≤ n := by simp [hge]
        rw [List.getElem_append_right hlen]
        have hnot : ¬ n < 2 ^ (K - 1) := Nat.not_lt.mpr hge
        simp [hnot]
  · simp only [hk, ↓reduceIte, bitSequenceList_def]
    have hk2 : 2 ≤ k := by omega
    set B : ℕ := 2 ^ (K - k)
    have hB : 0 < B := Nat.two_pow_pos _
    have h2K : 2 ^ K = 2 ^ k * B := by
      calc
        2 ^ K = 2 ^ (k + (K - k)) := by congr 1; omega
        _ = 2 ^ k * B := pow_add 2 k (K - k)
    have h2B : 2 ^ (K - k + 1) = 2 * B := by
      rw [pow_succ', Nat.mul_comm]
    have hmid_len :
        ((List.range (2 ^ (k - 1) - 1)).flatMap fun m ↦
          List.replicate (2 ^ (K - k + 1)) (decide (m % 2 = 1))).length =
        (2 ^ (k - 1) - 1) * (2 * B) := by
      rw [List.length_flatMap]
      simp [h2B, Nat.mul_comm]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h2k1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have htot_eq :
        B + (2 ^ (k - 1) - 1) * (2 * B) + B = 2 ^ K := by
      have h1 : B + (2 ^ (k - 1) - 1) * (2 * B) + B = (2 * 2 ^ (k - 1)) * B := by
        zify [h2k1]
        ring
      rw [h1, ← h2k, ← h2K]
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_replicate, hmid_len]
      exact htot_eq.symm
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, bitSequence_apply_of_two_le hk2 hkK]
      have hlen1 :
          (List.replicate B true ++
            (List.range (2 ^ (k - 1) - 1)).flatMap fun m ↦
              List.replicate (2 ^ (K - k + 1)) (decide (m % 2 = 1))).length =
          B + (2 ^ (k - 1) - 1) * (2 * B) := by
        simp [hmid_len]
      rcases lt_or_ge n B with h1 | h1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega)]
        have hq : n / B = 0 := Nat.div_eq_of_lt h1
        simp [B, hq]
      · rcases lt_or_ge n (B + (2 ^ (k - 1) - 1) * (2 * B)) with h2 | h2
        · rw [List.getElem_append_left (by omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          set d := n - B
          have hd_lt : d < (2 ^ (k - 1) - 1) * (2 * B) := by omega
          set m := d / (2 * B)
          set r := d % (2 * B)
          have hm_lt : m < 2 ^ (k - 1) - 1 := Nat.div_lt_of_lt_mul (by linarith)
          have hr_lt : r < 2 * B := Nat.mod_lt d (by omega)
          have hd_eq : m * (2 * B) + r = d := by
            rw [mul_comm]; exact Nat.div_add_mod d (2 * B)
          have hmid_len' :
              ((List.range (2 ^ (k - 1) - 1)).flatMap fun j ↦
                List.replicate (2 * B) (decide (j % 2 = 1))).length =
              (2 ^ (k - 1) - 1) * (2 * B) := by
            rw [List.length_flatMap]; simp [Nat.mul_comm]
          have hidx' : m * (2 * B) + r < ((List.range (2 ^ (k - 1) - 1)).flatMap fun j ↦
              List.replicate (2 * B) (decide (j % 2 = 1))).length := by
            omega
          have hget := flatMap_range_replicate_getElem (2 ^ (k - 1) - 1) (2 * B) m r
            (fun j ↦ decide (j % 2 = 1)) hm_lt hr_lt hidx'
          have hflat :
              ((List.range (2 ^ (k - 1) - 1)).flatMap fun j ↦
                List.replicate (2 ^ (K - k + 1)) (decide (j % 2 = 1)))[d]'(by
                  rw [hmid_len]; exact hd_lt) =
              decide (m % 2 = 1) := by
            simp only [h2B]
            calc
              ((List.range (2 ^ (k - 1) - 1)).flatMap fun j ↦
                  List.replicate (2 * B) (decide (j % 2 = 1)))[d]'(by omega) =
                ((List.range (2 ^ (k - 1) - 1)).flatMap fun j ↦
                  List.replicate (2 * B) (decide (j % 2 = 1)))[m * (2 * B) + r]'hidx' := by
                  congr 1
                  exact hd_eq.symm
              _ = decide (m % 2 = 1) := hget
          rw [hflat]
          have hn_eq : n = (2 * m + 1) * B + r := by
            calc
              n = B + d := (Nat.add_sub_of_le h1).symm
              _ = B + (m * (2 * B) + r) := by rw [hd_eq]
              _ = (2 * m + 1) * B + r := by ring
          have hq : n / B = 2 * m + 1 + r / B := by
            rw [hn_eq, mul_comm (2 * m + 1) B, Nat.mul_add_div hB]
          have hr_div : r / B = 0 ∨ r / B = 1 := by
            have hge0 : 0 ≤ r / B := Nat.zero_le _
            have hlt2 : r / B < 2 := Nat.div_lt_of_lt_mul (by linarith [hr_lt])
            omega
          rcases hr_div with h0 | h0
          · simp only [B, hq, h0, decide_eq_decide]
            have hpar : (2 * m + 1 + 0 + 1) / 2 = m + 1 := by omega
            rw [hpar, Nat.add_mod]
            omega
          · simp only [B, hq, h0, decide_eq_decide]
            have hpar : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
            rw [hpar, Nat.add_mod]
            omega
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen1, List.getElem_replicate]
          have hn_lt : n < 2 ^ K := by simpa using hn1
          have hbound : B + (2 ^ (k - 1) - 1) * (2 * B) = (2 ^ k - 1) * B := by
            rw [h2k, Nat.sub_mul, one_mul, Nat.sub_mul, one_mul]
            have h1' : 2 * B ≤ 2 * 2 ^ (k - 1) * B := by
              have : 2 ≤ 2 * 2 ^ (k - 1) := by omega
              exact Nat.mul_le_mul_right B this
            have h2' : B ≤ 2 * 2 ^ (k - 1) * B := by omega
            have h3' : 2 * 2 ^ (k - 1) * B = 2 ^ (k - 1) * (2 * B) := by ring
            omega
          have hn_lo : (2 ^ k - 1) * B ≤ n := by omega
          have hn_hi : n < (2 ^ k - 1 + 1) * B := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), ← h2K]
            exact hn_lt
          have hq : n / B = 2 ^ k - 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          have hadd : (2 ^ k - 1 + 1) / 2 = 2 ^ (k - 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), h2k, Nat.mul_div_right _ (by omega)]
          have heven : 2 ^ (k - 1) % 2 = 0 := by
            obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 1 := ⟨k - 2, by omega⟩
            rw [ht, pow_succ']
            norm_num
          simp [B, hq, hadd, heven]

end Papers.arxiv_2012_03422
