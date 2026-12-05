module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Amy Kanne, Ray Li, Mary
   Wootters, "Wedge-Lifted Codes", arXiv:2011.12435 (v1), https://arxiv.org/abs/2011.12435v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2011_12435.Preliminaries

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Combinatorial Counting of Coset-Bad Monomials

This module formalizes the bitwise and combinatorial counting results from Sections 3.2 and 3.3 of
*Wedge-Lifted Codes* (Hastings, Kanne, Li, and Wootters, `arXiv:2011.12435v1`):

1. **Bitwise subtraction in the $2$-shadow and bit-block reconstruction**:
   digitwise subtraction `((b - a).testBit i).toNat = (b.testBit i).toNat - (a.testBit i).toNat`
   when $a \le_2 b$, together with bit-block assembly `natOfBits`.
2. **Periodic bit-blocks and divisibility by $(2^{\ell' d} - 1) / (2^{\ell'} - 1)$**:
   an integer $a < 2^{\ell' d}$ ($d \ge 1$) is a multiple of $(2^{\ell' d} - 1) / (2^{\ell'} - 1)$
   if and only if its $\ell'$-bit blocks are identical across all $d$ blocks.
3. **Combinatorial coset-bad exponent pairs and naive upper bound**:
   the predicate `IsCosetBadPair q m a b` and finite set `cosetBadPairFinset q m`, the corrected
   naive upper bound `#(cosetBadPairFinset q m) ≤ ((q - 1) / m + 1) * q` for $q = 2^\ell$ and
   $m \mid q - 1$, and the exact count `#(cosetBadPairFinset 4 3) = 7`.
4. **Block characterization and exact count for subfield-index cosets**:
   when $q = 2^{\ell' d}$ and $m = (2^{\ell' d} - 1) / (2^{\ell'} - 1)$, a pair $(a, b)$ is
   coset-bad if and only if $a \vee b = q - 1$ and no residue class modulo $\ell'$ contains both a
   $(0, 1)$ bit pair and a $(1, 0)$ bit pair, yielding the exact count $(2^{d + 1} - 1)^{\ell'}$.
5. **Dyadic-rational subgroup divisor and growth bounds**:
   the product `dyadicFactorProd a b n = ∏_{i < b, a_i = 1} (2^{2^i n} + 1)`, its divisibility into
   $2^{2^b n} - 1$, and the two-sided bounds $2^{a n} \le \mathrm{dyadicFactorProd}\,a\,b\,n \le
   2^b \cdot 2^{a n}$ for $a < 2^b$.

## Main declarations

* `Papers.arxiv_2011_12435.testBit_sub_of_inTwoShadow`,
  `Papers.arxiv_2011_12435.testBit_sub_eq_and_not_of_inTwoShadow`.
* `Papers.arxiv_2011_12435.dvd_div_two_pow_sub_one_iff_periodic_bits`.
* `Papers.arxiv_2011_12435.IsCosetBadPair`,
  `Papers.arxiv_2011_12435.cosetBadPairFinset`,
  `Papers.arxiv_2011_12435.card_cosetBadPairFinset_le`,
  `Papers.arxiv_2011_12435.card_cosetBadPairFinset_four_three`.
* `Papers.arxiv_2011_12435.isCosetBadPair_block_iff`,
  `Papers.arxiv_2011_12435.card_cosetBadPairFinset_block_eq`.
* `Papers.arxiv_2011_12435.dyadicFactorProd`,
  `Papers.arxiv_2011_12435.dyadicFactorProd_dvd_two_pow_sub_one`,
  `Papers.arxiv_2011_12435.pow_mul_le_dyadicFactorProd`,
  `Papers.arxiv_2011_12435.dyadicFactorProd_le_two_pow_mul`,
  `Papers.arxiv_2011_12435.card_cosetBadPairFinset_dyadic_le`.

## Source correspondence

* `cosets.tex`, lines 61–86 (Corollary 3.12 /
  and Corollary 3.13 / ).
* `instantiations.tex`, lines 1–40 (Observation 3.14,
  Observation 3.15, Lemma 3.16 / , and Corollary 3.17 /
  ).
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2011_12435

/-! ### 1. Bitwise Subtraction in the $2$-Shadow and Bit-Block Reconstruction -/

section BitwiseSubtractionAndBlocks

private lemma sub_eq_xor_of_inTwoShadow {a b : ℕ} (h : InTwoShadow a b) :
    b - a = b ^^^ a := by
  have hbit := inTwoShadow_iff_testBit.mp h
  have hor : (b ^^^ a) ||| a = b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor, Nat.testBit_xor]
    cases ha : a.testBit i <;> cases hb : b.testBit i
    · rfl
    · rfl
    · have := hbit i ha
      rw [hb] at this
      contradiction
    · rfl
  have hand : (b ^^^ a) &&& a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit]
    cases ha : a.testBit i <;> cases hb : b.testBit i
    · rfl
    · rfl
    · have := hbit i ha
      rw [hb] at this
      contradiction
    · rfl
  have hsum := lor_add_land (b ^^^ a) a
  rw [hor, hand, add_zero] at hsum
  omega

/-- If $a \le_2 b$, then every binary digit of $b - a$ equals the difference of the corresponding
binary digits of $b$ and $a$. -/
theorem testBit_sub_of_inTwoShadow {a b : ℕ} (h : InTwoShadow a b) (i : ℕ) :
    ((b - a).testBit i).toNat = (b.testBit i).toNat - (a.testBit i).toNat := by
  have hbit := inTwoShadow_iff_testBit.mp h i
  rw [sub_eq_xor_of_inTwoShadow h, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i
  · rfl
  · rfl
  · have := hbit ha
    rw [hb] at this
    contradiction
  · rfl

/-- Boolean form of binary subtraction in the $2$-shadow: if $a \le_2 b$, then the $i$-th bit of
$b - a$ is `b.testBit i && !a.testBit i`. -/
theorem testBit_sub_eq_and_not_of_inTwoShadow {a b : ℕ} (h : InTwoShadow a b) (i : ℕ) :
    (b - a).testBit i = (b.testBit i && !a.testBit i) := by
  have hbit := inTwoShadow_iff_testBit.mp h i
  rw [sub_eq_xor_of_inTwoShadow h, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i
  · rfl
  · rfl
  · have := hbit ha
    rw [hb] at this
    contradiction
  · rfl

private lemma testBit_eq_decide_mod_two (x k : ℕ) :
    x.testBit k = decide (x / 2 ^ k % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]

private lemma testBit_add_mul_two_pow {A B N k : ℕ} (hA : A < 2 ^ N) :
    (A + B * 2 ^ N).testBit k = if k < N then A.testBit k else B.testBit (k - N) := by
  rw [testBit_eq_decide_mod_two]
  split_ifs with hk
  · rw [testBit_eq_decide_mod_two]
    have hpow : 2 ^ N = 2 ^ (N - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk.le]
    have hdiv : (A + B * 2 ^ N) / 2 ^ k = A / 2 ^ k + B * 2 ^ (N - k) := by
      rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have heven : 2 ∣ B * 2 ^ (N - k) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) B
    rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp heven, add_zero, Nat.mod_mod]
  · rw [testBit_eq_decide_mod_two]
    have hge : N ≤ k := Nat.le_of_not_gt hk
    have hpow : 2 ^ k = 2 ^ N * 2 ^ (k - N) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    have hdiv1 : (A + B * 2 ^ N) / 2 ^ N = B := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos N), Nat.div_eq_of_lt hA, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

/-- Assemble the natural number $< 2^N$ whose lower $N$ binary digits are given by `f`. -/
private def natOfBits (N : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ k ∈ Finset.range N, (f k).toNat * 2 ^ k

private lemma natOfBits_lt (N : ℕ) (f : ℕ → Bool) : natOfBits N f < 2 ^ N := by
  induction N with
  | zero => simp [natOfBits]
  | succ N ih =>
    rw [natOfBits, Finset.sum_range_succ]
    have h1 : ∑ k ∈ Finset.range N, (f k).toNat * 2 ^ k < 2 ^ N := ih
    have h2 : (f N).toNat * 2 ^ N ≤ 1 * 2 ^ N :=
      Nat.mul_le_mul_right _ (Bool.toNat_le (f N))
    have h3 : 2 ^ N + 1 * 2 ^ N = 2 ^ (N + 1) := by ring
    omega

private lemma testBit_natOfBits (N : ℕ) (f : ℕ → Bool) (k : ℕ) :
    (natOfBits N f).testBit k = if k < N then f k else false := by
  induction N with
  | zero => simp [natOfBits]
  | succ N ih =>
    rw [natOfBits, Finset.sum_range_succ, ← natOfBits,
      testBit_add_mul_two_pow (natOfBits_lt N f), ih]
    by_cases hkN : k < N
    · have hkN1 : k < N + 1 := Nat.lt_succ_of_lt hkN
      simp [hkN, hkN1]
    · by_cases heq : k = N
      · subst heq
        simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self]
        cases f k <;> decide
      · have hgt : ¬(k < N + 1) := by omega
        have hsub : 1 ≤ k - N := by omega
        simp only [hkN, hgt, ↓reduceIte]
        exact Nat.testBit_lt_two_pow
          ((Bool.toNat_le (f N)).trans_lt (Nat.one_lt_two_pow (by omega)))

private lemma eq_natOfBits_of_lt {a N : ℕ} (ha : a < 2 ^ N) :
    a = natOfBits N a.testBit := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_natOfBits]
  split_ifs with hk
  · rfl
  · exact Nat.testBit_lt_two_pow
      (ha.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hk)))

end BitwiseSubtractionAndBlocks

/-! ### 2. Periodic Bit-Blocks and Divisibility by $(2^{\ell' d} - 1) / (2^{\ell'} - 1)$ -/

section PeriodicBitBlocks

private lemma two_pow_sub_one_mul_geom_sum (ℓ' d : ℕ) :
    (2 ^ ℓ' - 1) * (∑ r ∈ Finset.range d, 2 ^ (r * ℓ')) = 2 ^ (ℓ' * d) - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 ^ (ℓ' * d) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ ℓ' := Nat.one_le_two_pow
    have hexp : 2 ^ ℓ' * 2 ^ (d * ℓ') = 2 ^ (ℓ' * (d + 1)) := by
      rw [← pow_add]
      congr 1
      ring
    have hcomm : 2 ^ (d * ℓ') = 2 ^ (ℓ' * d) := by rw [mul_comm]
    have hexp_le : ℓ' * d ≤ ℓ' * (d + 1) := by
      calc
        ℓ' * d ≤ ℓ' * d + ℓ' := Nat.le_add_right _ _
        _ = ℓ' * (d + 1) := by ring
    have hle : 2 ^ (ℓ' * d) ≤ 2 ^ (ℓ' * (d + 1)) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    calc
      2 ^ (ℓ' * d) - 1 + (2 ^ ℓ' - 1) * 2 ^ (d * ℓ') =
          2 ^ (ℓ' * d) - 1 + (2 ^ ℓ' * 2 ^ (d * ℓ') - 2 ^ (d * ℓ')) := by
        rw [Nat.sub_mul, one_mul]
      _ = 2 ^ (ℓ' * d) - 1 + (2 ^ (ℓ' * (d + 1)) - 2 ^ (ℓ' * d)) := by
        rw [hexp, hcomm]
      _ = 2 ^ (ℓ' * (d + 1)) - 1 := by
        rw [add_comm, Nat.sub_add_sub_cancel hle h1]

private lemma div_two_pow_sub_one_eq_geom_sum {ℓ' : ℕ} (hℓ' : 1 ≤ ℓ') (d : ℕ) :
    (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1) = ∑ r ∈ Finset.range d, 2 ^ (r * ℓ') := by
  have hpos : 0 < 2 ^ ℓ' - 1 := by
    have h2 : 2 ≤ 2 ^ ℓ' := by simpa using Nat.pow_le_pow_right (by omega) hℓ'
    omega
  rw [← two_pow_sub_one_mul_geom_sum ℓ' d, Nat.mul_div_cancel_left _ hpos]

private lemma mul_geom_sum_lt {c ℓ' d : ℕ} (hc : c < 2 ^ ℓ') :
    c * (∑ r ∈ Finset.range d, 2 ^ (r * ℓ')) < 2 ^ (ℓ' * d) := by
  have hcle : c ≤ 2 ^ ℓ' - 1 := Nat.le_sub_one_of_lt hc
  calc
    c * (∑ r ∈ Finset.range d, 2 ^ (r * ℓ')) ≤
        (2 ^ ℓ' - 1) * (∑ r ∈ Finset.range d, 2 ^ (r * ℓ')) :=
      Nat.mul_le_mul_right _ hcle
    _ = 2 ^ (ℓ' * d) - 1 := two_pow_sub_one_mul_geom_sum ℓ' d
    _ < 2 ^ (ℓ' * d) := Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one

private lemma testBit_mul_geom_sum {c ℓ' d r j : ℕ} (hc : c < 2 ^ ℓ') (hr : r < d) (hj : j < ℓ') :
    (c * ∑ r' ∈ Finset.range d, 2 ^ (r' * ℓ')).testBit (r * ℓ' + j) = c.testBit j := by
  induction d with
  | zero => exact (Nat.not_lt_zero r hr).elim
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hlt : c * ∑ r' ∈ Finset.range d, 2 ^ (r' * ℓ') < 2 ^ (d * ℓ') := by
      rw [mul_comm d ℓ']
      exact mul_geom_sum_lt hc
    rw [testBit_add_mul_two_pow hlt]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hrd | rfl
    · have hk : r * ℓ' + j < d * ℓ' := by
        calc
          r * ℓ' + j < r * ℓ' + ℓ' := Nat.add_lt_add_left hj _
          _ = (r + 1) * ℓ' := by ring
          _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' hrd
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      exact ih hrd
    · have hk : ¬(r * ℓ' + j < r * ℓ') := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, Nat.add_sub_cancel_left]

/-- An integer $a < 2^{\ell' d}$ ($d \ge 1$) is divisible by
$(2^{\ell' d} - 1) / (2^{\ell'} - 1)$ if and only if its binary digits are $\ell'$-periodic across
all $d$ blocks of length $\ell'$. -/
theorem dvd_div_two_pow_sub_one_iff_periodic_bits {ℓ' d a : ℕ} (hd : 1 ≤ d)
    (ha : a < 2 ^ (ℓ' * d)) :
    ((2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)) ∣ a ↔
      ∀ r < d, ∀ j < ℓ', a.testBit (r * ℓ' + j) = a.testBit j := by
  rcases Nat.eq_zero_or_pos ℓ' with rfl | hℓ'
  · simp only [zero_mul, pow_zero, tsub_self, Nat.div_zero, zero_dvd_iff, Nat.lt_one_iff] at ha ⊢
    subst ha
    simp
  · rw [div_two_pow_sub_one_eq_geom_sum hℓ' d]
    set M := ∑ r ∈ Finset.range d, 2 ^ (r * ℓ')
    have hM_pos : 1 ≤ M := by
      have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
      calc
        1 = 2 ^ (0 * ℓ') := by simp
        _ ≤ ∑ r ∈ Finset.range d, 2 ^ (r * ℓ') :=
          Finset.single_le_sum (fun r _ ↦ Nat.zero_le (2 ^ (r * ℓ'))) h0
    constructor
    · rintro ⟨c, rfl⟩ r hr j hj
      have hc : c < 2 ^ ℓ' := by
        by_contra hge
        have hge' : 2 ^ ℓ' ≤ c := Nat.le_of_not_gt hge
        have hprod : 2 ^ (ℓ' * d) ≤ M * c := by
          calc
            2 ^ (ℓ' * d) = (2 ^ (ℓ' * d) - 1) + 1 :=
              (Nat.sub_add_cancel Nat.one_le_two_pow).symm
            _ = (2 ^ ℓ' - 1) * M + 1 := by rw [two_pow_sub_one_mul_geom_sum]
            _ ≤ (2 ^ ℓ' - 1) * M + M := Nat.add_le_add_left hM_pos _
            _ = 2 ^ ℓ' * M := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
                (Nat.le_mul_of_pos_left M Nat.one_le_two_pow)]
            _ = M * 2 ^ ℓ' := mul_comm _ _
            _ ≤ M * c := Nat.mul_le_mul_left M hge'
        omega
      rw [mul_comm M c, testBit_mul_geom_sum hc hr hj]
      have h0 := testBit_mul_geom_sum hc hd hj
      simpa using h0.symm
    · intro hper
      let c := a % 2 ^ ℓ'
      have hc : c < 2 ^ ℓ' := Nat.mod_lt a (Nat.two_pow_pos ℓ')
      have hc_bit : ∀ j < ℓ', c.testBit j = a.testBit j := fun j hj ↦ by
        simp [c, Nat.testBit_mod_two_pow, hj]
      refine ⟨c, ?_⟩
      rw [mul_comm M c]
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < ℓ' * d
      · have hr : k / ℓ' < d := (Nat.div_lt_iff_lt_mul hℓ').mpr (by simpa [mul_comm] using hk)
        have hj : k % ℓ' < ℓ' := Nat.mod_lt k hℓ'
        have hk_decomp : k / ℓ' * ℓ' + k % ℓ' = k := Nat.div_add_mod' k ℓ'
        rw [← hk_decomp, testBit_mul_geom_sum hc hr hj, hc_bit (k % ℓ') hj,
          hper (k / ℓ') hr (k % ℓ') hj]
      · have hge : ℓ' * d ≤ k := Nat.le_of_not_gt hk
        have ha_false : a.testBit k = false :=
          Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by omega) hge))
        have hcM_false : (c * M).testBit k = false :=
          Nat.testBit_lt_two_pow
            ((mul_geom_sum_lt hc).trans_le (Nat.pow_le_pow_right (by omega) hge))
        rw [ha_false, hcM_false]

end PeriodicBitBlocks

/-! ### 3. Combinatorial Bad-Pair Predicate and Naive Upper Bound -/

section BadPairCounting

/-- Combinatorial characterization of an $(\mathcal{H}, q)$-bad exponent pair $(a, b)$ for cosets
of a subgroup $H \le \mathbb{F}_q^\times$ of order $m = |H|$: $a, b \le q - 1$, $a \vee b = q - 1$,
and there exists $i \equiv b \pmod m$ with $i \le_2 a \wedge b$. -/
def IsCosetBadPair (q m a b : ℕ) : Prop :=
  a ≤ q - 1 ∧ b ≤ q - 1 ∧ a ||| b = q - 1 ∧ ∃ i : ℕ, i ≡ b [MOD m] ∧ InTwoShadow i (a &&& b)

/-- Definitional formula for `IsCosetBadPair`. -/
theorem isCosetBadPair_def (q m a b : ℕ) :
    IsCosetBadPair q m a b =
      (a ≤ q - 1 ∧ b ≤ q - 1 ∧ a ||| b = q - 1 ∧
        ∃ i : ℕ, i ≡ b [MOD m] ∧ InTwoShadow i (a &&& b)) :=
  (rfl)

/-- Logical unfolding of `IsCosetBadPair`. -/
@[simp, grind =]
theorem isCosetBadPair_iff {q m a b : ℕ} :
    IsCosetBadPair q m a b ↔
      a ≤ q - 1 ∧ b ≤ q - 1 ∧ a ||| b = q - 1 ∧
        ∃ i : ℕ, i ≡ b [MOD m] ∧ InTwoShadow i (a &&& b) :=
  Iff.rfl

instance instDecidableIsCosetBadPair (q m a b : ℕ) : Decidable (IsCosetBadPair q m a b) :=
  decidable_of_iff
    (a ≤ q - 1 ∧ b ≤ q - 1 ∧ a ||| b = q - 1 ∧
      ∃ i ∈ Finset.range ((a &&& b) + 1), i ≡ b [MOD m] ∧ i &&& (a &&& b) = i)
    ⟨fun ⟨ha, hb, hor, i, _, hmod, hsh⟩ ↦
      isCosetBadPair_iff.mpr ⟨ha, hb, hor, ⟨i, hmod, inTwoShadow_iff_land_eq_left.mpr hsh⟩⟩,
     fun h ↦
      let ⟨ha, hb, hor, ⟨i, hmod, hsh⟩⟩ := isCosetBadPair_iff.mp h
      ⟨ha, hb, hor, i, Finset.mem_range.mpr (Nat.lt_add_one_of_le hsh.le),
        hmod, inTwoShadow_iff_land_eq_left.mp hsh⟩⟩

/-- The finite set of coset-bad exponent pairs $(a, b) \in \{0, \dots, q - 1\}^2$. -/
def cosetBadPairFinset (q m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range q ×ˢ Finset.range q).filter fun p ↦ IsCosetBadPair q m p.1 p.2

/-- Definitional formula for `cosetBadPairFinset`. -/
theorem cosetBadPairFinset_def (q m : ℕ) :
    cosetBadPairFinset q m =
      (Finset.range q ×ˢ Finset.range q).filter fun p ↦ IsCosetBadPair q m p.1 p.2 :=
  (rfl)

/-- Membership characterization for `cosetBadPairFinset`. -/
@[simp, grind =]
theorem mem_cosetBadPairFinset_iff {q m : ℕ} {p : ℕ × ℕ} :
    p ∈ cosetBadPairFinset q m ↔ p.1 < q ∧ p.2 < q ∧ IsCosetBadPair q m p.1 p.2 := by
  simp only [cosetBadPairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_assoc]

private noncomputable def fixedDiffBadPairs (q k : ℕ) : Finset (ℕ × ℕ) :=
  let _ := Classical.decPred fun p : ℕ × ℕ ↦
    p.1 ||| p.2 = q - 1 ∧ ∃ i : ℕ, p.2 - i = k ∧ InTwoShadow i (p.1 &&& p.2)
  (Finset.range q ×ˢ Finset.range q).filter fun p ↦
    p.1 ||| p.2 = q - 1 ∧ ∃ i : ℕ, p.2 - i = k ∧ InTwoShadow i (p.1 &&& p.2)

private lemma mem_fixedDiffBadPairs_iff {q k : ℕ} {p : ℕ × ℕ} :
    p ∈ fixedDiffBadPairs q k ↔
      p.1 < q ∧ p.2 < q ∧ p.1 ||| p.2 = q - 1 ∧
        ∃ i : ℕ, p.2 - i = k ∧ InTwoShadow i (p.1 &&& p.2) := by
  simp only [fixedDiffBadPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_assoc]

private lemma card_fixedDiffBadPairs_le {q ℓ k : ℕ} (hq : q = 2 ^ ℓ) :
    #(fixedDiffBadPairs q k) ≤ q := by
  let encode : ℕ × ℕ → (Fin ℓ → Bool) := fun p j ↦
    if k.testBit j.1 then p.1.testBit j.1 else p.2.testBit j.1
  have hinj : Set.InjOn encode (fixedDiffBadPairs q k : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rw [Finset.mem_coe, mem_fixedDiffBadPairs_iff] at hp₁ hp₂
    dsimp only at hp₁ hp₂
    obtain ⟨ha₁, hb₁, hor₁, i₁, rfl, hsh₁⟩ := hp₁
    obtain ⟨ha₂, hb₂, hor₂, i₂, hk₂, hsh₂⟩ := hp₂
    obtain ⟨hia₁, hib₁⟩ := inTwoShadow_land_iff.mp hsh₁
    obtain ⟨hia₂, hib₂⟩ := inTwoShadow_land_iff.mp hsh₂
    have hbit_pair : ∀ j < ℓ, a₁.testBit j = a₂.testBit j ∧ b₁.testBit j = b₂.testBit j := by
      intro j hj
      have henc := congrFun heq ⟨j, hj⟩
      dsimp only [encode] at henc
      have hd₁ := testBit_sub_of_inTwoShadow hib₁ j
      have hd₂ := testBit_sub_of_inTwoShadow hib₂ j
      rw [hk₂] at hd₂
      have hor_bit₁ : (a₁.testBit j || b₁.testBit j) = true := by
        have := congrArg (fun n : ℕ ↦ n.testBit j) hor₁
        rw [Nat.testBit_lor, hq, Nat.testBit_two_pow_sub_one, decide_eq_true hj] at this
        exact this
      have hor_bit₂ : (a₂.testBit j || b₂.testBit j) = true := by
        have := congrArg (fun n : ℕ ↦ n.testBit j) hor₂
        rw [Nat.testBit_lor, hq, Nat.testBit_two_pow_sub_one, decide_eq_true hj] at this
        exact this
      have hia_bit₁ := inTwoShadow_iff_testBit.mp hia₁ j
      have hia_bit₂ := inTwoShadow_iff_testBit.mp hia₂ j
      cases hkbit : (b₁ - i₁).testBit j <;> rw [hkbit] at henc hd₁ hd₂
      · rw [ite_eq_right_iff.mpr fun h ↦ (Bool.false_ne_true h).elim] at henc
        have hb_eq : b₁.testBit j = b₂.testBit j := henc
        have ha₁_true : a₁.testBit j = true := by
          cases ha : a₁.testBit j
          · rw [ha, Bool.false_or] at hor_bit₁
            have hi₁_true : i₁.testBit j = true := by
              cases hi : i₁.testBit j
              · rw [hor_bit₁, hi] at hd₁
                simp at hd₁
              · rfl
            exact absurd (hia_bit₁ hi₁_true) (by simp [ha])
          · rfl
        have ha₂_true : a₂.testBit j = true := by
          cases ha : a₂.testBit j
          · rw [ha, Bool.false_or] at hor_bit₂
            have hi₂_true : i₂.testBit j = true := by
              cases hi : i₂.testBit j
              · rw [hor_bit₂, hi] at hd₂
                simp at hd₂
              · rfl
            exact absurd (hia_bit₂ hi₂_true) (by simp [ha])
          · rfl
        exact ⟨ha₁_true.trans ha₂_true.symm, hb_eq⟩
      · simp only [↓reduceIte] at henc
        have hb₁_true : b₁.testBit j = true := by
          cases hb : b₁.testBit j
          · cases hi : i₁.testBit j <;> simp [hb, hi] at hd₁
          · rfl
        have hb₂_true : b₂.testBit j = true := by
          cases hb : b₂.testBit j
          · cases hi : i₂.testBit j <;> simp [hb, hi] at hd₂
          · rfl
        exact ⟨henc, hb₁_true.trans hb₂_true.symm⟩
    have ha_eq : a₁ = a₂ := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < ℓ
      · exact (hbit_pair j hj).1
      · have hge : ℓ ≤ j := Nat.le_of_not_gt hj
        rw [hq] at ha₁ ha₂
        rw [Nat.testBit_lt_two_pow (ha₁.trans_le (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (ha₂.trans_le (Nat.pow_le_pow_right (by omega) hge))]
    have hb_eq : b₁ = b₂ := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < ℓ
      · exact (hbit_pair j hj).2
      · have hge : ℓ ≤ j := Nat.le_of_not_gt hj
        rw [hq] at hb₁ hb₂
        rw [Nat.testBit_lt_two_pow (hb₁.trans_le (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (hb₂.trans_le (Nat.pow_le_pow_right (by omega) hge))]
    exact Prod.ext ha_eq hb_eq
  calc
    #(fixedDiffBadPairs q k) ≤ Fintype.card (Fin ℓ → Bool) :=
      Finset.card_le_card_of_injOn encode (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 2 ^ ℓ := by simp
    _ = q := hq.symm

/-- Naive upper bound on the number of coset-bad exponent pairs $(a, b) \in \{0, \dots, q-1\}^2$
when $q = 2^\ell$ ($\ell \ge 1$) and $m \mid q - 1$ ($m \ge 1$): there are at most
$((q - 1) / m + 1) \cdot q$ bad pairs. -/
theorem card_cosetBadPairFinset_le {q m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hq : q = 2 ^ ℓ)
    (hm_pos : 1 ≤ m) (hm_dvd : m ∣ q - 1) :
    #(cosetBadPairFinset q m) ≤ ((q - 1) / m + 1) * q := by
  have hq_ge_two : 2 ≤ q := by
    rw [hq]
    simpa using Nat.pow_le_pow_right (by omega) hℓ
  have hq_sub_eq : q - 1 = ((q - 1) / m) * m := (Nat.div_mul_cancel hm_dvd).symm
  let mults : Finset ℕ := (Finset.range q).filter fun k ↦ m ∣ k
  have hsub : cosetBadPairFinset q m ⊆ mults.biUnion (fixedDiffBadPairs q) := by
    intro ⟨a, b⟩ hp
    rw [mem_cosetBadPairFinset_iff, isCosetBadPair_iff] at hp
    obtain ⟨ha, hb, _, _, hor, i, hmod, hsh⟩ := hp
    have hib : InTwoShadow i b := (inTwoShadow_land_iff.mp hsh).2
    have hle : i ≤ b := hib.le
    rw [Finset.mem_biUnion]
    refine ⟨b - i, ?_, ?_⟩
    · simp only [mults, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.modEq_iff_dvd' hle).mp hmod⟩
    · rw [mem_fixedDiffBadPairs_iff]
      exact ⟨ha, hb, hor, i, rfl, hsh⟩
  have hmults_sub : mults ⊆ (Finset.range ((q - 1) / m + 1)).image (· * m) := by
    intro k hk
    simp only [mults, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkq, c, rfl⟩ := hk
    rw [Finset.mem_image]
    refine ⟨c, Finset.mem_range.mpr ?_, mul_comm c m⟩
    have hc_mul : c * m ≤ ((q - 1) / m) * m := by
      rw [mul_comm c m, ← hq_sub_eq]
      exact Nat.le_sub_one_of_lt hkq
    have hc_le : c ≤ (q - 1) / m := Nat.le_of_mul_le_mul_right hc_mul hm_pos
    omega
  have hmults_card : #mults ≤ (q - 1) / m + 1 :=
    (Finset.card_le_card hmults_sub).trans
      ((Finset.card_image_le).trans (by simp))
  calc
    #(cosetBadPairFinset q m) ≤ #(mults.biUnion (fixedDiffBadPairs q)) :=
      Finset.card_le_card hsub
    _ ≤ ∑ k ∈ mults, #(fixedDiffBadPairs q k) := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ mults, q := Finset.sum_le_sum fun k _ ↦ card_fixedDiffBadPairs_le hq
    _ = #mults * q := by simp
    _ ≤ ((q - 1) / m + 1) * q := Nat.mul_le_mul_right q hmults_card

/-- For $q = 4$ and $m = 3$, there are exactly $7$ coset-bad exponent pairs in $\{0, 1, 2, 3\}^2$
(showing that the $+ 1$ term in `card_cosetBadPairFinset_le` is sharp, since
$((4 - 1) / 3 + 1) \cdot 4 = 8 > 7 > 4$). -/
theorem card_cosetBadPairFinset_four_three :
    #(cosetBadPairFinset 4 3) = 7 := by
  decide

end BadPairCounting

/-! ### 4. Block Characterization and Exact Count for Subfield-Index Cosets -/

section BlockCharacterizationAndExactCount

/-- Bit-block characterization of coset-bad pairs when $q = 2^{\ell' d}$ and
$m = (2^{\ell' d} - 1) / (2^{\ell'} - 1)$ with $\ell', d \ge 1$: $(a, b)$ is coset-bad if and
only if $a, b \le q - 1$, $a \vee b = q - 1$, and no residue class $j \bmod \ell'$ contains both a
block $r$ with $(a, b)$ bits $(0, 1)$ and a block $s$ with bits $(1, 0)$. -/
theorem isCosetBadPair_block_iff {ℓ' d q m a b : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d)
    (hq : q = 2 ^ (ℓ' * d)) (hm : m = (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)) :
    IsCosetBadPair q m a b ↔
      a ≤ q - 1 ∧ b ≤ q - 1 ∧ a ||| b = q - 1 ∧
        ∀ r < d, ∀ s < d, ∀ j < ℓ',
          ¬(b.testBit (r * ℓ' + j) = true ∧ a.testBit (s * ℓ' + j) = true ∧
            a.testBit (r * ℓ' + j) = false ∧ b.testBit (s * ℓ' + j) = false) := by
  have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_two_pow
  rw [isCosetBadPair_iff]
  constructor
  · rintro ⟨ha, hb, hor, i, hmod, hsh⟩
    refine ⟨ha, hb, hor, ?_⟩
    obtain ⟨hia, hib⟩ := inTwoShadow_land_iff.mp hsh
    have hle : i ≤ b := hib.le
    have hb_lt : b < 2 ^ (ℓ' * d) := by omega
    have hsub_lt : b - i < 2 ^ (ℓ' * d) := (Nat.sub_le b i).trans_lt hb_lt
    have hdvd : ((2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)) ∣ b - i := by
      rw [← hm]
      exact (Nat.modEq_iff_dvd' hle).mp hmod
    have hper := (dvd_div_two_pow_sub_one_iff_periodic_bits hd hsub_lt).mp hdvd
    intro r hr s hs j hj ⟨hbr, has, har, hbs⟩
    have heq_sub : (b - i).testBit (r * ℓ' + j) = (b - i).testBit (s * ℓ' + j) :=
      (hper r hr j hj).trans (hper s hs j hj).symm
    have heq_toNat := congrArg Bool.toNat heq_sub
    rw [testBit_sub_of_inTwoShadow hib, testBit_sub_of_inTwoShadow hib] at heq_toNat
    have hir : i.testBit (r * ℓ' + j) = false := by
      cases hi : i.testBit (r * ℓ' + j)
      · rfl
      · have := inTwoShadow_iff_testBit.mp hia (r * ℓ' + j) hi
        rw [har] at this
        contradiction
    have his : i.testBit (s * ℓ' + j) = false := by
      cases hi : i.testBit (s * ℓ' + j)
      · rfl
      · have := inTwoShadow_iff_testBit.mp hib (s * ℓ' + j) hi
        rw [hbs] at this
        contradiction
    rw [hbr, hir, hbs, his] at heq_toNat
    simp at heq_toNat
  · rintro ⟨ha, hb, hor, hblock⟩
    refine ⟨ha, hb, hor, ?_⟩
    let f : ℕ → Bool := fun k ↦
      if ∃ s < d, b.testBit (s * ℓ' + k % ℓ') = false then b.testBit k else false
    let i := natOfBits (ℓ' * d) f
    have hi_bit : ∀ k : ℕ, i.testBit k = if k < ℓ' * d then f k else false :=
      testBit_natOfBits (ℓ' * d) f
    have hib : InTwoShadow i b := by
      rw [inTwoShadow_iff_testBit]
      intro k hk
      rw [hi_bit] at hk
      split_ifs at hk with hklt
      dsimp only [f] at hk
      split_ifs at hk
      exact hk
    have hia : InTwoShadow i a := by
      rw [inTwoShadow_iff_testBit]
      intro k hk
      rw [hi_bit] at hk
      split_ifs at hk with hklt
      dsimp only [f] at hk
      split_ifs at hk with hex
      obtain ⟨s, hs, hbs⟩ := hex
      set r := k / ℓ'
      set j := k % ℓ'
      have hr : r < d := (Nat.div_lt_iff_lt_mul hℓ').mpr (by simpa [mul_comm] using hklt)
      have hj : j < ℓ' := Nat.mod_lt k hℓ'
      have hk_decomp : r * ℓ' + j = k := Nat.div_add_mod' k ℓ'
      have hbr : b.testBit (r * ℓ' + j) = true := hk_decomp ▸ hk
      have hs_lt : s * ℓ' + j < ℓ' * d := by
        calc
          s * ℓ' + j < s * ℓ' + ℓ' := Nat.add_lt_add_left hj _
          _ = (s + 1) * ℓ' := by ring
          _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' hs
          _ = ℓ' * d := mul_comm d ℓ'
      have has : a.testBit (s * ℓ' + j) = true := by
        have hor_s := congrArg (fun n : ℕ ↦ n.testBit (s * ℓ' + j)) hor
        rw [Nat.testBit_lor, hbs, Bool.or_false, hq, Nat.testBit_two_pow_sub_one,
          decide_eq_true hs_lt] at hor_s
        exact hor_s
      rw [← hk_decomp]
      cases har : a.testBit (r * ℓ' + j)
      · exact (hblock r hr s hs j hj ⟨hbr, has, har, hbs⟩).elim
      · rfl
    have hsh : InTwoShadow i (a &&& b) := inTwoShadow_land_iff.mpr ⟨hia, hib⟩
    refine ⟨i, ?_, hsh⟩
    have hle : i ≤ b := hib.le
    rw [Nat.modEq_iff_dvd' hle, hm]
    have hb_lt : b < 2 ^ (ℓ' * d) := by omega
    have hsub_lt : b - i < 2 ^ (ℓ' * d) := (Nat.sub_le b i).trans_lt hb_lt
    rw [dvd_div_two_pow_sub_one_iff_periodic_bits hd hsub_lt]
    intro r hr j hj
    have hrj_lt : r * ℓ' + j < ℓ' * d := by
      calc
        r * ℓ' + j < r * ℓ' + ℓ' := Nat.add_lt_add_left hj _
        _ = (r + 1) * ℓ' := by ring
        _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' hr
        _ = ℓ' * d := mul_comm d ℓ'
    have hj_lt : j < ℓ' * d := by
      have : 0 * ℓ' + j < ℓ' * d := by
        calc
          0 * ℓ' + j < 0 * ℓ' + ℓ' := Nat.add_lt_add_left hj _
          _ = 1 * ℓ' := by ring
          _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' hd
          _ = ℓ' * d := mul_comm d ℓ'
      simpa using this
    rw [testBit_sub_eq_and_not_of_inTwoShadow hib, testBit_sub_eq_and_not_of_inTwoShadow hib,
      hi_bit (r * ℓ' + j), hi_bit j,
      ite_eq_left_iff.mpr fun h ↦ (h hrj_lt).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hj_lt).elim]
    dsimp only [f]
    have hmod_rj : (r * ℓ' + j) % ℓ' = j := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
    have hmod_j : j % ℓ' = j := Nat.mod_eq_of_lt hj
    rw [hmod_rj, hmod_j]
    split_ifs with hex
    · simp
    · push Not at hex
      have hbr : b.testBit (r * ℓ' + j) = true := by
        cases hb : b.testBit (r * ℓ' + j)
        · exact (hex r hr hb).elim
        · rfl
      have hb0 : b.testBit (0 * ℓ' + j) = true := by
        cases hb : b.testBit (0 * ℓ' + j)
        · exact (hex 0 hd hb).elim
        · rfl
      simp only [zero_mul, zero_add] at hb0
      simp [hbr, hb0]

private def IsValidBlockColumn (d : ℕ) (col : Fin d → Bool × Bool) : Prop :=
  (∀ r : Fin d, (col r).1 || (col r).2 = true) ∧
    ¬((∃ r : Fin d, col r = (false, true)) ∧ (∃ s : Fin d, col s = (true, false)))

private instance instDecidableIsValidBlockColumn (d : ℕ) (col : Fin d → Bool × Bool) :
    Decidable (IsValidBlockColumn d col) := by
  unfold IsValidBlockColumn
  infer_instance

private lemma card_validBlockColumn (d : ℕ) :
    Fintype.card {col : Fin d → Bool × Bool // IsValidBlockColumn d col} = 2 ^ (d + 1) - 1 := by
  let S₁ : Finset (Fin d → Bool × Bool) :=
    Finset.univ.filter fun col ↦ ∀ r : Fin d, (col r).2 = true
  let S₂ : Finset (Fin d → Bool × Bool) :=
    Finset.univ.filter fun col ↦ ∀ r : Fin d, (col r).1 = true
  have hunion : S₁ ∪ S₂ = Finset.univ.filter (IsValidBlockColumn d) := by
    ext col
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      IsValidBlockColumn]
    constructor
    · rintro (h2 | h1)
      · refine ⟨fun r ↦ by simp [h2 r], ?_⟩
        rintro ⟨_, ⟨s, hs⟩⟩
        have := h2 s
        rw [hs] at this
        contradiction
      · refine ⟨fun r ↦ by simp [h1 r], ?_⟩
        rintro ⟨⟨r, hr⟩, _⟩
        have := h1 r
        rw [hr] at this
        contradiction
    · rintro ⟨hor, hno⟩
      by_cases hex : ∃ r : Fin d, col r = (false, true)
      · left
        intro s
        have hs_or := hor s
        have hs_ne : col s ≠ (true, false) := fun hs ↦ hno ⟨hex, ⟨s, hs⟩⟩
        rcases hcol : col s with ⟨a, b⟩
        rw [hcol] at hs_or hs_ne
        cases a <;> cases b <;> simp_all
      · right
        intro r
        have hr_or := hor r
        have hr_ne : col r ≠ (false, true) := fun hr ↦ hex ⟨r, hr⟩
        rcases hcol : col r with ⟨a, b⟩
        rw [hcol] at hr_or hr_ne
        cases a <;> cases b <;> simp_all
  have hinter : S₁ ∩ S₂ = {fun _ : Fin d ↦ (true, true)} := by
    ext col
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h2, h1⟩
      ext r
      · exact h1 r
      · exact h2 r
    · rintro rfl
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard_S₁ : #S₁ = 2 ^ d := by
    have hbij : #S₁ = Fintype.card (Fin d → Bool) := by
      refine Finset.card_bij (fun col _ r ↦ (col r).1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        ext r
        · exact congrFun heq r
        · exact (hc₁ r).trans (hc₂ r).symm
      · intro g _
        refine ⟨fun r ↦ (g r, true), ?_, rfl⟩
        simp [S₁]
    simpa using hbij
  have hcard_S₂ : #S₂ = 2 ^ d := by
    have hbij : #S₂ = Fintype.card (Fin d → Bool) := by
      refine Finset.card_bij (fun col _ r ↦ (col r).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        ext r
        · exact (hc₁ r).trans (hc₂ r).symm
        · exact congrFun heq r
      · intro g _
        refine ⟨fun r ↦ (true, g r), ?_, rfl⟩
        simp [S₂]
    simpa using hbij
  have hsum := Finset.card_union_add_card_inter S₁ S₂
  have h1 : #S₁ = 2 ^ d := by convert hcard_S₁
  have h2 : #S₂ = 2 ^ d := by convert hcard_S₂
  rw [hinter, Finset.card_singleton, h1] at hsum
  have hsum' : #(S₁ ∪ S₂) + 1 = 2 ^ d + 2 ^ d := by
    convert hsum using 2
    exact h2.symm
  rw [Fintype.card_subtype]
  have hcard_eq : #{x | IsValidBlockColumn d x} = #(S₁ ∪ S₂) := by
    congr 1
    exact hunion.symm
  have hpow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
  omega

/-- Exact count of coset-bad exponent pairs when $q = 2^{\ell' d}$ and
$m = (2^{\ell' d} - 1) / (2^{\ell'} - 1)$ with $\ell', d \ge 1$: there are exactly
$(2^{d + 1} - 1)^{\ell'}$ bad pairs. -/
theorem card_cosetBadPairFinset_block_eq {ℓ' d q m : ℕ} (hℓ' : 1 ≤ ℓ') (hd : 1 ≤ d)
    (hq : q = 2 ^ (ℓ' * d)) (hm : m = (2 ^ (ℓ' * d) - 1) / (2 ^ ℓ' - 1)) :
    #(cosetBadPairFinset q m) = (2 ^ (d + 1) - 1) ^ ℓ' := by
  have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_two_pow
  let Col := {col : Fin d → Bool × Bool // IsValidBlockColumn d col}
  let equiv : {p : ℕ × ℕ // p ∈ cosetBadPairFinset q m} ≃ (Fin ℓ' → Col) :=
    { toFun := fun ⟨⟨a, b⟩, hp⟩ j ↦
        ⟨fun r ↦ (a.testBit (r.1 * ℓ' + j.1), b.testBit (r.1 * ℓ' + j.1)), by
          rw [mem_cosetBadPairFinset_iff, isCosetBadPair_block_iff hℓ' hd hq hm] at hp
          obtain ⟨ha, hb, _, _, hor, hblock⟩ := hp
          refine ⟨fun r ↦ ?_, ?_⟩
          · have hrj_lt : r.1 * ℓ' + j.1 < ℓ' * d := by
              calc
                r.1 * ℓ' + j.1 < r.1 * ℓ' + ℓ' := Nat.add_lt_add_left j.2 _
                _ = (r.1 + 1) * ℓ' := by ring
                _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' r.2
                _ = ℓ' * d := mul_comm d ℓ'
            have hor_rj := congrArg (fun n : ℕ ↦ n.testBit (r.1 * ℓ' + j.1)) hor
            rw [Nat.testBit_lor, hq, Nat.testBit_two_pow_sub_one, decide_eq_true hrj_lt] at hor_rj
            exact hor_rj
          · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
            have hr1 := congrArg Prod.fst hr
            have hr2 := congrArg Prod.snd hr
            have hs1 := congrArg Prod.fst hs
            have hs2 := congrArg Prod.snd hs
            exact hblock r.1 r.2 s.1 s.2 j.1 j.2 ⟨hr2, hs1, hr1, hs2⟩⟩
      invFun := fun g ↦
        let fa : ℕ → Bool := fun k ↦
          if hk : k < ℓ' * d then
            (g ⟨k % ℓ', Nat.mod_lt k hℓ'⟩).1
              ⟨k / ℓ', (Nat.div_lt_iff_lt_mul hℓ').mpr (by simpa [mul_comm] using hk)⟩ |>.1
          else false
        let fb : ℕ → Bool := fun k ↦
          if hk : k < ℓ' * d then
            (g ⟨k % ℓ', Nat.mod_lt k hℓ'⟩).1
              ⟨k / ℓ', (Nat.div_lt_iff_lt_mul hℓ').mpr (by simpa [mul_comm] using hk)⟩ |>.2
          else false
        ⟨(natOfBits (ℓ' * d) fa, natOfBits (ℓ' * d) fb), by
          have ha_lt : natOfBits (ℓ' * d) fa < q := hq ▸ natOfBits_lt (ℓ' * d) fa
          have hb_lt : natOfBits (ℓ' * d) fb < q := hq ▸ natOfBits_lt (ℓ' * d) fb
          rw [mem_cosetBadPairFinset_iff, isCosetBadPair_block_iff hℓ' hd hq hm]
          refine ⟨ha_lt, hb_lt, Nat.le_sub_one_of_lt ha_lt, Nat.le_sub_one_of_lt hb_lt, ?_, ?_⟩
          · apply Nat.eq_of_testBit_eq
            intro k
            rw [Nat.testBit_lor, testBit_natOfBits, testBit_natOfBits, hq,
              Nat.testBit_two_pow_sub_one]
            by_cases hk : k < ℓ' * d
            · simp only [hk, ↓reduceIte, decide_true, fa, fb, dite_true]
              exact (g ⟨k % ℓ', Nat.mod_lt k hℓ'⟩).2.1
                ⟨k / ℓ', (Nat.div_lt_iff_lt_mul hℓ').mpr (by simpa [mul_comm] using hk)⟩
            · simp [hk]
          · intro r hr s hs j hj ⟨hbr, has, har, hbs⟩
            have hrj_lt : r * ℓ' + j < ℓ' * d := by
              calc
                r * ℓ' + j < r * ℓ' + ℓ' := Nat.add_lt_add_left hj _
                _ = (r + 1) * ℓ' := by ring
                _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' hr
                _ = ℓ' * d := mul_comm d ℓ'
            have hsj_lt : s * ℓ' + j < ℓ' * d := by
              calc
                s * ℓ' + j < s * ℓ' + ℓ' := Nat.add_lt_add_left hj _
                _ = (s + 1) * ℓ' := by ring
                _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' hs
                _ = ℓ' * d := mul_comm d ℓ'
            have hmod_rj : (r * ℓ' + j) % ℓ' = j := by
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
            have hdiv_rj : (r * ℓ' + j) / ℓ' = r := by
              rw [mul_comm r ℓ', Nat.mul_add_div hℓ', Nat.div_eq_of_lt hj, add_zero]
            have hmod_sj : (s * ℓ' + j) % ℓ' = j := by
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
            have hdiv_sj : (s * ℓ' + j) / ℓ' = s := by
              rw [mul_comm s ℓ', Nat.mul_add_div hℓ', Nat.div_eq_of_lt hj, add_zero]
            rw [testBit_natOfBits] at hbr har
            rw [testBit_natOfBits] at has hbs
            simp only [hrj_lt, ↓reduceIte, fa, fb, ↓reduceDIte] at hbr har
            simp only [hsj_lt, ↓reduceIte, fa, fb, ↓reduceDIte] at has hbs
            have hj_eq_r : (⟨(r * ℓ' + j) % ℓ', Nat.mod_lt _ hℓ'⟩ : Fin ℓ') = ⟨j, hj⟩ :=
              Fin.ext hmod_rj
            have hj_eq_s : (⟨(s * ℓ' + j) % ℓ', Nat.mod_lt _ hℓ'⟩ : Fin ℓ') = ⟨j, hj⟩ :=
              Fin.ext hmod_sj
            have hr_eq : (⟨(r * ℓ' + j) / ℓ', by omega⟩ : Fin d) = ⟨r, hr⟩ :=
              Fin.ext hdiv_rj
            have hs_eq : (⟨(s * ℓ' + j) / ℓ', by omega⟩ : Fin d) = ⟨s, hs⟩ :=
              Fin.ext hdiv_sj
            rw [hj_eq_r, hr_eq] at hbr har
            rw [hj_eq_s, hs_eq] at has hbs
            have hcol_r : (g ⟨j, hj⟩).1 ⟨r, hr⟩ = (false, true) := Prod.ext har hbr
            have hcol_s : (g ⟨j, hj⟩).1 ⟨s, hs⟩ = (true, false) := Prod.ext has hbs
            exact (g ⟨j, hj⟩).2.2 ⟨⟨⟨r, hr⟩, hcol_r⟩, ⟨⟨s, hs⟩, hcol_s⟩⟩⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hp⟩
        have hp' := mem_cosetBadPairFinset_iff.mp hp
        have ha_lt : a < 2 ^ (ℓ' * d) := hq ▸ hp'.1
        have hb_lt : b < 2 ^ (ℓ' * d) := hq ▸ hp'.2.1
        have ha_eq : natOfBits (ℓ' * d) a.testBit = a := (eq_natOfBits_of_lt ha_lt).symm
        have hb_eq : natOfBits (ℓ' * d) b.testBit = b := (eq_natOfBits_of_lt hb_lt).symm
        refine Subtype.ext (Prod.ext ?_ ?_)
        · dsimp only
          suffices hfun :
              (fun k ↦ if hk : k < ℓ' * d then a.testBit (k / ℓ' * ℓ' + k % ℓ') else false) =
                a.testBit by
            exact (congrArg (natOfBits (ℓ' * d)) hfun).trans ha_eq
          ext k
          split_ifs with hk
          · rw [Nat.div_add_mod' k ℓ']
          · exact (Nat.testBit_lt_two_pow
              (ha_lt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hk)))).symm
        · dsimp only
          suffices hfun :
              (fun k ↦ if hk : k < ℓ' * d then b.testBit (k / ℓ' * ℓ' + k % ℓ') else false) =
                b.testBit by
            exact (congrArg (natOfBits (ℓ' * d)) hfun).trans hb_eq
          ext k
          split_ifs with hk
          · rw [Nat.div_add_mod' k ℓ']
          · exact (Nat.testBit_lt_two_pow
              (hb_lt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hk)))).symm
      right_inv := by
        intro g
        ext j r
        · have hrj_lt : r.1 * ℓ' + j.1 < ℓ' * d := by
            calc
              r.1 * ℓ' + j.1 < r.1 * ℓ' + ℓ' := Nat.add_lt_add_left j.2 _
              _ = (r.1 + 1) * ℓ' := by ring
              _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' r.2
              _ = ℓ' * d := mul_comm d ℓ'
          have hmod_rj : (r.1 * ℓ' + j.1) % ℓ' = j.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
          have hdiv_rj : (r.1 * ℓ' + j.1) / ℓ' = r.1 := by
            rw [mul_comm r.1 ℓ', Nat.mul_add_div hℓ', Nat.div_eq_of_lt j.2, add_zero]
          dsimp only
          rw [testBit_natOfBits]
          simp only [hrj_lt, ↓reduceIte, ↓reduceDIte]
          have hj_eq : (⟨(r.1 * ℓ' + j.1) % ℓ', Nat.mod_lt _ hℓ'⟩ : Fin ℓ') = j :=
            Fin.ext hmod_rj
          have hr_eq : (⟨(r.1 * ℓ' + j.1) / ℓ', by omega⟩ : Fin d) = r :=
            Fin.ext hdiv_rj
          rw [hj_eq, hr_eq]
        · have hrj_lt : r.1 * ℓ' + j.1 < ℓ' * d := by
            calc
              r.1 * ℓ' + j.1 < r.1 * ℓ' + ℓ' := Nat.add_lt_add_left j.2 _
              _ = (r.1 + 1) * ℓ' := by ring
              _ ≤ d * ℓ' := Nat.mul_le_mul_right ℓ' r.2
              _ = ℓ' * d := mul_comm d ℓ'
          have hmod_rj : (r.1 * ℓ' + j.1) % ℓ' = j.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
          have hdiv_rj : (r.1 * ℓ' + j.1) / ℓ' = r.1 := by
            rw [mul_comm r.1 ℓ', Nat.mul_add_div hℓ', Nat.div_eq_of_lt j.2, add_zero]
          dsimp only
          rw [testBit_natOfBits]
          simp only [hrj_lt, ↓reduceIte, ↓reduceDIte]
          have hj_eq : (⟨(r.1 * ℓ' + j.1) % ℓ', Nat.mod_lt _ hℓ'⟩ : Fin ℓ') = j :=
            Fin.ext hmod_rj
          have hr_eq : (⟨(r.1 * ℓ' + j.1) / ℓ', by omega⟩ : Fin d) = r :=
            Fin.ext hdiv_rj
          rw [hj_eq, hr_eq] }
  rw [← Fintype.card_coe (cosetBadPairFinset q m), Fintype.card_congr equiv,
    Fintype.card_fun, Fintype.card_fin, card_validBlockColumn d]

end BlockCharacterizationAndExactCount

/-! ### 5. Dyadic-Rational Subgroup Divisor and Growth Bounds -/

section DyadicRationalSubgroup

/-- The product $\prod_{i < b,\, a_i = 1} (2^{2^i n} + 1)$ used to construct multiplicative
subgroups of $\mathbb{F}_{2^{2^b n}}^\times$ of order $\Theta(2^{a n})$ for dyadic-rational
disjoint-repair-group parameters. -/
def dyadicFactorProd (a b n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range b).filter (fun i ↦ a.testBit i = true), (2 ^ (2 ^ i * n) + 1)

/-- Definitional formula for `dyadicFactorProd`. -/
theorem dyadicFactorProd_def (a b n : ℕ) :
    dyadicFactorProd a b n =
      ∏ i ∈ (Finset.range b).filter (fun i ↦ a.testBit i = true), (2 ^ (2 ^ i * n) + 1) :=
  (rfl)

private lemma two_pow_sub_one_mul_prod_range (b n : ℕ) :
    (2 ^ n - 1) * (∏ i ∈ Finset.range b, (2 ^ (2 ^ i * n) + 1)) = 2 ^ (2 ^ b * n) - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    set X := 2 ^ (2 ^ b * n)
    have hX : 1 ≤ X := Nat.one_le_two_pow
    have hX2 : X * X = 2 ^ (2 ^ (b + 1) * n) := by
      dsimp only [X]
      rw [← pow_add, pow_succ]
      congr 1
      ring
    calc
      (X - 1) * (X + 1) = (X - 1) * X + (X - 1) := by ring
      _ = (X * X - X) + (X - 1) := by rw [Nat.sub_mul, one_mul]
      _ = X * X - 1 := by
        have hle : X ≤ X * X := Nat.le_mul_self X
        omega
      _ = 2 ^ (2 ^ (b + 1) * n) - 1 := by rw [hX2]

/-- For any $a, b, n \in \mathbb{N}$, the dyadic factor product
$\prod_{i < b,\, a_i = 1} (2^{2^i n} + 1)$ divides $2^{2^b n} - 1$. -/
theorem dyadicFactorProd_dvd_two_pow_sub_one (a b n : ℕ) :
    dyadicFactorProd a b n ∣ 2 ^ (2 ^ b * n) - 1 := by
  rw [dyadicFactorProd_def, ← two_pow_sub_one_mul_prod_range b n]
  exact dvd_mul_of_dvd_right
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) _

private lemma sum_two_pow_filter_testBit {a b : ℕ} (ha : a < 2 ^ b) :
    ∑ i ∈ (Finset.range b).filter (fun i ↦ a.testBit i = true), 2 ^ i = a := by
  have hpart :=
    Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun i ↦ a.testBit i = true)
      (fun i ↦ (a.testBit i).toNat * 2 ^ i)
  have hzero :
      ∑ i ∈ (Finset.range b).filter (fun i ↦ ¬a.testBit i = true),
        (a.testBit i).toNat * 2 ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Bool.not_eq_true] at hi
    simp [hi.2]
  rw [hzero, add_zero] at hpart
  have hcongr :
      ∑ i ∈ (Finset.range b).filter (fun i ↦ a.testBit i = true), 2 ^ i =
        ∑ i ∈ (Finset.range b).filter (fun i ↦ a.testBit i = true),
          (a.testBit i).toNat * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi
    simp [hi.2]
  rw [hcongr, hpart]
  exact (eq_natOfBits_of_lt ha).symm

/-- Lower bound on the dyadic factor product: for $a < 2^b$,
$2^{a n} \le \prod_{i < b,\, a_i = 1} (2^{2^i n} + 1)$. -/
theorem pow_mul_le_dyadicFactorProd {a b n : ℕ} (ha : a < 2 ^ b) :
    2 ^ (a * n) ≤ dyadicFactorProd a b n := by
  rw [dyadicFactorProd_def]
  let S := (Finset.range b).filter (fun i ↦ a.testBit i = true)
  calc
    2 ^ (a * n) = 2 ^ ((∑ i ∈ S, 2 ^ i) * n) := by rw [sum_two_pow_filter_testBit ha]
    _ = 2 ^ (∑ i ∈ S, 2 ^ i * n) := by rw [Finset.sum_mul]
    _ = ∏ i ∈ S, 2 ^ (2 ^ i * n) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]
    _ ≤ ∏ i ∈ S, (2 ^ (2 ^ i * n) + 1) :=
      Finset.prod_le_prod fun _ _ ↦ Nat.le_succ _

/-- Upper bound on the dyadic factor product: for $a < 2^b$,
$\prod_{i < b,\, a_i = 1} (2^{2^i n} + 1) \le 2^b \cdot 2^{a n}$. -/
theorem dyadicFactorProd_le_two_pow_mul {a b n : ℕ} (ha : a < 2 ^ b) :
    dyadicFactorProd a b n ≤ 2 ^ b * 2 ^ (a * n) := by
  rw [dyadicFactorProd_def]
  let S := (Finset.range b).filter (fun i ↦ a.testBit i = true)
  have hcard : #S ≤ b :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hprod_bound :
      ∏ i ∈ S, (2 ^ (2 ^ i * n) + 1) ≤ ∏ i ∈ S, (2 * 2 ^ (2 ^ i * n)) := by
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have h1 : 1 ≤ 2 ^ (2 ^ i * n) := Nat.one_le_two_pow
    omega
  have hprod_split :
      ∏ i ∈ S, (2 * 2 ^ (2 ^ i * n)) = 2 ^ #S * 2 ^ (a * n) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    calc
      ∏ i ∈ S, 2 ^ (2 ^ i * n) = 2 ^ (∑ i ∈ S, 2 ^ i * n) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]
      _ = 2 ^ ((∑ i ∈ S, 2 ^ i) * n) := by rw [Finset.sum_mul]
      _ = 2 ^ (a * n) := by rw [sum_two_pow_filter_testBit ha]
  calc
    ∏ i ∈ S, (2 ^ (2 ^ i * n) + 1) ≤ 2 ^ #S * 2 ^ (a * n) :=
      hprod_bound.trans_eq hprod_split
    _ ≤ 2 ^ b * 2 ^ (a * n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hcard)

/-- Additive-exponent form of the upper bound on `dyadicFactorProd`:
for $a < 2^b$, $\mathrm{dyadicFactorProd}\,a\,b\,n \le 2^{a n + b}$. -/
theorem dyadicFactorProd_le_two_pow_add {a b n : ℕ} (ha : a < 2 ^ b) :
    dyadicFactorProd a b n ≤ 2 ^ (a * n + b) := by
  rw [pow_add, mul_comm (2 ^ (a * n)) (2 ^ b)]
  exact dyadicFactorProd_le_two_pow_mul ha

/-- Upper bound on the quotient $(2^{2^b n} - 1) / \mathrm{dyadicFactorProd}\,a\,b\,n$ for
$a < 2^b$: the coset count is at most $2^{(2^b - a) n}$. -/
theorem div_dyadicFactorProd_le {a b n : ℕ} (ha : a < 2 ^ b) :
    (2 ^ (2 ^ b * n) - 1) / dyadicFactorProd a b n ≤ 2 ^ ((2 ^ b - a) * n) := by
  have hpos : 0 < 2 ^ (a * n) := Nat.two_pow_pos _
  have hpow : 2 ^ ((2 ^ b - a) * n) * 2 ^ (a * n) = 2 ^ (2 ^ b * n) := by
    rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel ha.le]
  calc
    (2 ^ (2 ^ b * n) - 1) / dyadicFactorProd a b n ≤
        (2 ^ (2 ^ b * n) - 1) / 2 ^ (a * n) :=
      Nat.div_le_div_left (pow_mul_le_dyadicFactorProd ha) hpos
    _ ≤ 2 ^ (2 ^ b * n) / 2 ^ (a * n) :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    _ = 2 ^ ((2 ^ b - a) * n) := by
      rw [← hpow, Nat.mul_div_cancel _ hpos]

private def bitCount (N x : ℕ) : ℕ :=
  #((Finset.range N).filter fun i ↦ x.testBit i = true)

private def popcount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + popcount (n / 2)

private lemma popcount_zero : popcount 0 = 0 := by
  rw [popcount]
  simp

private lemma popcount_eq_mod_add_div {n : ℕ} (hn : n ≠ 0) :
    popcount n = n % 2 + popcount (n / 2) := by
  rw [popcount, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]

private lemma popcount_succ_le (n : ℕ) : popcount (n + 1) ≤ popcount n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [popcount]
    · rw [popcount_eq_mod_add_div (Nat.succ_ne_zero n), popcount_eq_mod_add_div hn0]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have hm : (n + 1) % 2 = 1 := by omega
        have hd : (n + 1) / 2 = n / 2 := by omega
        rw [h0, hm, hd]
        omega
      · have hm : (n + 1) % 2 = 0 := by omega
        have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
        rw [h1, hm, hd]
        have hih := ih (n / 2) hlt
        omega

private lemma popcount_add_le (x y : ℕ) : popcount (x + y) ≤ popcount x + popcount y := by
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | ind s ih =>
    subst h
    by_cases hx0 : x = 0
    · subst hx0; simp [popcount_zero]
    · by_cases hy0 : y = 0
      · subst hy0; simp [popcount_zero]
      · have hxy0 : x + y ≠ 0 := by omega
        rw [popcount_eq_mod_add_div hxy0, popcount_eq_mod_add_div hx0, popcount_eq_mod_add_div hy0]
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy
        · have hm : (x + y) % 2 = 0 := by omega
          have hd : (x + y) / 2 = x / 2 + y / 2 := by omega
          have hlt : x / 2 + y / 2 < x + y := by omega
          rw [hx, hy, hm, hd]
          have hih := ih _ hlt (x / 2) (y / 2) rfl
          omega
        · have hm : (x + y) % 2 = 1 := by omega
          have hd : (x + y) / 2 = x / 2 + y / 2 := by omega
          have hlt : x / 2 + y / 2 < x + y := by omega
          rw [hx, hy, hm, hd]
          have hih := ih _ hlt (x / 2) (y / 2) rfl
          omega
        · have hm : (x + y) % 2 = 1 := by omega
          have hd : (x + y) / 2 = x / 2 + y / 2 := by omega
          have hlt : x / 2 + y / 2 < x + y := by omega
          rw [hx, hy, hm, hd]
          have hih := ih _ hlt (x / 2) (y / 2) rfl
          omega
        · have hm : (x + y) % 2 = 0 := by omega
          have hd : (x + y) / 2 = x / 2 + y / 2 + 1 := by omega
          have hlt : x / 2 + y / 2 < x + y := by omega
          rw [hx, hy, hm, hd]
          have h1 := popcount_succ_le (x / 2 + y / 2)
          have hih := ih _ hlt (x / 2) (y / 2) rfl
          omega

private lemma popcount_mul_two (x : ℕ) : popcount (x * 2) = popcount x := by
  by_cases hx : x = 0
  · subst hx; simp [popcount_zero]
  · rw [popcount_eq_mod_add_div (by omega : x * 2 ≠ 0)]
    have hm : x * 2 % 2 = 0 := by omega
    have hd : x * 2 / 2 = x := by omega
    rw [hm, hd, zero_add]

private lemma popcount_mul_two_pow (x j : ℕ) : popcount (x * 2 ^ j) = popcount x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, popcount_mul_two, ih]

private lemma bitCount_eq_popcount {ℓ x : ℕ} (hx : x < 2 ^ ℓ) : bitCount ℓ x = popcount x := by
  induction ℓ generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    simp [bitCount, popcount_zero]
  | succ ℓ ih =>
    by_cases hx0 : x = 0
    · subst hx0
      simp [bitCount, popcount_zero]
    · have hdiv_lt : x / 2 < 2 ^ ℓ := by
        have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := by rw [pow_succ]
        omega
      have hpart :
          ((Finset.range (ℓ + 1)).filter fun i ↦ x.testBit i = true) =
            (if x.testBit 0 = true then {0} else ∅) ∪
              ((Finset.range ℓ).filter fun i ↦ (x / 2).testBit i = true).image Nat.succ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases k with
        | zero =>
          simp only [Nat.zero_lt_succ, true_and, Nat.succ_ne_zero, and_false, exists_false,
            or_false]
          by_cases h0 : x.testBit 0 = true <;> simp [h0]
        | succ k =>
          have hbit : x.testBit (k + 1) = (x / 2).testBit k := Nat.testBit_succ x k
          have hnot0 : (k + 1) ∉ (if x.testBit 0 = true then ({0} : Finset ℕ) else ∅) := by
            split_ifs <;> simp
          simp only [hnot0, false_or, Nat.succ_lt_succ_iff, Nat.succ_inj, exists_eq_right, hbit]
      have hdisj :
          Disjoint (if x.testBit 0 = true then ({0} : Finset ℕ) else ∅)
            (((Finset.range ℓ).filter fun i ↦ (x / 2).testBit i = true).image Nat.succ) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
        split_ifs at ha <;> simp at ha
      have h0_eq : (if x.testBit 0 = true then (1 : ℕ) else 0) = x % 2 := by
        rw [testBit_eq_decide_mod_two]
        simp only [pow_zero, Nat.div_one, decide_eq_true_eq]
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      rw [bitCount, hpart, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Nat.succ_injective, ← bitCount, ih hdiv_lt,
        popcount_eq_mod_add_div hx0]
      have hcard0 : #(if x.testBit 0 = true then ({0} : Finset ℕ) else ∅) = x % 2 := by
        rw [← h0_eq]
        split_ifs <;> simp
      rw [hcard0]

private lemma popcount_prod_two_pow_add_one_le (S : Finset ℕ) (n : ℕ) :
    popcount (∏ i ∈ S, (2 ^ (2 ^ i * n) + 1)) ≤ 2 ^ #S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [popcount]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    set P := ∏ i ∈ s, (2 ^ (2 ^ i * n) + 1)
    have hmul : (2 ^ (2 ^ x * n) + 1) * P = P * 2 ^ (2 ^ x * n) + P := by ring
    rw [hmul]
    calc
      popcount (P * 2 ^ (2 ^ x * n) + P) ≤ popcount (P * 2 ^ (2 ^ x * n)) + popcount P :=
        popcount_add_le _ _
      _ = popcount P + popcount P := by rw [popcount_mul_two_pow]
      _ = 2 * popcount P := by ring
      _ ≤ 2 * 2 ^ #s := Nat.mul_le_mul_left 2 ih

private lemma popcount_dyadicFactorProd_le (a b n : ℕ) :
    popcount (dyadicFactorProd a b n) ≤ 2 ^ b := by
  rw [dyadicFactorProd_def]
  have hcard : #((Finset.range b).filter fun i ↦ a.testBit i = true) ≤ b :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact (popcount_prod_two_pow_add_one_le _ n).trans (Nat.pow_le_pow_right (by omega) hcard)

private lemma card_fixedDiffBadPairs_inter_zero_ge {q ℓ k : ℕ}
    (hq : q = 2 ^ ℓ) (hk : k < 2 ^ ℓ) :
    2 ^ (ℓ - bitCount ℓ k) ≤ #(fixedDiffBadPairs q k ∩ fixedDiffBadPairs q 0) := by
  classical
  let Z : Finset ℕ := (Finset.range ℓ).filter fun i ↦ k.testBit i = false
  have hZ_card : #Z = ℓ - bitCount ℓ k := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range ℓ)
      (p := fun i ↦ k.testBit i = true)
    have hnot : ((Finset.range ℓ).filter fun i ↦ ¬k.testBit i = true) = Z := by
      ext i
      simp [Z]
    rw [Finset.card_range, hnot] at hsum
    change bitCount ℓ k + #Z = ℓ at hsum
    omega
  let mkPair : Finset ℕ → ℕ × ℕ := fun S ↦
    (q - 1, natOfBits ℓ fun i ↦ k.testBit i || decide (i ∈ S))
  have hmaps : ∀ S ∈ Z.powerset, mkPair S ∈ fixedDiffBadPairs q k ∩ fixedDiffBadPairs q 0 := by
    intro S hS
    set b := natOfBits ℓ fun i ↦ k.testBit i || decide (i ∈ S)
    have hb_lt : b < 2 ^ ℓ := natOfBits_lt ℓ _
    have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_two_pow
    have hq1_lt : q - 1 < q := by omega
    have hsh_b : InTwoShadow b (q - 1) := hq ▸ inTwoShadow_two_pow_sub_one hb_lt
    have hor : (q - 1) ||| b = q - 1 := by
      rw [Nat.lor_comm]
      exact inTwoShadow_iff_lor_eq_right.mp hsh_b
    have hand : (q - 1) &&& b = b := by
      rw [Nat.land_comm]
      exact inTwoShadow_iff_land_eq_left.mp hsh_b
    have hk_sh : InTwoShadow k b := by
      rw [inTwoShadow_iff_testBit]
      intro i hi
      have hi_lt : i < ℓ := by
        by_contra hge
        have hfalse := Nat.testBit_lt_two_pow
          (hk.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hge)))
        rw [hi] at hfalse
        contradiction
      rw [testBit_natOfBits, ite_eq_left_iff.mpr fun h ↦ (h hi_lt).elim, hi, Bool.true_or]
    have hsub_sh : InTwoShadow (b - k) b := by
      rw [inTwoShadow_iff_testBit]
      intro i hi
      rw [testBit_sub_eq_and_not_of_inTwoShadow hk_sh, Bool.and_eq_true] at hi
      exact hi.1
    rw [Finset.mem_inter, mem_fixedDiffBadPairs_iff, mem_fixedDiffBadPairs_iff]
    refine ⟨⟨hq1_lt, hq ▸ hb_lt, hor, b - k, ?_, hand ▸ hsub_sh⟩,
      ⟨hq1_lt, hq ▸ hb_lt, hor, b, Nat.sub_self b, hand ▸ inTwoShadow_refl b⟩⟩
    exact Nat.sub_sub_self hk_sh.le
  have hinj : Set.InjOn mkPair (Z.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hbEq :
        natOfBits ℓ (fun i ↦ k.testBit i || decide (i ∈ S₁)) =
          natOfBits ℓ (fun i ↦ k.testBit i || decide (i ∈ S₂)) := congrArg Prod.snd hEq
    have hS₁_sub : S₁ ⊆ Z := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁)
    have hS₂_sub : S₂ ⊆ Z := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂)
    ext i
    by_cases hiZ : i ∈ Z
    · have hi_lt : i < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hiZ).1
      have hk_false : k.testBit i = false := (Finset.mem_filter.mp hiZ).2
      have hbit := congrArg (fun n : ℕ ↦ n.testBit i) hbEq
      rw [testBit_natOfBits, testBit_natOfBits,
        ite_eq_left_iff.mpr fun h ↦ (h hi_lt).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hi_lt).elim, hk_false,
        Bool.false_or, Bool.false_or] at hbit
      exact decide_eq_decide.mp hbit
    · exact ⟨fun h ↦ (hiZ (hS₁_sub h)).elim, fun h ↦ (hiZ (hS₂_sub h)).elim⟩
  calc
    2 ^ (ℓ - bitCount ℓ k) = 2 ^ #Z := by rw [hZ_card]
    _ = #Z.powerset := (Finset.card_powerset Z).symm
    _ ≤ #(fixedDiffBadPairs q k ∩ fixedDiffBadPairs q 0) :=
      Finset.card_le_card_of_injOn mkPair (fun S hS ↦ hmaps S hS) hinj

private lemma card_cosetBadPairFinset_le_mul_of_popcount {q m ℓ W : ℕ}
    (hq : q = 2 ^ ℓ) (hm_pos : 1 ≤ m) (hm_dvd : m ∣ q - 1)
    (hW_le : W ≤ ℓ) (hpop : popcount m ≤ W) (ht_ge : 2 ^ (2 ^ W - 1) ≤ (q - 1) / m) :
    #(cosetBadPairFinset q m) ≤ ((q - 1) / m) * q := by
  classical
  set t := (q - 1) / m
  have hq_sub_eq : q - 1 = t * m := (Nat.div_mul_cancel hm_dvd).symm
  have hsub :
      cosetBadPairFinset q m ⊆
        fixedDiffBadPairs q 0 ∪
          (Finset.Icc 1 t).biUnion fun c ↦ fixedDiffBadPairs q (c * m) \ fixedDiffBadPairs q 0 := by
    intro ⟨a, b⟩ hp
    rw [mem_cosetBadPairFinset_iff, isCosetBadPair_iff] at hp
    obtain ⟨ha, hb, _, _, hor, i, hmod, hsh⟩ := hp
    have hib : InTwoShadow i b := (inTwoShadow_land_iff.mp hsh).2
    obtain ⟨c, hc_eq⟩ := (Nat.modEq_iff_dvd' hib.le).mp hmod
    have hcm : b - i = c * m := by rw [hc_eq, mul_comm]
    have hp_cm : (a, b) ∈ fixedDiffBadPairs q (c * m) :=
      mem_fixedDiffBadPairs_iff.mpr ⟨ha, hb, hor, i, hcm, hsh⟩
    rw [Finset.mem_union]
    by_cases h0 : (a, b) ∈ fixedDiffBadPairs q 0
    · exact Or.inl h0
    · right
      rw [Finset.mem_biUnion]
      have hc_ne : c ≠ 0 := by
        intro hc0
        subst hc0
        simp only [zero_mul] at hp_cm
        exact h0 hp_cm
      have hc_le : c ≤ t := by
        have hcm_le : c * m ≤ t * m := by
          rw [← hq_sub_eq, ← hcm]
          omega
        exact Nat.le_of_mul_le_mul_right hcm_le hm_pos
      refine ⟨c, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hc_ne, hc_le⟩,
        Finset.mem_sdiff.mpr ⟨hp_cm, h0⟩⟩
  have hcard_union :
      #(cosetBadPairFinset q m) ≤
        #(fixedDiffBadPairs q 0) +
          ∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m) \ fixedDiffBadPairs q 0) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum_split :
      (∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m) \ fixedDiffBadPairs q 0)) +
          (∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m) ∩ fixedDiffBadPairs q 0)) ≤
        t * q := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ c ∈ Finset.Icc 1 t,
          (#(fixedDiffBadPairs q (c * m) \ fixedDiffBadPairs q 0) +
            #(fixedDiffBadPairs q (c * m) ∩ fixedDiffBadPairs q 0))
          = ∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m)) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.card_sdiff_add_card_inter]
      _ ≤ ∑ _c ∈ Finset.Icc 1 t, q := Finset.sum_le_sum fun c _ ↦ card_fixedDiffBadPairs_le hq
      _ = t * q := by simp
  have hinter_ge :
      q ≤ ∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m) ∩ fixedDiffBadPairs q 0) := by
    have hpow_mem : ∀ j ∈ Finset.range (2 ^ W), 2 ^ j ∈ Finset.Icc 1 t := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, ?_⟩
      exact (Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt hj)).trans ht_ge
    have hsum_sub :
        ∑ j ∈ Finset.range (2 ^ W), #(fixedDiffBadPairs q (2 ^ j * m) ∩ fixedDiffBadPairs q 0) ≤
          ∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m) ∩ fixedDiffBadPairs q 0) := by
      rw [← Finset.sum_image (f := fun c ↦ #(fixedDiffBadPairs q (c * m) ∩ fixedDiffBadPairs q 0))
        (g := fun j : ℕ ↦ 2 ^ j) (fun _ _ _ _ h ↦ Nat.pow_right_injective (by decide) h)]
      exact Finset.sum_le_sum_of_subset fun c hc ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        exact hpow_mem j hj
    have hterm_ge :
        ∀ j ∈ Finset.range (2 ^ W),
          2 ^ (ℓ - W) ≤ #(fixedDiffBadPairs q (2 ^ j * m) ∩ fixedDiffBadPairs q 0) := by
      intro j hj
      have hj_le : 2 ^ j ≤ t := (Finset.mem_Icc.mp (hpow_mem j hj)).2
      have hjm_lt : 2 ^ j * m < 2 ^ ℓ := by
        have hle : 2 ^ j * m ≤ t * m := Nat.mul_le_mul_right m hj_le
        have hq_pos : 1 ≤ q := hq ▸ Nat.one_le_two_pow
        omega
      have hbc_le : bitCount ℓ (2 ^ j * m) ≤ W := by
        rw [bitCount_eq_popcount hjm_lt, mul_comm (2 ^ j) m, popcount_mul_two_pow]
        exact hpop
      have hexp_le : ℓ - W ≤ ℓ - bitCount ℓ (2 ^ j * m) := Nat.sub_le_sub_left hbc_le ℓ
      exact (Nat.pow_le_pow_right (by omega) hexp_le).trans
        (card_fixedDiffBadPairs_inter_zero_ge hq hjm_lt)
    calc
      q = 2 ^ ℓ := hq
      _ = 2 ^ W * 2 ^ (ℓ - W) := by rw [← pow_add, Nat.add_sub_of_le hW_le]
      _ = ∑ _j ∈ Finset.range (2 ^ W), 2 ^ (ℓ - W) := by simp
      _ ≤ ∑ j ∈ Finset.range (2 ^ W),
            #(fixedDiffBadPairs q (2 ^ j * m) ∩ fixedDiffBadPairs q 0) :=
        Finset.sum_le_sum hterm_ge
      _ ≤ ∑ c ∈ Finset.Icc 1 t, #(fixedDiffBadPairs q (c * m) ∩ fixedDiffBadPairs q 0) := hsum_sub
  have h0_le : #(fixedDiffBadPairs q 0) ≤ q := card_fixedDiffBadPairs_le hq
  omega

/-- Refined bad-pair upper bound for dyadic factor subgroups: for $a < 2^b$, $n \ge 1$,
$q = 2^{2^b n}$, $m = \mathrm{dyadicFactorProd}\,a\,b\,n$, and $t = (q - 1) / m$, once
$2^{2^{2^b} - 1} \le t$, the overlap among the fixed-difference slices $F(2^j m)$ and $F(0)$
compensates for the $+ 1$ boundary slice, yielding $\#(\mathrm{cosetBadPairFinset}\,q\,m) \le t q$.
-/
theorem card_cosetBadPairFinset_dyadic_le {a b n : ℕ} (hn : 1 ≤ n)
    (ht_ge : 2 ^ (2 ^ (2 ^ b) - 1) ≤ (2 ^ (2 ^ b * n) - 1) / dyadicFactorProd a b n) :
    #(cosetBadPairFinset (2 ^ (2 ^ b * n)) (dyadicFactorProd a b n)) ≤
      ((2 ^ (2 ^ b * n) - 1) / dyadicFactorProd a b n) * 2 ^ (2 ^ b * n) := by
  have hm_pos : 1 ≤ dyadicFactorProd a b n := by
    rw [dyadicFactorProd_def]
    exact Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _
  have hW_le : 2 ^ b ≤ 2 ^ b * n := Nat.le_mul_of_pos_right (2 ^ b) hn
  exact card_cosetBadPairFinset_le_mul_of_popcount rfl hm_pos
    (dyadicFactorProd_dvd_two_pow_sub_one a b n) hW_le (popcount_dyadicFactorProd_le a b n) ht_ge

end DyadicRationalSubgroup

end Papers.arxiv_2011_12435

