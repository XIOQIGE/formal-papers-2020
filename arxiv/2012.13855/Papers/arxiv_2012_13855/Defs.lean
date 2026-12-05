module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Barai, Anuradha S. Garge, "Trace and
   discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices",
   arXiv:2012.13855, https://arxiv.org/abs/2012.13855. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PowerSum.KatreGarge
public import PaperLib.LinearAlgebra.Matrix.PowerSum.RichmanPrime
public import PaperLib.NumberTheory.NumberField.OrderPowerResidue

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Shared Definitions, Section 1 Background, and Section 2 Matrix Power Formulas (`arXiv:2012.13855`)

This module formalizes the shared trace-residue sets and subgroups, all Section 1 cited
background theorems, and Section 2's explicit formulas for the $n$-th power and trace of a
$2 \times 2$ matrix over a commutative ring $R$ from Rakesh Barai and Anuradha S. Garge,
*Trace and discriminant criteria for a matrix to be a sum of sixth and eighth powers of matrices*,
`arXiv:2012.13855`.

## Main declarations

* `Papers.arxiv_2012_13855.sixthTraceModSet`: the set
  $S = \{x_0^6 - 2x_1^3 + 3x_2^2 \pmod{6R} : x_0, x_1, x_2 \in R\} \subseteq R / 6R$.
* `Papers.arxiv_2012_13855.eighthTraceModSet`: the set
  $S_1 = \{x_0^8 + 2x_1^4 + 4x_2^2 \pmod{8R} : x_0, x_1, x_2 \in R\} \subseteq R / 8R$.
* `Papers.arxiv_2012_13855.vaserstein_mem_powerSumAddSubmonoid_two`: Vaserstein's trace
  criterion for sums of squares ($n \ge 2$).
* `Papers.arxiv_2012_13855.richman_tfae_powerSum` and
  `Papers.arxiv_2012_13855.richman_tfae_powerSum_prime`: Richman's seven-power and prime
  five-power theorems ($n \ge k \ge 2$).
* `Papers.arxiv_2012_13855.katre_khule_forall_mem_powerSum_iff`: the Katre--Khule discriminant
  criterion for an order in a number field when $n \ge k \ge 2$.
* `Papers.arxiv_2012_13855.katre_garge_tfae_powerSum` and
  `Papers.arxiv_2012_13855.katre_garge_forall_mem_powerSum_of_le`: the Katre--Garge
  generalized trace criteria and size monotonicity.
* `Papers.arxiv_2012_13855.katre_garge_trace_criteria_23457` and
  `Papers.arxiv_2012_13855.katre_garge_discr_criteria_23457`: the Katre--Garge trace and
  discriminant criteria for $k \in \{2, 3, 4, 5, 7\}$ (with $n \ge 2$; see
  `README.md#formalization-notes` for
  $n = 1$).
* `Papers.arxiv_2012_13855.mclaughlin_pow_fin_two` and
  `Papers.arxiv_2012_13855.trace_pow_fin_two`: Mc Laughlin's $A^n$ entrywise formula and
  trace formula for $2 \times 2$ matrices.

## Source correspondence

From `main.tex`:

* Section 1, Theorem 1.1 (`main.tex:85-88`, Vaserstein):
  `vaserstein_mem_powerSumAddSubmonoid_two`,
  `vaserstein_mem_powerSumAddSubmonoid_two_iff_sum_sq`.
* Section 1, Theorem 1.2 (, `main.tex:92-102`, Richman):
  `richman_tfae_powerSum`, `richman_tfae_powerSum_prime`.
* Section 1, Theorem 1.3 (, `main.tex:106-108`, Katre--Khule):
  `katre_khule_forall_mem_powerSum_iff`.
* Section 1, Theorem 1.4 (, `main.tex:111-120`, Katre--Garge):
  `katre_garge_tfae_powerSum`.
* Section 1, Theorem 1.5 (, `main.tex:123-126`, Katre--Garge):
  `katre_garge_forall_mem_powerSum_of_le`.
* Section 1, Theorem 1.7 (, `main.tex:136-141`, Katre--Garge):
  `katre_garge_trace_criteria_23457` (adding $n \ge 2$).
* Section 1, Theorem 1.8 (, `main.tex:143-147`, Katre--Garge):
  `katre_garge_discr_criteria_23457` (adding $n \ge 2$).
* Section 2, Theorem 2.1 (, `main.tex:180-186`, Mc Laughlin):
  `mclaughlin_pow_fin_two`.
* Section 2, Corollary 2.2 (, `main.tex:188-213`):
  `trace_pow_fin_two`.

## Formalization Notes

* Theorems  (`main.tex:136-141`) and
  (`main.tex:143-147`) omit the matrix-size lower bound $n \ge 2$, which is required since
  $1 \times 1$ matrices do not satisfy either criterion in general; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_13855

open BigOperators Finset Matrix TauCeti.GlobalNumberFields

section TraceSets

/-- The sixth-power trace residue set in `R ⧸ Ideal.span {(6 : R)}`:
`S = {x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2 (mod 6R) : x₀, x₁, x₂ : R}`. -/
@[expose] def sixthTraceModSet (R : Type*) [CommRing R] : Set (R ⧸ Ideal.span {(6 : R)}) :=
  {y | ∃ x₀ x₁ x₂ : R, y = Ideal.Quotient.mk (Ideal.span {(6 : R)})
    (x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2)}

/-- Definitional unfolding of `sixthTraceModSet`. -/
lemma sixthTraceModSet_def (R : Type*) [CommRing R] :
    sixthTraceModSet R =
      {y | ∃ x₀ x₁ x₂ : R, y = Ideal.Quotient.mk (Ideal.span {(6 : R)})
        (x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2)} :=
  rfl

/-- Membership characterization for `sixthTraceModSet`. -/
@[simp]
lemma mem_sixthTraceModSet_iff {R : Type*} [CommRing R]
    (y : R ⧸ Ideal.span {(6 : R)}) :
    y ∈ sixthTraceModSet R ↔
      ∃ x₀ x₁ x₂ : R, y = Ideal.Quotient.mk (Ideal.span {(6 : R)})
        (x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2) :=
  Iff.rfl

/-- Quotient trace membership in `sixthTraceModSet` expressed explicitly over `R`. -/
lemma mk_mem_sixthTraceModSet_iff {R : Type*} [CommRing R] (r : R) :
    Ideal.Quotient.mk (Ideal.span {(6 : R)}) r ∈ sixthTraceModSet R ↔
      ∃ x₀ x₁ x₂ b : R, r = x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2 + 6 * b := by
  rw [mem_sixthTraceModSet_iff]
  constructor
  · rintro ⟨x₀, x₁, x₂, h⟩
    have hdiff : Ideal.Quotient.mk (Ideal.span {(6 : R)})
        (r - (x₀ ^ 6 - 2 * x₁ ^ 3 + 3 * x₂ ^ 2)) = 0 := by
      rw [map_sub, h, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
    obtain ⟨b, hb⟩ := hdiff
    exact ⟨x₀, x₁, x₂, b, eq_add_of_sub_eq' hb⟩
  · rintro ⟨x₀, x₁, x₂, b, rfl⟩
    refine ⟨x₀, x₁, x₂, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨b, by ring⟩

/-- The eighth-power trace residue set in `R ⧸ Ideal.span {(8 : R)}`:
`S₁ = {x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2 (mod 8R) : x₀, x₁, x₂ : R}`. -/
@[expose] def eighthTraceModSet (R : Type*) [CommRing R] : Set (R ⧸ Ideal.span {(8 : R)}) :=
  {y | ∃ x₀ x₁ x₂ : R, y = Ideal.Quotient.mk (Ideal.span {(8 : R)})
    (x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2)}

/-- Definitional unfolding of `eighthTraceModSet`. -/
lemma eighthTraceModSet_def (R : Type*) [CommRing R] :
    eighthTraceModSet R =
      {y | ∃ x₀ x₁ x₂ : R, y = Ideal.Quotient.mk (Ideal.span {(8 : R)})
        (x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2)} :=
  rfl

/-- Membership characterization for `eighthTraceModSet`. -/
@[simp]
lemma mem_eighthTraceModSet_iff {R : Type*} [CommRing R]
    (y : R ⧸ Ideal.span {(8 : R)}) :
    y ∈ eighthTraceModSet R ↔
      ∃ x₀ x₁ x₂ : R, y = Ideal.Quotient.mk (Ideal.span {(8 : R)})
        (x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2) :=
  Iff.rfl

/-- Quotient trace membership in `eighthTraceModSet` expressed explicitly over `R`. -/
lemma mk_mem_eighthTraceModSet_iff {R : Type*} [CommRing R] (r : R) :
    Ideal.Quotient.mk (Ideal.span {(8 : R)}) r ∈ eighthTraceModSet R ↔
      ∃ x₀ x₁ x₂ d : R, r = x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2 + 8 * d := by
  rw [mem_eighthTraceModSet_iff]
  constructor
  · rintro ⟨x₀, x₁, x₂, h⟩
    have hdiff : Ideal.Quotient.mk (Ideal.span {(8 : R)})
        (r - (x₀ ^ 8 + 2 * x₁ ^ 4 + 4 * x₂ ^ 2)) = 0 := by
      rw [map_sub, h, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
    obtain ⟨d, hd⟩ := hdiff
    exact ⟨x₀, x₁, x₂, d, eq_add_of_sub_eq' hd⟩
  · rintro ⟨x₀, x₁, x₂, d, rfl⟩
    refine ⟨x₀, x₁, x₂, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨d, by ring⟩

end TraceSets

section SectionOne

/-- **Vaserstein's theorem** (Section 1, Theorem 1.1; `\cite{lv}`, Theorem 1): for any
commutative ring `R` and `n ≥ 2`, a matrix `M : Matrix (Fin n) (Fin n) R` is a sum of squares in
`Matrix (Fin n) (Fin n) R` if and only if `M.trace` lies in `Ring.wittGhostSubring 2 1 R`, i.e.,
`M.trace = x₀ ^ 2 + 2 * x₁` for some `x₀, x₁ : R`. -/
theorem vaserstein_mem_powerSumAddSubmonoid_two {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 2 ↔
      ∃ x₀ x₁ : R, M.trace = x₀ ^ 2 + 2 * x₁ := by
  rw [Matrix.mem_powerSumAddSubmonoid_iff_mem_wittGhostSubring_of_prime hn Nat.prime_two,
    Ring.mem_wittGhostSubring_two_one_iff]

/-- **Vaserstein's theorem** in quotient-sum-of-squares form (Section 1, Theorem 1.1): for
`n ≥ 2`, `M` is a sum of squares in `Matrix (Fin n) (Fin n) R` if and only if `M.trace (mod 2R)`
is a sum of squares in `R ⧸ Ideal.span {(2 : R)}`. -/
theorem vaserstein_mem_powerSumAddSubmonoid_two_iff_sum_sq {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 2 ↔
      Ideal.Quotient.mk (Ideal.span {(2 : R)}) M.trace ∈
        AddSubmonoid.closure {y : R ⧸ Ideal.span {(2 : R)} | ∃ x, y = x ^ 2} := by
  let π := Ideal.Quotient.mk (Ideal.span {(2 : R)})
  have htwo : (2 : R ⧸ Ideal.span {(2 : R)}) = 0 := by
    change π 2 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [vaserstein_mem_powerSumAddSubmonoid_two hn M]
  constructor
  · rintro ⟨x₀, x₁, htr⟩
    refine AddSubmonoid.subset_closure ⟨π x₀, ?_⟩
    rw [← map_pow]
    change π M.trace = π (x₀ ^ 2)
    rw [htr, map_add, map_mul, map_ofNat]
    change π (x₀ ^ 2) + 2 * π x₁ = π (x₀ ^ 2)
    rw [show (2 : R ⧸ Ideal.span {(2 : R)}) = 0 from htwo, zero_mul, add_zero]
  · intro h
    have hsq : ∃ x₀ : R, π M.trace = π (x₀ ^ 2) := by
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ h
      · rintro y ⟨x, rfl⟩
        obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨x₀, by rw [← map_pow]⟩
      · exact ⟨0, by simp [π]⟩
      · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        rw [ha, hb]
        change π (a ^ 2) + π (b ^ 2) = π ((a + b) ^ 2)
        have hbin : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
        rw [hbin, map_add, map_add, map_mul, map_ofNat]
        change π (a ^ 2) + π (b ^ 2) = π (a ^ 2) + π (b ^ 2) + 2 * π (a * b)
        rw [show (2 : R ⧸ Ideal.span {(2 : R)}) = 0 from htwo, zero_mul, add_zero]
    obtain ⟨x₀, hx₀⟩ := hsq
    have hdiff : π (M.trace - x₀ ^ 2) = 0 := by
      rw [map_sub, hx₀, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
    obtain ⟨x₁, hx₁⟩ := hdiff
    exact ⟨x₀, x₁, eq_add_of_sub_eq' hx₁⟩

/-- **Richman's theorem** (Section 1, Theorem 1.2, ; `\cite{dr}`, Proposition 4.2):
for `n ≥ k ≥ 2`, `M` is a sum of `k`-th powers iff `M` is a sum of `7` `k`-th powers iff
`M.trace ∈ W(p, e, R)` for every prime power `p^e ∣ k`. -/
theorem richman_tfae_powerSum {R : Type*} [CommRing R] {n k : ℕ}
    (hnk : k ≤ n) (hk : 2 ≤ k) (M : Matrix (Fin n) (Fin n) R) :
    [M ∈ Matrix.powerSumAddSubmonoid (Fin n) R k,
     ∃ A : Fin 7 → Matrix (Fin n) (Fin n) R, M = ∑ i : Fin 7, A i ^ k,
     ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ k →
       have : Fact p.Prime := ⟨hp⟩
       M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R].TFAE :=
  Matrix.tfae_mem_powerSumAddSubmonoid_richman hnk hk M

/-- **Richman's theorem for prime exponents** (Section 1, Theorem 1.2, ):
for a prime `p ≤ n`, `M` is a sum of `p`-th powers iff `M` is a sum of `5` `p`-th powers iff
`M.trace ∈ W(p, 1, R)`. -/
theorem richman_tfae_powerSum_prime {R : Type*} [CommRing R] {n p : ℕ}
    (hpn : p ≤ n) (hp : Nat.Prime p) (M : Matrix (Fin n) (Fin n) R) :
    [M ∈ Matrix.powerSumAddSubmonoid (Fin n) R p,
     ∃ A : Fin 5 → Matrix (Fin n) (Fin n) R, M = ∑ i : Fin 5, A i ^ p,
     have : Fact p.Prime := ⟨hp⟩
     M.trace ∈ Ring.wittGhostSubring p 1 R].TFAE :=
  Matrix.tfae_mem_powerSumAddSubmonoid_richman_prime hpn hp M

private lemma add_prime_mul_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    (a b : R) :
    ∀ j : ℕ, ∃ w : R, (a + (p : R) * b) ^ p ^ j = a ^ p ^ j + (p : R) ^ (j + 1) * w
  | 0 => ⟨b, by ring⟩
  | j + 1 => by
    obtain ⟨w, hw⟩ := add_prime_mul_pow_prime_pow hp a b j
    rw [pow_succ, pow_mul, hw]
    have hbin : (a ^ p ^ j + (p : R) ^ (j + 1) * w) ^ p =
        (a ^ p ^ j) ^ p +
          ∑ i ∈ Finset.Ico 1 p,
            ((p.choose i : R) * (a ^ p ^ j) ^ (p - i) * ((p : R) ^ (j + 1) * w) ^ i) +
          ((p : R) ^ (j + 1) * w) ^ p := by
      have hsum := (Commute.all ((p : R) ^ (j + 1) * w) (a ^ p ^ j)).add_pow p
      rw [add_comm ((p : R) ^ (j + 1) * w) (a ^ p ^ j)] at hsum
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot hp.pos] at hsum
      simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Nat.choose_self, tsub_self] at hsum
      rw [hsum]
      have hswap : (∑ k ∈ Finset.Ico 1 p,
          ((p : R) ^ (j + 1) * w) ^ k * (a ^ p ^ j) ^ (p - k) * (p.choose k : R)) =
          ∑ i ∈ Finset.Ico 1 p,
            ((p.choose i : R) * (a ^ p ^ j) ^ (p - i) * ((p : R) ^ (j + 1) * w) ^ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hswap, add_assoc]
    have hdiv_mid : ∀ i ∈ Finset.Ico 1 p, ∃ c : R,
        ((p.choose i : R) * (a ^ p ^ j) ^ (p - i) * ((p : R) ^ (j + 1) * w) ^ i) =
          (p : R) ^ (j + 2) * c := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : i ≠ 0)
      have hpow : ((p : R) ^ (j + 1) * w) ^ i = (p : R) ^ (j + 1) *
          (((p : R) ^ (j + 1)) ^ r * w ^ i) := by
        rw [mul_pow, hr, pow_succ', mul_assoc]
      have hcho : p ∣ p.choose i := hp.dvd_choose_self (by omega) hi.2
      obtain ⟨q, hq⟩ := hcho
      have hqR : (p.choose i : R) = (p : R) * (q : R) := by
        rw [hq, Nat.cast_mul]
      refine ⟨(q : R) * (a ^ p ^ j) ^ (p - i) * (((p : R) ^ (j + 1)) ^ r * w ^ i), ?_⟩
      rw [hpow, hqR, pow_succ]
      ring
    choose c hc using hdiv_mid
    have hsum_mid : (∑ i ∈ Finset.Ico 1 p,
        ((p.choose i : R) * (a ^ p ^ j) ^ (p - i) * ((p : R) ^ (j + 1) * w) ^ i)) =
        (p : R) ^ (j + 2) * ∑ i : {x : ℕ // x ∈ Finset.Ico 1 p}, c i.1 i.2 := by
      rw [← Finset.sum_coe_sort (Finset.Ico 1 p), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ hc i.1 i.2
    have hlast : ∃ c_last : R, ((p : R) ^ (j + 1) * w) ^ p = (p : R) ^ (j + 2) * c_last := by
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hexp : (j + 2) ≤ (j + 1) * p := by nlinarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
      refine ⟨(p : R) ^ d * w ^ p, ?_⟩
      rw [mul_pow, ← pow_mul, hd, pow_add, mul_assoc]
    obtain ⟨c_last, hlast_eq⟩ := hlast
    refine ⟨(∑ i : {x : ℕ // x ∈ Finset.Ico 1 p}, c i.1 i.2) + c_last, ?_⟩
    rw [hbin, hsum_mid, hlast_eq, ← pow_mul, ← pow_succ]
    ring

private lemma wittGhostSubring_eq_top_of_forall_pow_add_prime_mul {R : Type*} [CommRing R]
    {p : ℕ} (hp : Nat.Prime p) (h : ∀ x : R, ∃ y z : R, x = y ^ p + (p : R) * z) :
    ∀ s : ℕ, have : Fact p.Prime := ⟨hp⟩
      Ring.wittGhostSubring p s R = ⊤ := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro s
  rw [eq_top_iff]
  have hmem_top : ∀ s r : R, ∀ n : ℕ, True → r ∈ Ring.wittGhostSubring p n R := by
    intro _ r n _
    induction n generalizing r with
    | zero =>
      rw [Ring.mem_wittGhostSubring_iff]
      refine ⟨![r], ?_⟩
      simp
    | succ n ih =>
      have hpow_lift : ∀ (x : R) (k : ℕ), ∃ y w : R, x = y ^ p ^ k + (p : R) * w := by
        intro x k
        induction k generalizing x with
        | zero => exact ⟨x, 0, by simp⟩
        | succ k ihk =>
          obtain ⟨u, w₁, hu⟩ := ihk x
          obtain ⟨y, w₂, hy⟩ := h u
          obtain ⟨w₃, hw₃⟩ := add_prime_mul_pow_prime_pow hp (y ^ p) w₂ k
          have hlift : u ^ p ^ k = y ^ p ^ (k + 1) + (p : R) ^ (k + 1) * w₃ := by
            have hcomm : u ^ p ^ k = (y ^ p + (p : R) * w₂) ^ p ^ k := by rw [hy]
            rw [hcomm, hw₃, ← pow_mul, ← pow_succ']
          have hk1 : (p : R) ^ (k + 1) = (p : R) * (p : R) ^ k := by rw [pow_succ']
          refine ⟨y, (p : R) ^ k * w₃ + w₁, ?_⟩
          rw [hu, hlift, hk1]
          ring
      obtain ⟨y, z, hyz⟩ := hpow_lift r (n + 1)
      have hz_mem : z ∈ Ring.wittGhostSubring p n R := ih z
      have hpy_mem : (p : R) * z ∈ Ring.wittGhostSubring p (n + 1) R := by
        obtain ⟨x, hx⟩ := (Ring.mem_wittGhostSubring_iff p n z).mp hz_mem
        let x' : Fin (n + 2) → R := Fin.cons 0 x
        have hx'' : (p : R) * z =
            ∑ i : Fin (n + 2), (p : R) ^ (i : ℕ) * x' i ^ p ^ (n + 1 - (i : ℕ)) := by
          rw [Fin.sum_univ_succ]
          simp only [x', Fin.val_zero, pow_zero, one_mul, tsub_zero, Fin.cons_zero,
            zero_pow (pow_ne_zero (n + 1) hp.ne_zero), Fin.val_succ, Fin.cons_succ, zero_add]
          rw [hx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ', mul_assoc]
          congr 2
          have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
          have hsub : n + 1 - ((i : ℕ) + 1) = n - (i : ℕ) := by omega
          rw [hsub]
        exact hx'' ▸ Ring.sum_pow_mul_pow_mem_wittGhostSubring p (n + 1) x'
      have hy_mem : y ^ p ^ (n + 1) ∈ Ring.wittGhostSubring p (n + 1) R := by
        let x₀ : Fin (n + 2) → R := fun i ↦ if (i : ℕ) = 0 then y else 0
        have hx₀ : y ^ p ^ (n + 1) =
            ∑ i : Fin (n + 2), (p : R) ^ (i : ℕ) * x₀ i ^ p ^ (n + 1 - (i : ℕ)) := by
          rw [Fin.sum_univ_succ]
          have hsum0 : (∑ i : Fin (n + 1),
              (p : R) ^ ((Fin.succ i : Fin (n + 2)) : ℕ) *
                x₀ (Fin.succ i) ^ p ^ (n + 1 - ((Fin.succ i : Fin (n + 2)) : ℕ))) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hzero : x₀ (Fin.succ i) = 0 := by simp [x₀]
            rw [hzero, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]
          rw [hsum0, add_zero]
          simp [x₀]
        exact hx₀ ▸ Ring.sum_pow_mul_pow_mem_wittGhostSubring p (n + 1) x₀
      rw [hyz]
      exact add_mem hy_mem hpy_mem
  intro r _
  exact hmem_top 0 r s trivial

/-- **Katre--Khule discriminant criterion** (Section 1, Theorem 1.3, ; `\cite{kk}`,
Theorem 1): for an order `O` of an algebraic number field `K` and integers `n ≥ k ≥ 2`, every
matrix in `Matrix (Fin n) (Fin n) O.toSubalgebra` is a sum of `k`-th powers if and only if
`IsCoprime (k : ℤ) O.discr`. -/
theorem katre_khule_forall_mem_powerSum_iff {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n k : ℕ} (hnk : k ≤ n) (hk : 2 ≤ k) :
    (∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra k) ↔
      IsCoprime (k : ℤ) O.discr := by
  constructor
  · intro hall
    rw [← Nat.prod_primeFactorsList (by omega : k ≠ 0)]
    have hprod : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p ∧ p ∣ k) →
        IsCoprime ((l.prod : ℕ) : ℤ) O.discr := by
      intro l hl
      induction l with
      | nil => simp [isCoprime_one_left]
      | cons p l ih =>
        obtain ⟨hp, hpk⟩ := hl p (List.mem_cons_self)
        have hl_tail : ∀ q ∈ l, Nat.Prime q ∧ q ∣ k := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
        have hcop_tail := ih hl_tail
        have hcop_p : IsCoprime (p : ℤ) O.discr := by
          rw [← PaperLib.NumberFieldOrder.forall_pow_add_prime_mul_iff_isCoprime_discr O hp]
          intro x
          let M : Matrix (Fin n) (Fin n) O.toSubalgebra :=
            Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ x
          have hM_mem := hall M
          let _ : Fact p.Prime := ⟨hp⟩
          have hM_tr : M.trace ∈ Ring.wittGhostSubring p (k.factorization p) O.toSubalgebra :=
            (Matrix.mem_powerSumAddSubmonoid_iff_forall_mem_wittGhostSubring hnk hk M).mp hM_mem
              p hp hpk
          have htr_eq : M.trace = x := by simp [M]
          rw [htr_eq, Ring.mem_wittGhostSubring_iff] at hM_tr
          obtain ⟨y, hy⟩ := hM_tr
          let s := k.factorization p
          have hs_pos : 1 ≤ s := hp.factorization_pos_of_dvd (by omega) hpk
          have hsub : ∃ u z : O.toSubalgebra,
              x = u ^ p + (p : O.toSubalgebra) * z := by
            have hdecomp : x = y 0 ^ p ^ s + ∑ i : Fin s,
                (p : O.toSubalgebra) ^ ((i : ℕ) + 1) *
                  y (Fin.succ i) ^ p ^ (s - ((i : ℕ) + 1)) := by
              rw [hy, Fin.sum_univ_succ]
              simp [s]
            have hsum_dvd : ∃ w : O.toSubalgebra,
                (∑ i : Fin s, (p : O.toSubalgebra) ^ ((i : ℕ) + 1) *
                  y (Fin.succ i) ^ p ^ (s - ((i : ℕ) + 1))) = (p : O.toSubalgebra) * w := by
              refine ⟨∑ i : Fin s, (p : O.toSubalgebra) ^ (i : ℕ) *
                y (Fin.succ i) ^ p ^ (s - ((i : ℕ) + 1)), ?_⟩
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pow_succ', mul_assoc]
            obtain ⟨w, hw⟩ := hsum_dvd
            refine ⟨y 0 ^ p ^ (s - 1), w, ?_⟩
            rw [hdecomp, hw, ← pow_mul]
            have hpow_eq : p ^ (s - 1) * p = p ^ s := by
              rw [← pow_succ, Nat.sub_add_cancel hs_pos]
            rw [hpow_eq]
          exact hsub
        rw [List.prod_cons, Nat.cast_mul]
        exact hcop_p.mul_left hcop_tail
    refine hprod k.primeFactorsList fun p hp ↦ ?_
    exact ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp⟩
  · intro hcop M
    rw [Matrix.mem_powerSumAddSubmonoid_iff_forall_mem_wittGhostSubring hnk hk]
    intro p hp hpk
    let _ : Fact p.Prime := ⟨hp⟩
    have hcop_p : IsCoprime (p : ℤ) O.discr := by
      have hp_dvd_k : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hpk
      obtain ⟨q, hq⟩ := hp_dvd_k
      obtain ⟨a, b, hab⟩ := hcop
      refine ⟨a * q, b, ?_⟩
      rw [← hab, hq]
      ring
    have hpow : ∀ x : O.toSubalgebra,
        ∃ y z : O.toSubalgebra, x = y ^ p + (p : O.toSubalgebra) * z :=
      PaperLib.NumberFieldOrder.exists_pow_add_prime_mul_of_isCoprime_discr O hp hcop_p
    have htop := wittGhostSubring_eq_top_of_forall_pow_add_prime_mul hp hpow (k.factorization p)
    change M.trace ∈ Ring.wittGhostSubring p (k.factorization p) O.toSubalgebra
    rw [htop]
    exact Subring.mem_top _

/-- **Katre--Garge generalized trace criteria** (Section 1, Theorem 1.4, ;
`\cite{kg}`, Theorem 3.1): for any `n, k ≥ 2`, the five trace-power conditions are equivalent. -/
theorem katre_garge_tfae_powerSum {R : Type*} [CommRing R] {n k : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (M : Matrix (Fin n) (Fin n) R) :
    [M ∈ Matrix.powerSumAddSubmonoid (Fin n) R k,
     M.trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) R k,
     M.trace ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R k,
     Ideal.Quotient.mk (Ideal.span {(Nat.factorial k : R)}) M.trace ∈
       AddSubgroup.map (Ideal.Quotient.mk (Ideal.span {(Nat.factorial k : R)})).toAddMonoidHom
         (Matrix.tracePowerSumAddSubgroup (Fin n) R k),
     Ideal.Quotient.mk (Ideal.span {(Nat.factorial k : R)}) M.trace ∈
       AddSubmonoid.map (Ideal.Quotient.mk (Ideal.span {(Nat.factorial k : R)})).toAddMonoidHom
         (Matrix.tracePowerSumAddSubmonoid (Fin n) R k)].TFAE :=
  Matrix.tfae_mem_powerSumAddSubmonoid hn hk M

/-- **Katre--Garge size monotonicity** (Section 1, Theorem 1.5, ; `\cite{kg}`,
Theorem 3.5): if every `m × m` matrix over `R` is a sum of `k`-th powers (`1 ≤ m ≤ n`, `k ≥ 2`),
then every `n × n` matrix over `R` is a sum of `k`-th powers. -/
theorem katre_garge_forall_mem_powerSum_of_le {R : Type*} [CommRing R] {m n k : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 2 ≤ k)
    (h : ∀ A : Matrix (Fin m) (Fin m) R, A ∈ Matrix.powerSumAddSubmonoid (Fin m) R k) :
    ∀ M : Matrix (Fin n) (Fin n) R, M ∈ Matrix.powerSumAddSubmonoid (Fin n) R k :=
  Matrix.forall_mem_powerSumAddSubmonoid_of_le hm hmn hk h

private lemma companionFinTwo_trace_pow_mem {R : Type*} [CommRing R] (n k : ℕ) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (t δ : R) :
    (Matrix.companionFinTwo t δ ^ k).trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) R k := by
  let C : Matrix (Fin n) (Fin n) R := Matrix.embedBlock hn (Matrix.companionFinTwo t δ)
  have htr : (C ^ k).trace = (Matrix.companionFinTwo t δ ^ k).trace := by
    dsimp [C]
    rw [Matrix.embedBlock_pow hn _ hk, Matrix.embedBlock_trace]
  rw [← htr]
  exact Matrix.trace_pow_mem_tracePowerSumAddSubmonoid k C

private lemma companionFinTwo_trace_pow_mem_subgroup {R : Type*} [CommRing R] (n k : ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (t δ : R) :
    (Matrix.companionFinTwo t δ ^ k).trace ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R k :=
  Matrix.tracePowerSumAddSubmonoid_le_tracePowerSumAddSubgroup
    (companionFinTwo_trace_pow_mem n k hn hk t δ)

private lemma companionFinTwo_pow_trace_two {R : Type*} [CommRing R] (t δ : R) :
    (Matrix.companionFinTwo t δ ^ 2).trace = t ^ 2 - 2 * δ := by
  have h := Matrix.trace_pow_fin_two (Matrix.companionFinTwo t δ) (by omega : 1 ≤ 2)
  rw [Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det] at h
  rw [h]
  norm_num [Finset.sum_Icc_succ_top]
  ring

private lemma companionFinTwo_pow_trace_three {R : Type*} [CommRing R] (t δ : R) :
    (Matrix.companionFinTwo t δ ^ 3).trace = t ^ 3 - 3 * t * δ := by
  have h := Matrix.trace_pow_fin_two (Matrix.companionFinTwo t δ) (by omega : 1 ≤ 3)
  rw [Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det] at h
  rw [h]
  norm_num [Finset.sum_Icc_succ_top]
  ring

private lemma companionFinTwo_pow_trace_four {R : Type*} [CommRing R] (t δ : R) :
    (Matrix.companionFinTwo t δ ^ 4).trace = t ^ 4 - 4 * t ^ 2 * δ + 2 * δ ^ 2 := by
  have h := Matrix.trace_pow_fin_two (Matrix.companionFinTwo t δ) (by omega : 1 ≤ 4)
  rw [Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det] at h
  rw [h]
  norm_num [Finset.sum_Icc_succ_top]
  ring

private lemma companionFinTwo_pow_trace_five {R : Type*} [CommRing R] (t δ : R) :
    (Matrix.companionFinTwo t δ ^ 5).trace = t ^ 5 - 5 * t ^ 3 * δ + 5 * t * δ ^ 2 := by
  have h := Matrix.trace_pow_fin_two (Matrix.companionFinTwo t δ) (by omega : 1 ≤ 5)
  rw [Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det] at h
  rw [h]
  norm_num [Finset.sum_Icc_succ_top]
  ring

private lemma companionFinTwo_pow_trace_seven {R : Type*} [CommRing R] (t δ : R) :
    (Matrix.companionFinTwo t δ ^ 7).trace =
      t ^ 7 - 7 * t ^ 5 * δ + 14 * t ^ 3 * δ ^ 2 - 7 * t * δ ^ 3 := by
  have h := Matrix.trace_pow_fin_two (Matrix.companionFinTwo t δ) (by omega : 1 ≤ 7)
  rw [Matrix.companionFinTwo_trace, Matrix.companionFinTwo_det] at h
  rw [h]
  norm_num [Finset.sum_Icc_succ_top]
  ring

/-- **Katre--Garge trace criteria for `k = 2, 3, 4, 5, 7`** (Section 1, Theorem 1.7,
; with the required hypothesis `2 ≤ n`, see `README.md#formalization-notes` for
`n = 1`):
- for `k ∈ {2, 3, 5, 7}`, `M` is a sum of `k`-th powers if `M.trace` is a `k`-th power mod `kR`;
- for `k = 4`, `M` is a sum of fourth powers if `M.trace = x₀ ^ 4 + 2 * x₁ ^ 2 + 4 * x₂`. -/
theorem katre_garge_trace_criteria_23457 {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (∀ k ∈ ({2, 3, 5, 7} : Finset ℕ), ∀ M : Matrix (Fin n) (Fin n) R,
      (∃ x b : R, M.trace = x ^ k + (k : R) * b) →
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) R k) ∧
    (∀ M : Matrix (Fin n) (Fin n) R,
      (∃ x₀ x₁ x₂ : R, M.trace = x₀ ^ 4 + 2 * x₁ ^ 2 + 4 * x₂) →
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) R 4) := by
  constructor
  · intro k hk M ⟨x, b, htr⟩
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    rw [Matrix.mem_powerSumAddSubmonoid_iff_trace_mem_subgroup hn hk2]
    let trk : R → R → R := fun t δ ↦ (Matrix.companionFinTwo t δ ^ k).trace
    have hmem : ∀ t δ : R, trk t δ ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R k :=
      fun t δ ↦ companionFinTwo_trace_pow_mem_subgroup n k hn (by omega) t δ
    rcases (by simpa using hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7) with rfl | rfl | rfl | rfl
    · have hid : x ^ 2 + ((2 : ℕ) : R) * b = trk x 0 + trk 0 (-b) := by
        dsimp [trk]
        simp only [companionFinTwo_pow_trace_two]
        ring
      rw [htr, hid]
      exact add_mem (hmem x 0) (hmem 0 (-b))
    · have hid : x ^ 3 + ((3 : ℕ) : R) * b = trk x 0 + trk 1 0 - trk 1 b := by
        dsimp [trk]
        simp only [companionFinTwo_pow_trace_three]
        ring
      rw [htr, hid]
      exact sub_mem (add_mem (hmem x 0) (hmem 1 0)) (hmem 1 b)
    · let s5 : R := trk 1 b + trk b 1 + trk (b ^ 2) 1 + trk (b ^ 2) b + trk (b ^ 2) (b ^ 2) +
          trk (b ^ 2 + 1) b
      let X : R := -b ^ 7 + b ^ 6 + 2 * b ^ 4 - 2 * b ^ 3 + 2 * b ^ 2
      have hs5_mem : s5 ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 5 := by
        refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
          apply hmem
      have hid5 : (5 : R) * b =
          -s5 + 2 • trk 1 0 - 14 • trk b 0 + 4 • trk (b ^ 2) 0 + trk 1 (-X) - trk 1 X := by
        dsimp [s5, X, trk]
        simp only [companionFinTwo_pow_trace_five, nsmul_eq_mul]
        ring
      have h5b : (5 : R) * b ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 5 := by
        rw [hid5]
        refine sub_mem (add_mem (add_mem (sub_mem (add_mem (neg_mem hs5_mem)
          (nsmul_mem (hmem 1 0) 2)) (nsmul_mem (hmem b 0) 14))
          (nsmul_mem (hmem (b ^ 2) 0) 4)) (hmem 1 (-X))) (hmem 1 X)
      have hx5 : x ^ 5 = trk x 0 := by
        dsimp [trk]
        simp only [companionFinTwo_pow_trace_five]
        ring
      rw [htr, show ((5 : ℕ) : R) = 5 by norm_num, hx5]
      exact add_mem (hmem x 0) h5b
    · let Y : R := -b ^ 12 - b ^ 11 + 2 * b ^ 10 + 2 * b ^ 9 + b ^ 8 - 2 * b ^ 6 - b ^ 5 +
          b ^ 4 - b ^ 3
      have h98Y : -(98 : R) * Y =
          (trk (1 + Y) 0 - trk (1 - Y) 0 - 2 • trk Y 0) -
            3 • (trk Y (-1) - trk Y 1) - 5 • (trk 1 (-Y) - trk 1 Y) := by
        dsimp [trk]
        simp only [companionFinTwo_pow_trace_seven, nsmul_eq_mul]
        ring
      have h98Y_mem : -(98 : R) * Y ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 7 := by
        rw [h98Y]
        refine sub_mem (sub_mem (sub_mem (sub_mem (hmem (1 + Y) 0) (hmem (1 - Y) 0))
          (nsmul_mem (hmem Y 0) 2)) (nsmul_mem (sub_mem (hmem Y (-1)) (hmem Y 1)) 3))
          (nsmul_mem (sub_mem (hmem 1 (-Y)) (hmem 1 Y)) 5)
      have h5040Y_mem : (5040 : R) * Y ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 7 := by
        have hfac := Matrix.factorial_mul_mem_tracePowerSumAddSubmonoid hn (by omega : 2 ≤ 7) Y
        norm_num [Nat.factorial] at hfac
        exact Matrix.tracePowerSumAddSubmonoid_le_tracePowerSumAddSubgroup hfac
      have h14Y_eq : (14 : R) * Y = -(2 • ((5040 : R) * Y) + 103 • (-(98 : R) * Y)) := by
        simp only [nsmul_eq_mul]
        ring
      have h14Y_mem : (14 : R) * Y ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 7 := by
        rw [h14Y_eq]
        exact neg_mem (add_mem (nsmul_mem h5040Y_mem 2) (nsmul_mem h98Y_mem 103))
      let s7 : R := trk 1 0 + trk 1 b + trk 1 (b + 1) + trk 1 (b ^ 2) + trk b 0 +
          trk (b ^ 2) 0 + trk (b ^ 2) b + trk (b ^ 2) (b ^ 2) + trk (b ^ 2) (b ^ 2 + b)
      have hs7_mem : s7 ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 7 := by
        refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_)
          ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> apply hmem
      have h7b_eq : (7 : R) * b =
          -s7 + 4 • trk (b ^ 2) 0 - 20 • trk b 0 + 4 • trk 1 0 + (14 : R) * Y := by
        dsimp [s7, Y, trk]
        simp only [companionFinTwo_pow_trace_seven, nsmul_eq_mul]
        ring
      have h7b_mem : (7 : R) * b ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 7 := by
        rw [h7b_eq]
        refine add_mem (add_mem (sub_mem (add_mem (neg_mem hs7_mem)
          (nsmul_mem (hmem (b ^ 2) 0) 4)) (nsmul_mem (hmem b 0) 20))
          (nsmul_mem (hmem 1 0) 4)) h14Y_mem
      have hx7 : x ^ 7 = trk x 0 := by
        dsimp [trk]
        simp only [companionFinTwo_pow_trace_seven]
        ring
      rw [htr, show ((7 : ℕ) : R) = 7 by norm_num, hx7]
      exact add_mem (hmem x 0) h7b_mem
  · intro M ⟨x₀, x₁, x₂, htr⟩
    rw [Matrix.mem_powerSumAddSubmonoid_iff_trace_mem_subgroup hn (by omega : 2 ≤ 4)]
    let tr4 : R → R → R := fun t δ ↦ (Matrix.companionFinTwo t δ ^ 4).trace
    have hmem : ∀ t δ : R, tr4 t δ ∈ Matrix.tracePowerSumAddSubgroup (Fin n) R 4 :=
      fun t δ ↦ companionFinTwo_trace_pow_mem_subgroup n 4 hn (by omega) t δ
    have hid4 : x₀ ^ 4 + 2 * x₁ ^ 2 + 4 * x₂ =
        tr4 x₀ 0 + tr4 0 x₁ + tr4 1 0 + tr4 0 x₂ - tr4 1 x₂ := by
      dsimp [tr4]
      simp only [companionFinTwo_pow_trace_four]
      ring
    rw [htr, hid4]
    exact sub_mem (add_mem (add_mem (add_mem (hmem x₀ 0) (hmem 0 x₁)) (hmem 1 0)) (hmem 0 x₂))
      (hmem 1 x₂)

/-- **Katre--Garge discriminant criteria for `k = 2, 3, 4, 5, 7`** (Section 1, Theorem 1.8,
; with the required hypothesis `2 ≤ n`, see `README.md#formalization-notes`
for `n = 1`):
- for `k ∈ {2, 3, 5, 7}`, every matrix over `O` is a sum of `k`-th powers iff
  `IsCoprime (k : ℤ) O.discr`;
- for `k = 4`, every matrix over `O` is a sum of fourth powers iff `IsCoprime (2 : ℤ) O.discr`. -/
theorem katre_garge_discr_criteria_23457 {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {n : ℕ} (hn : 2 ≤ n) :
    (∀ k ∈ ({2, 3, 5, 7} : Finset ℕ),
      (∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
          M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra k) ↔
        IsCoprime (k : ℤ) O.discr) ∧
    ((∀ M : Matrix (Fin n) (Fin n) O.toSubalgebra,
        M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 4) ↔
      IsCoprime (2 : ℤ) O.discr) := by
  constructor
  · intro k hk
    have hk_prime : Nat.Prime k := by
      fin_cases hk <;> decide
    constructor
    · intro hall
      rw [← PaperLib.NumberFieldOrder.forall_pow_add_prime_mul_iff_isCoprime_discr O hk_prime]
      intro x
      let M : Matrix (Fin n) (Fin n) O.toSubalgebra :=
        Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ x
      have hM := hall M
      have htr : M.trace ∈ Matrix.tracePowerSumAddSubmonoid (Fin n) O.toSubalgebra k :=
        (Matrix.mem_powerSumAddSubmonoid_iff_trace_mem hn hk_prime.two_le M).mp hM
      rw [Matrix.mem_tracePowerSumAddSubmonoid_iff] at htr
      obtain ⟨l, hl⟩ := htr
      have htr_eq : M.trace = x := by simp [M]
      rw [htr_eq] at hl
      let _ : Fact k.Prime := ⟨hk_prime⟩
      have hmem_witt : x ∈ Ring.wittGhostSubring k 1 O.toSubalgebra := by
        rw [hl]
        refine list_sum_mem ?_
        rintro _ hmem_l
        rw [List.mem_map] at hmem_l
        obtain ⟨A, _, rfl⟩ := hmem_l
        simpa [pow_one] using Matrix.trace_pow_prime_pow_mem_wittGhostSubring 1 n A
      rw [Ring.mem_wittGhostSubring_iff] at hmem_witt
      obtain ⟨y, hy⟩ := hmem_witt
      refine ⟨y 0, y 1, ?_⟩
      simpa [Fin.sum_univ_two] using hy
    · intro hcop M
      refine (katre_garge_trace_criteria_23457 (R := O.toSubalgebra) hn).1 k hk M ?_
      exact PaperLib.NumberFieldOrder.exists_pow_add_prime_mul_of_isCoprime_discr
        O hk_prime hcop M.trace
  · constructor
    · intro hall
      apply (PaperLib.NumberFieldOrder.forall_pow_add_prime_mul_iff_isCoprime_discr
        O Nat.prime_two).mp
      intro x
      let M : Matrix (Fin n) (Fin n) O.toSubalgebra :=
        Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ x
      have hM4 : M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 4 := hall M
      have hM2 : M ∈ Matrix.powerSumAddSubmonoid (Fin n) O.toSubalgebra 2 := by
        rw [Matrix.mem_powerSumAddSubmonoid_iff] at hM4 ⊢
        obtain ⟨l, hl⟩ := hM4
        refine ⟨l.map (· ^ 2), ?_⟩
        rw [hl, List.map_map]
        congr 1
        refine List.map_congr_left fun A _ ↦ ?_
        dsimp only [Function.comp_apply]
        calc
          A ^ 4 = A ^ (2 * 2) := by norm_num
          _ = (A ^ 2) ^ 2 := pow_mul A 2 2
      have htr := (vaserstein_mem_powerSumAddSubmonoid_two hn M).mp hM2
      simpa [M] using htr
    · intro hcop M
      have h2 := PaperLib.NumberFieldOrder.exists_pow_add_prime_mul_of_isCoprime_discr
        O Nat.prime_two hcop
      obtain ⟨l, m, hlm⟩ := h2 M.trace
      obtain ⟨x₀, l₁, hl⟩ := h2 l
      obtain ⟨x₁, m₁, hm⟩ := h2 m
      refine (katre_garge_trace_criteria_23457 (R := O.toSubalgebra) hn).2 M ⟨x₀, x₁,
        x₀ ^ 2 * l₁ + l₁ ^ 2 + m₁, ?_⟩
      rw [hlm, hl, hm]
      simp only [Nat.cast_ofNat]
      ring

end SectionOne

section SectionTwo

/-- **Mc Laughlin's `2 × 2` matrix power formula** (Section 2, Theorem 2.1, ;
`\cite{la}`, Theorem 1): for any `A : Matrix (Fin 2) (Fin 2) R` and `1 ≤ n`,
`A ^ n` equals the explicit formula in terms of `Matrix.mclaughlinY A.trace A.det`. -/
theorem mclaughlin_pow_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    {n : ℕ} (hn : 1 ≤ n) :
    A ^ n = Matrix.of
      ![![Matrix.mclaughlinY A.trace A.det n - A 1 1 * Matrix.mclaughlinY A.trace A.det (n - 1),
          A 0 1 * Matrix.mclaughlinY A.trace A.det (n - 1)],
        ![A 1 0 * Matrix.mclaughlinY A.trace A.det (n - 1),
          Matrix.mclaughlinY A.trace A.det n -
            A 0 0 * Matrix.mclaughlinY A.trace A.det (n - 1)]] :=
  Matrix.pow_fin_two_eq A hn

/-- **Trace of the `n`-th power of a `2 × 2` matrix** (Section 2, Corollary 2.2, ):
for `A : Matrix (Fin 2) (Fin 2) R` and `1 ≤ n`, `(A ^ n).trace` equals
`A.trace ^ n + ∑ r ∈ Icc 1 (n / 2), (-1)^r * (n/r * C(n-r-1, r-1)) * t^(n-2r) * δ^r`. -/
theorem trace_pow_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    {n : ℕ} (hn : 1 ≤ n) :
    (A ^ n).trace = A.trace ^ n +
      ∑ r ∈ Finset.Icc 1 (n / 2),
        (-1 : R) ^ r * (((n * (n - r - 1).choose (r - 1)) / r : ℕ) : R) *
          A.trace ^ (n - 2 * r) * A.det ^ r :=
  Matrix.trace_pow_fin_two A hn

end SectionTwo

end Papers.arxiv_2012_13855
