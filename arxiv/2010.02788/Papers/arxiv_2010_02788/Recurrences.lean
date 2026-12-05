module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, and Edward L. Smith,
"Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less
than k", arXiv:2010.02788 (v1), https://arxiv.org/abs/2010.02788v1. Original paper copyright (c)
2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2010_02788.GeneratingFunction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations and Square-Power Identities for $a_k(n)$ and $p(n)$

This module formalizes the recurrence relations, theta-series identities, and concluding remarks
in `arXiv:2010.02788`, Sections 6–7:

1. **Generalized pentagonal number recurrence (Theorem `\ref{t5.2}`)**: for $k \ge 2$ and
   $k \nmid n$, $a_k(n) = \sum_{m \ne 0,\, \omega(m) \le n} (-1)^{m-1} a_k(n - \omega(m))$.
2. **Triangular number recurrence (Theorem `\ref{t5.3}`)**: for $k \ge 2$ even and $n$ odd,
   $a_k(n) = \sum_{m \ge 1,\, m(m+1)/2 \le n} (-1)^{m(m+1)/2 - 1} a_k(n - m(m+1)/2)$.
3. **Square power recurrence and even-$n$ identity (Theorems `\ref{t6.3}` and `\ref{t6.4}`)**:
   for $k \ge 2$ even,
   - if $n$ is odd:
     $a_k(n) = \sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} a_k(n - m^2)
       + \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} a_k(n - 2m^2)$;
   - if $n$ is even:
     $\sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} a_k(n - m^2)
       = \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} a_k(n - 2m^2)$.
4. **Partition function square-power identity (Theorem `\ref{t6.5}`)**: for $n$ even,
   $\sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} p(n - m^2)
     = \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} p(n - 2m^2)
     = \frac{p(n) - p_{\mathcal{DO}}(n)}{2}$, together with the Choliy–Kolitsch–Sills identity.
5. **Concluding remarks (Section 7)**: general $m \mid k$ divisibility vanishing of
   `[q^n] (q; q)_∞ (-q^m; q^m)_∞ A_k(q)` when $m \nmid n$, and the equivalence of the two
   square-power recurrences for even $k$ and arbitrary $n$.

## Main declarations

* `Papers.arxiv_2010_02788.divisiblePartCount_pentagonal_recurrence` (Theorem `\ref{t5.2}`).
* `Papers.arxiv_2010_02788.pentagonalSeries_mul_tprod_one_add_even`,
  `Papers.arxiv_2010_02788.divisiblePartCount_triangular_recurrence` (Theorem `\ref{t5.3}`).
* `Papers.arxiv_2010_02788.divisiblePartCount_square_recurrence` (Theorem `\ref{t6.3}`).
* `Papers.arxiv_2010_02788.divisiblePartCount_square_identity_of_even` (Theorem `\ref{t6.4}`).
* `Papers.arxiv_2010_02788.partition_cks_identity_of_even`,
  `Papers.arxiv_2010_02788.partition_square_identity_of_even`,
  `Papers.arxiv_2010_02788.partition_square_identity_of_even_rat` (Theorem `\ref{t6.5}`).
* `Papers.arxiv_2010_02788.coeff_pentagonal_mul_neg_expand_mul_divisiblePartSeries_eq_zero`,
  `Papers.arxiv_2010_02788.divisiblePartCount_square_recurrence_iff`,
  `Papers.arxiv_2010_02788.coeff_pentagonal_mul_weight_two_eq_zero_iff` (Section 7).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788`):
* Section 6 (Theorem ): `divisiblePartCount_pentagonal_recurrence`.
* Section 6 (Theorem ): `pentagonalSeries_mul_tprod_one_add_even`,
  `divisiblePartCount_triangular_recurrence`.
* Section 6 (Theorem ): `divisiblePartCount_square_recurrence`.
* Section 6 (Theorem ): `divisiblePartCount_square_identity_of_even`.
* Section 6 (Theorem ): `partition_cks_identity_of_even`,
  `partition_square_identity_of_even`, `partition_square_identity_of_even_rat`.
* Section 7:
  `coeff_pentagonal_mul_neg_expand_mul_divisiblePartSeries_eq_zero`,
  `divisiblePartCount_square_recurrence_iff`,
  `coeff_pentagonal_mul_weight_two_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2010_02788

open Finset Nat.Partition PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Generalized Pentagonal Number Recurrence (Theorem `\ref{t5.2}`) -/

/-- For $k \ge 2$ and $k \nmid n$, the sequence $a_k(n)$ satisfies Euler's generalized pentagonal
number recurrence
$$a_k(n) = \sum_{\substack{m \in [-n, n] \setminus \{0\} \\ m(3m-1)/2 \le n}}
  (-1)^{m-1} a_k\!\left(n - \frac{m(3m-1)}{2}\right).$$ -/
theorem divisiblePartCount_pentagonal_recurrence {k n : ℕ} (hk : 2 ≤ k) (hnd : ¬ k ∣ n) :
    (divisiblePartCount k n : ℤ) =
      ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ m ≠ 0 ∧ pentagonal m ≤ n),
        (Int.negOnePow (m - 1) : ℤ) * (divisiblePartCount k (n - pentagonal m) : ℤ) := by
  have hgen := congrArg (PowerSeries.coeff n) (pentagonalSeries_mul_divisiblePartSeries ℤ hk)
  have hrhs : PowerSeries.coeff n
      (expand k (by omega) (pentagonalSeries ℤ) * divisiblePartWeightSeries ℤ k) = 0 := by
    conv_lhs => rw [divisiblePartWeightSeries_eq_expand ℤ hk, ← map_mul]
    exact PowerSeries.coeff_expand_of_not_dvd k (by omega) _ hnd
  rw [hrhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hgen
  simp only [coeff_divisiblePartSeries] at hgen
  have hsum_pent : ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ pentagonal m ≤ n),
      (Int.negOnePow m : ℤ) * (divisiblePartCount k (n - pentagonal m) : ℤ) = 0 := by
    rw [← hgen]
    refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
      omega
    · intro j hj hnot
      simp only [Finset.mem_range] at hj
      have hj_not : j ∉ Set.range pentagonal := by
        rintro ⟨m, rfl⟩
        apply hnot
        refine ⟨m, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨neg_le_and_le_of_pentagonal_le (by omega), by omega⟩
      rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hj_not, zero_mul]
    · intro m _
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
  have h0mem : (0 : ℤ) ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ pentagonal m ≤ n) := by
    simp [pentagonal_def]
  rw [← Finset.add_sum_erase _ _ h0mem] at hsum_pent
  have h0term : (Int.negOnePow 0 : ℤ) * (divisiblePartCount k (n - pentagonal 0) : ℤ) =
      (divisiblePartCount k n : ℤ) := by
    simp [pentagonal_def]
  rw [h0term] at hsum_pent
  have herase : ((Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ pentagonal m ≤ n)).erase 0 =
      (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ m ≠ 0 ∧ pentagonal m ≤ n) := by
    ext m
    simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [herase] at hsum_pent
  have heq : (divisiblePartCount k n : ℤ) =
      -∑ m ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ m ≠ 0 ∧ pentagonal m ≤ n),
        (Int.negOnePow m : ℤ) * (divisiblePartCount k (n - pentagonal m) : ℤ) :=
    eq_neg_of_add_eq_zero_left hsum_pent
  rw [heq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow : (Int.negOnePow (m - 1) : ℤ) = -(Int.negOnePow m : ℤ) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one]
    push_cast
    ring
  rw [hpow]
  ring

/-! ### Triangular Number Recurrence (Theorem `\ref{t5.3}`) -/

/-- Theta product identity $(q; q)_\infty (-q^2; q^2)_\infty = \sum_{m=0}^{\infty}
(-1)^{m(m+1)/2} q^{m(m+1)/2}$ (Andrews, Eq. (2.2.13)), stated via `signedTriangularSeries`. -/
theorem pentagonalSeries_mul_tprod_one_add_even (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    pentagonalSeries R * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) =
      signedTriangularSeries R := by
  have h_add_two : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
    have h := congrArg (expand 2 (NeZero.ne 2))
      (tprod_one_add_succ_mul_pentagonalSeries (R := R))
    rw [map_mul] at h
    have hexp22 : expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
        expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
      ext n
      by_cases h4 : 4 ∣ n
      · obtain ⟨q, rfl⟩ := h4
        rw [show 4 * q = 2 * (2 * q) by ring, coeff_expand_mul, coeff_expand_mul]
        rw [show 2 * (2 * q) = 4 * q by ring, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4]
        by_cases h2 : 2 ∣ n
        · obtain ⟨q, rfl⟩ := h2
          rw [coeff_expand_mul, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)]
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
    have hmulti : Multipliable fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1)) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ ?_).multipliable
      rw [add_sub_cancel_left]
      have hge := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact pow_dvd_pow (X : R⟦X⟧) (by omega)
    rw [hexp22, expand_tprod hmulti 2 (NeZero.ne 2)] at h
    rw [← h]
    congr 2
    funext n
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [signedTriangularSeries_eq_tprod_odd_mul_expand_four, ← h_add_two, ← mul_assoc,
    mul_comm (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))),
    mul_assoc, tprod_one_sub_odd_mul_expand_two, mul_comm]

/-- For $k \ge 2$ even and $n$ odd, the sequence $a_k(n)$ satisfies the triangular number
recurrence
$$a_k(n) = \sum_{\substack{m \ge 1 \\ m(m+1)/2 \le n}}
  (-1)^{\frac{m(m+1)}{2} - 1} a_k\!\left(n - \frac{m(m+1)}{2}\right),$$
equivalently with sign $-\,(-1)^{m(m+1)/2} = (-1)^{\lceil m/2 \rceil - 1}$ matching
$a_k(n) = a_k(n-1) + a_k(n-3) - a_k(n-6) - a_k(n-10) + a_k(n-15) + a_k(n-21) - \cdots$. -/
theorem divisiblePartCount_triangular_recurrence {k n : ℕ} (hk : 2 ≤ k) (hkeven : Even k)
    (hnodd : Odd n) :
    (divisiblePartCount k n : ℤ) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m * (m + 1) / 2 ≤ n),
        -(Int.negOnePow ((m * (m + 1) / 2 : ℕ) : ℤ) : ℤ) *
          (divisiblePartCount k (n - m * (m + 1) / 2) : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  obtain ⟨k', hk'⟩ := hkeven
  have hk'_ne : k' ≠ 0 := by omega
  have hprod_even : ∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (i + 1))) =
      expand 2 (NeZero.ne 2) (∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (i + 1))) := by
    have hmulti : Multipliable fun i : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (i + 1)) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun d i hi ↦ ?_).multipliable
      rw [add_sub_cancel_left]
      exact pow_dvd_pow (X : ℤ⟦X⟧) (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)
    rw [expand_tprod hmulti 2 (NeZero.ne 2)]
    congr 1; funext i
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hexp_k : ∀ f : ℤ⟦X⟧, expand k (by omega) f =
      expand 2 (NeZero.ne 2) (expand k' hk'_ne f) := by
    intro f
    ext m
    have hk_eq : k = 2 * k' := by omega
    by_cases hd : 2 * k' ∣ m
    · obtain ⟨q, rfl⟩ := hd
      have h1 : coeff (2 * k' * q) (expand k (by omega) f) = coeff q f := by
        have := PowerSeries.coeff_expand_mul k (by omega) f q
        rwa [← hk_eq]
      rw [h1, mul_assoc, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) f (by rwa [hk_eq])]
      by_cases h2 : 2 ∣ m
      · obtain ⟨q, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul]
        exact (PowerSeries.coeff_expand_of_not_dvd k' hk'_ne f
          fun ⟨r, hr⟩ ↦ hd ⟨r, by rw [hr, mul_assoc]⟩).symm
      · exact (PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2).symm
  have hid : signedTriangularSeries ℤ * divisiblePartSeries ℤ k =
      expand 2 (NeZero.ne 2)
        ((∏' i : ℕ, (1 + (X : ℤ⟦X⟧) ^ (i + 1))) *
          expand k' hk'_ne (pentagonalSeries ℤ * dissect k 0 (divisiblePartWeightSeries ℤ k))) := by
    rw [← pentagonalSeries_mul_tprod_one_add_even ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_divisiblePartSeries ℤ hk]
    conv_lhs => rw [divisiblePartWeightSeries_eq_expand ℤ hk, ← map_mul]
    rw [hexp_k, hprod_even, ← map_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hid
  have hnot2 : ¬ 2 ∣ n := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hnodd
  rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hnot2, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [coeff_divisiblePartSeries] at hcoeff
  have htri_inj : Function.Injective (fun m : ℕ ↦ m * (m + 1) / 2) := by
    refine (strictMono_nat_of_lt_succ fun m ↦ ?_).injective
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have h2 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    rw [show m + 1 + 1 = m + 2 by omega]
    nlinarith
  have htri_le : ∀ m : ℕ, m * (m + 1) / 2 ≤ n → m ≤ n := by
    intro m hm
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    rcases m with _ | m
    · omega
    · nlinarith
  have hsum_tri : ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m * (m + 1) / 2 ≤ n),
      (Int.negOnePow ((m * (m + 1) / 2 : ℕ) : ℤ) : ℤ) *
        (divisiblePartCount k (n - m * (m + 1) / 2) : ℤ) = 0 := by
    rw [← hcoeff]
    refine Finset.sum_of_injOn (fun m : ℕ ↦ m * (m + 1) / 2) htri_inj.injOn ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro j hj hnot
      simp only [Finset.mem_range] at hj
      have hj_not : ∀ m : ℕ, m * (m + 1) / 2 ≠ j := by
        intro m hm
        apply hnot
        refine ⟨m, ?_, hm⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (htri_le m (by omega)), by omega⟩
      rw [coeff_signedTriangularSeries_eq_zero ℤ hj_not, zero_mul]
    · intro m _
      rw [coeff_signedTriangularSeries_tri, Int.negOnePow_ceilHalf_eq_negOnePow_tri, Int.cast_id]
  have h0mem : 0 ∈ (Finset.range (n + 1)).filter (fun m ↦ m * (m + 1) / 2 ≤ n) := by simp
  rw [← Finset.add_sum_erase _ _ h0mem] at hsum_tri
  have h0term : (Int.negOnePow ((0 * (0 + 1) / 2 : ℕ) : ℤ) : ℤ) *
      (divisiblePartCount k (n - 0 * (0 + 1) / 2) : ℤ) = (divisiblePartCount k n : ℤ) := by simp
  rw [h0term] at hsum_tri
  have herase : ((Finset.range (n + 1)).filter (fun m ↦ m * (m + 1) / 2 ≤ n)).erase 0 =
      (Finset.Icc 1 n).filter (fun m ↦ m * (m + 1) / 2 ≤ n) := by
    ext m
    simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase] at hsum_tri
  have heq : (divisiblePartCount k n : ℤ) =
      -∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m * (m + 1) / 2 ≤ n),
        (Int.negOnePow ((m * (m + 1) / 2 : ℕ) : ℤ) : ℤ) *
          (divisiblePartCount k (n - m * (m + 1) / 2) : ℤ) :=
    eq_neg_of_add_eq_zero_left hsum_tri
  rw [heq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### Square Power Identities and Recurrences (`\ref{t6.3}`, `\ref{t6.4}`, `\ref{t6.5}`) -/

/-- Gauss's square power product identity
$(q; q)_\infty (q; q^2)_\infty = \sum_{m \in \mathbb{Z}} (-1)^m q^{m^2} = \varphi(-q)$. -/
private lemma pentagonalSeries_mul_tprod_one_sub_odd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    pentagonalSeries R * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      rescale (-1 : R) (ramanujanPhi R) := by
  rw [rescale_neg_one_ramanujanPhi_eq_tprod, sq,
    mul_assoc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))),
    mul_comm (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))
      (expand 2 (NeZero.ne 2) (pentagonalSeries R)),
    ← mul_assoc, tprod_one_sub_odd_mul_expand_two]

/-- Doubled Gauss square power product identity
$(q; q)_\infty (-q; q^2)_\infty = \sum_{m \in \mathbb{Z}} (-1)^m q^{2m^2} = \varphi(-q^2)$. -/
private lemma pentagonalSeries_mul_tprod_one_add_odd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    pentagonalSeries R * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) =
      expand 2 (NeZero.ne 2) (rescale (-1 : R) (ramanujanPhi R)) := by
  rw [expand_two_rescale_neg_one_ramanujanPhi_eq_tprod]
  have h1 := tprod_one_sub_odd_mul_expand_two (R := R)
  have h2 := tprod_one_add_odd_mul_tprod_one_sub_odd (R := R)
  have h3 := tprod_one_sub_four_add_two_mul_expand_four (R := R)
  calc pentagonalSeries R * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)))
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) := by rw [h1]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by ring
    _ = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by rw [h2, ← h3]
    _ = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by ring

/-- Coefficient extraction for $\varphi(-q) \cdot A(q)$ for any sequence `a : ℕ → ℕ`. -/
private lemma coeff_rescale_neg_one_ramanujanPhi_mul (a : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (rescale (-1 : ℤ) (ramanujanPhi ℤ) * PowerSeries.mk fun m ↦ (a m : ℤ)) =
      (a n : ℤ) -
        2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt n), (-1 : ℤ) ^ (m - 1) * (a (n - m ^ 2) : ℤ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
  have hsq_inj : Function.Injective (fun m : ℕ ↦ m ^ 2) :=
    fun _ _ h ↦ Nat.pow_left_injective two_ne_zero h
  have hsplit : ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * coeff i (ramanujanPhi ℤ) * (a (n - i) : ℤ) =
      ∑ m ∈ Finset.range (Nat.sqrt n + 1),
        (-1 : ℤ) ^ (m ^ 2) * coeff (m ^ 2) (ramanujanPhi ℤ) * (a (n - m ^ 2) : ℤ) := by
    symm
    refine Finset.sum_of_injOn (fun m : ℕ ↦ m ^ 2) hsq_inj.injOn ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm ⊢
      have hle : m ≤ Nat.sqrt n := Nat.lt_succ_iff.mp hm
      have hsq : m ^ 2 ≤ n := by
        calc m ^ 2 ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left hle 2
          _ ≤ n := by rw [sq]; exact Nat.sqrt_le n
      dsimp only
      omega
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      have hj_nsq : ¬ IsSquare j := by
        rintro ⟨m, rfl⟩
        apply hnot
        refine ⟨m, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_range]
          have hle : m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
          omega
        · dsimp only; rw [sq]
      rw [coeff_ramanujanPhi_eq_zero ℤ hj_nsq, mul_zero, zero_mul]
  rw [hsplit, Finset.sum_range_succ']
  simp only [pow_zero, zero_pow two_ne_zero, coeff_ramanujanPhi_zero, mul_one, one_mul,
    Nat.sub_zero]
  have htail : ∑ x ∈ Finset.range (Nat.sqrt n),
      (-1 : ℤ) ^ ((x + 1) ^ 2) * coeff ((x + 1) ^ 2) (ramanujanPhi ℤ) *
        (a (n - (x + 1) ^ 2) : ℤ) =
      -(2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ (m - 1) * (a (n - m ^ 2) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun x ↦ x + 1) (fun m ↦ m - 1)
      (fun x hx ↦ by rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ Nat.add_sub_cancel _ 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega)
      fun x _ ↦ ?_
    rw [coeff_ramanujanPhi_sq ℤ (Nat.succ_ne_zero x), Nat.add_sub_cancel]
    have hpar : (-1 : ℤ) ^ ((x + 1) ^ 2) = -((-1 : ℤ) ^ x) := by
      rcases Nat.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hodd : Odd ((x + 1) ^ 2) := ⟨2 * t ^ 2 + 2 * t, by rw [ht]; ring⟩
        rw [hodd.neg_one_pow, (show Even x from ⟨t, ht⟩).neg_one_pow]
      · have hev' : Even ((x + 1) ^ 2) := ⟨2 * (t + 1) ^ 2, by rw [ht]; ring⟩
        rw [hev'.neg_one_pow, (show Odd x from ⟨t, ht⟩).neg_one_pow]; ring
    rw [hpar]
    ring
  rw [htail]
  ring

/-- Coefficient extraction for $\varphi(-q^2) \cdot A(q)$ for any sequence `a : ℕ → ℕ`. -/
private lemma coeff_expand_two_rescale_neg_one_ramanujanPhi_mul (a : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n
      (expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) *
        PowerSeries.mk fun m ↦ (a m : ℤ)) =
      (a n : ℤ) -
        2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
          (-1 : ℤ) ^ (m - 1) * (a (n - 2 * m ^ 2) : ℤ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have h2sq_inj : Function.Injective (fun m : ℕ ↦ 2 * m ^ 2) :=
    fun _ _ h ↦ Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_left Nat.two_pos h)
  have hsplit : ∑ i ∈ Finset.range (n + 1),
      coeff i (expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ))) * (a (n - i) : ℤ) =
      ∑ m ∈ Finset.range (Nat.sqrt (n / 2) + 1),
        (-1 : ℤ) ^ (m ^ 2) * coeff (m ^ 2) (ramanujanPhi ℤ) * (a (n - 2 * m ^ 2) : ℤ) := by
    symm
    refine Finset.sum_of_injOn (fun m : ℕ ↦ 2 * m ^ 2) h2sq_inj.injOn ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm ⊢
      have hle : m ≤ Nat.sqrt (n / 2) := Nat.lt_succ_iff.mp hm
      have hsq : m ^ 2 ≤ n / 2 := by
        calc m ^ 2 ≤ Nat.sqrt (n / 2) ^ 2 := Nat.pow_le_pow_left hle 2
          _ ≤ n / 2 := by rw [sq]; exact Nat.sqrt_le (n / 2)
      dsimp only
      omega
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      by_cases h2 : 2 ∣ j
      · obtain ⟨q, rfl⟩ := h2
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]
        have hq_nsq : ¬ IsSquare q := by
          rintro ⟨m, rfl⟩
          apply hnot
          refine ⟨m, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_range]
            have hle : m ≤ Nat.sqrt (n / 2) := Nat.le_sqrt.mpr (by omega)
            omega
          · dsimp only; rw [sq]
        rw [coeff_ramanujanPhi_eq_zero ℤ hq_nsq, mul_zero, zero_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2, zero_mul]
    · intro m _
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale]
  rw [hsplit, Finset.sum_range_succ']
  simp only [pow_zero, zero_pow two_ne_zero, coeff_ramanujanPhi_zero, mul_one, one_mul,
    mul_zero, Nat.sub_zero]
  have htail : ∑ x ∈ Finset.range (Nat.sqrt (n / 2)),
      (-1 : ℤ) ^ ((x + 1) ^ 2) * coeff ((x + 1) ^ 2) (ramanujanPhi ℤ) *
        (a (n - 2 * (x + 1) ^ 2) : ℤ) =
      -(2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (a (n - 2 * m ^ 2) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun x ↦ x + 1) (fun m ↦ m - 1)
      (fun x hx ↦ by rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ Nat.add_sub_cancel _ 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega)
      fun x _ ↦ ?_
    rw [coeff_ramanujanPhi_sq ℤ (Nat.succ_ne_zero x), Nat.add_sub_cancel]
    have hpar : (-1 : ℤ) ^ ((x + 1) ^ 2) = -((-1 : ℤ) ^ x) := by
      rcases Nat.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hodd : Odd ((x + 1) ^ 2) := ⟨2 * t ^ 2 + 2 * t, by rw [ht]; ring⟩
        rw [hodd.neg_one_pow, (show Even x from ⟨t, ht⟩).neg_one_pow]
      · have hev' : Even ((x + 1) ^ 2) := ⟨2 * (t + 1) ^ 2, by rw [ht]; ring⟩
        rw [hev'.neg_one_pow, (show Odd x from ⟨t, ht⟩).neg_one_pow]; ring
    rw [hpar]
    ring
  rw [htail]
  ring

/-- Symmetry relation $g_k(q) = f_k(-q)$ between the two series
$f_k(q) = \varphi(-q) A_k(q)$ and $g_k(q) = \varphi(-q^2) A_k(q)$ for even $k \ge 2$. -/
private lemma rescale_neg_one_fk_eq_gk {k : ℕ} (hk : 2 ≤ k) (hkeven : Even k) :
    rescale (-1 : ℤ) (rescale (-1 : ℤ) (ramanujanPhi ℤ) * divisiblePartSeries ℤ k) =
      expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) * divisiblePartSeries ℤ k := by
  let _ : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  obtain ⟨k', hk'⟩ := hkeven
  have hfk : rescale (-1 : ℤ) (ramanujanPhi ℤ) * divisiblePartSeries ℤ k =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
        expand k (by omega) (pentagonalSeries ℤ * dissect k 0 (divisiblePartWeightSeries ℤ k)) := by
    rw [← pentagonalSeries_mul_tprod_one_sub_odd ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_divisiblePartSeries ℤ hk]
    conv_lhs => rw [divisiblePartWeightSeries_eq_expand ℤ hk, ← map_mul]
  have hgk : expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) * divisiblePartSeries ℤ k =
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) *
        expand k (by omega) (pentagonalSeries ℤ * dissect k 0 (divisiblePartWeightSeries ℤ k)) := by
    rw [← pentagonalSeries_mul_tprod_one_add_odd ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_divisiblePartSeries ℤ hk]
    conv_lhs => rw [divisiblePartWeightSeries_eq_expand ℤ hk, ← map_mul]
  have hres_even : ∀ f : ℤ⟦X⟧, rescale (-1 : ℤ) (expand k (by omega) f) =
      expand k (by omega) f := by
    intro f
    ext m
    rw [PowerSeries.coeff_rescale]
    by_cases h : k ∣ m
    · obtain ⟨q, rfl⟩ := h
      have hev : Even (k * q) := by
        rw [hk', add_mul]
        exact ⟨k' * q, rfl⟩
      rw [hev.neg_one_pow, one_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) f h, mul_zero]
  have hres_odd : rescale (-1 : ℤ) (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have h1 := (hasProd_one_sub_X_pow_odd ℤ).tprod_eq
    have h2 := (hasProd_oddDistinctsSeries ℤ).tprod_eq
    rw [h1, ← h2]
    ext m
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
    simp
  rw [hfk, hgk, map_mul, hres_odd, hres_even]

/-- For $k \ge 2$ even and $n$ odd, the sequence $a_k(n)$ satisfies the square power recurrence
$$a_k(n) = \sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} a_k(n - m^2)
  + \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} a_k(n - 2m^2).$$ -/
theorem divisiblePartCount_square_recurrence {k n : ℕ} (hk : 2 ≤ k) (hkeven : Even k)
    (hnodd : Odd n) :
    (divisiblePartCount k n : ℤ) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt n), (-1 : ℤ) ^ (m - 1) * (divisiblePartCount k (n - m ^ 2) : ℤ) +
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (divisiblePartCount k (n - 2 * m ^ 2) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (rescale_neg_one_fk_eq_gk hk hkeven)
  rw [PowerSeries.coeff_rescale, hnodd.neg_one_pow, neg_one_mul,
    divisiblePartSeries_def,
    coeff_rescale_neg_one_ramanujanPhi_mul (divisiblePartCount k) n,
    coeff_expand_two_rescale_neg_one_ramanujanPhi_mul (divisiblePartCount k) n] at h
  linarith

/-- For $k \ge 2$ and $n$ both even,
$$\sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} a_k(n - m^2)
  = \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} a_k(n - 2m^2).$$ -/
theorem divisiblePartCount_square_identity_of_even {k n : ℕ} (hk : 2 ≤ k) (hkeven : Even k)
    (hneven : Even n) :
    ∑ m ∈ Finset.Icc 1 (Nat.sqrt n), (-1 : ℤ) ^ (m - 1) * (divisiblePartCount k (n - m ^ 2) : ℤ) =
    ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
      (-1 : ℤ) ^ (m - 1) * (divisiblePartCount k (n - 2 * m ^ 2) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (rescale_neg_one_fk_eq_gk hk hkeven)
  rw [PowerSeries.coeff_rescale, hneven.neg_one_pow, one_mul,
    divisiblePartSeries_def,
    coeff_rescale_neg_one_ramanujanPhi_mul (divisiblePartCount k) n,
    coeff_expand_two_rescale_neg_one_ramanujanPhi_mul (divisiblePartCount k) n] at h
  linarith

/-- Choliy–Kolitsch–Sills identity: for $n$ even,
$$p(n) - \sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} p(n - m^2)
  - \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} p(n - 2m^2) = p_{\mathcal{DO}}(n),$$
where $p_{\mathcal{DO}}(n) = |\mathrm{oddDistincts}(n)|$ is the number of partitions of $n$ into
distinct odd parts. -/
theorem partition_cks_identity_of_even {n : ℕ} (hneven : Even n) :
    (Fintype.card n.Partition : ℤ) -
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - m ^ 2).Partition : ℤ) -
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℤ) =
      ((oddDistincts n).card : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hf : rescale (-1 : ℤ) (ramanujanPhi ℤ) * partitionSeries ℤ =
      rescale (-1 : ℤ) (oddDistinctsSeries ℤ) := by
    rw [← pentagonalSeries_mul_tprod_one_sub_odd ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_partitionSeries ℤ, mul_one, (hasProd_one_sub_X_pow_odd ℤ).tprod_eq]
  have hg : expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) * partitionSeries ℤ =
      oddDistinctsSeries ℤ := by
    rw [← pentagonalSeries_mul_tprod_one_add_odd ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_partitionSeries ℤ, mul_one, (hasProd_oddDistinctsSeries ℤ).tprod_eq]
  have hcf := congrArg (PowerSeries.coeff n) hf
  have hcg := congrArg (PowerSeries.coeff n) hg
  rw [PowerSeries.coeff_rescale, hneven.neg_one_pow, one_mul, coeff_oddDistinctsSeries,
    partitionSeries_def,
    coeff_rescale_neg_one_ramanujanPhi_mul (fun m ↦ Fintype.card m.Partition) n] at hcf
  rw [coeff_oddDistinctsSeries, partitionSeries_def,
    coeff_expand_two_rescale_neg_one_ramanujanPhi_mul (fun m ↦ Fintype.card m.Partition) n] at hcg
  linarith

/-- Integer square-power identity for the partition function: for $n$ even,
$$\sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} p(n - m^2)
  = \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} p(n - 2m^2)$$
and twice their common value equals $p(n) - p_{\mathcal{DO}}(n)$. -/
theorem partition_square_identity_of_even {n : ℕ} (hneven : Even n) :
    (∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - m ^ 2).Partition : ℤ) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℤ)) ∧
    2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℤ) =
      (Fintype.card n.Partition : ℤ) - ((oddDistincts n).card : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hf : rescale (-1 : ℤ) (ramanujanPhi ℤ) * partitionSeries ℤ =
      rescale (-1 : ℤ) (oddDistinctsSeries ℤ) := by
    rw [← pentagonalSeries_mul_tprod_one_sub_odd ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_partitionSeries ℤ, mul_one, (hasProd_one_sub_X_pow_odd ℤ).tprod_eq]
  have hg : expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (ramanujanPhi ℤ)) * partitionSeries ℤ =
      oddDistinctsSeries ℤ := by
    rw [← pentagonalSeries_mul_tprod_one_add_odd ℤ, mul_comm (pentagonalSeries ℤ), mul_assoc,
      pentagonalSeries_mul_partitionSeries ℤ, mul_one, (hasProd_oddDistinctsSeries ℤ).tprod_eq]
  have hcf := congrArg (PowerSeries.coeff n) hf
  have hcg := congrArg (PowerSeries.coeff n) hg
  rw [PowerSeries.coeff_rescale, hneven.neg_one_pow, one_mul, coeff_oddDistinctsSeries,
    partitionSeries_def,
    coeff_rescale_neg_one_ramanujanPhi_mul (fun m ↦ Fintype.card m.Partition) n] at hcf
  rw [coeff_oddDistinctsSeries, partitionSeries_def,
    coeff_expand_two_rescale_neg_one_ramanujanPhi_mul (fun m ↦ Fintype.card m.Partition) n] at hcg
  constructor <;> linarith

/-- Rational square-power identity for the partition function: for $n$ even,
$$\sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} p(n - m^2)
  = \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} p(n - 2m^2)
  = \frac{p(n) - p_{\mathcal{DO}}(n)}{2}.$$ -/
theorem partition_square_identity_of_even_rat {n : ℕ} (hneven : Even n) :
    (∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℚ) ^ (m - 1) * (Fintype.card (n - m ^ 2).Partition : ℚ) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℚ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℚ)) ∧
    (∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℚ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℚ) =
      ((Fintype.card n.Partition : ℚ) - ((oddDistincts n).card : ℚ)) / 2) := by
  obtain ⟨h1, h2⟩ := partition_square_identity_of_even hneven
  have h1q : ((∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - m ^ 2).Partition : ℤ) : ℤ) : ℚ) =
      ((∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℤ) : ℤ) : ℚ) :=
    congrArg Int.cast h1
  have h2q : ((2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (Fintype.card (n - 2 * m ^ 2).Partition : ℤ) : ℤ) : ℚ) =
      (((Fintype.card n.Partition : ℤ) - ((oddDistincts n).card : ℤ) : ℤ) : ℚ) :=
    congrArg Int.cast h2
  push_cast at h1q h2q
  exact ⟨h1q, by linarith⟩

/-! ### Concluding Remarks (Section 7) -/

/-- For $k \ge 2$, $1 \le m$, $m \mid k$, and $m \nmid n$, the $n$-th coefficient of
$(q; q)_\infty (-q^m; q^m)_\infty \sum_{j=0}^\infty a_k(j) q^j$ vanishes. -/
theorem coeff_pentagonal_mul_neg_expand_mul_divisiblePartSeries_eq_zero (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hmk : m ∣ k)
    (hnd : ¬ m ∣ n) :
    PowerSeries.coeff n
      (pentagonalSeries R * (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (m * (i + 1)))) *
        divisiblePartSeries R k) = 0 := by
  obtain ⟨q, hkq⟩ := hmk
  have hq_ne : q ≠ 0 := by
    intro hq0; rw [hq0, mul_zero] at hkq; omega
  have hm_ne : m ≠ 0 := by omega
  have hmulti : Multipliable fun i : ℕ ↦ (1 + (X : R⟦X⟧) ^ (i + 1)) := by
    refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun d i hi ↦ ?_).multipliable
    rw [add_sub_cancel_left]
    exact pow_dvd_pow (X : R⟦X⟧) (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)
  have hprod_m : (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (m * (i + 1)))) =
      expand m hm_ne (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1))) := by
    rw [expand_tprod hmulti m hm_ne]
    congr 1; funext i
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hexp_k : ∀ f : R⟦X⟧, expand k (by omega) f =
      expand m hm_ne (expand q hq_ne f) := by
    intro f
    ext r
    by_cases hdr : m * q ∣ r
    · obtain ⟨t, rfl⟩ := hdr
      have h1 : coeff (m * q * t) (expand k (by omega) f) = coeff t f := by
        have := PowerSeries.coeff_expand_mul k (by omega) f t
        rwa [← hkq]
      rw [h1, mul_assoc, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) f (by rwa [hkq])]
      by_cases hmr : m ∣ r
      · obtain ⟨t, rfl⟩ := hmr
        rw [PowerSeries.coeff_expand_mul]
        exact (PowerSeries.coeff_expand_of_not_dvd q hq_ne f
          fun ⟨s, hs⟩ ↦ hdr ⟨s, by rw [hs, mul_assoc]⟩).symm
      · exact (PowerSeries.coeff_expand_of_not_dvd m hm_ne _ hmr).symm
  have hid : pentagonalSeries R * (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (m * (i + 1)))) *
      divisiblePartSeries R k =
      expand m hm_ne ((∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1))) *
        expand q hq_ne (pentagonalSeries R * dissect k 0 (divisiblePartWeightSeries R k))) := by
    rw [mul_comm (pentagonalSeries R), mul_assoc,
      pentagonalSeries_mul_divisiblePartSeries R hk]
    conv_lhs => rw [divisiblePartWeightSeries_eq_expand R hk, ← map_mul]
    rw [hexp_k, hprod_m, ← map_mul]
  rw [hid, PowerSeries.coeff_expand_of_not_dvd m hm_ne _ hnd]

/-- For even $k \ge 2$ and arbitrary $n \in \mathbb{N}$, the recurrence
$a_k(n) = 2 \sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} a_k(n - m^2)$ holds if and only if
$a_k(n) = 2 \sum_{m=1}^{\lfloor\sqrt{n/2}\rfloor} (-1)^{m-1} a_k(n - 2m^2)$ holds. -/
theorem divisiblePartCount_square_recurrence_iff {k : ℕ} (hk : 2 ≤ k) (hkeven : Even k) (n : ℕ) :
    ((divisiblePartCount k n : ℤ) =
      2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ (m - 1) * (divisiblePartCount k (n - m ^ 2) : ℤ)) ↔
    ((divisiblePartCount k n : ℤ) =
      2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n / 2)),
        (-1 : ℤ) ^ (m - 1) * (divisiblePartCount k (n - 2 * m ^ 2) : ℤ)) := by
  rcases Nat.even_or_odd n with hne | hno
  · have h := divisiblePartCount_square_identity_of_even hk hkeven hne
    rw [h]
  · have h := divisiblePartCount_square_recurrence hk hkeven hno
    constructor <;> intro h' <;> linarith

/-- For $n \in \mathbb{N}$, the $k = 2$ square-power recurrence
$a_2(n) = 2 \sum_{m=1}^{\lfloor\sqrt{n}\rfloor} (-1)^{m-1} a_2(n - m^2)$ holds if and only if the
$q^n$ coefficient vanishes in
$$(q; q^2)_\infty (q^2; q^2)_\infty \sum_{m=1}^{\infty} \frac{q^{2m}}{1 + q^{2m}}
  = (q; q)_\infty \sum_{m=1}^{\infty} \frac{q^{2m}}{1 + q^{2m}}.$$ -/
theorem coeff_pentagonal_mul_weight_two_eq_zero_iff (n : ℕ) :
    PowerSeries.coeff n (pentagonalSeries ℤ * divisiblePartWeightSeries ℤ 2) = 0 ↔
      (divisiblePartCount 2 n : ℤ) =
        2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt n),
          (-1 : ℤ) ^ (m - 1) * (divisiblePartCount 2 (n - m ^ 2) : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hprod : pentagonalSeries ℤ * divisiblePartWeightSeries ℤ 2 =
      rescale (-1 : ℤ) (ramanujanPhi ℤ) * divisiblePartSeries ℤ 2 := by
    rw [← tprod_one_sub_odd_mul_expand_two (R := ℤ), mul_assoc,
      ← pentagonalSeries_mul_divisiblePartSeries ℤ (le_refl 2),
      ← mul_assoc, mul_comm (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))),
      pentagonalSeries_mul_tprod_one_sub_odd ℤ]
  have hc := congrArg (PowerSeries.coeff n) hprod
  rw [divisiblePartSeries_def,
    coeff_rescale_neg_one_ramanujanPhi_mul (divisiblePartCount 2) n] at hc
  rw [hc, sub_eq_zero]

end Papers.arxiv_2010_02788
