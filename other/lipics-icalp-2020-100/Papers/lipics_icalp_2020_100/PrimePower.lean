module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen
   Wu, Zhiyu Xia, and Yufan Zheng, "On the Degree of Boolean Functions as Polynomials over
   $\mathbb{Z}_{m}$", lipics-icalp-2020-100, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.100.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_100.Mahler
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight Lower Bound for Modulo-`p ^ k` Degree of Symmetric Boolean Functions

This module formalizes Section 3.1 of `lipics-icalp-2020-100`, culminating in Theorem 1.3:

- Theorem 3.1: Lucas's theorem (via Mathlib's `Choose.choose_modEq_prod_range_choose_nat`).
- Lemma 3.2: Low modulo-`p ^ k` degree (`≤ p ^ t - 1`) forces `p ^ t`-periodicity.
- Lemma 3.3: Symmetric functions with base-`p` period `p` have exact modulo-`p ^ k` degree
  `(p - 1) * k` for `n ≥ (p - 1) * k`.
- Proposition 3.5: Unimodularity `det(C) = ±1` of the generalized binomial matrix
  `C_{i, j} = C(-j, i)`.
- Lemma 3.4: Kernel analysis of the Mahler coefficient matrix `S` yielding
  `deg_{p ^ k}(f) ≥ (k - 1) * φ(p ^ t) + p ^ (t - 1)` (`= (k - 2) * φ(p ^ t) + p ^ t` in `ℤ`)
  whenever `π_p(f) = p ^ t` and `n ≥ (k - 1) * φ(p ^ t) + p ^ t - 1`.
- Theorem 1.3: Tight lower bound `deg_{p ^ k}(f) ≥ (p - 1) * k` for non-trivial symmetric `f`
  with `n ≥ (k - 1) * φ(p ^ μ) + p ^ μ - 1` where `μ = Nat.clog p ((p - 1) * k)`, together with
  a counterexample witness for the literal `⌈log_p((p - 1) * k - 1)⌉` threshold at
  `p = 2, k = 3, n = 3, f = NAE_3`.
-/

public section

namespace Papers.lipics_icalp_2020_100

open Cslib Cslib.BitString Finset Matrix

/-! ### Theorem 3.1 (Lucas) and Lemma 3.2 -/

/-- **Theorem 3.1 (Lucas)**: Binomial coefficients modulo a prime `p` factor digit-by-digit in
base `p`. -/
theorem lucas_theorem {p n m v : ℕ} (hp : p.Prime) (hn : n < p ^ v) (hm : m < p ^ v) :
    n.choose m ≡ ∏ i ∈ range v, (n / p ^ i % p).choose (m / p ^ i % p) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  exact Choose.choose_modEq_prod_range_choose_nat hn hm

lemma choose_modEq_of_mod_eq_prime_pow {p t a b j : ℕ} (hp : p.Prime) (hj : j < p ^ t)
    (hab : a % p ^ t = b % p ^ t) :
    a.choose j ≡ b.choose j [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := a) (k := j) t
  have h2 := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := b) (k := j) t
  have hjdiv : j / p ^ t = 0 := Nat.div_eq_of_lt hj
  rw [hjdiv, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1 h2
  have hdig : ∀ i ∈ range t, a / p ^ i % p = b / p ^ i % p := by
    intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    have hpow_dvd : p ^ (i + 1) ∣ p ^ t := Nat.pow_dvd_pow p hit
    have hmod_eq : ∀ x, x / p ^ i % p = (x % p ^ t) / p ^ i % p := by
      intro x
      have hdiv_mod : x = (x / p ^ t) * p ^ t + x % p ^ t := (Nat.div_add_mod' x (p ^ t)).symm
      have hpt : p ^ t = p ^ (t - i) * p ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hit)]
      have hpos : 0 < p ^ i := Nat.pow_pos hp.pos
      have h1' : x / p ^ i = (x / p ^ t) * p ^ (t - i) + (x % p ^ t) / p ^ i := by
        have hx_eq : x = p ^ i * ((x / p ^ t) * p ^ (t - i)) + x % p ^ t := by
          calc x = (x / p ^ t) * p ^ t + x % p ^ t := hdiv_mod
            _ = (x / p ^ t) * (p ^ (t - i) * p ^ i) + x % p ^ t := by rw [hpt]
            _ = p ^ i * ((x / p ^ t) * p ^ (t - i)) + x % p ^ t := by ring
        conv_lhs => rw [hx_eq]
        rw [Nat.mul_add_div hpos]
      rw [h1', Nat.add_mod]
      have hdvd_p : p ∣ p ^ (t - i) := dvd_pow_self p (by omega)
      have hzero : ((x / p ^ t) * p ^ (t - i)) % p = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd_p _)
      rw [hzero, zero_add, Nat.mod_mod]
    rw [hmod_eq a, hmod_eq b, hab]
  have hprod : (∏ i ∈ range t, ((a / p ^ i % p).choose (j / p ^ i % p) : ℤ)) =
      ∏ i ∈ range t, ((b / p ^ i % p).choose (j / p ^ i % p) : ℤ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hdig i hi]
  have hZ : (a.choose j : ℤ) ≡ (b.choose j : ℤ) [ZMOD p] := by
    have h1' : (a.choose j : ℤ) ≡
        ∏ i ∈ range t, ((a / p ^ i % p).choose (j / p ^ i % p) : ℤ) [ZMOD p] := by
      simpa using h1
    have h2' : (b.choose j : ℤ) ≡
        ∏ i ∈ range t, ((b / p ^ i % p).choose (j / p ^ i % p) : ℤ) [ZMOD p] := by
      simpa using h2
    exact h1'.trans (hprod ▸ h2'.symm)
  exact Int.natCast_modEq_iff.mp hZ

/-- **Lemma 3.2**: For prime `p`, `k ≥ 1`, `t : ℕ`, and a symmetric Boolean function `f`,
if `deg_{p ^ k}(f) ≤ p ^ t - 1`, then `f` is `p ^ t`-periodic. -/
theorem isPeriodic_of_modDegree_le_prime_pow_sub_one {p t k n : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {f : BooleanFunction n} (hfs : IsSymmetric f)
    (hdeg : modDegree (p ^ k) f ≤ p ^ t - 1) :
    IsPeriodic f (p ^ t) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg_p : modDegree p f ≤ p ^ t - 1 :=
    (modDegree_le_of_dvd (dvd_pow_self p (by omega)) f).trans hdeg
  intro a b ha hb hdvd
  have hab : a % p ^ t = b % p ^ t := by
    have hz : (b : ℤ) ≡ (a : ℤ) [ZMOD ((p ^ t : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr hdvd
    exact_mod_cast hz.symm
  have heval : ∀ x, x ≤ n →
      bitVal (ZMod p) (univariate f x) =
        ∑ j ∈ range (min n (p ^ t - 1) + 1), mahlerCoeff p f j * (x.choose j : ZMod p) := by
    intro x hx
    have hZ := mahlerCoeffZ_eval f (d := n) hx
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hZ
    push_cast at hcast
    simp only [paddedUnivariate_apply, hx, ↓reduceIte] at hcast
    have hbit : ((bitVal ℤ (univariate f x) : ℤ) : ZMod p) = bitVal (ZMod p) (univariate f x) := by
      cases univariate f x <;> simp [bitVal]
    rw [hbit] at hcast
    rw [← hcast]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_
    intro j hj hnj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgt : p ^ t - 1 < j := by
      rw [Finset.mem_range] at hnj
      omega
    have hzero : mahlerCoeff p f j = 0 :=
      (modDegree_le_iff_mahlerCoeff p hfs (p ^ t - 1)).mp hdeg_p j hgt hjn
    rw [hzero, zero_mul]
  have heq_val : bitVal (ZMod p) (univariate f a) = bitVal (ZMod p) (univariate f b) := by
    rw [heval a ha, heval b hb]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < p ^ t := by
      have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
      have := Finset.mem_range.mp hj
      omega
    have hmod := choose_modEq_of_mod_eq_prime_pow hp hjlt hab
    have hz : (a.choose j : ZMod p) = (b.choose j : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    rw [hz]
  cases ha' : univariate f a <;> cases hb' : univariate f b
  · rfl
  · rw [ha', hb'] at heq_val; simp [bitVal] at heq_val
  · rw [ha', hb'] at heq_val; simp [bitVal] at heq_val
  · rfl

/-! ### Lemma 3.3: Exact degree for base-`p` period `p` -/

lemma paddedUnivariate_eq_sum_modIndicator {L n : ℕ} (hL : 0 < L) {f : BooleanFunction n}
    (hper : IsPeriodic f L) (hLn : L - 1 ≤ n) {i : ℕ} (hi : i ≤ n) :
    paddedUnivariate f i =
      ∑ a ∈ range L, bitVal ℤ (univariate f a) * modIndicator a L i := by
  have himod : i % L < L := Nat.mod_lt i hL
  rw [Finset.sum_eq_single (i % L)]
  · have himod_n : i % L ≤ n := by omega
    have hdvd : (L : ℤ) ∣ (i : ℤ) - (i % L : ℕ) := by
      refine ⟨(i / L : ℕ), ?_⟩
      have := Nat.div_add_mod i L
      omega
    have hu : univariate f i = univariate f (i % L) := hper i (i % L) hi himod_n hdvd
    simp [paddedUnivariate_apply, hi, modIndicator_apply, hu]
  · intro a ha hne
    have halt : a < L := Finset.mem_range.mp ha
    have hmod_ne : i % L ≠ a % L := by
      rw [Nat.mod_eq_of_lt halt]
      exact Ne.symm hne
    simp [modIndicator_apply, hmod_ne]
  · intro h; exact absurd (Finset.mem_range.mpr himod) h

/-- **Lemma 3.3**: If `f` is a symmetric Boolean function with `π_p(f) = p` and `n ≥ (p - 1) * k`
(for prime `p` and `k ≥ 1`), then `deg_{p ^ k}(f) = (p - 1) * k`. -/
theorem modDegree_eq_of_basePeriod_prime {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {f : BooleanFunction n} (hfs : IsSymmetric f) (hpi : basePeriod p f = p)
    (hn : (p - 1) * k ≤ n) :
    modDegree (p ^ k) f = (p - 1) * k := by
  have hper : IsPeriodic f (p ^ 1) := by
    have h := isPeriodic_basePeriod hp.two_le f
    rwa [hpi, ← pow_one p] at h
  have hd_eq : (k - 1) * Nat.totient (p ^ 1) + p ^ 1 - 1 = (p - 1) * k := by
    rw [pow_one, Nat.totient_prime hp]
    have hp2 : 2 ≤ p := hp.two_le
    calc (k - 1) * (p - 1) + p - 1 = (k - 1) * (p - 1) + (p - 1) := by omega
      _ = ((k - 1) + 1) * (p - 1) := by ring
      _ = k * (p - 1) := by rw [Nat.sub_add_cancel hk]
      _ = (p - 1) * k := by ring
  refine le_antisymm ?_ ?_
  · have hle := modDegree_le_of_isPeriodic_prime_pow hp le_rfl hk hfs hper
    rwa [hd_eq] at hle
  · set d := (p - 1) * k
    have hpn : p - 1 ≤ n := by
      calc p - 1 = (p - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (p - 1) * k := Nat.mul_le_mul_left _ hk
        _ ≤ n := hn
    have hsum_eq : ∀ i ≤ d,
        paddedUnivariate f i =
          ∑ a ∈ range p, bitVal ℤ (univariate f a) * modIndicator a p i :=
      fun i hi => paddedUnivariate_eq_sum_modIndicator hp.pos (by simpa using hper) hpn
        (hi.trans hn)
    have hcoeff : mahlerCoeff (p ^ k) f d =
        ∑ a ∈ range p,
          (bitVal ℤ (univariate f a) : ZMod (p ^ k)) *
            ((fwdDiff^[d] (modIndicator a p) 0 : ℤ) : ZMod (p ^ k)) := by
      rw [mahlerCoeff_eq, mahlerCoeffZ_eq, fwdDiff_iter_eq_of_eq_on hsum_eq]
      have hlin : fwdDiff^[d]
          (fun i => ∑ a ∈ range p, bitVal ℤ (univariate f a) * modIndicator a p i) 0 =
          ∑ a ∈ range p, bitVal ℤ (univariate f a) * fwdDiff^[d] (modIndicator a p) 0 := by
        rw [fwdDiff_iter_eq_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [fwdDiff_iter_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
      push_cast
      rfl
    have hshift : ∀ a ∈ range p,
        ((fwdDiff^[d] (modIndicator a p) 0 : ℤ) : ZMod (p ^ k)) =
          ((fwdDiff^[d] (dvdIndicator p) 0 : ℤ) : ZMod (p ^ k)) := by
      intro a _
      have hs := modIndicator_mahler_shift (p := p) (t := 1) (k := k) (a := a) (ℓ := d)
        hp le_rfl hk (by rw [hd_eq])
      rw [hd_eq, pow_one] at hs
      simpa [negNatChoose_zero] using hs
    set N := ((range p).filter (fun a => univariate f a = true)).card
    have hN_sum :
        (∑ a ∈ range p, (bitVal ℤ (univariate f a) : ZMod (p ^ k))) = (N : ZMod (p ^ k)) := by
      simp only [N, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases univariate f a <;> simp [bitVal]
    have hcoeff_prod : mahlerCoeff (p ^ k) f d =
        (N : ZMod (p ^ k)) * ((fwdDiff^[d] (dvdIndicator p) 0 : ℤ) : ZMod (p ^ k)) := by
      rw [hcoeff]
      have h1 : ∑ a ∈ range p,
          (bitVal ℤ (univariate f a) : ZMod (p ^ k)) *
            ((fwdDiff^[d] (modIndicator a p) 0 : ℤ) : ZMod (p ^ k)) =
          ∑ a ∈ range p,
            (bitVal ℤ (univariate f a) : ZMod (p ^ k)) *
              ((fwdDiff^[d] (dvdIndicator p) 0 : ℤ) : ZMod (p ^ k)) :=
        Finset.sum_congr rfl fun a ha => by rw [hshift a ha]
      rw [h1, ← Finset.sum_mul, hN_sum]
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      have hall_false : ∀ a < p, univariate f a = false := by
        intro a ha
        by_contra hne
        have htrue : univariate f a = true := by cases h : univariate f a <;> simp_all
        have hmem : a ∈ (range p).filter (fun a => univariate f a = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, htrue⟩
        have hpos : 0 < N := Finset.card_pos.mpr ⟨a, hmem⟩
        omega
      have hconst : ¬IsNonTrivial f := by
        rw [hfs.isNonTrivial_iff_univariate]
        push Not
        intro a b ha hb
        have ha' : univariate f a = univariate f (a % p) := by
          refine hper a (a % p) ha (by have := Nat.mod_lt a hp.pos; omega) ?_
          rw [pow_one]
          exact ⟨(a / p : ℕ), by have := Nat.div_add_mod a p; omega⟩
        have hb' : univariate f b = univariate f (b % p) := by
          refine hper b (b % p) hb (by have := Nat.mod_lt b hp.pos; omega) ?_
          rw [pow_one]
          exact ⟨(b / p : ℕ), by have := Nat.div_add_mod b p; omega⟩
        rw [ha', hb', hall_false _ (Nat.mod_lt a hp.pos), hall_false _ (Nat.mod_lt b hp.pos)]
      have h1 := (basePeriod_eq_one_iff hp.two_le hfs).mpr hconst
      have hp2 := hp.two_le
      omega
    have hN_lt : N < p := by
      by_contra hge
      have hNp : N = p := le_antisymm ((Finset.card_filter_le _ _).trans_eq (Finset.card_range p))
        (by omega)
      have hall_true : ∀ a < p, univariate f a = true := by
        intro a ha
        have hfull : (range p).filter (fun a => univariate f a = true) = range p :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [Finset.card_range]; omega)
        have hmem : a ∈ (range p).filter (fun a => univariate f a = true) := by
          rw [hfull]; exact Finset.mem_range.mpr ha
        exact (Finset.mem_filter.mp hmem).2
      have hconst : ¬IsNonTrivial f := by
        rw [hfs.isNonTrivial_iff_univariate]
        push Not
        intro a b ha hb
        have ha' : univariate f a = univariate f (a % p) := by
          refine hper a (a % p) ha (by have := Nat.mod_lt a hp.pos; omega) ?_
          rw [pow_one]
          exact ⟨(a / p : ℕ), by have := Nat.div_add_mod a p; omega⟩
        have hb' : univariate f b = univariate f (b % p) := by
          refine hper b (b % p) hb (by have := Nat.mod_lt b hp.pos; omega) ?_
          rw [pow_one]
          exact ⟨(b / p : ℕ), by have := Nat.div_add_mod b p; omega⟩
        rw [ha', hb', hall_true _ (Nat.mod_lt a hp.pos), hall_true _ (Nat.mod_lt b hp.pos)]
      have h1 := (basePeriod_eq_one_iff hp.two_le hfs).mpr hconst
      have hp2 := hp.two_le
      omega
    refine le_modDegree_of_mahlerCoeff_ne_zero hfs hn ?_
    rw [hcoeff_prod]
    have hlead := fwdDiff_dvdIndicator_leading_modEq (p := p) (t := 1) hp le_rfl k hk
    rw [hd_eq, pow_one] at hlead
    have hleadZ : ((fwdDiff^[d] (dvdIndicator p) 0 : ℤ) : ZMod (p ^ k)) =
        (((-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p - 1) : ℤ) : ZMod (p ^ k)) :=
      (ZMod.intCast_eq_intCast_iff _ _ (p ^ k)).mpr hlead
    rw [hleadZ, ← Int.cast_natCast N, ← Int.cast_mul]
    intro h0
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (N : ℤ) * ((-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p - 1)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mp h0
    have hnat_dvd : p ^ k ∣ N * p ^ (k - 1) := by
      have h1 := Int.ofNat_dvd_left.mp hdvd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have hpk : p ^ k = p * p ^ (k - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hpk] at hnat_dvd
    have hpN : p ∣ N := (mul_dvd_mul_iff_right (Nat.pow_pos hp.pos).ne').mp hnat_dvd
    exact Nat.not_dvd_of_pos_of_lt hN_pos hN_lt hpN

/-! ### Proposition 3.5: Unimodularity of the matrix `C_{i, j} = C(-j, i)` -/

/-- The `m × m` generalized binomial matrix `C_{i, j} = C(-j, i)` (Section 3.1). -/
@[expose] def negBinomMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => negNatChoose j.1 i.1

private lemma fwdDiff_iter_negNatChoose (k i a : ℕ) :
    fwdDiff^[k] (fun j => negNatChoose j i) a =
      if k ≤ i then (-1 : ℤ) ^ k * negNatChoose (a + k) (i - k) else 0 := by
  induction k generalizing i a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff_apply, ih i (a + 1), ih i a]
    by_cases hki : k ≤ i
    · simp only [hki, ↓reduceIte]
      by_cases hk1 : k + 1 ≤ i
      · simp only [hk1, ↓reduceIte]
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        have hadd : a + 1 + k = (a + k) + 1 := by omega
        have hadd2 : a + (k + 1) = (a + k) + 1 := by omega
        rw [hsub, hadd, hadd2, ← mul_sub, negNatChoose_succ_sub, pow_succ]
        ring
      · simp only [hk1, ↓reduceIte]
        have heq : i - k = 0 := by omega
        rw [heq, negNatChoose_zero, negNatChoose_zero, sub_self]
    · have hk1 : ¬ k + 1 ≤ i := by omega
      simp only [hki, hk1, ↓reduceIte, sub_self]

/-- **Proposition 3.5**: The matrix `C_{i, j} = C(-j, i)` has determinant `±1`
(specifically `(-1) ^ (m * (m - 1) / 2)`). -/
theorem det_negBinomMatrix (m : ℕ) :
    (negBinomMatrix m).det = 1 ∨ (negBinomMatrix m).det = -1 := by
  let U : Matrix (Fin m) (Fin m) ℤ := fun j k =>
    if j.1 ≤ k.1 then (-1 : ℤ) ^ (k.1 - j.1) * (k.1.choose j.1 : ℤ) else 0
  have hU_tri : U.BlockTriangular id := by
    intro j k hjk
    have hlt : k.1 < j.1 := hjk
    simp only [U, show ¬ j.1 ≤ k.1 by omega, ↓reduceIte]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  have hCU : ∀ i k : Fin m, (negBinomMatrix m * U) i k =
      if k.1 ≤ i.1 then (-1 : ℤ) ^ k.1 * negNatChoose k.1 (i.1 - k.1) else 0 := by
    intro i k
    rw [Matrix.mul_apply]
    have hsum : ∑ j : Fin m, negBinomMatrix m i j * U j k =
        ∑ j ∈ range (k.1 + 1),
          (-1 : ℤ) ^ (k.1 - j) * (k.1.choose j : ℤ) * negNatChoose j i.1 := by
      have h1 : ∑ j : Fin m, negBinomMatrix m i j * U j k =
          ∑ j ∈ range m,
            if hj : j < m then negBinomMatrix m i ⟨j, hj⟩ * U ⟨j, hj⟩ k else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [h1]
      symm
      refine (Finset.sum_congr rfl fun j hj => ?_).trans
        (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.2)) fun j hj hnj => ?_)
      · have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjm : j < m := lt_of_le_of_lt hjk k.2
        simp only [hjm, ↓reduceDIte, negBinomMatrix, U, hjk, ↓reduceIte]
        ring
      · have hjm : j < m := Finset.mem_range.mp hj
        have hgt : k.1 < j := by rw [Finset.mem_range] at hnj; omega
        simp only [hjm, ↓reduceDIte, U, show ¬ j ≤ k.1 by omega, ↓reduceIte, mul_zero]
    have hrhs : (if k.1 ≤ i.1 then (-1 : ℤ) ^ k.1 * negNatChoose k.1 (i.1 - k.1) else 0) =
        fwdDiff^[k.1] (fun j => negNatChoose j i.1) 0 := by
      rw [fwdDiff_iter_negNatChoose, zero_add]
    rw [hsum, hrhs, fwdDiff_iter_eq_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hCU_tri : (negBinomMatrix m * U).BlockTriangular OrderDual.toDual := by
    intro i k hik
    have hlt : i.1 < k.1 := hik
    rw [hCU i k]
    simp [show ¬ k.1 ≤ i.1 by omega]
  have hdet_eq : (negBinomMatrix m).det = ∏ i : Fin m, (-1 : ℤ) ^ i.1 := by
    have hmul := Matrix.det_mul (negBinomMatrix m) U
    rw [hU_det, mul_one] at hmul
    rw [← hmul, Matrix.det_of_isLowerTriangular (negBinomMatrix m * U) hCU_tri]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hCU i i]
    simp [negNatChoose_zero]
  rw [hdet_eq]
  have hpm : ∀ s : Finset (Fin m),
      (∏ i ∈ s, (-1 : ℤ) ^ i.1) = 1 ∨ (∏ i ∈ s, (-1 : ℤ) ^ i.1) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases neg_one_pow_eq_or ℤ a.1 with h1 | h1 <;> rcases ih with h2 | h2 <;>
        simp [h1, h2]
  exact hpm Finset.univ

/-! ### Lemma 3.4: Kernel of the Mahler coefficient matrix -/

private lemma modIndicator_mahler_dvd_prev {p t k a ℓ : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (_hk : 1 ≤ k) (hℓ : (k - 1) * Nat.totient (p ^ t) + p ^ (t - 1) ≤ ℓ) :
    ((p ^ (k - 1) : ℕ) : ℤ) ∣ fwdDiff^[ℓ] (modIndicator a (p ^ t)) 0 := by
  cases hk1 : k - 1 with
  | zero => simp
  | succ j =>
    have htot : Nat.totient (p ^ t) = (p - 1) * p ^ (t - 1) := by
      rw [Nat.totient_prime_pow hp ht]; ring
    have hadd : p ^ (t - 1) + Nat.totient (p ^ t) = p ^ t := by
      rw [htot]
      have hp1 : 1 ≤ p := hp.one_le
      calc p ^ (t - 1) + (p - 1) * p ^ (t - 1) = (1 + (p - 1)) * p ^ (t - 1) := by ring
        _ = p * p ^ (t - 1) := by rw [Nat.add_sub_cancel' hp1]
        _ = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
    have hlo : j * Nat.totient (p ^ t) + p ^ t ≤ ℓ := by
      have : (j + 1) * Nat.totient (p ^ t) + p ^ (t - 1) = j * Nat.totient (p ^ t) + p ^ t := by
        linarith [Nat.add_mul j 1 (Nat.totient (p ^ t))]
      rw [hk1] at hℓ
      omega
    have hper : ∀ x, modIndicator a (p ^ t) (x + p ^ t) = modIndicator a (p ^ t) x := by
      intro x; simp [modIndicator_apply]
    exact wilson_fwdDiff_dvd hp ht hper j ℓ 0 hlo

/-- **Lemma 3.4**: For prime `p`, `t ≥ 1`, `k ≥ 1`, and a symmetric Boolean function `f` with
`π_p(f) = p ^ t` and `n ≥ (k - 1) * φ(p ^ t) + p ^ t - 1`, we have
`deg_{p ^ k}(f) ≥ (k - 1) * φ(p ^ t) + p ^ (t - 1)` (which equals `(k - 2) * φ(p ^ t) + p ^ t`
over `ℤ`). -/
theorem modDegree_ge_of_basePeriod_prime_pow {p t k n : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hk : 1 ≤ k) {f : BooleanFunction n} (hfs : IsSymmetric f) (hpi : basePeriod p f = p ^ t)
    (hn : (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤ n) :
    (k - 1) * Nat.totient (p ^ t) + p ^ (t - 1) ≤ modDegree (p ^ k) f := by
  have : Fact p.Prime := ⟨hp⟩
  set d := (k - 1) * Nat.totient (p ^ t) + p ^ t - 1
  set m := Nat.totient (p ^ t)
  have htot : m = (p - 1) * p ^ (t - 1) := by
    dsimp only [m]; rw [Nat.totient_prime_pow hp ht]; ring
  have hadd : p ^ (t - 1) + m = p ^ t := by
    rw [htot]
    have hp1 : 1 ≤ p := hp.one_le
    calc p ^ (t - 1) + (p - 1) * p ^ (t - 1) = (1 + (p - 1)) * p ^ (t - 1) := by ring
      _ = p * p ^ (t - 1) := by rw [Nat.add_sub_cancel' hp1]
      _ = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have hm_le_pt : m ≤ p ^ t := by omega
  have hd_ge_lo : ∀ r : Fin m, (k - 1) * m + p ^ (t - 1) ≤ d - r.1 := by
    intro r
    have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
    have hr : r.1 < m := r.2
    dsimp only [d, m] at *
    omega
  have hd_sub_eq : d - (m - 1) = (k - 1) * m + p ^ (t - 1) := by
    have hm_pos : 1 ≤ m := by
      rw [htot]; exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.pow_pos hp.pos)
    have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
    dsimp only [d, m] at *
    omega
  -- Scaled Mahler coefficient matrix `S : Matrix (Fin m) (Fin (p ^ t)) (ZMod p)`
  let S : Matrix (Fin m) (Fin (p ^ t)) (ZMod p) := fun r a =>
    ((fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod p)
  -- Helper: dividing a congruence mod `p ^ k` by `p ^ (k - 1)` gives a congruence mod `p`
  have hdiv_mod : ∀ x y : ℤ,
      ((p ^ (k - 1) : ℕ) : ℤ) ∣ x → ((p ^ (k - 1) : ℕ) : ℤ) ∣ y →
      (x : ZMod (p ^ k)) = (y : ZMod (p ^ k)) →
      ((x / ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod p) =
        ((y / ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod p) := by
    intro x y hx hy heq
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ y - x :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub x y (p ^ k)).mp heq
    obtain ⟨qx, rfl⟩ := hx
    obtain ⟨qy, rfl⟩ := hy
    have hne : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hp.pos).ne'
    rw [Int.mul_ediv_cancel_left _ hne, Int.mul_ediv_cancel_left _ hne]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub qx qy p).mpr ?_
    have hpk : ((p ^ k : ℕ) : ℤ) = ((p ^ (k - 1) : ℕ) : ℤ) * (p : ℤ) := by
      have : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
      exact_mod_cast this
    rw [hpk, ← mul_sub] at hdvd
    exact (mul_dvd_mul_iff_left hne).mp hdvd
  -- Shift identity for entries of `S`
  have hS_shift : ∀ (r : Fin m) (a : Fin (p ^ t)),
      S r a = ∑ j ∈ range (r.1 + 1),
        (negNatChoose a.1 j : ZMod p) *
          S ⟨r.1 - j, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ ⟨0, Nat.pow_pos hp.pos⟩ := by
    intro r a
    have hshift := modIndicator_mahler_shift (p := p) (t := t) (k := k) (a := a.1) (ℓ := d - r.1)
      hp ht hk (Nat.sub_le d r.1)
    have hr_le_d : r.1 ≤ d := by
      have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
      have := r.2
      omega
    have hsub_eq : d - (d - r.1) = r.1 := Nat.sub_sub_self hr_le_d
    rw [hsub_eq] at hshift
    have hdiv_lhs := modIndicator_mahler_dvd_prev (a := a.1) hp ht hk (hd_ge_lo r)
    have hdiv_term : ∀ j ∈ range (r.1 + 1),
        ((p ^ (k - 1) : ℕ) : ℤ) ∣
          negNatChoose a.1 j * fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 := by
      intro j hj
      refine dvd_mul_of_dvd_right ?_ _
      rw [← modIndicator_zero]
      exact modIndicator_mahler_dvd_prev (a := 0) hp ht hk (by
        have := hd_ge_lo r; omega)
    have hdiv_rhs : ((p ^ (k - 1) : ℕ) : ℤ) ∣
        ∑ j ∈ range (r.1 + 1),
          negNatChoose a.1 j * fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 :=
      Finset.dvd_sum hdiv_term
    have hcast_eq : ((fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) =
        ((∑ j ∈ range (r.1 + 1),
          negNatChoose a.1 j * fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 : ℤ) :
            ZMod (p ^ k)) := by
      push_cast
      exact hshift
    have hS_eq := hdiv_mod _ _ hdiv_lhs hdiv_rhs hcast_eq
    have hne : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hp.pos).ne'
    have hdiv_sum :
        (∑ j ∈ range (r.1 + 1),
          negNatChoose a.1 j * fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0) /
            ((p ^ (k - 1) : ℕ) : ℤ) =
        ∑ j ∈ range (r.1 + 1),
          negNatChoose a.1 j *
            (fwdDiff^[d - (r.1 - j)] (modIndicator 0 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ)) := by
      have hmul : ((p ^ (k - 1) : ℕ) : ℤ) *
          (∑ j ∈ range (r.1 + 1),
            negNatChoose a.1 j *
              (fwdDiff^[d - (r.1 - j)] (modIndicator 0 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ))) =
          ∑ j ∈ range (r.1 + 1),
            negNatChoose a.1 j * fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hidx : d - (r.1 - j) = j + (d - r.1) := by omega
        rw [hidx, modIndicator_zero]
        have hdvd_j : ((p ^ (k - 1) : ℕ) : ℤ) ∣
            fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 := by
          rw [← modIndicator_zero]
          exact modIndicator_mahler_dvd_prev (a := 0) hp ht hk (by have := hd_ge_lo r; omega)
        calc ((p ^ (k - 1) : ℕ) : ℤ) * (negNatChoose a.1 j *
                (fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ)))
            = negNatChoose a.1 j * (((p ^ (k - 1) : ℕ) : ℤ) *
                (fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ))) := by
              ring
          _ = negNatChoose a.1 j * fwdDiff^[j + (d - r.1)] (dvdIndicator (p ^ t)) 0 := by
              rw [Int.mul_ediv_cancel' hdvd_j]
      rw [← hmul, Int.mul_ediv_cancel_left _ hne]
    simpa only [S, hdiv_sum, Int.cast_sum, Int.cast_mul] using hS_eq
  -- Leading entry `S 0 0 ≠ 0`
  have hm_pos : 0 < m := by
    rw [htot]; exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.pow_pos hp.pos)
  have hS00 : S ⟨0, hm_pos⟩ ⟨0, Nat.pow_pos hp.pos⟩ ≠ 0 := by
    have hlead := fwdDiff_dvdIndicator_leading_modEq hp ht k hk
    have hdiv0 : ((p ^ (k - 1) : ℕ) : ℤ) ∣ fwdDiff^[d] (modIndicator 0 (p ^ t)) 0 := by
      simpa using modIndicator_mahler_dvd_prev (a := 0) hp ht hk (hd_ge_lo ⟨0, hm_pos⟩)
    have hdiv_rhs : ((p ^ (k - 1) : ℕ) : ℤ) ∣ (-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1) := by
      refine ⟨(-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1), ?_⟩
      rw [show (-(p : ℤ)) = (-1 : ℤ) * (p : ℤ) by ring, mul_pow]
      push_cast
      ring
    have hcast_eq : ((fwdDiff^[d] (modIndicator 0 (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) =
        (((-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1) : ℤ) : ZMod (p ^ k)) := by
      rw [modIndicator_zero]
      exact (ZMod.intCast_eq_intCast_iff _ _ (p ^ k)).mpr hlead
    have hS0_eq := hdiv_mod _ _ hdiv0 hdiv_rhs hcast_eq
    have hrhs_div : ((-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1)) / ((p ^ (k - 1) : ℕ) : ℤ) =
        (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1) := by
      have hne : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hp.pos).ne'
      have hfac : (-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1) =
          ((p ^ (k - 1) : ℕ) : ℤ) * ((-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1)) := by
        rw [show (-(p : ℤ)) = (-1 : ℤ) * (p : ℤ) by ring, mul_pow]; push_cast; ring
      rw [hfac, Int.mul_ediv_cancel_left _ hne]
    simp only [S, Nat.sub_zero]
    rw [hS0_eq, hrhs_div]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- Factorization of the leading `m × m` submatrix `S' = T * C`
  let S' : Matrix (Fin m) (Fin m) (ZMod p) := fun r a => S r ⟨a.1, lt_of_lt_of_le a.2 hm_le_pt⟩
  let T : Matrix (Fin m) (Fin m) (ZMod p) := fun r j =>
    if j.1 ≤ r.1 then
      S ⟨r.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ ⟨0, Nat.pow_pos hp.pos⟩
    else 0
  let Cp : Matrix (Fin m) (Fin m) (ZMod p) := (negBinomMatrix m).map (Int.castRingHom (ZMod p))
  have hS'_eq : S' = T * Cp := by
    ext r a
    rw [Matrix.mul_apply]
    simp only [S', hS_shift r ⟨a.1, lt_of_lt_of_le a.2 hm_le_pt⟩]
    have h1 : ∑ j : Fin m, T r j * Cp j a =
        ∑ j ∈ range m, if hj : j < m then T r ⟨j, hj⟩ * Cp ⟨j, hj⟩ a else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [h1]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt r.2)) fun j hj hnj => ?_)
    · have hjr : j ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjm : j < m := lt_of_le_of_lt hjr r.2
      simp only [hjm, ↓reduceDIte, T, hjr, ↓reduceIte, Cp, Matrix.map_apply, negBinomMatrix,
        Int.coe_castRingHom]
      ring
    · have hjm : j < m := Finset.mem_range.mp hj
      have hgt : r.1 < j := by rw [Finset.mem_range] at hnj; omega
      simp only [hjm, ↓reduceDIte, T, show ¬ j ≤ r.1 by omega, ↓reduceIte, zero_mul]
  have hT_det : T.det ≠ 0 := by
    have htri : T.BlockTriangular OrderDual.toDual := by
      intro r j hrj
      have hlt : r.1 < j.1 := hrj
      simp only [T, show ¬ j.1 ≤ r.1 by omega, ↓reduceIte]
    rw [Matrix.det_of_isLowerTriangular T htri]
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    simpa [T] using hS00
  have hCp_det : Cp.det ≠ 0 := by
    have hdet : Cp.det = ((negBinomMatrix m).det : ZMod p) := by
      simpa [Cp] using (RingHom.map_det (Int.castRingHom (ZMod p)) (negBinomMatrix m)).symm
    rw [hdet]
    rcases det_negBinomMatrix m with h | h <;> rw [h] <;> simp
  have hS'_det : S'.det ≠ 0 := by
    rw [hS'_eq, Matrix.det_mul]
    exact mul_ne_zero hT_det hCp_det
  -- Surjectivity of `S.mulVecLin` via invertibility of `S'`
  have hS_surj : Function.Surjective S.mulVecLin := by
    have hS'_unit : IsUnit S'.det := isUnit_iff_ne_zero.mpr hS'_det
    intro y
    let x' : Fin m → ZMod p := S'⁻¹.mulVec y
    let x : Fin (p ^ t) → ZMod p := fun j =>
      if hj : j.1 < m then x' ⟨j.1, hj⟩ else 0
    refine ⟨x, ?_⟩
    ext r
    have hrow : (S.mulVecLin x) r = (S'.mulVec x') r := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have h1 : ∑ j : Fin (p ^ t), S r j * x j =
          ∑ j ∈ range (p ^ t), if hj : j < p ^ t then S r ⟨j, hj⟩ * x ⟨j, hj⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp
      have h2 : ∑ j : Fin m, S' r j * x' j =
          ∑ j ∈ range m, if hj : j < m then S' r ⟨j, hj⟩ * x' ⟨j, hj⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [h1, h2]
      symm
      refine (Finset.sum_congr rfl fun j hj => ?_).trans
        (Finset.sum_subset (Finset.range_mono hm_le_pt) fun j hj hnj => ?_)
      · have hjm : j < m := Finset.mem_range.mp hj
        have hjpt : j < p ^ t := lt_of_lt_of_le hjm hm_le_pt
        simp only [hjm, hjpt, ↓reduceDIte, x, S']
      · have hjpt : j < p ^ t := Finset.mem_range.mp hj
        have hjm : ¬ j < m := by simpa using hnj
        simp only [hjpt, ↓reduceDIte, x, hjm, mul_zero]
    rw [hrow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S' hS'_unit, Matrix.one_mulVec]
  -- Rank-nullity: `finrank (ker S.mulVecLin) = p ^ (t - 1)`
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker S.mulVecLin) = p ^ (t - 1) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    have hrange : LinearMap.range S.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hS_surj
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  -- Basis vectors `w^{(i)}` of `ker S.mulVecLin`
  let w : Fin (p ^ (t - 1)) → (Fin (p ^ t) → ZMod p) := fun i j =>
    if j.1 % p ^ (t - 1) = i.1 then 1 else 0
  have hw_li : LinearIndependent (ZMod p) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpt1_le : p ^ (t - 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (Nat.sub_le t 1)
    have hi_pt : i.1 < p ^ t := lt_of_lt_of_le i.2 hpt1_le
    have hval := congrFun hc ⟨i.1, hi_pt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i] at hval
    · simp only [w, Nat.mod_eq_of_lt i.2, ↓reduceIte, mul_one] at hval
      exact hval
    · intro j _ hji
      have hne : i.1 % p ^ (t - 1) ≠ j.1 := by
        rw [Nat.mod_eq_of_lt i.2]
        exact fun h => hji (Fin.ext h.symm)
      simp [w, hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hw_mem_ker : ∀ i : Fin (p ^ (t - 1)), w i ∈ LinearMap.ker S.mulVecLin := by
    intro i
    rw [LinearMap.mem_ker]
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    -- Show `∑ j, S r j * w i j = 0` by comparing with `modIndicator i (p ^ (t - 1))`
    have hsum_ind : ∀ x : ℕ, modIndicator i.1 (p ^ (t - 1)) x =
        ∑ j : Fin (p ^ t),
          (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) * modIndicator j.1 (p ^ t) x := by
      intro x
      have hxlt : x % p ^ t < p ^ t := Nat.mod_lt x (Nat.pow_pos hp.pos)
      rw [Finset.sum_eq_single ⟨x % p ^ t, hxlt⟩]
      · have hmod_mod : (x % p ^ t) % p ^ (t - 1) = x % p ^ (t - 1) :=
          Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow p (Nat.sub_le t 1))
        simp [modIndicator_apply, hmod_mod, Nat.mod_eq_of_lt i.2]
      · intro j _ hne
        have hne' : x % p ^ t ≠ j.1 % p ^ t := by
          rw [Nat.mod_eq_of_lt j.2]
          exact fun h => hne (Fin.ext h.symm)
        simp [modIndicator_apply, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlin : fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 =
        ∑ j : Fin (p ^ t),
          (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) *
            fwdDiff^[d - r.1] (modIndicator j.1 (p ^ t)) 0 := by
      have hfn : modIndicator i.1 (p ^ (t - 1)) =
          fun x => ∑ j : Fin (p ^ t),
            (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) * modIndicator j.1 (p ^ t) x :=
        funext hsum_ind
      rw [hfn, fwdDiff_iter_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fwdDiff_iter_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hdvd_pk : ((p ^ k : ℕ) : ℤ) ∣ fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 := by
      by_cases ht1 : t = 1
      · subst ht1
        have hi0 : i.1 = 0 := by
          have h : i.1 < 1 := by simpa using i.2
          omega
        have hconst : modIndicator i.1 (p ^ (1 - 1)) = fun _ => 1 := by
          funext x; simp [modIndicator_apply, hi0, Nat.mod_one]
        have hdr_pos : 1 ≤ d - r.1 := by
          have := hd_ge_lo r
          have : 1 ≤ p ^ (1 - 1) := by simp
          omega
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hdr_pos
        rw [hconst, hs, Function.iterate_add_apply, Function.iterate_one]
        have h1 : fwdDiff (fun _ => (1 : ℤ)) = 0 := by funext x; simp [fwdDiff_apply]
        rw [h1]
        have h0iter : ∀ s, fwdDiff^[s] (0 : ℕ → ℤ) 0 = 0 := by
          intro s
          induction s with
          | zero => rfl
          | succ s ihs =>
            have h0 : fwdDiff (0 : ℕ → ℤ) = 0 := by funext x; simp [fwdDiff_apply]
            rw [Function.iterate_succ_apply, h0, ihs]
        simp [h0iter]
      · have htprev : 1 ≤ t - 1 := by omega
        have hper_prev : ∀ x,
            modIndicator i.1 (p ^ (t - 1)) (x + p ^ (t - 1)) =
              modIndicator i.1 (p ^ (t - 1)) x := by
          intro x; simp [modIndicator_apply]
        have htot_le : Nat.totient (p ^ (t - 1)) ≤ m := by
          rw [htot, Nat.totient_prime_pow hp htprev]
          have hpow : p ^ (t - 1 - 1) ≤ p ^ (t - 1) := Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)
          have := Nat.mul_le_mul_left (p - 1) hpow
          linarith [mul_comm (p ^ (t - 1 - 1)) (p - 1)]
        have hge : (k - 1) * Nat.totient (p ^ (t - 1)) + p ^ (t - 1) ≤ d - r.1 := by
          have := hd_ge_lo r
          have := Nat.mul_le_mul_left (k - 1) htot_le
          omega
        have hres := wilson_fwdDiff_dvd hp htprev hper_prev (k - 1) (d - r.1) 0 hge
        rwa [Nat.sub_add_cancel hk] at hres
    -- Divide `hlin` by `p ^ (k - 1)` and reduce mod `p`
    have hne : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hp.pos).ne'
    have hdiv_lhs :
        ((p ^ (k - 1) : ℕ) : ℤ) ∣ fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (Nat.sub_le k 1))) hdvd_pk
    have hdiv_sum :
        fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 / ((p ^ (k - 1) : ℕ) : ℤ) =
        ∑ j : Fin (p ^ t),
          (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) *
            (fwdDiff^[d - r.1] (modIndicator j.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ)) := by
      have hmul : ((p ^ (k - 1) : ℕ) : ℤ) *
          (∑ j : Fin (p ^ t),
            (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) *
              (fwdDiff^[d - r.1] (modIndicator j.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ))) =
          fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 := by
        rw [hlin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := modIndicator_mahler_dvd_prev (a := j.1) hp ht hk (hd_ge_lo r)
        calc ((p ^ (k - 1) : ℕ) : ℤ) * ((if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) *
                (fwdDiff^[d - r.1] (modIndicator j.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ)))
            = (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) *
                (((p ^ (k - 1) : ℕ) : ℤ) *
                  (fwdDiff^[d - r.1] (modIndicator j.1 (p ^ t)) 0 /
                    ((p ^ (k - 1) : ℕ) : ℤ))) := by
              ring
          _ = (if j.1 % p ^ (t - 1) = i.1 then (1 : ℤ) else 0) *
                fwdDiff^[d - r.1] (modIndicator j.1 (p ^ t)) 0 := by
              rw [Int.mul_ediv_cancel' hj]
      rw [← hmul, Int.mul_ediv_cancel_left _ hne]
    have hzero_p : ((fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 /
        ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
      have hzero_pk : ((fwdDiff^[d - r.1] (modIndicator i.1 (p ^ (t - 1))) 0 : ℤ) : ZMod (p ^ k)) =
          ((0 : ℤ) : ZMod (p ^ k)) := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hdvd_pk
      have hres := hdiv_mod _ 0 hdiv_lhs (dvd_zero _) hzero_pk
      simpa using hres
    rw [hdiv_sum, Int.cast_sum] at hzero_p
    rw [← hzero_p]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [S, w, Int.cast_mul, apply_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> simp
  -- `ker S.mulVecLin = span {w_i}` by dimension counting
  have hker_eq_span : LinearMap.ker S.mulVecLin = Submodule.span (ZMod p) (Set.range w) := by
    have hle : Submodule.span (ZMod p) (Set.range w) ≤ LinearMap.ker S.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hw_mem_ker i
    have hdim_span : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range w)) =
        p ^ (t - 1) := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdim_span.trans hker_dim.symm)).symm
  -- Vector `v` of values of `f` on `0 .. p ^ t - 1`
  let v : Fin (p ^ t) → ZMod p := fun j => bitVal (ZMod p) (univariate f j.1)
  have hper_f : IsPeriodic f (p ^ t) := by
    have h := isPeriodic_basePeriod hp.two_le f
    rwa [hpi] at h
  have hnot_per_prev : ¬IsPeriodic f (p ^ (t - 1)) := by
    obtain ⟨t', ht'_eq, _, ht'_min⟩ := basePeriod_eq_pow hp.two_le f
    have htt' : t' = t := Nat.pow_right_injective hp.two_le (ht'_eq.symm.trans hpi)
    rw [← htt']
    exact ht'_min (t' - 1) (by omega)
  have hv_not_ker : v ∉ LinearMap.ker S.mulVecLin := by
    rw [hker_eq_span]
    intro hv_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    obtain ⟨c, hc⟩ := hv_mem
    apply hnot_per_prev
    intro a b ha hb hdvd
    have hpt_sub : p ^ t - 1 ≤ n := by omega
    have ha_mod : a % p ^ t ≤ n := by have := Nat.mod_lt a (Nat.pow_pos (n := t) hp.pos); omega
    have hb_mod : b % p ^ t ≤ n := by have := Nat.mod_lt b (Nat.pow_pos (n := t) hp.pos); omega
    have hua : univariate f a = univariate f (a % p ^ t) :=
      hper_f a (a % p ^ t) ha ha_mod ⟨(a / p ^ t : ℕ), by have := Nat.div_add_mod a (p ^ t); omega⟩
    have hub : univariate f b = univariate f (b % p ^ t) :=
      hper_f b (b % p ^ t) hb hb_mod ⟨(b / p ^ t : ℕ), by have := Nat.div_add_mod b (p ^ t); omega⟩
    rw [hua, hub]
    have hmod_prev : (a % p ^ t) % p ^ (t - 1) = (b % p ^ t) % p ^ (t - 1) := by
      rw [Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow p (Nat.sub_le t 1)),
        Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow p (Nat.sub_le t 1))]
      have hz : (b : ℤ) ≡ (a : ℤ) [ZMOD ((p ^ (t - 1) : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr hdvd
      exact_mod_cast hz.symm
    have hveq : ∀ j : Fin (p ^ t),
        v j = c ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩ := by
      intro j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.sum_eq_single ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩] at hj
      · simpa [w] using hj.symm
      · intro i _ hine
        have hne : j.1 % p ^ (t - 1) ≠ i.1 := fun h => hine (Fin.ext h.symm)
        simp [w, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hval_eq : bitVal (ZMod p) (univariate f (a % p ^ t)) =
        bitVal (ZMod p) (univariate f (b % p ^ t)) := by
      have ha' := hveq ⟨a % p ^ t, Nat.mod_lt a (Nat.pow_pos hp.pos)⟩
      have hb' := hveq ⟨b % p ^ t, Nat.mod_lt b (Nat.pow_pos hp.pos)⟩
      change v ⟨a % p ^ t, Nat.mod_lt a (Nat.pow_pos hp.pos)⟩ =
        v ⟨b % p ^ t, Nat.mod_lt b (Nat.pow_pos hp.pos)⟩
      rw [ha', hb']
      congr 1
      exact Fin.ext hmod_prev
    cases h1 : univariate f (a % p ^ t) <;> cases h2 : univariate f (b % p ^ t)
    · rfl
    · rw [h1, h2] at hval_eq; simp [bitVal] at hval_eq
    · rw [h1, h2] at hval_eq; simp [bitVal] at hval_eq
    · rfl
  -- Pick `r : Fin m` with `(S.mulVec v) r ≠ 0`
  rw [LinearMap.mem_ker] at hv_not_ker
  have hex : ∃ r : Fin m, (S.mulVecLin v) r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_not_ker (funext hall)
  obtain ⟨r, hr_ne⟩ := hex
  -- Relate `(S.mulVecLin v) r` to `mahlerCoeffZ f (d - r.1)`
  have hpt_sub : p ^ t - 1 ≤ n := by omega
  have hsum_f : ∀ i ≤ d - r.1,
      paddedUnivariate f i =
        ∑ a ∈ range (p ^ t), bitVal ℤ (univariate f a) * modIndicator a (p ^ t) i :=
    fun i hi => paddedUnivariate_eq_sum_modIndicator (Nat.pow_pos hp.pos) hper_f hpt_sub
      (hi.trans ((Nat.sub_le d r.1).trans hn))
  have hmahler_eq : mahlerCoeffZ f (d - r.1) =
      ∑ a : Fin (p ^ t),
        bitVal ℤ (univariate f a.1) * fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 := by
    rw [mahlerCoeffZ_eq, fwdDiff_iter_eq_of_eq_on hsum_f, fwdDiff_iter_eq_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fwdDiff_iter_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcoeff_ne : mahlerCoeff (p ^ k) f (d - r.1) ≠ 0 := by
    intro hzero
    rw [mahlerCoeff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hne : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hp.pos).ne'
    have hdiv_f : ((p ^ (k - 1) : ℕ) : ℤ) ∣ mahlerCoeffZ f (d - r.1) :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (Nat.sub_le k 1))) hzero
    have hdiv_sum : mahlerCoeffZ f (d - r.1) / ((p ^ (k - 1) : ℕ) : ℤ) =
        ∑ a : Fin (p ^ t),
          bitVal ℤ (univariate f a.1) *
            (fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ)) := by
      have hmul : ((p ^ (k - 1) : ℕ) : ℤ) *
          (∑ a : Fin (p ^ t),
            bitVal ℤ (univariate f a.1) *
              (fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ))) =
          mahlerCoeffZ f (d - r.1) := by
        rw [hmahler_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha := modIndicator_mahler_dvd_prev (a := a.1) hp ht hk (hd_ge_lo r)
        calc ((p ^ (k - 1) : ℕ) : ℤ) * (bitVal ℤ (univariate f a.1) *
                (fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 / ((p ^ (k - 1) : ℕ) : ℤ)))
            = bitVal ℤ (univariate f a.1) *
                (((p ^ (k - 1) : ℕ) : ℤ) *
                  (fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 /
                    ((p ^ (k - 1) : ℕ) : ℤ))) := by
              ring
          _ = bitVal ℤ (univariate f a.1) *
                fwdDiff^[d - r.1] (modIndicator a.1 (p ^ t)) 0 := by
              rw [Int.mul_ediv_cancel' ha]
      rw [← hmul, Int.mul_ediv_cancel_left _ hne]
    have hzero_p : ((mahlerCoeffZ f (d - r.1) / ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
      have hzero_pk : ((mahlerCoeffZ f (d - r.1) : ℤ) : ZMod (p ^ k)) =
          ((0 : ℤ) : ZMod (p ^ k)) := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hzero
      simpa using hdiv_mod _ 0 hdiv_f (dvd_zero _) hzero_pk
    rw [hdiv_sum, Int.cast_sum] at hzero_p
    apply hr_ne
    rw [← hzero_p]
    change ∑ a : Fin (p ^ t), S r a * v a = _
    simp only [S, v]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Int.cast_mul, mul_comm]
    congr 1
    cases univariate f a.1 <;> simp [bitVal]
  have hle := le_modDegree_of_mahlerCoeff_ne_zero hfs ((Nat.sub_le d r.1).trans hn) hcoeff_ne
  exact (hd_ge_lo r).trans hle

/-- Integer form of Lemma 3.4 matching `(k - 2) * φ(p ^ t) + p ^ t ≤ deg_{p ^ k}(f)`. -/
theorem modDegree_ge_of_basePeriod_prime_pow_int {p t k n : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hk : 1 ≤ k) {f : BooleanFunction n} (hfs : IsSymmetric f) (hpi : basePeriod p f = p ^ t)
    (hn : (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤ n) :
    ((k : ℤ) - 2) * (Nat.totient (p ^ t) : ℤ) + (p ^ t : ℤ) ≤ (modDegree (p ^ k) f : ℤ) := by
  have hnat := modDegree_ge_of_basePeriod_prime_pow hp ht hk hfs hpi hn
  have htot : Nat.totient (p ^ t) = (p - 1) * p ^ (t - 1) := by
    rw [Nat.totient_prime_pow hp ht]; ring
  have hadd : p ^ (t - 1) + Nat.totient (p ^ t) = p ^ t := by
    rw [htot]
    have hp1 : 1 ≤ p := hp.one_le
    calc p ^ (t - 1) + (p - 1) * p ^ (t - 1) = (1 + (p - 1)) * p ^ (t - 1) := by ring
      _ = p * p ^ (t - 1) := by rw [Nat.add_sub_cancel' hp1]
      _ = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have hnatZ : (((k - 1) * Nat.totient (p ^ t) + p ^ (t - 1) : ℕ) : ℤ) ≤
      (modDegree (p ^ k) f : ℤ) := by exact_mod_cast hnat
  have heq : ((k : ℤ) - 2) * (Nat.totient (p ^ t) : ℤ) + (p ^ t : ℤ) =
      (((k - 1) * Nat.totient (p ^ t) + p ^ (t - 1) : ℕ) : ℤ) := by
    have hkZ : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have haddZ : (p ^ (t - 1) : ℤ) + (Nat.totient (p ^ t) : ℤ) = (p ^ t : ℤ) := by
      exact_mod_cast hadd
    push_cast [hkZ]
    linarith
  linarith

/-! ### Theorem 1.3: Tight lower bound for symmetric functions over `ZMod (p ^ k)` -/

/-- Repaired threshold exponent `μ = ⌈log_p((p - 1) * k)⌉` for Theorem 1.3. -/
def symPrimePowMu (p k : ℕ) : ℕ :=
  Nat.clog p ((p - 1) * k)

/-- Input-size threshold `(k - 1) * φ(p ^ μ) + p ^ μ - 1` for Theorem 1.3. -/
def symPrimePowThreshold (p k : ℕ) : ℕ :=
  (k - 1) * Nat.totient (p ^ symPrimePowMu p k) + p ^ symPrimePowMu p k - 1

/-- The threshold satisfies `(k - 1) * φ(p ^ μ) + p ^ μ - 1 ≤ p ^ 2 * k ^ 2` (i.e. `O(p^2 k^2)`). -/
theorem symPrimePowThreshold_le_sq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    symPrimePowThreshold p k ≤ p ^ 2 * k ^ 2 := by
  unfold symPrimePowThreshold symPrimePowMu
  set μ := Nat.clog p ((p - 1) * k)
  have hpmu : p ^ μ ≤ p * ((p - 1) * k) := by
    cases hμ : μ with
    | zero =>
      simp only [pow_zero]
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : 1 ≤ p - 1 := by omega
      have h2 : 1 ≤ (p - 1) * k := Nat.mul_pos h1 hk
      nlinarith
    | succ m =>
      have hlt : p ^ m < (p - 1) * k := by
        have h := Nat.lt_clog_iff_pow_lt (b := p) hp.one_lt (x := (p - 1) * k) (y := m)
        exact h.mp (by omega)
      rw [pow_succ']
      exact Nat.mul_le_mul_left p hlt.le
  have htot_le : Nat.totient (p ^ μ) ≤ p ^ μ := Nat.totient_le _
  have h1 : (k - 1) * Nat.totient (p ^ μ) + p ^ μ ≤ k * p ^ μ := by
    calc (k - 1) * Nat.totient (p ^ μ) + p ^ μ
        ≤ (k - 1) * p ^ μ + p ^ μ := Nat.add_le_add_right (Nat.mul_le_mul_left _ htot_le) _
      _ = ((k - 1) + 1) * p ^ μ := by ring
      _ = k * p ^ μ := by rw [Nat.sub_add_cancel hk]
  have h2 : k * p ^ μ ≤ p ^ 2 * k ^ 2 := by
    have hp_sub : p - 1 ≤ p := Nat.sub_le p 1
    calc k * p ^ μ ≤ k * (p * ((p - 1) * k)) := Nat.mul_le_mul_left k hpmu
      _ ≤ k * (p * (p * k)) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left p
          (Nat.mul_le_mul_right k hp_sub))
      _ = p ^ 2 * k ^ 2 := by ring
  omega

/-- **Theorem 1.3**: For any prime `p`, positive integer `k`, and non-trivial symmetric Boolean
function `f : BooleanFunction n` with `n ≥ (k - 1) * φ(p ^ μ) + p ^ μ - 1` where
`μ = ⌈log_p((p - 1) * k)⌉`, we have `deg_{p ^ k}(f) ≥ (p - 1) * k`. -/
theorem theorem_1_3 {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {f : BooleanFunction n}
    (hfs : IsSymmetric f) (hnt : IsNonTrivial f) (hn : symPrimePowThreshold p k ≤ n) :
    (p - 1) * k ≤ modDegree (p ^ k) f := by
  by_contra hlt
  push Not at hlt
  by_cases hpk1 : (p - 1) * k = 1
  · have hdeg0 : modDegree (p ^ k) f = 0 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hpm1 : 1 ≤ p - 1 := by omega
    have hk1 : k = 1 := by nlinarith
    have hp2' : p = 2 := by rw [hk1, mul_one] at hpk1; omega
    subst hk1 hp2'
    have hper : IsPeriodic f (2 ^ 0) := by
      intro a b ha hb _
      have hdeg2 : modDegree 2 f = 0 := by simpa using hdeg0
      have heval : ∀ x ≤ n, bitVal (ZMod 2) (univariate f x) = mahlerCoeff 2 f 0 := by
        intro x hx
        have hZ := mahlerCoeffZ_eval f (d := n) hx
        have hcast := congrArg (Int.cast : ℤ → ZMod 2) hZ
        push_cast at hcast
        simp only [paddedUnivariate_apply, hx, ↓reduceIte] at hcast
        have hbit : ((bitVal ℤ (univariate f x) : ℤ) : ZMod 2) =
            bitVal (ZMod 2) (univariate f x) := by
          cases univariate f x <;> simp [bitVal]
        rw [hbit] at hcast
        rw [← hcast, Finset.sum_eq_single 0]
        · simp [mahlerCoeff_eq]
        · intro j hj hj0
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h0 : mahlerCoeff 2 f j = 0 :=
            (modDegree_le_iff_mahlerCoeff 2 hfs 0).mp hdeg2.le j (Nat.pos_of_ne_zero hj0) hjn
          simp only [mahlerCoeff_eq] at h0
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
      have hval : bitVal (ZMod 2) (univariate f a) = bitVal (ZMod 2) (univariate f b) :=
        (heval a ha).trans (heval b hb).symm
      cases h1 : univariate f a <;> cases h2 : univariate f b
      · rfl
      · rw [h1, h2] at hval; simp [bitVal] at hval
      · rw [h1, h2] at hval; simp [bitVal] at hval
      · rfl
    obtain ⟨a, b, ha, hb, hab⟩ := hfs.isNonTrivial_iff_univariate.mp hnt
    exact hab (isPeriodicOn_one_iff.mp hper a b ha hb)
  · have hpk2 : 2 ≤ (p - 1) * k := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 1 ≤ (p - 1) * k := Nat.mul_pos (by omega) hk
      omega
    set μ := symPrimePowMu p k
    have hμ_pos : 1 ≤ μ := by
      have h : 0 < Nat.clog p ((p - 1) * k) :=
        (Nat.clog_pos hp.one_lt (by omega))
      dsimp only [μ, symPrimePowMu]
      omega
    have hle_pow : (p - 1) * k ≤ p ^ μ := Nat.le_pow_clog hp.one_lt ((p - 1) * k)
    have hdeg_le : modDegree (p ^ k) f ≤ p ^ μ - 1 := by omega
    have hper_mu : IsPeriodic f (p ^ μ) :=
      isPeriodic_of_modDegree_le_prime_pow_sub_one hp hk hfs hdeg_le
    obtain ⟨t, ht_eq, _, _⟩ := basePeriod_eq_pow hp.two_le f
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      have h1 : basePeriod p f = 1 := by rw [ht_eq, ht0, pow_zero]
      exact ((basePeriod_eq_one_iff hp.two_le hfs).mp h1) hnt
    have ht_le : t ≤ μ := by
      have hle := basePeriod_le_pow hp.two_le hper_mu
      rw [ht_eq] at hle
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hn_t : (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤ n := by
      have hpt_le : p ^ t ≤ p ^ μ := Nat.pow_le_pow_right hp.pos ht_le
      have htot_le : Nat.totient (p ^ t) ≤ Nat.totient (p ^ μ) := by
        rw [Nat.totient_prime_pow hp ht_pos, Nat.totient_prime_pow hp hμ_pos]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
      have h1 : (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤ symPrimePowThreshold p k := by
        change (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤
          (k - 1) * Nat.totient (p ^ μ) + p ^ μ - 1
        have := Nat.mul_le_mul_left (k - 1) htot_le
        omega
      exact h1.trans hn
    by_cases ht1 : t = 1
    · subst ht1
      rw [pow_one] at ht_eq
      have hnt1 : (p - 1) * k ≤ n := by
        rw [pow_one, Nat.totient_prime hp] at hn_t
        have hp2 : 2 ≤ p := hp.two_le
        have h : (k - 1) * (p - 1) + p - 1 = (p - 1) * k := by
          calc (k - 1) * (p - 1) + p - 1 = (k - 1) * (p - 1) + (p - 1) := by omega
            _ = ((k - 1) + 1) * (p - 1) := by ring
            _ = k * (p - 1) := by rw [Nat.sub_add_cancel hk]
            _ = (p - 1) * k := by ring
        omega
      have hdeg_eq := modDegree_eq_of_basePeriod_prime hp hk hfs ht_eq hnt1
      omega
    · have ht2 : 2 ≤ t := by omega
      have hge := modDegree_ge_of_basePeriod_prime_pow hp ht_pos hk hfs ht_eq hn_t
      have htot_ge : Nat.totient (p ^ 2) ≤ Nat.totient (p ^ t) := by
        rw [Nat.totient_prime_pow hp (by norm_num), Nat.totient_prime_pow hp ht_pos]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
      have hpow_ge : p ≤ p ^ (t - 1) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (t - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have htot2 : Nat.totient (p ^ 2) = p * (p - 1) := by
        rw [Nat.totient_prime_pow hp (by norm_num)]; simp
      have hstrict : (p - 1) * k < (k - 1) * Nat.totient (p ^ t) + p ^ (t - 1) := by
        have hp2 : 2 ≤ p := hp.two_le
        have h1 : (k - 1) * (p * (p - 1)) + p ≤ (k - 1) * Nat.totient (p ^ t) + p ^ (t - 1) := by
          have := Nat.mul_le_mul_left (k - 1) (htot2 ▸ htot_ge)
          omega
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        have h2 : (p - 1) * k < (k - 1) * (p * (p - 1)) + p := by
          have hpm1 : 1 ≤ p - 1 := by omega
          have hmul_eq : (p - 1) * k = (k - 1) * (p - 1) + (p - 1) := by
            calc (p - 1) * k = (p - 1) * ((k - 1) + 1) := by rw [← hk_eq]
              _ = (k - 1) * (p - 1) + (p - 1) := by ring
          have hmul_le : (k - 1) * (p - 1) ≤ (k - 1) * (p * (p - 1)) :=
            Nat.mul_le_mul_left (k - 1) (Nat.le_mul_of_pos_left (p - 1) hp.pos)
          omega
        omega
      omega

/-- **Tightness of Theorem 1.3**: For every prime `p`, `k ≥ 1`, and `n ≥ (p - 1) * k`,
`MOD_n^{0, p}` is a non-trivial symmetric Boolean function with `deg_{p ^ k}(MOD_n^{0, p}) =
(p - 1) * k`. -/
theorem theorem_1_3_tight {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : (p - 1) * k ≤ n) :
    IsSymmetric (modFun n 0 p) ∧ IsNonTrivial (modFun n 0 p) ∧
      modDegree (p ^ k) (modFun n 0 p) = (p - 1) * k := by
  have hp2 : 2 ≤ p := hp.two_le
  have hn1 : 1 ≤ n := by
    have : 1 ≤ (p - 1) * k := Nat.mul_pos (by omega) hk
    omega
  have hfs := isSymmetric_modFun n 0 p
  have hnt : IsNonTrivial (modFun n 0 p) := by
    rw [hfs.isNonTrivial_iff_univariate]
    refine ⟨0, 1, by omega, hn1, ?_⟩
    rw [univariate_modFun (by omega), univariate_modFun hn1]
    simp [Nat.mod_eq_of_lt hp.one_lt]
  have hd : (k - 1) * Nat.totient (p ^ 1) + p ^ 1 - 1 = (p - 1) * k := by
    rw [pow_one, Nat.totient_prime hp]
    calc (k - 1) * (p - 1) + p - 1 = (k - 1) * (p - 1) + (p - 1) := by omega
      _ = ((k - 1) + 1) * (p - 1) := by ring
      _ = k * (p - 1) := by rw [Nat.sub_add_cancel hk]
      _ = (p - 1) * k := by ring
  refine ⟨hfs, hnt, ?_⟩
  have hdeg := modDegree_modFun_zero (p := p) (t := 1) (k := k) (n := n) hp le_rfl hk
    (by rwa [hd])
  rw [hd] at hdeg
  rwa [pow_one] at hdeg

/-- Counterexample witness for the literal `μ = ⌈log_p((p - 1) * k - 1)⌉` formula in Theorem 1.3:
for `p = 2, k = 3`, `μ_lit = ⌈log_2(2)⌉ = 1`, giving threshold `(3 - 1) * φ(2) + 2 - 1 = 3`,
yet `NAE_3` is non-trivial symmetric on `n = 3` bits with `deg_8(NAE_3) = 2 < 3 = (2 - 1) * 3`. -/
theorem theorem_1_3_literal_mu_counterexample :
    let p := 2
    let k := 3
    let μ_lit := Nat.clog p ((p - 1) * k - 1)
    let n := (k - 1) * Nat.totient (p ^ μ_lit) + p ^ μ_lit - 1
    p.Prime ∧ 1 ≤ k ∧ μ_lit = 1 ∧ n = 3 ∧
      IsSymmetric (naeFun n) ∧ IsNonTrivial (naeFun n) ∧
      modDegree (p ^ k) (naeFun n) = 2 ∧ modDegree (p ^ k) (naeFun n) < (p - 1) * k := by
  have hmu : Nat.clog 2 ((2 - 1) * 3 - 1) = 1 := by decide
  have hn : (3 - 1) * Nat.totient (2 ^ Nat.clog 2 ((2 - 1) * 3 - 1)) +
      2 ^ Nat.clog 2 ((2 - 1) * 3 - 1) - 1 = 3 := by decide
  have hfs : IsSymmetric (naeFun 3) := isSymmetric_naeFun 3
  have hnt : IsNonTrivial (naeFun 3) := by
    rw [hfs.isNonTrivial_iff_univariate]
    refine ⟨0, 1, by omega, by omega, ?_⟩
    simp [univariate_naeFun]
  have hu0 : paddedUnivariate (naeFun 3) 0 = 0 := by decide
  have hu1 : paddedUnivariate (naeFun 3) 1 = 1 := by decide
  have hu2 : paddedUnivariate (naeFun 3) 2 = 1 := by decide
  have hu3 : paddedUnivariate (naeFun 3) 3 = 0 := by decide
  have h2 : mahlerCoeff 8 (naeFun 3) 2 = 7 := by
    have hz : mahlerCoeffZ (naeFun 3) 2 = -1 := by
      simp [mahlerCoeffZ_eq, fwdDiff_apply, hu0, hu1, hu2]
    rw [mahlerCoeff_eq, hz]; decide
  have h3 : mahlerCoeff 8 (naeFun 3) 3 = 0 := by
    have hz : mahlerCoeffZ (naeFun 3) 3 = 0 := by
      simp [mahlerCoeffZ_eq, fwdDiff_apply, hu0, hu1, hu2, hu3]
    rw [mahlerCoeff_eq, hz]; decide
  have hdeg : modDegree 8 (naeFun 3) = 2 := by
    refine le_antisymm ?_ (le_modDegree_of_mahlerCoeff_ne_zero hfs (by omega) (by rw [h2]; decide))
    rw [modDegree_le_iff_mahlerCoeff 8 hfs]
    intro ℓ hgt hle
    have hℓ3 : ℓ = 3 := by omega
    rw [hℓ3, h3]
  dsimp only
  rw [hn]
  exact ⟨Nat.prime_two, by norm_num, hmu, rfl, hfs, hnt, hdeg, by
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num, hdeg]; omega⟩

end Papers.lipics_icalp_2020_100
