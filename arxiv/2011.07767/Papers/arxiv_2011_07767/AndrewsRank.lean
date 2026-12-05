module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.FiniteQSeries

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Int.Interval

/-!
# Andrews's Finite Bilinear Rank Generating Function Identity

This module formalizes Andrews's finite bilinear rank generating function identity (`(3.5)`)
from Section 3 of `arXiv:2011.07767` over any field under standard Lean axioms, via polynomial
interpolation on the $2 N + 1$ points $q^i$ ($-N \le i \le N$).

## Main declarations

- `Papers.«arxiv-2011.07767».andrews_finite_rank_bilinear`

## Source correspondence

Source file: `main.tex`:
- Section 3 (`L586–590`): eq. `(3.5)`.
-/

public section

namespace Papers.arxiv_2011_07767

open Polynomial

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### Polynomial interpolation helpers for Andrews's finite bilinear rank identity -/

private noncomputable def rankFactor {K : Type*} [CommRing K] (q : K) (k : ℕ) : K[X] :=
  (1 - C (q ^ k) * X) * (X - C (q ^ k))

private lemma rankFactor_eval {K : Type*} [CommRing K] (q z : K) (k : ℕ) :
    (rankFactor q k).eval z = (1 - z * q ^ k) * (z - q ^ k) := by
  simp [rankFactor, mul_comm]

private lemma rankFactor_natDegree_le {K : Type*} [Field K] (q : K) (k : ℕ) :
    (rankFactor q k).natDegree ≤ 2 := by
  rw [rankFactor]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (1 - C (q ^ k) * X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (X - C (q ^ k)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  omega

private lemma prod_rankFactor_natDegree_le {K : Type*} [Field K] (q : K) (s : Finset ℕ) :
    (∏ k ∈ s, rankFactor q k).natDegree ≤ 2 * s.card := by
  refine (Polynomial.natDegree_prod_le s _).trans ?_
  calc ∑ k ∈ s, (rankFactor q k).natDegree
      ≤ ∑ _k ∈ s, 2 := Finset.sum_le_sum fun k _ ↦ rankFactor_natDegree_le q k
    _ = 2 * s.card := by simp [mul_comm]

private lemma rankFactor_eval_inv {K : Type*} [Field K] (q : K) {z : K} (hz : z ≠ 0) (k : ℕ) :
    z ^ 2 * (rankFactor q k).eval z⁻¹ = (rankFactor q k).eval z := by
  rw [rankFactor_eval, rankFactor_eval]
  field_simp [hz]

private lemma prod_Icc_one_sub_pow {R : Type*} [CommRing R] (q : R) (a b : ℕ) :
    (∏ k ∈ Finset.Icc (a + 1) (a + b), (1 - q ^ k)) =
      TauCeti.qPochhammer (q ^ (a + 1)) q b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hinsert :
        Finset.Icc (a + 1) (a + (b + 1)) =
          insert (a + b + 1) (Finset.Icc (a + 1) (a + b)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : a + b + 1 ∉ Finset.Icc (a + 1) (a + b) := by
      simp only [Finset.mem_Icc]; omega
    rw [hinsert, Finset.prod_insert hnotmem, ih, TauCeti.qPochhammer_succ, ← pow_add,
      show a + 1 + b = a + b + 1 by omega, mul_comm]

private lemma prod_Icc_pow_sub_pow_right {R : Type*} [CommRing R] (q : R) (m a b : ℕ) :
    (∏ k ∈ Finset.Icc (m + a + 1) (m + a + b), (q ^ m - q ^ k)) =
      q ^ (m * b) * TauCeti.qPochhammer (q ^ (a + 1)) q b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hinsert :
        Finset.Icc (m + a + 1) (m + a + (b + 1)) =
          insert (m + a + b + 1) (Finset.Icc (m + a + 1) (m + a + b)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + a + b + 1 ∉ Finset.Icc (m + a + 1) (m + a + b) := by
      simp only [Finset.mem_Icc]; omega
    rw [hinsert, Finset.prod_insert hnotmem, ih, TauCeti.qPochhammer_succ]
    have hfac : q ^ m - q ^ (m + a + b + 1) = q ^ m * (1 - q ^ (a + 1) * q ^ b) := by
      rw [← pow_add, mul_sub, mul_one, ← pow_add,
        show m + (a + 1 + b) = m + a + b + 1 by omega]
    rw [hfac, mul_add, mul_one, pow_add]
    ring

private lemma prod_Icc_pow_sub_pow_left {R : Type*} [CommRing R] (q : R) (m : ℕ) (hm : 1 ≤ m) :
    (∏ k ∈ Finset.Icc 1 (m - 1), (q ^ m - q ^ k)) =
      (-1 : R) ^ (m - 1) * q ^ (m.choose 2) * TauCeti.qPochhammer q q (m - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hrew :
      (∏ k ∈ Finset.Icc 1 d, (q ^ (d + 1) - q ^ k)) =
        (∏ _k ∈ Finset.Icc 1 d, (-1 : R)) * (∏ k ∈ Finset.Icc 1 d, q ^ k) *
          ∏ k ∈ Finset.Icc 1 d, (1 - q ^ (d + 1 - k)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).2
    have hsub : k + (d + 1 - k) = d + 1 := by omega
    calc q ^ (d + 1) - q ^ k = q ^ (k + (d + 1 - k)) - q ^ k := by rw [hsub]
      _ = (-1 : R) * q ^ k * (1 - q ^ (d + 1 - k)) := by rw [pow_add]; ring
  rw [hrew, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ k ∈ Finset.Icc 1 d, k = (d + 1).choose 2 := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have h1 : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 + k)) = n * (n + 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have heven : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
        refine Nat.eq_div_of_mul_eq_left (by norm_num) ?_
        rw [add_mul, Nat.div_mul_cancel heven]
        ring
    simpa [Nat.choose_two_right, Nat.mul_comm] using h1 d
  have hbij :
      (∏ k ∈ Finset.Icc 1 d, (1 - q ^ (d + 1 - k))) =
        ∏ j ∈ Finset.Icc 1 d, (1 - q ^ j) := by
    refine Finset.prod_bij (fun k _ ↦ d + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj
      refine ⟨d + 1 - j, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj; omega
    · intro _ _; rfl
  rw [hsum, hbij]
  simpa using congrArg (((-1 : R) ^ d * q ^ ((d + 1).choose 2)) * ·)
    (prod_Icc_one_sub_pow q 0 d)

private noncomputable def rankPolyLHS {K : Type*} [Field K] (q : K) (N : ℕ) : K[X] :=
  ∑ n ∈ Finset.range (N + 1),
    C (QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2)) * X ^ n *
      ∏ k ∈ Finset.Icc (n + 1) N, rankFactor q k

private noncomputable def rankPolyRHS {K : Type*} [Field K] (q : K) (N : ℕ) : K[X] :=
  C ((TauCeti.qPochhammer q q N)⁻¹) * (∏ k ∈ Finset.Icc 1 N, rankFactor q k) +
    (1 - X) *
      ∑ n ∈ Finset.Icc 1 N,
        C (QAnalogue.qBinom q N n *
            ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
              TauCeti.qPochhammer q q (n + N))) *
          ((X - C (q ^ n)) - (1 - C (q ^ n) * X)) *
          ∏ k ∈ (Finset.Icc 1 N).erase n, rankFactor q k

private lemma rankPolyLHS_natDegree_le {K : Type*} [Field K] (q : K) (N : ℕ) :
    (rankPolyLHS q N).natDegree ≤ 2 * N := by
  rw [rankPolyLHS]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun n hn ↦ ?_⟩
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (C (QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2)) *
      X ^ n).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 := prod_rankFactor_natDegree_le q (Finset.Icc (n + 1) N)
  rw [Nat.card_Icc] at h2
  omega

private lemma rankPolyRHS_natDegree_le {K : Type*} [Field K] (q : K) (N : ℕ) :
    (rankPolyRHS q N).natDegree ≤ 2 * N := by
  rw [rankPolyRHS]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h2 := prod_rankFactor_natDegree_le q (Finset.Icc 1 N)
    rw [Nat.card_Icc] at h2
    omega
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1x : (1 - (X : K[X])).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have hsum :
          (∑ n ∈ Finset.Icc 1 N,
              C (QAnalogue.qBinom q N n *
                  ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                    TauCeti.qPochhammer q q (n + N))) *
                ((X - C (q ^ n)) - (1 - C (q ^ n) * X)) *
                ∏ k ∈ (Finset.Icc 1 N).erase n, rankFactor q k).natDegree ≤ 2 * N - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun n hn ↦ ?_⟩
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hlin : ((X - C (q ^ n)) - (1 - C (q ^ n) * X)).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
          · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have hleft :
            (C (QAnalogue.qBinom q N n *
                ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                  TauCeti.qPochhammer q q (n + N))) *
              ((X - C (q ^ n)) - (1 - C (q ^ n) * X))).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans hlin
        have hprod := prod_rankFactor_natDegree_le q ((Finset.Icc 1 N).erase n)
        rw [Finset.card_erase_of_mem hn, Nat.card_Icc] at hprod
        omega
      omega

private lemma rankPolyLHS_eval_inv {K : Type*} [Field K] (q : K) (N : ℕ) {z : K} (hz : z ≠ 0) :
    z ^ (2 * N) * (rankPolyLHS q N).eval z⁻¹ = (rankPolyLHS q N).eval z := by
  rw [rankPolyLHS]
  simp only [eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hprod :
      z ^ (2 * (N - n)) * ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z⁻¹ =
        ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z := by
    have hcard : (Finset.Icc (n + 1) N).card = N - n := by rw [Nat.card_Icc]; omega
    have hpow : z ^ (2 * (N - n)) = ∏ _k ∈ Finset.Icc (n + 1) N, z ^ 2 := by
      rw [Finset.prod_const, hcard, pow_mul]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ rankFactor_eval_inv q hz k
  have hexp : 2 * N = 2 * n + 2 * (N - n) := by omega
  calc z ^ (2 * N) * (QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) *
          z⁻¹ ^ n * ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z⁻¹)
      = QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) *
          (z ^ (2 * n) * z⁻¹ ^ n) *
          (z ^ (2 * (N - n)) * ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z⁻¹) := by
        rw [hexp, pow_add]; ring
    _ = QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) * z ^ n *
          ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z := by
        rw [hprod, two_mul, pow_add, mul_assoc (z ^ n), ← mul_pow z z⁻¹ n, mul_inv_cancel₀ hz,
          one_pow, mul_one]

private lemma rankPolyRHS_eval_inv {K : Type*} [Field K] (q : K) (N : ℕ) {z : K} (hz : z ≠ 0) :
    z ^ (2 * N) * (rankPolyRHS q N).eval z⁻¹ = (rankPolyRHS q N).eval z := by
  rw [rankPolyRHS]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum, Polynomial.eval_prod]
  rw [mul_add]
  congr 1
  · have hprod :
        z ^ (2 * N) * ∏ k ∈ Finset.Icc 1 N, (rankFactor q k).eval z⁻¹ =
          ∏ k ∈ Finset.Icc 1 N, (rankFactor q k).eval z := by
      have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
      have hpow : z ^ (2 * N) = ∏ _k ∈ Finset.Icc 1 N, z ^ 2 := by
        rw [Finset.prod_const, hcard, pow_mul]
      rw [hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ rankFactor_eval_inv q hz k
    rw [← mul_assoc, mul_comm (z ^ (2 * N)), mul_assoc, hprod]
  · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hNpos : 1 ≤ N := by
      have h1 := (Finset.mem_Icc.mp hn).1
      have h2 := (Finset.mem_Icc.mp hn).2
      omega
    have hprod :
        z ^ (2 * (N - 1)) * ∏ k ∈ (Finset.Icc 1 N).erase n, (rankFactor q k).eval z⁻¹ =
          ∏ k ∈ (Finset.Icc 1 N).erase n, (rankFactor q k).eval z := by
      have hcard : ((Finset.Icc 1 N).erase n).card = N - 1 := by
        rw [Finset.card_erase_of_mem hn, Nat.card_Icc]; omega
      have hpow : z ^ (2 * (N - 1)) = ∏ _k ∈ (Finset.Icc 1 N).erase n, z ^ 2 := by
        rw [Finset.prod_const, hcard, pow_mul]
      rw [hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ rankFactor_eval_inv q hz k
    have hexp : 2 * N = 2 + 2 * (N - 1) := by omega
    have hmid :
        z ^ 2 * (1 - z⁻¹) * (z⁻¹ - q ^ n - (1 - q ^ n * z⁻¹)) =
          (1 - z) * (z - q ^ n - (1 - q ^ n * z)) := by
      field_simp [hz]; ring
    calc z ^ (2 * N) * (1 - z⁻¹) *
            (QAnalogue.qBinom q N n *
                ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                  TauCeti.qPochhammer q q (n + N)) *
              (z⁻¹ - q ^ n - (1 - q ^ n * z⁻¹)) *
              ∏ k ∈ (Finset.Icc 1 N).erase n, (rankFactor q k).eval z⁻¹)
        = (z ^ 2 * (1 - z⁻¹) * (z⁻¹ - q ^ n - (1 - q ^ n * z⁻¹))) *
            (QAnalogue.qBinom q N n *
              ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                TauCeti.qPochhammer q q (n + N))) *
            (z ^ (2 * (N - 1)) *
              ∏ k ∈ (Finset.Icc 1 N).erase n, (rankFactor q k).eval z⁻¹) := by
          rw [hexp, pow_add]; ring
      _ = (1 - z) *
            (QAnalogue.qBinom q N n *
                ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                  TauCeti.qPochhammer q q (n + N)) *
              (z - q ^ n - (1 - q ^ n * z)) *
              ∏ k ∈ (Finset.Icc 1 N).erase n, (rankFactor q k).eval z) := by
          rw [hmid, hprod]; ring

private lemma rankPoly_eval_one_eq {K : Type*} [Field K] {q : K} {N : ℕ}
    (hq : ∀ k ∈ Finset.Icc 1 N, q ^ k ≠ 1) :
    (rankPolyLHS q N).eval 1 = (rankPolyRHS q N).eval 1 := by
  have hprod_one : ∀ n ≤ N,
      (∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval 1) =
        (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q n) ^ 2 := by
    intro n hn
    have hsplit : (∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval 1) =
        (∏ k ∈ Finset.Icc (n + 1) (n + (N - n)), (1 - q ^ k)) ^ 2 := by
      rw [Nat.add_sub_cancel' hn, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [rankFactor_eval, one_mul, sq]
    rw [hsplit, prod_Icc_one_sub_pow]
    have hadd := TauCeti.qPochhammer_add q q n (N - n)
    rw [Nat.add_sub_cancel' hn, show q * q ^ n = q ^ (n + 1) by rw [pow_succ']] at hadd
    have hne : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 hn⟩)
    rw [hadd, mul_div_cancel_left₀ _ hne]
  have hL : (rankPolyLHS q N).eval 1 = TauCeti.qPochhammer q q N := by
    rw [rankPolyLHS]
    simp only [eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, one_pow, mul_one]
    have hrew :
        (∑ n ∈ Finset.range (N + 1),
            QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) *
              ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval 1) =
          TauCeti.qPochhammer q q N ^ 2 *
            ∑ n ∈ Finset.range (N + 1),
              QAnalogue.qBinom q N n * (q ^ (n ^ 2) / TauCeti.qPochhammer q q n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hne : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero fun k hk ↦
        hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          le_trans (Finset.mem_Icc.mp hk).2 hnN⟩)
      rw [hprod_one n hnN]
      field_simp [hne]
    rw [hrew, ← andrews_finite_durfee_sum hq]
    have hneN := qPochhammer_self_ne_zero hq
    field_simp [hneN]
  have hR : (rankPolyRHS q N).eval 1 = TauCeti.qPochhammer q q N := by
    rw [rankPolyRHS]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod, sub_self, zero_mul, add_zero]
    have h0 := hprod_one 0 (Nat.zero_le N)
    simp only [zero_add, TauCeti.qPochhammer_zero, div_one] at h0
    rw [h0]
    have hneN := qPochhammer_self_ne_zero hq
    field_simp [hneN]
  rw [hL, hR]

private lemma rankPolyLHS_eval_pow {K : Type*} [Field K] {q : K} {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hq : ∀ k ∈ Finset.Icc 1 (2 * N), q ^ k ≠ 1) :
    (rankPolyLHS q N).eval (q ^ m) =
      TauCeti.qPochhammer q q N * q ^ (m * (m + N)) := by
  rw [rankPolyLHS]
  simp only [eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
  set M := N - m with hM_def
  have hNm : m + M = N := Nat.add_sub_cancel' hmN
  have hsum_shift :
      (∑ n ∈ Finset.range (N + 1),
          QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) * (q ^ m) ^ n *
            ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval (q ^ m)) =
        ∑ j ∈ Finset.range (M + 1),
          QAnalogue.qBinom q N (m + j) * TauCeti.qPochhammer q q (m + j) *
            q ^ ((m + j) ^ 2) * (q ^ m) ^ (m + j) *
            ∏ k ∈ Finset.Icc (m + j + 1) N, (rankFactor q k).eval (q ^ m) := by
    have hrange : N + 1 = m + (M + 1) := by omega
    rw [hrange, Finset.sum_range_add]
    have hzero :
        (∑ n ∈ Finset.range m,
            QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) * (q ^ m) ^ n *
              ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval (q ^ m)) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnm : n < m := Finset.mem_range.mp hn
      have hmem : m ∈ Finset.Icc (n + 1) N := Finset.mem_Icc.mpr ⟨by omega, hmN⟩
      have hfac0 : (rankFactor q m).eval (q ^ m) = 0 := by
        rw [rankFactor_eval, sub_self, mul_zero]
      rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
    rw [hzero, zero_add]
  rw [hsum_shift]
  have hpoch_shift_ne : TauCeti.qPochhammer (q ^ (2 * m + 1)) q M ≠ 0 :=
    qPochhammer_pow_ne_zero fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
  have hrew :
      (∑ j ∈ Finset.range (M + 1),
          QAnalogue.qBinom q N (m + j) * TauCeti.qPochhammer q q (m + j) *
            q ^ ((m + j) ^ 2) * (q ^ m) ^ (m + j) *
            ∏ k ∈ Finset.Icc (m + j + 1) N, (rankFactor q k).eval (q ^ m)) =
        (TauCeti.qPochhammer q q N * q ^ (m * (m + N)) *
            TauCeti.qPochhammer (q ^ (2 * m + 1)) q M) *
          ∑ j ∈ Finset.range (M + 1),
            QAnalogue.qBinom q M j *
              (q ^ (j * (j + 2 * m)) / TauCeti.qPochhammer (q ^ (2 * m + 1)) q j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hprod_split :
        (∏ k ∈ Finset.Icc (m + j + 1) N, (rankFactor q k).eval (q ^ m)) =
          (∏ k ∈ Finset.Icc (m + j + 1) N, (1 - q ^ (m + k))) *
            ∏ k ∈ Finset.Icc (m + j + 1) N, (q ^ m - q ^ k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [rankFactor_eval, ← pow_add]
    have hprod1 :
        (∏ k ∈ Finset.Icc (m + j + 1) N, (1 - q ^ (m + k))) =
          TauCeti.qPochhammer (q ^ (2 * m + j + 1)) q (M - j) := by
      have hbij :
          (∏ k ∈ Finset.Icc (m + j + 1) N, (1 - q ^ (m + k))) =
            ∏ t ∈ Finset.Icc ((2 * m + j) + 1) ((2 * m + j) + (M - j)), (1 - q ^ t) := by
        refine Finset.prod_bij (fun k _ ↦ m + k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ hab; omega
        · intro t ht
          refine ⟨t - m, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at ht ⊢; omega
          · simp only [Finset.mem_Icc] at ht; omega
        · intro _ _; rfl
      rw [hbij, prod_Icc_one_sub_pow]
    have hprod2 :
        (∏ k ∈ Finset.Icc (m + j + 1) N, (q ^ m - q ^ k)) =
          q ^ (m * (M - j)) * TauCeti.qPochhammer (q ^ (j + 1)) q (M - j) := by
      have hNeq : N = m + j + (M - j) := by omega
      conv_lhs => rw [hNeq]
      exact prod_Icc_pow_sub_pow_right q m j (M - j)
    rw [hprod_split, hprod1, hprod2]
    have hadd1 := TauCeti.qPochhammer_add (q ^ (2 * m + 1)) q j (M - j)
    rw [Nat.add_sub_cancel' hjM, ← pow_add,
      show 2 * m + 1 + j = 2 * m + j + 1 by omega] at hadd1
    have hadd2 := TauCeti.qPochhammer_add q q j (M - j)
    rw [Nat.add_sub_cancel' hjM, show q * q ^ j = q ^ (j + 1) by rw [pow_succ']] at hadd2
    have hqMj_ne : TauCeti.qPochhammer q q (M - j) ≠ 0 := qPochhammer_self_ne_zero fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hqj_ne : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_self_ne_zero fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hq2mj_ne : TauCeti.qPochhammer (q ^ (2 * m + 1)) q j ≠ 0 :=
      qPochhammer_pow_ne_zero fun k hk ↦
        hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hbinN := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (n := N) (k := m + j)
      (by omega)
    rw [show N - (m + j) = M - j by omega] at hbinN
    have hbinM := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (n := M) (k := j) hjM
    have hexp :
        (m + j) ^ 2 + m * (m + j) + m * (M - j) = m * (m + N) + j * (j + 2 * m) := by
      have h1 : m * (m + j) + m * (M - j) = m * (m + M) := by
        rw [← mul_add, show m + j + (M - j) = m + M by omega]
      rw [add_assoc, h1, hNm]; ring
    rw [← pow_mul q m (m + j)]
    have hqpow :
        q ^ ((m + j) ^ 2) * q ^ (m * (m + j)) * q ^ (m * (M - j)) =
          q ^ (m * (m + N)) * q ^ (j * (j + 2 * m)) := by
      rw [← pow_add, ← pow_add, hexp, pow_add]
    have hbin_eq :
        QAnalogue.qBinom q N (m + j) * TauCeti.qPochhammer q q (m + j) *
            TauCeti.qPochhammer (q ^ (j + 1)) q (M - j) =
          TauCeti.qPochhammer q q N * QAnalogue.qBinom q M j := by
      apply mul_right_cancel₀ (mul_ne_zero hqMj_ne hqj_ne)
      calc QAnalogue.qBinom q N (m + j) * TauCeti.qPochhammer q q (m + j) *
              TauCeti.qPochhammer (q ^ (j + 1)) q (M - j) *
              (TauCeti.qPochhammer q q (M - j) * TauCeti.qPochhammer q q j)
          = (QAnalogue.qBinom q N (m + j) *
              (TauCeti.qPochhammer q q (m + j) * TauCeti.qPochhammer q q (M - j))) *
              (TauCeti.qPochhammer q q j * TauCeti.qPochhammer (q ^ (j + 1)) q (M - j)) := by
            ring
        _ = TauCeti.qPochhammer q q N * TauCeti.qPochhammer q q M := by rw [hbinN, ← hadd2]
        _ = TauCeti.qPochhammer q q N *
              (QAnalogue.qBinom q M j *
                (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (M - j))) := by rw [hbinM]
        _ = TauCeti.qPochhammer q q N * QAnalogue.qBinom q M j *
              (TauCeti.qPochhammer q q (M - j) * TauCeti.qPochhammer q q j) := by ring
    have hpoch_ratio :
        TauCeti.qPochhammer (q ^ (2 * m + j + 1)) q (M - j) =
          TauCeti.qPochhammer (q ^ (2 * m + 1)) q M /
            TauCeti.qPochhammer (q ^ (2 * m + 1)) q j := by
      rw [hadd1, mul_div_cancel_left₀ _ hq2mj_ne]
    rw [hpoch_ratio]
    calc QAnalogue.qBinom q N (m + j) * TauCeti.qPochhammer q q (m + j) *
            q ^ ((m + j) ^ 2) * q ^ (m * (m + j)) *
            (TauCeti.qPochhammer (q ^ (2 * m + 1)) q M /
                TauCeti.qPochhammer (q ^ (2 * m + 1)) q j *
              (q ^ (m * (M - j)) * TauCeti.qPochhammer (q ^ (j + 1)) q (M - j)))
        = (QAnalogue.qBinom q N (m + j) * TauCeti.qPochhammer q q (m + j) *
            TauCeti.qPochhammer (q ^ (j + 1)) q (M - j)) *
            (q ^ ((m + j) ^ 2) * q ^ (m * (m + j)) * q ^ (m * (M - j))) *
            (TauCeti.qPochhammer (q ^ (2 * m + 1)) q M /
              TauCeti.qPochhammer (q ^ (2 * m + 1)) q j) := by ring
      _ = (TauCeti.qPochhammer q q N * QAnalogue.qBinom q M j) *
            (q ^ (m * (m + N)) * q ^ (j * (j + 2 * m))) *
            (TauCeti.qPochhammer (q ^ (2 * m + 1)) q M /
              TauCeti.qPochhammer (q ^ (2 * m + 1)) q j) := by rw [hbin_eq, hqpow]
      _ = TauCeti.qPochhammer q q N * q ^ (m * (m + N)) *
            TauCeti.qPochhammer (q ^ (2 * m + 1)) q M *
            (QAnalogue.qBinom q M j *
              (q ^ (j * (j + 2 * m)) / TauCeti.qPochhammer (q ^ (2 * m + 1)) q j)) := by ring
  rw [hrew, shifted_finite_durfee_sum M (2 * m) fun k hk ↦
    hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
      have := (Finset.mem_Icc.mp hk).2; omega⟩)]
  field_simp [hpoch_shift_ne]

private lemma rankPolyRHS_eval_pow {K : Type*} [Field K] {q : K} {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hq : ∀ k ∈ Finset.Icc 1 (2 * N), q ^ k ≠ 1) :
    (rankPolyRHS q N).eval (q ^ m) =
      TauCeti.qPochhammer q q N * q ^ (m * (m + N)) := by
  rw [rankPolyRHS]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum, Polynomial.eval_prod]
  have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
  have hfac0 : (rankFactor q m).eval (q ^ m) = 0 := by rw [rankFactor_eval, sub_self, mul_zero]
  rw [Finset.prod_eq_zero hm_mem hfac0, mul_zero, zero_add]
  rw [Finset.sum_eq_single m]
  · simp only [sub_self, zero_sub]
    have hprod_split :
        (∏ k ∈ (Finset.Icc 1 N).erase m, (rankFactor q k).eval (q ^ m)) =
          (∏ k ∈ (Finset.Icc 1 N).erase m, (1 - q ^ (m + k))) *
            ∏ k ∈ (Finset.Icc 1 N).erase m, (q ^ m - q ^ k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [rankFactor_eval, ← pow_add]
    have hfirst_prod :
        (1 - q ^ m * q ^ m) * ∏ k ∈ (Finset.Icc 1 N).erase m, (1 - q ^ (m + k)) =
          TauCeti.qPochhammer (q ^ (m + 1)) q N := by
      rw [← pow_add,
        Finset.mul_prod_erase (Finset.Icc 1 N) (fun k ↦ 1 - q ^ (m + k)) hm_mem]
      have hbij :
          (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (m + k))) =
            ∏ t ∈ Finset.Icc (m + 1) (m + N), (1 - q ^ t) := by
        refine Finset.prod_bij (fun k _ ↦ m + k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ hab; omega
        · intro t ht
          refine ⟨t - m, ?_, ?_⟩
          · simp only [Finset.mem_Icc] at ht ⊢; omega
          · simp only [Finset.mem_Icc] at ht; omega
        · intro _ _; rfl
      rw [hbij, prod_Icc_one_sub_pow]
    have herase_union :
        (Finset.Icc 1 N).erase m = Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 1) N := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc (m + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hsecond_prod :
        (∏ k ∈ (Finset.Icc 1 N).erase m, (q ^ m - q ^ k)) =
          ((-1 : K) ^ (m - 1) * q ^ (m.choose 2) * TauCeti.qPochhammer q q (m - 1)) *
            (q ^ (m * (N - m)) * TauCeti.qPochhammer q q (N - m)) := by
      rw [herase_union, Finset.prod_union hdisj, prod_Icc_pow_sub_pow_left q m hm1]
      congr 1
      have hNeq : N = m + 0 + (N - m) := by omega
      conv_lhs => rw [hNeq]
      simpa using prod_Icc_pow_sub_pow_right q m 0 (N - m)
    have hadd_mN := TauCeti.qPochhammer_add q q m N
    rw [show q * q ^ m = q ^ (m + 1) by rw [pow_succ']] at hadd_mN
    have hpoch_mN_ne : TauCeti.qPochhammer q q (m + N) ≠ 0 :=
      qPochhammer_self_ne_zero fun k hk ↦
        hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hpoch_m_succ :
        (1 - q ^ m) * TauCeti.qPochhammer q q (m - 1) = TauCeti.qPochhammer q q m := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, TauCeti.qPochhammer_succ, show q * q ^ d = q ^ (d + 1) by
        rw [pow_succ'], mul_comm]
    have hsign : (-1 : K) ^ m * -((-1 : K) ^ (m - 1)) = 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, pow_succ]
      calc (-1 : K) ^ d * -1 * -((-1 : K) ^ d) = ((-1 : K) ^ d) ^ 2 := by ring
        _ = ((-1 : K) ^ 2) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1 := by norm_num
    have hexp :
        m * (3 * m + 1) / 2 + m.choose 2 + m * (N - m) = m * (m + N) := by
      have h1 : m * (3 * m + 1) / 2 + m.choose 2 = 2 * m ^ 2 := by
        rw [Nat.choose_two_right]
        cases m with
        | zero => omega
        | succ d =>
          have hpar1 : 2 ∣ (d + 1) * (3 * (d + 1) + 1) := by
            rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
            · exact ⟨(k + 1) * (6 * k + 7), by ring⟩
          have hpar2 : 2 ∣ (d + 1) * d := by
            rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self d).two_dvd
          simp only [Nat.add_sub_cancel]
          have hmul :
              2 * ((d + 1) * (3 * (d + 1) + 1) / 2 + (d + 1) * d / 2) =
                2 * (2 * (d + 1) ^ 2) := by
            rw [mul_add, Nat.mul_div_cancel' hpar1, Nat.mul_div_cancel' hpar2]; ring
          exact Nat.mul_left_cancel (by norm_num) hmul
      rw [h1]
      have h2 : 2 * m ^ 2 + m * (N - m) = m * (m + N) := by
        have h3 : m * m + m * (N - m) = m * N := by
          rw [← mul_add, Nat.add_sub_cancel' hmN]
        have : 2 * m ^ 2 = m * m + m * m := by ring
        rw [this, add_assoc, h3]; ring
      exact h2
    have hqpow :
        q ^ (m * (3 * m + 1) / 2) * q ^ (m.choose 2) * q ^ (m * (N - m)) =
          q ^ (m * (m + N)) := by
      rw [← pow_add, ← pow_add, hexp]
    have hbinN := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q hmN
    rw [hprod_split, hsecond_prod]
    calc (1 - q ^ m) *
            (QAnalogue.qBinom q N m *
                ((-1 : K) ^ m * TauCeti.qPochhammer q q m * q ^ (m * (3 * m + 1) / 2) /
                  TauCeti.qPochhammer q q (m + N)) *
              -(1 - q ^ m * q ^ m) *
              ((∏ k ∈ (Finset.Icc 1 N).erase m, (1 - q ^ (m + k))) *
                ((-1 : K) ^ (m - 1) * q ^ (m.choose 2) * TauCeti.qPochhammer q q (m - 1) *
                  (q ^ (m * (N - m)) * TauCeti.qPochhammer q q (N - m)))))
        = ((-1 : K) ^ m * -((-1 : K) ^ (m - 1))) *
            (QAnalogue.qBinom q N m *
              (((1 - q ^ m) * TauCeti.qPochhammer q q (m - 1)) *
                TauCeti.qPochhammer q q (N - m))) *
            (q ^ (m * (3 * m + 1) / 2) * q ^ (m.choose 2) * q ^ (m * (N - m))) *
            ((TauCeti.qPochhammer q q m *
                ((1 - q ^ m * q ^ m) *
                  ∏ k ∈ (Finset.Icc 1 N).erase m, (1 - q ^ (m + k)))) /
              TauCeti.qPochhammer q q (m + N)) := by ring
      _ = 1 * TauCeti.qPochhammer q q N * q ^ (m * (m + N)) *
            (TauCeti.qPochhammer q q (m + N) / TauCeti.qPochhammer q q (m + N)) := by
          rw [hsign, hpoch_m_succ, hbinN, hqpow, hfirst_prod, ← hadd_mN]
      _ = TauCeti.qPochhammer q q N * q ^ (m * (m + N)) := by
          rw [div_self hpoch_mN_ne, one_mul, mul_one]
  · intro n hn hnm
    have hmem : m ∈ (Finset.Icc 1 N).erase n := Finset.mem_erase.mpr ⟨hnm.symm, hm_mem⟩
    rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
  · intro hnot; exact absurd hm_mem hnot

/-! ### Andrews's finite bilinear rank generating function identity -/

/-- Andrews's finite bilinear rank generating function identity over any field: for $q \ne 0$,
$z \ne 0$, $q^m \ne 1$ ($1 \le m \le 2 N$), and $z q^k \ne 1$, $z \ne q^k$ ($1 \le k \le N$),
$\sum_{n = 0}^N \genfrac{[}{]}{0pt}{}{N}{n}_q \frac{(q; q)_n q^{n^2}}{(z q; q)_n (z^{-1} q; q)_n}
= \frac{1}{(q; q)_N} + (1 - z) \sum_{n = 1}^N \genfrac{[}{]}{0pt}{}{N}{n}_q
\frac{(-1)^n (q; q)_n q^{n(3n + 1)/2}}{(q; q)_{n + N}}
\left(\frac{1}{1 - z q^n} - \frac{1}{z - q^n}\right)$. -/
theorem andrews_finite_rank_bilinear {K : Type*} [Field K] {q z : K} {N : ℕ}
    (hq0 : q ≠ 0) (hq : ∀ m ∈ Finset.Icc 1 (2 * N), q ^ m ≠ 1)
    (hz0 : z ≠ 0) (hz1 : ∀ k ∈ Finset.Icc 1 N, z * q ^ k ≠ 1)
    (hz2 : ∀ k ∈ Finset.Icc 1 N, z ≠ q ^ k) :
    (∑ n ∈ Finset.range (N + 1),
      QAnalogue.qBinom q N n *
        (TauCeti.qPochhammer q q n * q ^ (n ^ 2) /
          (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n))) =
      (TauCeti.qPochhammer q q N)⁻¹ +
        (1 - z) *
          ∑ n ∈ Finset.Icc 1 N,
            QAnalogue.qBinom q N n *
              ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                TauCeti.qPochhammer q q (n + N)) *
              (1 / (1 - z * q ^ n) - 1 / (z - q ^ n)) := by
  classical
  have hpoly_eq : rankPolyLHS q N = rankPolyRHS q N := by
    set D : K[X] := rankPolyLHS q N - rankPolyRHS q N
    suffices hD : D = 0 from sub_eq_zero.mp hD
    by_contra hDne
    have hdeg : D.natDegree ≤ 2 * N :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (rankPolyLHS_natDegree_le q N) (rankPolyRHS_natDegree_le q N))
    set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    set S : Finset K := I.image (fun i : ℤ ↦ q ^ i)
    have hinj : Set.InjOn (fun i : ℤ ↦ q ^ i) (I : Set ℤ) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, I, Finset.mem_Icc] at hi hj
      dsimp only at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set d : ℕ := (j - i).toNat
        have hd1 : 1 ≤ d := by omega
        have hd2 : d ≤ 2 * N := by omega
        have hdz : (d : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
        have hqd : q ^ d = 1 := by
          rw [← zpow_natCast, hdz, zpow_sub₀ hq0, hij, div_self (zpow_ne_zero j hq0)]
        exact hq d (Finset.mem_Icc.mpr ⟨hd1, hd2⟩) hqd
      · set d : ℕ := (i - j).toNat
        have hd1 : 1 ≤ d := by omega
        have hd2 : d ≤ 2 * N := by omega
        have hdz : (d : ℤ) = i - j := Int.toNat_of_nonneg (by omega)
        have hqd : q ^ d = 1 := by
          rw [← zpow_natCast, hdz, zpow_sub₀ hq0, hij, div_self (zpow_ne_zero j hq0)]
        exact hq d (Finset.mem_Icc.mpr ⟨hd1, hd2⟩) hqd
    have hScard : S.card = 2 * N + 1 := by
      rw [Finset.card_image_of_injOn hinj]
      simp only [I, Int.card_Icc]
      omega
    have hSsub : S ⊆ D.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot.def]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [I, Finset.mem_Icc] at hi
      rw [Polynomial.eval_sub, sub_eq_zero]
      rcases lt_trichotomy i 0 with hlt | rfl | hgt
      · set m : ℕ := (-i).toNat
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        have hiz : i = -(m : ℤ) := by omega
        rw [hiz, zpow_neg, zpow_natCast]
        have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hq0
        apply mul_left_cancel₀ (pow_ne_zero (2 * N) hqm_ne)
        rw [rankPolyLHS_eval_inv q N hqm_ne, rankPolyRHS_eval_inv q N hqm_ne,
          rankPolyLHS_eval_pow hm1 hmN hq, rankPolyRHS_eval_pow hm1 hmN hq]
      · simp only [zpow_zero]
        exact rankPoly_eval_one_eq fun k hk ↦
          hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩)
      · set m : ℕ := i.toNat
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        have hiz : i = (m : ℤ) := by omega
        rw [hiz, zpow_natCast, rankPolyLHS_eval_pow hm1 hmN hq, rankPolyRHS_eval_pow hm1 hmN hq]
    have hle : S.card ≤ D.natDegree :=
      (Finset.card_le_card hSsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D))
    omega
  set P : K := ∏ k ∈ Finset.Icc 1 N, (rankFactor q k).eval z
  have hP_ne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    rw [rankFactor_eval]
    exact mul_ne_zero (sub_ne_zero.mpr (hz1 k hk).symm) (sub_ne_zero.mpr (hz2 k hk))
  have hpoch_rel : ∀ n ≤ N,
      (∏ k ∈ Finset.Icc 1 n, (rankFactor q k).eval z) =
        z ^ n * (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n) := by
    intro n _
    induction n with
    | zero => simp
    | succ n ih =>
      have hinsert : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hinsert, Finset.prod_insert hnotmem, ih (by omega), rankFactor_eval,
        TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
      have h1 : z * q * q ^ n = z * q ^ (n + 1) := by rw [pow_succ', mul_assoc]
      have h2 : z * (1 - z⁻¹ * q * q ^ n) = z - q ^ (n + 1) := by
        rw [pow_succ']; field_simp [hz0]
      rw [h1]
      calc (1 - z * q ^ (n + 1)) * (z - q ^ (n + 1)) *
              (z ^ n * (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n))
          = (1 - z * q ^ (n + 1)) * (z * (1 - z⁻¹ * q * q ^ n)) *
              (z ^ n *
                (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n)) := by
            rw [h2]
        _ = z ^ (n + 1) * (TauCeti.qPochhammer (z * q) q n * (1 - z * q ^ (n + 1)) *
              (TauCeti.qPochhammer (z⁻¹ * q) q n * (1 - z⁻¹ * q * q ^ n))) := by
            rw [pow_succ z n]; ring
  have hL :
      (∑ n ∈ Finset.range (N + 1),
          QAnalogue.qBinom q N n *
            (TauCeti.qPochhammer q q n * q ^ (n ^ 2) /
              (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n))) * P =
        (rankPolyLHS q N).eval z := by
    rw [Finset.sum_mul, rankPolyLHS]
    simp only [eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hunion : Finset.Icc 1 N = Finset.Icc 1 n ∪ Finset.Icc (n + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hPsplit : P =
        z ^ n * (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n) *
          ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z := by
      dsimp only [P]
      rw [hunion, Finset.prod_union hdisj, hpoch_rel n hnN]
    have hdenom_ne :
        TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hPsplit
      exact hP_ne hPsplit
    rw [hPsplit]
    calc QAnalogue.qBinom q N n *
            (TauCeti.qPochhammer q q n * q ^ (n ^ 2) /
              (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n)) *
            (z ^ n * (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n) *
              ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z)
        = QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) * z ^ n *
            ((TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n) /
              (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n)) *
            ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z := by ring
      _ = QAnalogue.qBinom q N n * TauCeti.qPochhammer q q n * q ^ (n ^ 2) * z ^ n *
            ∏ k ∈ Finset.Icc (n + 1) N, (rankFactor q k).eval z := by
          rw [div_self hdenom_ne, mul_one]
  have hR :
      ((TauCeti.qPochhammer q q N)⁻¹ +
          (1 - z) *
            ∑ n ∈ Finset.Icc 1 N,
              QAnalogue.qBinom q N n *
                ((-1 : K) ^ n * TauCeti.qPochhammer q q n * q ^ (n * (3 * n + 1) / 2) /
                  TauCeti.qPochhammer q q (n + N)) *
                (1 / (1 - z * q ^ n) - 1 / (z - q ^ n))) * P =
        (rankPolyRHS q N).eval z := by
    rw [rankPolyRHS]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, eval_finset_sum, Polynomial.eval_prod]
    rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h1n : 1 - z * q ^ n ≠ 0 := sub_ne_zero.mpr (hz1 n hn).symm
    have h2n : z - q ^ n ≠ 0 := sub_ne_zero.mpr (hz2 n hn)
    have hPsplit : P = (rankFactor q n).eval z *
        ∏ k ∈ (Finset.Icc 1 N).erase n, (rankFactor q k).eval z :=
      (Finset.mul_prod_erase (Finset.Icc 1 N) (fun k ↦ (rankFactor q k).eval z) hn).symm
    rw [hPsplit, rankFactor_eval]
    field_simp [h1n, h2n]
  apply mul_right_cancel₀ hP_ne
  rw [hL, hR, hpoly_eq]

end Papers.arxiv_2011_07767
