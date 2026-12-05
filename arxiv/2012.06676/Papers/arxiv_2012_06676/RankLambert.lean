module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, "A new approach to the Dyson
   rank conjectures", arXiv:2012.06676, https://arxiv.org/abs/2012.06676, DOI:
   https://doi.org/10.1007/s11139-021-00530-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06676.Defs
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs

/-!
# Lambert-Series Identity for the Two-Variable Dyson Rank Generating Function

This module establishes the basic symmetry, $z = 1$ specialization, and bilateral Lambert-series
representation of the analytic Dyson rank generating function
$R(z; q) = \sum_{n=0}^\infty q^{n^2} / ((z q; q)_n (z^{-1} q; q)_n)$ from Frank Garvan's paper
*"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`).

## Main results

* `rankGen_inv`: inversion symmetry $R(z^{-1}; q) = R(z; q)$.
* `rankGen_one_eq_inv_qPochhammerInf`: specialization $R(1; q) = (q; q)_\infty^{-1}$ for
  $\|q\| < 1$.
* `summable_rankGen_lambert`: summability of the bilateral Lambert series on $\mathbb{Z}$.
* `rankGen_eq_lambert`: the Lambert-series identity
  $R(z; q) = \frac{1 - z}{(q; q)_\infty} \sum_{n=-\infty}^\infty
  \frac{(-1)^n q^{n(3n+1)/2}}{1 - z q^n}$.

All proofs use only standard Lean axioms, combining the Kronecker-delta and unit Bailey pairs with
the weak analytic Bailey lemma.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators

public section

/-! ### Private Bailey-pair construction for the rank generating function -/

private lemma qPochhammer_succ_pow (q : ℂ) (m : ℕ) :
    TauCeti.qPochhammer q q (m + 1) = TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
  rw [TauCeti.qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_mul_succ_pow (a q : ℂ) (m : ℕ) :
    TauCeti.qPochhammer (a * q) q (m + 1) =
      TauCeti.qPochhammer (a * q) q m * (1 - a * q ^ (m + 1)) := by
  rw [TauCeti.qPochhammer_succ, mul_assoc, ← pow_succ']

private lemma one_sub_mul_qPochhammer_shift (a q : ℂ) (r : ℕ) :
    (1 - a) * TauCeti.qPochhammer (a * q) q r = TauCeti.qPochhammer a q r * (1 - a * q ^ r) := by
  rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]

private lemma sum_rankBailey_kernel {z q : ℂ} (hz0 : z ≠ 0)
    (hq : ∀ k, TauCeti.qPochhammer q q k ≠ 0)
    (hzq : ∀ k, TauCeti.qPochhammer (z * q) q k ≠ 0)
    (hziq : ∀ k, TauCeti.qPochhammer (z⁻¹ * q) q k ≠ 0)
    (r m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      TauCeti.qPochhammer z q (r + j) * TauCeti.qPochhammer z⁻¹ q (r + j) * q ^ (r + j) /
        (TauCeti.qPochhammer q q (2 * r + j) * TauCeti.qPochhammer q q j)) =
      (TauCeti.qPochhammer z q r * TauCeti.qPochhammer z⁻¹ q r * q ^ r /
        (TauCeti.qPochhammer (z * q) q r * TauCeti.qPochhammer (z⁻¹ * q) q r)) *
      (TauCeti.qPochhammer (z * q) q (r + m) * TauCeti.qPochhammer (z⁻¹ * q) q (r + m) /
        (TauCeti.qPochhammer q q (2 * r + m) * TauCeti.qPochhammer q q m)) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero,
      TauCeti.qPochhammer_zero, mul_one]
    have hB1 : TauCeti.qPochhammer (z * q) q r ≠ 0 := hzq r
    have hB2 : TauCeti.qPochhammer (z⁻¹ * q) q r ≠ 0 := hziq r
    set B1 := TauCeti.qPochhammer (z * q) q r
    set B2 := TauCeti.qPochhammer (z⁻¹ * q) q r
    set D := TauCeti.qPochhammer q q (2 * r)
    have hD : D ≠ 0 := hq (2 * r)
    field_simp [hB1, hB2, hD]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hq1 : 1 - q ^ (2 * r + m + 1) ≠ 0 :=
      right_ne_zero_of_mul (qPochhammer_succ_pow q (2 * r + m) ▸ hq (2 * r + m + 1))
    have hq2 : 1 - q ^ (m + 1) ≠ 0 :=
      right_ne_zero_of_mul (qPochhammer_succ_pow q m ▸ hq (m + 1))
    have h1 := one_sub_mul_qPochhammer_shift z q r
    have h2 := one_sub_mul_qPochhammer_shift z⁻¹ q r
    rw [show r + (m + 1) = (r + m) + 1 by omega, show 2 * r + (m + 1) = (2 * r + m) + 1 by omega,
      TauCeti.qPochhammer_succ_left z q (r + m), TauCeti.qPochhammer_succ_left z⁻¹ q (r + m),
      qPochhammer_mul_succ_pow z q (r + m), qPochhammer_mul_succ_pow z⁻¹ q (r + m),
      qPochhammer_succ_pow q (2 * r + m), qPochhammer_succ_pow q m]
    have hp1 : q ^ (r + m + 1) = q ^ r * q ^ (m + 1) := by
      rw [← pow_add, add_assoc]
    have hp2 : q ^ (2 * r + m + 1) = q ^ r * q ^ r * q ^ (m + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    have hB1 : TauCeti.qPochhammer (z * q) q r ≠ 0 := hzq r
    have hB2 : TauCeti.qPochhammer (z⁻¹ * q) q r ≠ 0 := hziq r
    have hD1 : TauCeti.qPochhammer q q (2 * r + m) ≠ 0 := hq (2 * r + m)
    have hD2 : TauCeti.qPochhammer q q m ≠ 0 := hq m
    set zi := z⁻¹
    set A1 := TauCeti.qPochhammer z q r
    set A2 := TauCeti.qPochhammer zi q r
    set B1 := TauCeti.qPochhammer (z * q) q r
    set B2 := TauCeti.qPochhammer (zi * q) q r
    set C1 := TauCeti.qPochhammer (z * q) q (r + m)
    set C2 := TauCeti.qPochhammer (zi * q) q (r + m)
    set D1 := TauCeti.qPochhammer q q (2 * r + m)
    set D2 := TauCeti.qPochhammer q q m
    have hmul :
        (1 - z) * B1 * ((1 - zi) * B2) = A1 * (1 - z * q ^ r) * (A2 * (1 - zi * q ^ r)) := by
      rw [h1, h2]
    field_simp [hB1, hB2, hD1, hD2, hq1, hq2]
    rw [hp1, hp2]
    linear_combination
      C1 * C2 * q ^ r * q ^ (m + 1) * hmul -
        A1 * A2 * C1 * C2 * q ^ r *
          (q ^ r * q ^ r * q ^ (m + 1) * q ^ (m + 1) - q ^ r * q ^ r * q ^ (m + 1)) * hzi

private noncomputable def rankBaileyAlpha (z q : ℂ) (r : ℕ) : ℂ :=
  (TauCeti.qPochhammer z q r * TauCeti.qPochhammer z⁻¹ q r * q ^ r /
    (TauCeti.qPochhammer (z * q) q r * TauCeti.qPochhammer (z⁻¹ * q) q r)) *
    QCalculus.deltaBaileyAlpha 1 q r

private noncomputable def rankBaileyBeta (z q : ℂ) (n : ℕ) : ℂ :=
  (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n)⁻¹

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1), f k r) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - r + 1), f (r + j) r := by
  trans ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), if r ≤ k then f k r else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij (fun j => r + j)
      (fun j hj => by
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ _ _ _ h => by dsimp at h; omega)
      (fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ => rfl)

private lemma isBaileyPair_rank {z q : ℂ} (hz0 : z ≠ 0)
    (hq : ∀ k, TauCeti.qPochhammer q q k ≠ 0)
    (hzq : ∀ k, TauCeti.qPochhammer (z * q) q k ≠ 0)
    (hziq : ∀ k, TauCeti.qPochhammer (z⁻¹ * q) q k ≠ 0) :
    QCalculus.IsBaileyPair 1 q (rankBaileyAlpha z q) (rankBaileyBeta z q) := by
  intro n
  have hdelta := QCalculus.isBaileyPair_delta (a := (1 : ℂ)) (q := q) hq (fun m => by
    simpa using hq m)
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        TauCeti.qPochhammer z q k * TauCeti.qPochhammer z⁻¹ q k * q ^ k *
          QCalculus.deltaBaileyBeta (F := ℂ) k) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [QCalculus.deltaBaileyBeta_def, hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  have h2 :
      (∑ r ∈ Finset.range (n + 1),
        rankBaileyAlpha z q r *
          (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n /
            (TauCeti.qPochhammer (1 * q) q (n + r) * TauCeti.qPochhammer q q (n - r)))) = 1 := by
    calc (∑ r ∈ Finset.range (n + 1),
          rankBaileyAlpha z q r *
            (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n /
              (TauCeti.qPochhammer (1 * q) q (n + r) * TauCeti.qPochhammer q q (n - r))))
        = ∑ r ∈ Finset.range (n + 1),
            QCalculus.deltaBaileyAlpha 1 q r *
              ∑ j ∈ Finset.range (n - r + 1),
                TauCeti.qPochhammer z q (r + j) * TauCeti.qPochhammer z⁻¹ q (r + j) * q ^ (r + j) /
                  (TauCeti.qPochhammer q q (2 * r + j) * TauCeti.qPochhammer q q j) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [sum_rankBailey_kernel hz0 hq hzq hziq r (n - r), Nat.add_sub_of_le hrn,
            show 2 * r + (n - r) = n + r by omega, rankBaileyAlpha, one_mul]
          ring
      _ = ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1),
            QCalculus.deltaBaileyAlpha 1 q r *
              (TauCeti.qPochhammer z q k * TauCeti.qPochhammer z⁻¹ q k * q ^ k /
                (TauCeti.qPochhammer q q (k + r) * TauCeti.qPochhammer q q (k - r))) := by
          rw [sum_range_triangular_swap]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          rw [Nat.add_sub_cancel_left, show r + j + r = 2 * r + j by omega]
      _ = ∑ k ∈ Finset.range (n + 1),
            TauCeti.qPochhammer z q k * TauCeti.qPochhammer z⁻¹ q k * q ^ k *
              QCalculus.deltaBaileyBeta (F := ℂ) k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hdelta k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [one_mul]; ring
      _ = 1 := h1
  have hden : TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n ≠ 0 :=
    mul_ne_zero (hzq n) (hziq n)
  rw [rankBaileyBeta]
  apply mul_left_cancel₀ hden
  refine (mul_inv_cancel₀ hden).trans (h2.symm.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma rankBaileyAlpha_zero (z q : ℂ) : rankBaileyAlpha z q 0 = 1 := by
  simp [rankBaileyAlpha]

private lemma rankBaileyAlpha_succ {z q : ℂ}
    (hq : ∀ k, TauCeti.qPochhammer q q k ≠ 0)
    (hzq : ∀ k, TauCeti.qPochhammer (z * q) q k ≠ 0)
    (hziq : ∀ k, TauCeti.qPochhammer (z⁻¹ * q) q k ≠ 0) (k : ℕ) :
    rankBaileyAlpha z q (k + 1) =
      (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) *
        ((1 - z) * (1 - z⁻¹) * (1 + q ^ (k + 1))) /
        ((1 - z * q ^ (k + 1)) * (1 - z⁻¹ * q ^ (k + 1))) := by
  rw [rankBaileyAlpha, QCalculus.deltaBaileyAlpha_succ]
  have h1q : 1 - q ^ (k + 1) ≠ 0 :=
    right_ne_zero_of_mul (qPochhammer_succ_pow q k ▸ hq (k + 1))
  have h1z : 1 - z * q ^ (k + 1) ≠ 0 :=
    right_ne_zero_of_mul (qPochhammer_mul_succ_pow z q k ▸ hzq (k + 1))
  have h1zi : 1 - z⁻¹ * q ^ (k + 1) ≠ 0 :=
    right_ne_zero_of_mul (qPochhammer_mul_succ_pow z⁻¹ q k ▸ hziq (k + 1))
  have hsq : 1 - q ^ (2 * (k + 1)) = (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) := by
    rw [mul_comm 2 (k + 1), pow_mul]; ring
  have hexp : (k + 1) * (k + 2) / 2 = (k + 1) + (k + 1) * k / 2 := by
    have h2 : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
    obtain ⟨t, ht⟩ := h2
    have h3 : (k + 1) * (k + 2) = 2 * ((k + 1) + t) := by linarith
    omega
  rw [TauCeti.qPochhammer_succ_left z q k, TauCeti.qPochhammer_succ_left z⁻¹ q k,
    qPochhammer_mul_succ_pow z q k, qPochhammer_mul_succ_pow z⁻¹ q k,
    qPochhammer_succ_pow q k, one_mul, one_mul, hsq, hexp, pow_add q (k + 1)]
  have hqk := hq k
  have hzq_k := hzq k
  have hziq_k := hziq k
  set zi := z⁻¹
  set P1 := TauCeti.qPochhammer (z * q) q k
  set P2 := TauCeti.qPochhammer (zi * q) q k
  set Q := TauCeti.qPochhammer q q k
  field_simp [hqk, hzq_k, hziq_k, h1q, h1z, h1zi]

private lemma inv_mul_pow_ne_one {z q : ℂ} (hz0 : z ≠ 0) (hq0 : q ≠ 0)
    (hz : ∀ n : ℤ, z * q ^ n ≠ 1) (k : ℤ) : z⁻¹ * q ^ k ≠ 1 := by
  intro h
  apply hz (-k)
  have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
  have h1 : q ^ k = z := by
    have := congrArg (z * ·) h
    simpa [← mul_assoc, mul_inv_cancel₀ hz0] using this
  rw [zpow_neg, ← h1, mul_inv_cancel₀ hqk]

private lemma norm_one_sub_mul_pow_eventually_ge {c q : ℂ} (hq : ‖q‖ < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ ‖1 - c * q ^ k‖ := by
  have htend : Filter.Tendsto (fun k : ℕ => ‖1 - c * q ^ k‖) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ => c * q ^ k) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub h0).norm
  exact htend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))

private lemma pent_nat_ge (k : ℕ) : k ≤ k * (3 * k + 1) / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    have : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) + 1) := by nlinarith
    omega

private lemma summable_lambert_pos {c q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ => (-1 : ℂ) ^ k * q ^ (k * (3 * k + 1) / 2) / (1 - c * q ^ k) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (norm_one_sub_mul_pow_eventually_ge (c := c) hq)
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun m : ℕ => (2 : ℝ) * ‖q‖ ^ (m + N) :=
    ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left 2
  refine Summable.of_norm_bounded hgeom fun m => ?_
  have hk := hN (m + N) (Nat.le_add_left N m)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hpow : ‖q‖ ^ ((m + N) * (3 * (m + N) + 1) / 2) ≤ ‖q‖ ^ (m + N) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (pent_nat_ge (m + N))
  calc ‖q‖ ^ ((m + N) * (3 * (m + N) + 1) / 2) / ‖1 - c * q ^ (m + N)‖
      ≤ ‖q‖ ^ (m + N) / (1 / 2 : ℝ) := div_le_div₀ (by positivity) hpow (by norm_num) hk
    _ = 2 * ‖q‖ ^ (m + N) := by ring

private lemma two_dvd_pent_sub (m : ℕ) : 2 ∣ (m + 1) * (3 * m + 2) := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
  · exact ⟨(t + 1) * (6 * t + 5), by ring⟩

private lemma lambert_neg_term {z q : ℂ} (hz0 : z ≠ 0) (hq0 : q ≠ 0) (k : ℕ) :
    (-1 : ℂ) ^ (-(k : ℤ)) * q ^ ((-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) / 2) /
        (1 - z * q ^ (-(k : ℤ))) =
      -z⁻¹ * ((-1 : ℂ) ^ k * q ^ (k * (3 * k + 1) / 2) / (1 - z⁻¹ * q ^ k)) := by
  have hsign : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have hexp1 : (-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) / 2 = ((k * (3 * k - 1) / 2 : ℕ) : ℤ) := by
    cases k with
    | zero => simp
    | succ m =>
      obtain ⟨t, ht⟩ := two_dvd_pent_sub m
      have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have htZ : ((m + 1 : ℕ) : ℤ) * (3 * (m : ℤ) + 2) = 2 * (t : ℤ) := by exact_mod_cast ht
      have h3 : (-((m + 1 : ℕ) : ℤ)) * (3 * (-((m + 1 : ℕ) : ℤ)) + 1) = 2 * (t : ℤ) := by
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ m
        rw [hcast] at htZ ⊢
        linarith
      rw [h3, Int.mul_ediv_cancel_left _ (by norm_num), hsub, ht,
        Nat.mul_div_cancel_left _ (by norm_num)]
  have hexp2 : (k * (3 * k - 1) / 2 : ℕ) + k = k * (3 * k + 1) / 2 := by
    cases k with
    | zero => simp
    | succ m =>
      obtain ⟨t, ht⟩ := two_dvd_pent_sub m
      have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have h4 : (m + 1) * (3 * (m + 1) + 1) = 2 * (t + (m + 1)) := by linarith
      rw [hsub, ht, h4, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
  rw [hsign, hexp1, zpow_natCast, zpow_neg, zpow_natCast, ← hexp2, pow_add]
  have hden : 1 - z * (q ^ k)⁻¹ = -z * (q ^ k)⁻¹ * (1 - z⁻¹ * q ^ k) := by
    field_simp [hz0, hqk]; ring
  rw [hden]
  field_simp [hz0, hqk]

private lemma tsum_int_eq_zero_add_pairs {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' k : ℕ, (f (k + 1 : ℕ) + f (-((k + 1 : ℕ) : ℤ))) := by
  have hpos : Summable fun k : ℕ => f ((k + 1 : ℕ) : ℤ) :=
    hf.comp_injective fun a b h => by omega
  have hneg : Summable fun k : ℕ => f (-((k + 1 : ℕ) : ℤ)) :=
    hf.comp_injective fun a b h => by omega
  rw [tsum_int_eq_zero_add_tsum_pnat hf, add_assoc]
  congr 1
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (n : ℤ)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => f (-(n : ℤ))), ← hpos.tsum_add hneg]

/-! ### Main theorems -/

/-- Inversion symmetry $R(z^{-1}; q) = R(z; q)$ for the Dyson rank generating function. -/
theorem rankGen_inv (z q : ℂ) : rankGen z⁻¹ q = rankGen z q := by
  rw [rankGen_def, rankGen_def]
  refine tsum_congr fun n => ?_
  rw [inv_inv, mul_comm (TauCeti.qPochhammer (z⁻¹ * q) q n)]

/-- At $z = 1$, the Dyson rank generating function reduces to the partition generating function
$(q; q)_\infty^{-1}$ for $\|q\| < 1$. -/
theorem rankGen_one_eq_inv_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    rankGen 1 q = (TauCeti.qPochhammerInf q q)⁻¹ := by
  have haq : TauCeti.qPochhammerInf ((1 : ℂ) * q) q ≠ 0 := by
    simpa using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hα : Summable fun r : ℕ =>
      ‖QCalculus.unitBaileyAlpha (F := ℂ) r‖ * ‖(1 : ℂ)‖ ^ r * ‖q‖ ^ (r ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun r hr => by
      rw [Finset.mem_singleton] at hr
      simp [QCalculus.unitBaileyAlpha_def, hr]
  have h := QCalculus.tsum_weak_bailey_lemma (QCalculus.isBaileyPair_unit (1 : ℂ) q) hq haq hα
  have hrhs :
      (∑' n : ℕ, (1 : ℂ) ^ n * q ^ (n ^ 2) * QCalculus.unitBaileyAlpha (F := ℂ) n) = 1 := by
    rw [tsum_eq_single (0 : ℕ) fun r hr => by simp [QCalculus.unitBaileyAlpha_def, hr]]
    simp
  rw [hrhs, mul_one, one_mul] at h
  rw [rankGen_def, ← h]
  refine tsum_congr fun n => ?_
  rw [QCalculus.unitBaileyBeta_def, one_pow, one_mul, one_mul, inv_one, one_mul, div_eq_mul_inv]

/-- Summability of the bilateral Lambert series appearing in the Dyson rank identity. -/
theorem summable_rankGen_lambert {z q : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0) :
    Summable fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - z * q ^ n) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [Finset.mem_singleton] at hn
    have hpos : n * (3 * n + 1) / 2 ≠ 0 := by
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have : 2 ≤ n * (3 * n + 1) := by nlinarith
        omega
      · have : 4 ≤ n * (3 * n + 1) := by nlinarith
        omega
    rw [zero_zpow _ hpos, mul_zero, zero_div]
  · rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine (summable_lambert_pos (c := z) hq).congr fun k => ?_
      have hexp : ((k : ℤ) * (3 * (k : ℤ) + 1) / 2) = ((k * (3 * k + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast rfl
      rw [hexp, zpow_natCast, zpow_natCast, zpow_natCast]
    · refine ((summable_lambert_pos (c := z⁻¹) hq).mul_left (-z⁻¹)).congr fun k => ?_
      exact (lambert_neg_term hz0 hq0 k).symm

/-- Bilateral Lambert-series identity for the two-variable Dyson rank generating function:
$$R(z; q) = \frac{1 - z}{(q; q)_\infty}
\sum_{n=-\infty}^\infty \frac{(-1)^n q^{n(3n+1)/2}}{1 - z q^n}$$
for $\|q\| < 1$, $z \ne 0$, and $z q^n \ne 1$ for all $n \in \mathbb{Z}$. -/
theorem rankGen_eq_lambert {z q : ℂ} (hq : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ n : ℤ, z * q ^ n ≠ 1) :
    rankGen z q =
      ((1 - z) / TauCeti.qPochhammerInf q q) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - z * q ^ n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by simpa using (hz 0).symm)
    have hlhs : rankGen z 0 = 1 := by
      rw [rankGen_def, tsum_eq_single (0 : ℕ)]
      · simp
      · intro n hn
        have hsq : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
        rw [zero_pow hsq, zero_div]
    have hrhs :
        (∑' n : ℤ, (-1 : ℂ) ^ n * (0 : ℂ) ^ (n * (3 * n + 1) / 2) / (1 - z * (0 : ℂ) ^ n)) =
          (1 - z)⁻¹ := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp [one_div]
      · intro n hn
        have hpos : n * (3 * n + 1) / 2 ≠ 0 := by
          rcases lt_or_gt_of_ne hn with hlt | hgt
          · have : 2 ≤ n * (3 * n + 1) := by nlinarith
            omega
          · have : 4 ≤ n * (3 * n + 1) := by nlinarith
            omega
        rw [zero_zpow _ hpos, mul_zero, zero_div]
    rw [hlhs, hrhs, TauCeti.qPochhammerInf_zero_right, sub_zero, div_one, mul_inv_cancel₀ hz1]
  · have hqInf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hq_ne : ∀ k, TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqInf
    have hzq_ne : ∀ k, TauCeti.qPochhammer (z * q) q k ≠ 0 := fun k => by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hi : z * q * q ^ i = z * q ^ ((i + 1 : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_succ', mul_assoc]
      rw [hi]
      exact sub_ne_zero.mpr (hz ((i + 1 : ℕ) : ℤ)).symm
    have hziq_ne : ∀ k, TauCeti.qPochhammer (z⁻¹ * q) q k ≠ 0 := fun k => by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hi : z⁻¹ * q * q ^ i = z⁻¹ * q ^ ((i + 1 : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_succ', mul_assoc]
      rw [hi]
      exact sub_ne_zero.mpr (inv_mul_pow_ne_one hz0 hq0 hz ((i + 1 : ℕ) : ℤ)).symm
    have hpair := isBaileyPair_rank hz0 hq_ne hzq_ne hziq_ne
    have hα : Summable fun r : ℕ =>
        ‖rankBaileyAlpha z q r‖ * ‖(1 : ℂ)‖ ^ r * ‖q‖ ^ (r ^ 2) := by
      have hev : ∀ᶠ r : ℕ in Filter.atTop,
          1 ≤ r ∧ (1 / 2 : ℝ) ≤ ‖1 - z * q ^ r‖ ∧ (1 / 2 : ℝ) ≤ ‖1 - z⁻¹ * q ^ r‖ :=
        (Filter.eventually_ge_atTop 1).and
          ((norm_one_sub_mul_pow_eventually_ge (c := z) hq).and
            (norm_one_sub_mul_pow_eventually_ge (c := z⁻¹) hq))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      rw [← summable_nat_add_iff N]
      have hgeom : Summable fun m : ℕ => (8 * ‖1 - z‖ * ‖1 - z⁻¹‖ : ℝ) * ‖q‖ ^ (m + N) :=
        ((summable_nat_add_iff N).mpr
          (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
      obtain ⟨hr, hz1, hzi1⟩ := hN (m + N) (Nat.le_add_left N m)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr
      rw [hk, rankBaileyAlpha_succ hq_ne hzq_ne hziq_ne k, norm_one, one_pow, mul_one,
        norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_pow]
      have h1plus : ‖1 + q ^ (k + 1)‖ ≤ 2 := by
        calc ‖1 + q ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (k + 1)‖ := norm_add_le _ _
          _ = 1 + ‖q‖ ^ (k + 1) := by rw [norm_one, norm_pow]
          _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = 2 := by norm_num
      have hqle1 : ‖q‖ ^ ((k + 1) * (k + 2) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have hqsq : ‖q‖ ^ ((k + 1) ^ 2) ≤ ‖q‖ ^ (k + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      have hden : (1 / 4 : ℝ) ≤ ‖1 - z * q ^ (k + 1)‖ * ‖1 - z⁻¹ * q ^ (k + 1)‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖1 - z * q ^ (k + 1)‖ := hk ▸ hz1
        have h2 : (1 / 2 : ℝ) ≤ ‖1 - z⁻¹ * q ^ (k + 1)‖ := hk ▸ hzi1
        have := mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
        linarith
      calc ‖q‖ ^ ((k + 1) * (k + 2) / 2) * (‖1 - z‖ * ‖1 - z⁻¹‖ * ‖1 + q ^ (k + 1)‖) /
              (‖1 - z * q ^ (k + 1)‖ * ‖1 - z⁻¹ * q ^ (k + 1)‖) * ‖q‖ ^ ((k + 1) ^ 2)
          ≤ 1 * (‖1 - z‖ * ‖1 - z⁻¹‖ * 2) / (1 / 4 : ℝ) * ‖q‖ ^ (k + 1) := by
            refine mul_le_mul ?_ hqsq (by positivity) (by positivity)
            refine div_le_div₀ (by positivity) ?_ (by norm_num) hden
            gcongr
        _ = 8 * ‖1 - z‖ * ‖1 - z⁻¹‖ * ‖q‖ ^ (k + 1) := by ring
    have haq : TauCeti.qPochhammerInf ((1 : ℂ) * q) q ≠ 0 := by rw [one_mul]; exact hqInf
    have hbailey := QCalculus.tsum_weak_bailey_lemma hpair hq haq hα
    rw [one_mul] at hbailey
    have hlhs : rankGen z q = ∑' n : ℕ, (1 : ℂ) ^ n * q ^ (n ^ 2) * rankBaileyBeta z q n := by
      rw [rankGen_def]
      refine tsum_congr fun n => by rw [rankBaileyBeta, one_pow, one_mul, div_eq_mul_inv]
    have hrhs_nat :
        (∑' r : ℕ, (1 : ℂ) ^ r * q ^ (r ^ 2) * rankBaileyAlpha z q r) =
          (1 - z) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - z * q ^ n) := by
      have hsum_alpha : Summable fun r : ℕ => (1 : ℂ) ^ r * q ^ (r ^ 2) * rankBaileyAlpha z q r :=
        QCalculus.summable_weak_bailey_lemma_rhs hα
      have hsum_int := summable_rankGen_lambert hq hz0
      rw [hsum_alpha.tsum_eq_zero_add, tsum_int_eq_zero_add_pairs hsum_int, mul_add]
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by simpa using (hz 0).symm)
      congr 1
      · simp [rankBaileyAlpha_zero, mul_inv_cancel₀ hz1]
      · rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [rankBaileyAlpha_succ hq_ne hzq_ne hziq_ne k, one_pow, one_mul,
          lambert_neg_term hz0 hq0 (k + 1)]
        have hexp_int :
            (((k + 1 : ℕ) : ℤ) * (3 * ((k + 1 : ℕ) : ℤ) + 1) / 2) =
              (((k + 1) * (3 * (k + 1) + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast rfl
        have hexp_nat :
            (k + 1) ^ 2 + (k + 1) * (k + 2) / 2 = (k + 1) * (3 * (k + 1) + 1) / 2 := by
          have h2 : 2 ∣ (k + 1) * (k + 2) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
            · exact ⟨(t + 1) * (2 * t + 3), by ring⟩
          obtain ⟨t, ht⟩ := h2
          have h3 : (k + 1) * (3 * (k + 1) + 1) = 2 * ((k + 1) ^ 2 + t) := by nlinarith
          omega
        have h1z : 1 - z * q ^ (k + 1) ≠ 0 :=
          right_ne_zero_of_mul (qPochhammer_mul_succ_pow z q k ▸ hzq_ne (k + 1))
        have h1zi : 1 - z⁻¹ * q ^ (k + 1) ≠ 0 :=
          right_ne_zero_of_mul (qPochhammer_mul_succ_pow z⁻¹ q k ▸ hziq_ne (k + 1))
        rw [hexp_int, zpow_natCast, zpow_natCast, zpow_natCast, ← hexp_nat, pow_add]
        set Qk := q ^ (k + 1)
        have h1zi' : z - Qk ≠ 0 := by
          have : z - Qk = z * (1 - z⁻¹ * Qk) := by
            rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
          exact this ▸ mul_ne_zero hz0 h1zi
        field_simp [hz0, h1z, h1zi, h1zi']
        ring
    rw [hlhs, hbailey, hrhs_nat]
    ring

end

end Papers.arxiv_2012_06676
