module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irem Kucukoglu, "Implementation of
   computation formulas for certain classes of Apostol-type polynomials and some properties
   associated with these polynomials", arXiv:2012.09208 (v1), https://arxiv.org/abs/2012.09208v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09208.Preliminaries

/-!
# Identities and Series Representations for $\lambda$-Apostol--Daehee Numbers and Polynomials

This module formalizes the generating-function identities, explicit computation formulas, and
infinite series representations from Section 2 of Irem Kucukoglu, *"Implementation of computation
formulas for certain classes of Apostol-type polynomials and some properties associated with these
polynomials"*, `arXiv:2012.09208v1`.

All results are proved under standard Lean axioms, building directly on the formal generating
series and real analytic expansions established in `Papers.arxiv_2012_09208.Preliminaries`.

## Main declarations

- `Papers.arxiv_2012_09208.apostolStirlingSumA`, `Papers.arxiv_2012_09208.paperSumA`:
  repaired triple convolution sum $A(m)$ (restoring $\lambda^k$) and literal printed sum from
  Section 2.
- `Papers.arxiv_2012_09208.choose_add_eq_apostolStirlingSumA`,
  `Papers.arxiv_2012_09208.factorial_mul_choose_add_eq_apostolStirlingSumA`,
  `Papers.arxiv_2012_09208.sum_choose_descPochhammer_eq_apostolStirlingSumA`: repaired binomial
  and Chu--Vandermonde identities expressing $\binom{x + y}{m}$ and
  $\sum_{k=0}^{m} \binom{m}{k} (x)_k (y)_{m - k}$ in terms of $\mathfrak{D}_j(x; \lambda)$,
  $\mathfrak{D}_{m - k - j}(y; \lambda)$, and $S_1(k, n)$ for $m \ge 2$.
- `Papers.arxiv_2012_09208.theorem1_unadjusted_counterexample`,
  `Papers.arxiv_2012_09208.theorem1_factorial_only_counterexample`,
  `Papers.arxiv_2012_09208.corollary1_unadjusted_counterexample`,
  `Papers.arxiv_2012_09208.theorem1_missing_factorial_counterexample`: concrete counterexamples
  at $\lambda = e$ ($\lambda > 0$, $\lambda \neq 1$, $\log \lambda = 1$) witnessing the omitted
  $\lambda^k$ and $(m!)^{-1}$ factors in the printed statements.
- `Papers.arxiv_2012_09208.apostolDaeheeSeries_eq_mul_simsekSeries`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_eq_simsekPolyFun_daehee`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_eq_simsekPolyFun_sum`,
  `Papers.arxiv_2012_09208.apostolDaeheeNumber_eq_simsekNumber_sum`,
  `Papers.arxiv_2012_09208.apostolDaeheeNumber_closed_form`,
  `Papers.arxiv_2012_09208.sum_div_pow_div_sub_one_eq_apostolDaeheeNumber`: functional equation
  and finite-sum formulas connecting $\mathfrak{D}_n(x; \lambda)$ and $\mathfrak{D}_n(\lambda)$
  with Simsek polynomials $Y_n(x; \lambda)$, Simsek numbers $Y_n(\lambda)$, and Daehee numbers
  $D_n$.
- `Papers.arxiv_2012_09208.hasSum_negHigherSimsekNumber_apostolDaeheeNumber`,
  `Papers.arxiv_2012_09208.apostolDaeheeNumber_eq_tsum_negHigherSimsekNumber`,
  `Papers.arxiv_2012_09208.hasSum_negHigherSimsekPolyFun_apostolDaeheePolyFun`,
  `Papers.arxiv_2012_09208.apostolDaeheePolyFun_eq_tsum_negHigherSimsekPolyFun`: infinite series
  representation $\mathfrak{D}_m(x; \lambda) = \sum_{n=0}^{\infty} (-1)^n \frac{2^n Q_m(x;
  \lambda, n)}{n + 1}$ on $|\lambda - 1| < 1$.
- `Papers.arxiv_2012_09208.apostolIdentities_joint_witness`: concrete joint intended-domain
  benchmark at $\lambda = 3 / 2$, $x = 2$, $y = 1$, $m = 3$.

## Source correspondence

Source file: `Arxiv2020Kucukoglu.tex` (`arXiv:2012.09208v1`,
Section 2, lines 341--495):

- Theorem 1 (, lines 385--396) and Corollary 1 (, lines 399--406):
  `apostolStirlingSumA`, `paperSumA`, `choose_add_eq_apostolStirlingSumA`,
  `factorial_mul_choose_add_eq_apostolStirlingSumA`,
  `sum_choose_descPochhammer_eq_apostolStirlingSumA`, `theorem1_unadjusted_counterexample`,
  `theorem1_factorial_only_counterexample`, `corollary1_unadjusted_counterexample`,
  `theorem1_missing_factorial_counterexample`.
- Functional equation (2.3) (line 410) and Theorem 2 (, lines 422--428):
  `apostolDaeheeSeries_eq_mul_simsekSeries`, `apostolDaeheePolyFun_eq_simsekPolyFun_daehee`.
- Corollaries 2--5 (--, lines 431--469):
  `apostolDaeheePolyFun_eq_simsekPolyFun_sum`, `apostolDaeheeNumber_eq_simsekNumber_sum`,
  `apostolDaeheeNumber_closed_form`, `sum_div_pow_div_sub_one_eq_apostolDaeheeNumber`.
- Theorem 3 (, lines 487--494):
  `hasSum_negHigherSimsekNumber_apostolDaeheeNumber`,
  `apostolDaeheeNumber_eq_tsum_negHigherSimsekNumber`,
  `hasSum_negHigherSimsekPolyFun_apostolDaeheePolyFun`,
  `apostolDaeheePolyFun_eq_tsum_negHigherSimsekPolyFun`.

## Formalization Notes

- Section 2, Theorem 1 (, lines 385--396) and Corollary 1 (,
  lines 399--406) of `arXiv:2012.09208v1`:
  1. In passing from $(\log(1 + \lambda t))^n / n!$ on line 366 to the Stirling expansion on
     line 373 via Eq. , the rescaling factor $\lambda^m$ (hence $\lambda^k$ inside
     $A(m)$ on line 394) is omitted. At $\lambda = e$, $x = 0$, $y = 0$, $m = 2$, both left-hand
     sides equal $0$ whereas the printed right-hand side with `paperSumA` evaluates to
     $-8(e - 1) / e^2 \neq 0$ (`theorem1_unadjusted_counterexample`,
     `corollary1_unadjusted_counterexample`, and `theorem1_factorial_only_counterexample`).
  2. On line 378, the left-hand side expands in $t^m$ as $\sum_{m=0}^{\infty} \binom{x + y}{m}
     \lambda^m t^m$ while the right-hand side expands in $t^m / m!$; comparing coefficients of
     $t^m / m!$ introduces a factor of $m!$ on the left-hand side, so $\binom{x + y}{m}$ in
     Theorem 1 requires an outer factor of $(m!)^{-1}$ (`choose_add_eq_apostolStirlingSumA`), as
     witnessed at $\lambda = e$, $x = 1$, $y = 1$, $m = 2$ ($1 \neq 2$,
     `theorem1_missing_factorial_counterexample`). In Corollary 1, multiplying $\binom{x + y}{m}$
     by $m!$ via Eq.  cancels $(m!)^{-1}$, so Corollary 1 holds directly
     once $\lambda^k$ is restored in $A(m)$ (`sum_choose_descPochhammer_eq_apostolStirlingSumA`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2012_09208

/-! ### 1. Binomial and Chu--Vandermonde identities via Apostol--Daehee convolutions -/

/-- Repaired triple convolution sum
$A(m) = \sum_{k=0}^{m} \sum_{n=0}^{k} \sum_{j=0}^{m - k} \binom{m}{k} \binom{-2}{n}
\binom{m - k}{j} \frac{n!\, \lambda^k\, S_1(k, n)\, \mathfrak{D}_j(x; \lambda)\,
\mathfrak{D}_{m - k - j}(y; \lambda)}{(\log \lambda)^n}$ including the rescaling factor
$\lambda^k$ from $(\log(1 + \lambda t))^n / n! = \sum_{k=n}^{\infty} \lambda^k S_1(k, n)
t^k / k!$. -/
noncomputable def apostolStirlingSumA (m : ℕ) (x y lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    ∑ n ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (m - k + 1),
        (m.choose k : ℝ) * Ring.choose (-2 : ℝ) n * ((m - k).choose j : ℝ) *
          ((n.factorial : ℝ) * lam ^ k * (Nat.signedStirlingFirst k n : ℝ) *
            apostolDaeheePolyFun j x lam * apostolDaeheePolyFun (m - k - j) y lam /
            Real.log lam ^ n)

/-- Definitional unfolding of `apostolStirlingSumA`. -/
theorem apostolStirlingSumA_def (m : ℕ) (x y lam : ℝ) :
    apostolStirlingSumA m x y lam =
      ∑ k ∈ Finset.range (m + 1),
        ∑ n ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (m - k + 1),
            (m.choose k : ℝ) * Ring.choose (-2 : ℝ) n * ((m - k).choose j : ℝ) *
              ((n.factorial : ℝ) * lam ^ k * (Nat.signedStirlingFirst k n : ℝ) *
                apostolDaeheePolyFun j x lam * apostolDaeheePolyFun (m - k - j) y lam /
                Real.log lam ^ n) :=
  rfl

/-- Literal triple sum printed for $A(m)$ without the $\lambda^k$ rescaling factor. -/
noncomputable def paperSumA (m : ℕ) (x y lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    ∑ n ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (m - k + 1),
        (m.choose k : ℝ) * Ring.choose (-2 : ℝ) n * ((m - k).choose j : ℝ) *
          ((n.factorial : ℝ) * (Nat.signedStirlingFirst k n : ℝ) *
            apostolDaeheePolyFun j x lam * apostolDaeheePolyFun (m - k - j) y lam /
            Real.log lam ^ n)

/-- Definitional unfolding of `paperSumA`. -/
theorem paperSumA_def (m : ℕ) (x y lam : ℝ) :
    paperSumA m x y lam =
      ∑ k ∈ Finset.range (m + 1),
        ∑ n ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (m - k + 1),
            (m.choose k : ℝ) * Ring.choose (-2 : ℝ) n * ((m - k).choose j : ℝ) *
              ((n.factorial : ℝ) * (Nat.signedStirlingFirst k n : ℝ) *
                apostolDaeheePolyFun j x lam * apostolDaeheePolyFun (m - k - j) y lam /
                Real.log lam ^ n) :=
  rfl

private lemma eval_descPochhammer_eq_factorial_mul_ring_choose (a : ℝ) (r : ℕ) :
    (descPochhammer ℝ r).eval a = (r.factorial : ℝ) * Ring.choose a r := by
  have h := PowerSeries.factorial_mul_coeff_binomialSeries a r
  rwa [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, eq_comm] at h

private lemma ring_choose_neg_succ (j r : ℕ) :
    Ring.choose (-((j : ℝ) + 1)) r = (-1 : ℝ) ^ r * ((r + j).choose j : ℝ) := by
  have hpoch :
      (descPochhammer ℝ r).eval (-((j : ℝ) + 1)) =
        (r.factorial : ℝ) * ((-1 : ℝ) ^ r * ((r + j).choose j : ℝ)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j (r + 1))
      rw [Nat.add_sub_cancel] at h1
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j r)
      rw [Nat.add_sub_cancel] at h2
      have hidx : r + 1 + j = (r + j) + 1 := by omega
      have hfac : (r + 1 + j).factorial = (r + j + 1) * (r + j).factorial := by
        rw [hidx, Nat.factorial_succ]
      have hnat : (r + 1 + j).choose j * (r + 1).factorial =
          (r + j + 1) * ((r + j).choose j * r.factorial) := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j)
        calc
          (r + 1 + j).choose j * (r + 1).factorial * j.factorial
              = (r + 1 + j).choose j * j.factorial * (r + 1).factorial := by ring
          _ = (r + j + 1) * ((r + j).choose j * j.factorial * r.factorial) := by
                rw [h1, hfac, h2]
          _ = (r + j + 1) * ((r + j).choose j * r.factorial) * j.factorial := by ring
      have hcast : ((r + 1 + j).choose j : ℝ) * ((r + 1).factorial : ℝ) =
          ((r : ℝ) + (j : ℝ) + 1) * (((r + j).choose j : ℝ) * (r.factorial : ℝ)) := by
        exact_mod_cast hnat
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, pow_succ]
      linear_combination (-1 : ℝ) ^ r * hcast
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  apply mul_left_cancel₀ hrf
  rw [← eval_descPochhammer_eq_factorial_mul_ring_choose, hpoch]

private lemma ring_choose_neg_two (n : ℕ) :
    Ring.choose (-2 : ℝ) n = (-1 : ℝ) ^ n * (n + 1 : ℝ) := by
  have h := ring_choose_neg_succ 1 n
  norm_num [Nat.choose_one_right] at h
  exact h

private lemma one_add_sq_mul_partial_inv {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (1 + u) ^ 2 * ∑ n ∈ Finset.range (m + 1), (-1 : R) ^ n * ((n : R) + 1) * u ^ n =
      1 + (-1 : R) ^ m * ((m : R) + 2) * u ^ (m + 1) +
        (-1 : R) ^ m * ((m : R) + 1) * u ^ (m + 2) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_add, mul_one, pow_one]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-1 : R) m]
    push_cast
    ring

private def logRatioSeries (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.C (Real.log lam)⁻¹ * PowerSeries.rescale lam (PowerSeries.log ℝ)

private lemma coeff_logRatioSeries_pow (lam : ℝ) (n k : ℕ) :
    PowerSeries.coeff k (logRatioSeries lam ^ n) =
      (n.factorial : ℝ) * lam ^ k * (Nat.signedStirlingFirst k n : ℝ) /
        ((k.factorial : ℝ) * Real.log lam ^ n) := by
  dsimp [logRatioSeries]
  rw [mul_pow, ← map_pow, ← map_pow, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
    PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_stirlingFirstPow, eq_ratCast, inv_pow]
  push_cast
  ring

private lemma coeff_logRatioSeries_pow_eq_zero_of_lt (lam : ℝ) {n k : ℕ} (hkn : k < n) :
    PowerSeries.coeff k (logRatioSeries lam ^ n) = 0 := by
  rw [coeff_logRatioSeries_pow, Nat.signedStirlingFirst_eq_zero_of_lt hkn]
  simp

private def invOneAddLogRatioSq (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦
    ∑ n ∈ Finset.range (k + 1),
      Ring.choose (-2 : ℝ) n * PowerSeries.coeff k (logRatioSeries lam ^ n)

private lemma mul_invOneAddLogRatioSq (lam : ℝ) :
    (1 + logRatioSeries lam) ^ 2 * invOneAddLogRatioSq lam = 1 := by
  ext m
  let S : PowerSeries ℝ :=
    ∑ n ∈ Finset.range (m + 1),
      PowerSeries.C (Ring.choose (-2 : ℝ) n) * logRatioSeries lam ^ n
  have hcoeff_eq : ∀ k ≤ m,
      PowerSeries.coeff k (invOneAddLogRatioSq lam) = PowerSeries.coeff k S := fun k hkm ↦ by
    dsimp [invOneAddLogRatioSq, S]
    rw [PowerSeries.coeff_mk, map_sum]
    simp_rw [PowerSeries.coeff_C_mul]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkm)) fun n _ hnk ↦ ?_
    rw [Finset.mem_range, not_lt] at hnk
    rw [coeff_logRatioSeries_pow_eq_zero_of_lt lam hnk, mul_zero]
  have hmul_coeff :
      PowerSeries.coeff m ((1 + logRatioSeries lam) ^ 2 * invOneAddLogRatioSq lam) =
        PowerSeries.coeff m ((1 + logRatioSeries lam) ^ 2 * S) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoeff_eq (m - j) (Nat.sub_le m j)]
  rw [hmul_coeff]
  have hS_alg : S = ∑ n ∈ Finset.range (m + 1),
      (-1 : PowerSeries ℝ) ^ n * ((n : PowerSeries ℝ) + 1) * logRatioSeries lam ^ n := by
    dsimp [S]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ring_choose_neg_two]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast]
  rw [hS_alg, one_add_sq_mul_partial_inv (logRatioSeries lam) m, map_add, map_add]
  have hv1 : PowerSeries.coeff m
      ((-1 : PowerSeries ℝ) ^ m * ((m : PowerSeries ℝ) + 2) *
        logRatioSeries lam ^ (m + 1)) = 0 := by
    have hC : (-1 : PowerSeries ℝ) ^ m * ((m : PowerSeries ℝ) + 2) =
        PowerSeries.C ((-1 : ℝ) ^ m * ((m : ℝ) + 2)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_ofNat]
    rw [hC, PowerSeries.coeff_C_mul,
      coeff_logRatioSeries_pow_eq_zero_of_lt lam (Nat.lt_succ_self m), mul_zero]
  have hv2 : PowerSeries.coeff m
      ((-1 : PowerSeries ℝ) ^ m * ((m : PowerSeries ℝ) + 1) *
        logRatioSeries lam ^ (m + 2)) = 0 := by
    have hC : (-1 : PowerSeries ℝ) ^ m * ((m : PowerSeries ℝ) + 1) =
        PowerSeries.C ((-1 : ℝ) ^ m * ((m : ℝ) + 1)) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast]
    rw [hC, PowerSeries.coeff_C_mul, coeff_logRatioSeries_pow_eq_zero_of_lt lam (by omega),
      mul_zero]
  rw [hv1, hv2, add_zero, add_zero]

private lemma factorial_mul_coeff_apostolConvolution (r : ℕ) (x y lam : ℝ) :
    (r.factorial : ℝ) *
        PowerSeries.coeff r
          (invOneAddLogRatioSq lam *
            (apostolDaeheeSeries lam x * apostolDaeheeSeries lam y)) =
      apostolStirlingSumA r x y lam := by
  have hprod : ∀ s : ℕ,
      (s.factorial : ℝ) *
          PowerSeries.coeff s (apostolDaeheeSeries lam x * apostolDaeheeSeries lam y) =
        ∑ j ∈ Finset.range (s + 1),
          (s.choose j : ℝ) * apostolDaeheePolyFun j x lam *
            apostolDaeheePolyFun (s - j) y lam := fun s ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (s.factorial : ℝ) =
        (s.choose j : ℝ) * (j.factorial : ℝ) * ((s - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjs).symm
    rw [apostolDaeheePolyFun_def, apostolDaeheePolyFun_def, hch]
    ring
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    apostolStirlingSumA_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (r.factorial : ℝ) =
      (r.choose k : ℝ) * (k.factorial : ℝ) * ((r - k).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkr).symm
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinv_k : (k.factorial : ℝ) * PowerSeries.coeff k (invOneAddLogRatioSq lam) =
      ∑ n ∈ Finset.range (k + 1),
        Ring.choose (-2 : ℝ) n *
          ((n.factorial : ℝ) * lam ^ k * (Nat.signedStirlingFirst k n : ℝ) /
            Real.log lam ^ n) := by
    dsimp [invOneAddLogRatioSq]
    rw [PowerSeries.coeff_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_logRatioSeries_pow]
    field_simp [hkf]
  calc
    (r.factorial : ℝ) *
        (PowerSeries.coeff k (invOneAddLogRatioSq lam) *
          PowerSeries.coeff (r - k) (apostolDaeheeSeries lam x * apostolDaeheeSeries lam y))
        = (r.choose k : ℝ) *
            (((k.factorial : ℝ) * PowerSeries.coeff k (invOneAddLogRatioSq lam)) *
              (((r - k).factorial : ℝ) *
                PowerSeries.coeff (r - k)
                  (apostolDaeheeSeries lam x * apostolDaeheeSeries lam y))) := by
          rw [hch]; ring
    _ = ∑ n ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (r - k + 1),
            (r.choose k : ℝ) * Ring.choose (-2 : ℝ) n * ((r - k).choose j : ℝ) *
              ((n.factorial : ℝ) * lam ^ k * (Nat.signedStirlingFirst k n : ℝ) *
                apostolDaeheePolyFun j x lam * apostolDaeheePolyFun (r - k - j) y lam /
                Real.log lam ^ n) := by
          rw [hinv_k, hprod (r - k), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- Factorial-scaled binomial identity expressing $m!\, \binom{x + y}{m}$ for $m \ge 2$,
$\lambda > 0$, $\lambda \neq 1$ as a linear combination of `apostolStirlingSumA` at indices
$m - 2$, $m - 1$, and $m$. -/
theorem factorial_mul_choose_add_eq_apostolStirlingSumA {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) {m : ℕ} (hm : 2 ≤ m) (x y : ℝ) :
    (m.factorial : ℝ) * Ring.choose (x + y) m =
      lam ^ (4 - (m : ℤ)) / Real.log lam ^ 2 * (m : ℝ) * ((m : ℝ) - 1) *
          apostolStirlingSumA (m - 2) x y lam +
        2 * lam ^ (2 - (m : ℤ)) * (lam - 1) / Real.log lam ^ 2 * (m : ℝ) *
          apostolStirlingSumA (m - 1) x y lam +
        lam ^ (-(m : ℤ)) * (lam - 1) ^ 2 / Real.log lam ^ 2 *
          apostolStirlingSumA m x y lam := by
  have hL : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam hlam1
  have hlam0 : lam ≠ 0 := hlam.ne'
  let P : PowerSeries ℝ := PowerSeries.C (lam - 1) + PowerSeries.C (lam ^ 2) * PowerSeries.X
  let K : PowerSeries ℝ :=
    invOneAddLogRatioSq lam * (apostolDaeheeSeries lam x * apostolDaeheeSeries lam y)
  have hW : PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ) =
      PowerSeries.C (Real.log lam) * (1 + logRatioSeries lam) := by
    dsimp [logRatioSeries]
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hL, map_one, one_mul]
  have hDx := mul_apostolDaeheeSeries hlam x
  have hDy := mul_apostolDaeheeSeries hlam y
  have hseries :
      PowerSeries.C (Real.log lam ^ 2)⁻¹ * (P ^ 2 * K) =
        PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ (x + y)) := by
    have hmul :
        (P * apostolDaeheeSeries lam x) * (P * apostolDaeheeSeries lam y) =
          PowerSeries.C (Real.log lam ^ 2) * (1 + logRatioSeries lam) ^ 2 *
            PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ (x + y)) := by
      dsimp [P]
      rw [hDx, hDy, hW]
      calc
        PowerSeries.C (Real.log lam) * (1 + logRatioSeries lam) *
            PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) *
            (PowerSeries.C (Real.log lam) * (1 + logRatioSeries lam) *
              PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ y))
            = (PowerSeries.C (Real.log lam) * PowerSeries.C (Real.log lam)) *
                (1 + logRatioSeries lam) ^ 2 *
                (PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ x) *
                  PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ y)) := by ring
        _ = PowerSeries.C (Real.log lam ^ 2) * (1 + logRatioSeries lam) ^ 2 *
              PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ (x + y)) := by
              rw [← map_mul, ← sq, ← map_mul, PowerSeries.binomialSeries_add]
    calc
      PowerSeries.C (Real.log lam ^ 2)⁻¹ * (P ^ 2 * K)
          = PowerSeries.C (Real.log lam ^ 2)⁻¹ * invOneAddLogRatioSq lam *
              ((P * apostolDaeheeSeries lam x) * (P * apostolDaeheeSeries lam y)) := by
            dsimp [K]; ring
      _ = (PowerSeries.C (Real.log lam ^ 2)⁻¹ * PowerSeries.C (Real.log lam ^ 2)) *
            ((1 + logRatioSeries lam) ^ 2 * invOneAddLogRatioSq lam) *
            PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ (x + y)) := by
            rw [hmul]; ring
      _ = PowerSeries.rescale lam (PowerSeries.binomialSeries ℝ (x + y)) := by
            rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hL), map_one,
              mul_invOneAddLogRatioSq lam, one_mul, one_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hP2 : P ^ 2 * K =
      PowerSeries.C ((lam - 1) ^ 2) * K +
        PowerSeries.C (2 * lam ^ 2 * (lam - 1)) * (PowerSeries.X * K) +
        PowerSeries.C (lam ^ 4) * (PowerSeries.X ^ 2 * K) := by
    dsimp [P]; simp only [map_mul, map_pow, map_ofNat]; ring
  have hc := congrArg (fun f ↦ ((r + 2).factorial : ℝ) * PowerSeries.coeff (r + 2) f) hseries
  have hr2_step : r + 2 = (r + 1) + 1 := rfl
  rw [PowerSeries.coeff_C_mul, hP2, map_add, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
  rw [hr2_step, PowerSeries.coeff_succ_X_mul, ← hr2_step, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hc
  have hfac1 : ((r + 2).factorial : ℝ) = ((r + 2 : ℕ) : ℝ) * ((r + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (r + 1), Nat.cast_mul]
  have hfac2 : ((r + 2).factorial : ℝ) =
      ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * (r.factorial : ℝ) := by
    rw [hfac1, Nat.factorial_succ r]
    push_cast
    ring
  have hK2 : ((r + 2).factorial : ℝ) * PowerSeries.coeff (r + 2) K =
      apostolStirlingSumA (r + 2) x y lam :=
    factorial_mul_coeff_apostolConvolution (r + 2) x y lam
  have hK1 : ((r + 1).factorial : ℝ) * PowerSeries.coeff (r + 1) K =
      apostolStirlingSumA (r + 1) x y lam :=
    factorial_mul_coeff_apostolConvolution (r + 1) x y lam
  have hK0 : (r.factorial : ℝ) * PowerSeries.coeff r K = apostolStirlingSumA r x y lam :=
    factorial_mul_coeff_apostolConvolution r x y lam
  have hlhs :
      ((r + 2).factorial : ℝ) *
          ((Real.log lam ^ 2)⁻¹ *
            ((lam - 1) ^ 2 * PowerSeries.coeff (r + 2) K +
              2 * lam ^ 2 * (lam - 1) * PowerSeries.coeff (r + 1) K +
              lam ^ 4 * PowerSeries.coeff r K)) =
        (Real.log lam ^ 2)⁻¹ *
          ((lam - 1) ^ 2 * apostolStirlingSumA (r + 2) x y lam +
            2 * lam ^ 2 * (lam - 1) * ((r + 2 : ℕ) : ℝ) *
              apostolStirlingSumA (r + 1) x y lam +
            lam ^ 4 * ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) *
              apostolStirlingSumA r x y lam) := by
    have hterm1 : ((r + 2).factorial : ℝ) * PowerSeries.coeff (r + 1) K =
        ((r + 2 : ℕ) : ℝ) * apostolStirlingSumA (r + 1) x y lam := by
      rw [hfac1, mul_assoc, hK1]
    have hterm0 : ((r + 2).factorial : ℝ) * PowerSeries.coeff r K =
        ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * apostolStirlingSumA r x y lam := by
      rw [hfac2, mul_assoc, hK0]
    calc
      ((r + 2).factorial : ℝ) *
          ((Real.log lam ^ 2)⁻¹ *
            ((lam - 1) ^ 2 * PowerSeries.coeff (r + 2) K +
              2 * lam ^ 2 * (lam - 1) * PowerSeries.coeff (r + 1) K +
              lam ^ 4 * PowerSeries.coeff r K))
          = (Real.log lam ^ 2)⁻¹ *
              ((lam - 1) ^ 2 * (((r + 2).factorial : ℝ) * PowerSeries.coeff (r + 2) K) +
                2 * lam ^ 2 * (lam - 1) *
                  (((r + 2).factorial : ℝ) * PowerSeries.coeff (r + 1) K) +
                lam ^ 4 * (((r + 2).factorial : ℝ) * PowerSeries.coeff r K)) := by ring
      _ = (Real.log lam ^ 2)⁻¹ *
            ((lam - 1) ^ 2 * apostolStirlingSumA (r + 2) x y lam +
              2 * lam ^ 2 * (lam - 1) * ((r + 2 : ℕ) : ℝ) *
                apostolStirlingSumA (r + 1) x y lam +
              lam ^ 4 * ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) *
                apostolStirlingSumA r x y lam) := by
            rw [hK2, hterm1, hterm0]; ring
  rw [hlhs] at hc
  have hz_cancel : lam ^ (r + 2) * lam ^ (-((r + 2 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hlam0, add_neg_cancel, zpow_zero]
  have hz4 : lam ^ 4 * lam ^ (-((r + 2 : ℕ) : ℤ)) = lam ^ (4 - ((r + 2 : ℕ) : ℤ)) := by
    have hexp : (4 : ℤ) - ((r + 2 : ℕ) : ℤ) = (4 : ℕ) + -((r + 2 : ℕ) : ℤ) := by ring
    rw [hexp, zpow_add₀ hlam0, zpow_natCast]
  have hz2 : lam ^ 2 * lam ^ (-((r + 2 : ℕ) : ℤ)) = lam ^ (2 - ((r + 2 : ℕ) : ℤ)) := by
    have hexp : (2 : ℤ) - ((r + 2 : ℕ) : ℤ) = (2 : ℕ) + -((r + 2 : ℕ) : ℤ) := by ring
    rw [hexp, zpow_add₀ hlam0, zpow_natCast]
  have hscaled := congrArg (fun v ↦ v * lam ^ (-((r + 2 : ℕ) : ℤ))) hc.symm
  have hsub2 : r + 2 - 2 = r := Nat.add_sub_cancel r 2
  have hsub1 : r + 2 - 1 = r + 1 := by omega
  rw [hsub2, hsub1]
  calc
    ((r + 2).factorial : ℝ) * Ring.choose (x + y) (r + 2)
        = ((r + 2).factorial : ℝ) * (lam ^ (r + 2) * Ring.choose (x + y) (r + 2)) *
            lam ^ (-((r + 2 : ℕ) : ℤ)) := by
          linear_combination ((r + 2).factorial : ℝ) * Ring.choose (x + y) (r + 2) *
            hz_cancel.symm
    _ = (Real.log lam ^ 2)⁻¹ *
          ((lam ^ 4 * lam ^ (-((r + 2 : ℕ) : ℤ))) * ((r + 2 : ℕ) : ℝ) *
              (((r + 2 : ℕ) : ℝ) - 1) * apostolStirlingSumA r x y lam +
            2 * (lam ^ 2 * lam ^ (-((r + 2 : ℕ) : ℤ))) * (lam - 1) * ((r + 2 : ℕ) : ℝ) *
              apostolStirlingSumA (r + 1) x y lam +
            lam ^ (-((r + 2 : ℕ) : ℤ)) * (lam - 1) ^ 2 *
              apostolStirlingSumA (r + 2) x y lam) := by
          rw [hscaled]; ring
    _ = lam ^ (4 - ((r + 2 : ℕ) : ℤ)) / Real.log lam ^ 2 * ((r + 2 : ℕ) : ℝ) *
            (((r + 2 : ℕ) : ℝ) - 1) * apostolStirlingSumA r x y lam +
          2 * lam ^ (2 - ((r + 2 : ℕ) : ℤ)) * (lam - 1) / Real.log lam ^ 2 * ((r + 2 : ℕ) : ℝ) *
            apostolStirlingSumA (r + 1) x y lam +
          lam ^ (-((r + 2 : ℕ) : ℤ)) * (lam - 1) ^ 2 / Real.log lam ^ 2 *
            apostolStirlingSumA (r + 2) x y lam := by
          rw [hz4, hz2]; ring

/-- Repaired binomial identity expressing $\binom{x + y}{m}$ for $m \ge 2$, $\lambda > 0$,
$\lambda \neq 1$ in terms of `apostolStirlingSumA` at $m - 2$, $m - 1$, and $m$, including the
outer $(m!)^{-1}$ factor and the inner $\lambda^k$ rescaling factor. -/
theorem choose_add_eq_apostolStirlingSumA {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    {m : ℕ} (hm : 2 ≤ m) (x y : ℝ) :
    Ring.choose (x + y) m =
      (m.factorial : ℝ)⁻¹ *
        (lam ^ (4 - (m : ℤ)) / Real.log lam ^ 2 * (m : ℝ) * ((m : ℝ) - 1) *
            apostolStirlingSumA (m - 2) x y lam +
          2 * lam ^ (2 - (m : ℤ)) * (lam - 1) / Real.log lam ^ 2 * (m : ℝ) *
            apostolStirlingSumA (m - 1) x y lam +
          lam ^ (-(m : ℤ)) * (lam - 1) ^ 2 / Real.log lam ^ 2 *
            apostolStirlingSumA m x y lam) := by
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← factorial_mul_choose_add_eq_apostolStirlingSumA hlam hlam1 hm x y,
    inv_mul_cancel_left₀ hmf]

/-- Repaired Chu--Vandermonde convolution identity expressing
$\sum_{k=0}^{m} \binom{m}{k} (x)_k (y)_{m - k}$ for $m \ge 2$, $\lambda > 0$, $\lambda \neq 1$ in
terms of `apostolStirlingSumA` at $m - 2$, $m - 1$, and $m$. -/
theorem sum_choose_descPochhammer_eq_apostolStirlingSumA {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) {m : ℕ} (hm : 2 ≤ m) (x y : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (descPochhammer ℝ k).eval x * (descPochhammer ℝ (m - k)).eval y =
      lam ^ (4 - (m : ℤ)) / Real.log lam ^ 2 * (m : ℝ) * ((m : ℝ) - 1) *
          apostolStirlingSumA (m - 2) x y lam +
        2 * lam ^ (2 - (m : ℤ)) * (lam - 1) / Real.log lam ^ 2 * (m : ℝ) *
          apostolStirlingSumA (m - 1) x y lam +
        lam ^ (-(m : ℤ)) * (lam - 1) ^ 2 / Real.log lam ^ 2 *
          apostolStirlingSumA m x y lam := by
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcv := congrArg (fun v ↦ (m.factorial : ℝ) * v) (chu_vandermonde x y m)
  rw [mul_inv_cancel_left₀ hmf] at hcv
  rw [← hcv, factorial_mul_choose_add_eq_apostolStirlingSumA hlam hlam1 hm x y]

private lemma paperSumA_rhs_exp_one_eq :
    let e := Real.exp 1
    e ^ (4 - (2 : ℤ)) / Real.log e ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) * paperSumA (2 - 2) 0 0 e +
      2 * e ^ (2 - (2 : ℤ)) * (e - 1) / Real.log e ^ 2 * (2 : ℝ) * paperSumA (2 - 1) 0 0 e +
      e ^ (-(2 : ℤ)) * (e - 1) ^ 2 / Real.log e ^ 2 * paperSumA 2 0 0 e =
      -8 * (e - 1) / e ^ 2 := by
  intro e
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := lt_trans zero_lt_one he_gt
  have he1 : e ≠ 1 := he_gt.ne'
  have hsub : e - 1 ≠ 0 := sub_ne_zero.mpr he1
  have he0 : e ≠ 0 := he_pos.ne'
  have hlog : Real.log e = 1 := Real.log_exp 1
  have hs21 : Nat.signedStirlingFirst 2 1 = -1 := by
    rw [Nat.signedStirlingFirst_one_right]; norm_num
  simp only [show 2 - 2 = 0 from rfl, show 2 - 1 = 1 from rfl, paperSumA_def,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.sub_zero, apostolDaeheePolyFun_zero_left, ring_choose_neg_two, hlog]
  rw [apostolDaeheeNumber_zero he_pos he1, apostolDaeheeNumber_one he_pos he1,
    apostolDaeheeNumber_two he_pos he1, hlog, hs21]
  simp only [Nat.signedStirlingFirst_self, Nat.signedStirlingFirst_succ_zero,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two]
  have hz42 : e ^ (4 - (2 : ℤ)) = e ^ 2 := by norm_num
  have hz22 : e ^ (2 - (2 : ℤ)) = 1 := by norm_num
  have hzm2 : e ^ (-(2 : ℤ)) = (e ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz42, hz22, hzm2]
  push_cast
  field_simp [hsub, he0]
  ring

/-- Counterexample at $\lambda = e > 0$ ($\lambda \neq 1$, $\log \lambda = 1$), $x = 0$, $y = 0$,
$m = 2$ showing that $\binom{x + y}{m}$ ($= 0$) differs from the literal printed right-hand side
evaluated with `paperSumA` ($= -8(e - 1) / e^2 < 0$). -/
theorem theorem1_unadjusted_counterexample :
    let e := Real.exp 1
    Ring.choose ((0 : ℝ) + 0) 2 ≠
      e ^ (4 - (2 : ℤ)) / Real.log e ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) * paperSumA (2 - 2) 0 0 e +
        2 * e ^ (2 - (2 : ℤ)) * (e - 1) / Real.log e ^ 2 * (2 : ℝ) * paperSumA (2 - 1) 0 0 e +
        e ^ (-(2 : ℤ)) * (e - 1) ^ 2 / Real.log e ^ 2 * paperSumA 2 0 0 e := by
  intro e
  have hch : Ring.choose ((0 : ℝ) + 0) 2 = 0 := by norm_num
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := lt_trans zero_lt_one he_gt
  have hrhs_neg : -8 * (e - 1) / e ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (pow_pos he_pos 2)
  rw [hch, paperSumA_rhs_exp_one_eq]
  exact hrhs_neg.ne'

/-- Counterexample at $\lambda = e$, $x = 0$, $y = 0$, $m = 2$ showing that even after including
the outer $(m!)^{-1}$ factor, replacing `apostolStirlingSumA` by `paperSumA` still fails
($0 \neq -4(e - 1) / e^2$). -/
theorem theorem1_factorial_only_counterexample :
    let e := Real.exp 1
    Ring.choose ((0 : ℝ) + 0) 2 ≠
      ((2 : ℕ).factorial : ℝ)⁻¹ *
        (e ^ (4 - (2 : ℤ)) / Real.log e ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) *
            paperSumA (2 - 2) 0 0 e +
          2 * e ^ (2 - (2 : ℤ)) * (e - 1) / Real.log e ^ 2 * (2 : ℝ) *
            paperSumA (2 - 1) 0 0 e +
          e ^ (-(2 : ℤ)) * (e - 1) ^ 2 / Real.log e ^ 2 * paperSumA 2 0 0 e) := by
  intro e
  have hch : Ring.choose ((0 : ℝ) + 0) 2 = 0 := by norm_num
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := lt_trans zero_lt_one he_gt
  rw [hch, paperSumA_rhs_exp_one_eq]
  have hneg : ((2 : ℕ).factorial : ℝ)⁻¹ * (-8 * (e - 1) / e ^ 2) < 0 := by
    refine mul_neg_of_pos_of_neg (by norm_num [Nat.factorial]) ?_
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos he_pos 2)
  exact hneg.ne'

/-- Counterexample at $\lambda = e > 0$ ($\lambda \neq 1$, $\log \lambda = 1$), $x = 0$, $y = 0$,
$m = 2$ showing that $\sum_{k=0}^{2} \binom{2}{k} (0)_k (0)_{2 - k}$ ($= 0$) differs from the
literal printed right-hand side evaluated with `paperSumA` ($= -8(e - 1) / e^2 < 0$). -/
theorem corollary1_unadjusted_counterexample :
    let e := Real.exp 1
    ∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℝ) * (descPochhammer ℝ k).eval 0 * (descPochhammer ℝ (2 - k)).eval 0 ≠
      e ^ (4 - (2 : ℤ)) / Real.log e ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) * paperSumA (2 - 2) 0 0 e +
        2 * e ^ (2 - (2 : ℤ)) * (e - 1) / Real.log e ^ 2 * (2 : ℝ) * paperSumA (2 - 1) 0 0 e +
        e ^ (-(2 : ℤ)) * (e - 1) ^ 2 / Real.log e ^ 2 * paperSumA 2 0 0 e := by
  intro e
  have hlhs :
      ∑ k ∈ Finset.range 3,
        (Nat.choose 2 k : ℝ) * (descPochhammer ℝ k).eval 0 *
          (descPochhammer ℝ (2 - k)).eval 0 = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right]
    simp
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := lt_trans zero_lt_one he_gt
  rw [hlhs, paperSumA_rhs_exp_one_eq]
  exact (div_neg_of_neg_of_pos (by linarith) (pow_pos he_pos 2)).ne'

/-- Counterexample at $\lambda = e > 0$ ($\lambda \neq 1$, $\log \lambda = 1$), $x = 1$, $y = 1$,
$m = 2$ showing that $\binom{1 + 1}{2} = 1$ differs from the expression with `apostolStirlingSumA`
when the outer $(m!)^{-1}$ factor is omitted ($1 \neq 2$). -/
theorem theorem1_missing_factorial_counterexample :
    let e := Real.exp 1
    Ring.choose ((1 : ℝ) + 1) 2 ≠
      e ^ (4 - (2 : ℤ)) / Real.log e ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) *
          apostolStirlingSumA (2 - 2) 1 1 e +
        2 * e ^ (2 - (2 : ℤ)) * (e - 1) / Real.log e ^ 2 * (2 : ℝ) *
          apostolStirlingSumA (2 - 1) 1 1 e +
        e ^ (-(2 : ℤ)) * (e - 1) ^ 2 / Real.log e ^ 2 *
          apostolStirlingSumA 2 1 1 e := by
  intro e
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := lt_trans zero_lt_one he_gt
  have h := factorial_mul_choose_add_eq_apostolStirlingSumA he_pos he_gt.ne' (le_refl 2) 1 1
  norm_num [Nat.factorial] at h
  have h2ch : ((2 : ℕ).factorial : ℝ) * Ring.choose ((1 : ℝ) + 1) 2 = 2 := by
    rw [← eval_descPochhammer_eq_factorial_mul_ring_choose, show (2 : ℕ) = 1 + 1 from rfl,
      descPochhammer_succ_right]
    norm_num [descPochhammer_one]
  norm_num [Nat.factorial] at h2ch
  intro heq
  norm_num at heq
  linarith

/-! ### 2. Functional equation and explicit computation formulas via Simsek and Daehee sequences -/

/-- Formal power-series factorization
$G_{\mathfrak{D}}(X, x; \lambda) = \left(\frac{\log \lambda}{2} + \frac{\lambda}{2} X
F_D(\lambda X)\right) F(X, x, \lambda)$ in $\mathbb{R}\llbracket X \rrbracket$ for $\lambda > 0$,
$\lambda \neq 1$. -/
theorem apostolDaeheeSeries_eq_mul_simsekSeries {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (x : ℝ) :
    apostolDaeheeSeries lam x =
      (PowerSeries.C (Real.log lam / 2) +
          PowerSeries.C (lam / 2) * PowerSeries.X *
            PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
        simsekSeries lam x := by
  have hdeglog : PowerSeries.C lam *
      (PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee ℝ)) =
      PowerSeries.rescale lam (PowerSeries.log ℝ) := by
    rw [← PowerSeries.degLog_def, PowerSeries.C_mul_degLog]
  have hscale :
      (PowerSeries.C (Real.log lam / 2) +
          PowerSeries.C (lam / 2) * PowerSeries.X *
            PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
        PowerSeries.C 2 =
      PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ) := by
    calc
      (PowerSeries.C (Real.log lam / 2) +
          PowerSeries.C (lam / 2) * PowerSeries.X *
            PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
          PowerSeries.C 2
          = (PowerSeries.C (Real.log lam / 2) * PowerSeries.C 2) +
              (PowerSeries.C (lam / 2) * PowerSeries.C 2) *
                (PowerSeries.X * PowerSeries.rescale lam (PowerSeries.daehee ℝ)) := by ring
      _ = PowerSeries.C (Real.log lam) + PowerSeries.rescale lam (PowerSeries.log ℝ) := by
            rw [← map_mul, ← map_mul, div_mul_cancel₀ _ two_ne_zero,
              div_mul_cancel₀ _ two_ne_zero, hdeglog]
  rw [apostolDaeheeSeries_def, apostolDaeheeNumSeries_of_pos_of_ne_one hlam hlam1,
    simsekSeries_def, simsekNumSeries_def, ← hscale]
  ring

/-- Convolution formula expressing $\mathfrak{D}_n(x; \lambda)$ in terms of Simsek polynomials
$Y_j(x; \lambda)$ and Daehee numbers $D_{n - j - 1}$ for $\lambda > 0$, $\lambda \neq 1$:
$\mathfrak{D}_n(x; \lambda) = \frac{\log \lambda}{2} Y_n(x; \lambda) + \frac{1}{2} \sum_{j=0}^{n-1}
n \binom{n - 1}{j} \lambda^{n - j} D_{n - j - 1} Y_j(x; \lambda)$. -/
theorem apostolDaeheePolyFun_eq_simsekPolyFun_daehee {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (n : ℕ) (x : ℝ) :
    apostolDaeheePolyFun n x lam =
      Real.log lam / 2 * simsekPolyFun n x lam +
        (1 / 2 : ℝ) *
          ∑ j ∈ Finset.range n,
            (n : ℝ) * ((n - 1).choose j : ℝ) * lam ^ (n - j) *
              (daeheeNumber (n - j - 1) : ℝ) * simsekPolyFun j x lam := by
  have hc := congrArg (fun f ↦ (n.factorial : ℝ) * PowerSeries.coeff n f)
    (apostolDaeheeSeries_eq_mul_simsekSeries hlam hlam1 x)
  rw [← apostolDaeheePolyFun_def, add_mul, map_add, mul_add, PowerSeries.coeff_C_mul,
    ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc, ← simsekPolyFun_def] at hc
  rw [hc]
  congr 1
  cases n with
  | zero =>
    simp
  | succ m =>
    have hcomm :
        PowerSeries.C (lam / 2) * PowerSeries.X *
            PowerSeries.rescale lam (PowerSeries.daehee ℝ) * simsekSeries lam x =
          PowerSeries.X *
            (simsekSeries lam x *
              (PowerSeries.C (lam / 2) * PowerSeries.rescale lam (PowerSeries.daehee ℝ))) := by
      ring
    rw [hcomm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (m.factorial : ℝ) =
        (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjm).symm
    have hm1f : ((m + 1).factorial : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, hch]; ring
    have hmjf : ((m - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hsub2 : m + 1 - j = (m - j) + 1 := Nat.succ_sub hjm
    have hsub3 : m + 1 - j - 1 = m - j := by omega
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_daehee, eq_ratCast,
      hsub1, hsub3, hsub2, pow_succ, hm1f, simsekPolyFun_def]
    push_cast
    field_simp [hmjf]

/-- Explicit finite-sum representation of $\mathfrak{D}_n(x; \lambda)$ in terms of Simsek
polynomials $Y_j(x; \lambda)$ for $\lambda > 0$, $\lambda \neq 1$:
$\mathfrak{D}_n(x; \lambda) = \frac{\log \lambda}{2} Y_n(x; \lambda) - \frac{n!}{2}
\sum_{j=0}^{n-1} (-1)^{n - j} \frac{\lambda^{n - j} Y_j(x; \lambda)}{j!\, (n - j)}$. -/
theorem apostolDaeheePolyFun_eq_simsekPolyFun_sum {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (n : ℕ) (x : ℝ) :
    apostolDaeheePolyFun n x lam =
      Real.log lam / 2 * simsekPolyFun n x lam -
        (n.factorial : ℝ) / 2 *
          ∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ (n - j) *
              (lam ^ (n - j) * simsekPolyFun j x lam /
                ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) := by
  rw [apostolDaeheePolyFun_eq_simsekPolyFun_daehee hlam hlam1 n x]
  cases n with
  | zero => simp
  | succ m =>
    rw [sub_eq_add_neg, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) * ((m - j).factorial : ℝ) *
        (j.factorial : ℝ) = ((m + 1).factorial : ℝ) := by
      have hc : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
          (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      rw [Nat.factorial_succ, Nat.cast_mul, ← hc]; ring
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hsub2 : m + 1 - j = (m - j) + 1 := Nat.succ_sub hjm
    have hsub3 : m + 1 - j - 1 = m - j := by omega
    have hmj1 : (((m - j) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hsub1, hsub3, hsub2, daeheeNumber_def, pow_succ (-1 : ℝ) (m - j)]
    push_cast at hch hmj1 ⊢
    field_simp [hjf, hmj1]
    rw [← hch]
    ring

/-- Finite-sum representation of the $\lambda$-Apostol--Daehee numbers $\mathfrak{D}_n(\lambda)$
in terms of the Simsek numbers $Y_j(\lambda)$ for $\lambda > 0$, $\lambda \neq 1$:
$\mathfrak{D}_n(\lambda) = \frac{\log \lambda}{2} Y_n(\lambda) + \frac{n!}{2} \sum_{j=0}^{n-1}
(-1)^{n - j - 1} \frac{\lambda^{n - j} Y_j(\lambda)}{j!\, (n - j)}$. -/
theorem apostolDaeheeNumber_eq_simsekNumber_sum {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (n : ℕ) :
    apostolDaeheeNumber n lam =
      Real.log lam / 2 * simsekNumber n lam +
        (n.factorial : ℝ) / 2 *
          ∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ (n - j - 1) *
              (lam ^ (n - j) * simsekNumber j lam /
                ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) := by
  have h := apostolDaeheePolyFun_eq_simsekPolyFun_sum hlam hlam1 n 0
  rw [apostolDaeheePolyFun_zero_left, simsekPolyFun_zero_left] at h
  rw [h, sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hpow : (-1 : ℝ) ^ (n - j) = -((-1 : ℝ) ^ (n - j - 1)) := by
    conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [simsekPolyFun_zero_left, hpow]
  ring

/-- Explicit closed-form computation formula for $\mathfrak{D}_n(\lambda)$ when $\lambda > 0$,
$\lambda \neq 1$:
$\mathfrak{D}_n(\lambda) = \frac{(-1)^n n!}{\lambda - 1} \left(\left(\frac{\lambda^2}{\lambda -
1}\right)^n \log \lambda - \lambda^n \sum_{j=0}^{n-1} \frac{1}{n - j}
\left(\frac{\lambda}{\lambda - 1}\right)^j\right)$. -/
theorem apostolDaeheeNumber_closed_form {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1) (n : ℕ) :
    apostolDaeheeNumber n lam =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) / (lam - 1) *
        ((lam ^ 2 / (lam - 1)) ^ n * Real.log lam -
          lam ^ n *
            ∑ j ∈ Finset.range n, (1 / ((n - j : ℕ) : ℝ)) * (lam / (lam - 1)) ^ j) := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  rw [apostolDaeheeNumber_eq_simsekNumber_sum hlam hlam1 n, simsekNumber_eq hlam1 n]
  have hsum :
      (n.factorial : ℝ) / 2 *
          ∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ (n - j - 1) *
              (lam ^ (n - j) * simsekNumber j lam /
                ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))) =
        -((-1 : ℝ) ^ n * (n.factorial : ℝ) / (lam - 1) *
          (lam ^ n * ∑ j ∈ Finset.range n, (1 / ((n - j : ℕ) : ℝ)) * (lam / (lam - 1)) ^ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsign : (-1 : ℝ) ^ (n - j - 1) * (-1 : ℝ) ^ j = -((-1 : ℝ) ^ n) := by
      rw [← pow_add, show (n - j - 1) + j = n - 1 by omega]
      conv_rhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]; ring
    have hpow : lam ^ (n - j) * (lam ^ 2 / (lam - 1)) ^ j =
        lam ^ n * (lam / (lam - 1)) ^ j := by
      have hsplit : lam ^ 2 / (lam - 1) = lam * (lam / (lam - 1)) := by ring
      rw [hsplit, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjn.le]
    rw [simsekNumber_eq hlam1 j]
    calc
      (n.factorial : ℝ) / 2 *
          ((-1 : ℝ) ^ (n - j - 1) *
            (lam ^ (n - j) * (2 * (-1 : ℝ) ^ j * ((j.factorial : ℝ) / (lam - 1)) *
              (lam ^ 2 / (lam - 1)) ^ j) / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ))))
          = ((-1 : ℝ) ^ (n - j - 1) * (-1 : ℝ) ^ j) * (n.factorial : ℝ) / (lam - 1) *
              ((lam ^ (n - j) * (lam ^ 2 / (lam - 1)) ^ j) *
                ((j.factorial : ℝ) / ((j.factorial : ℝ) * ((n - j : ℕ) : ℝ)))) := by
            field_simp [hsub, hjf, hnj]
      _ = -((-1 : ℝ) ^ n * (n.factorial : ℝ) / (lam - 1) *
            (lam ^ n * (1 / ((n - j : ℕ) : ℝ) * (lam / (lam - 1)) ^ j))) := by
            rw [hsign, hpow, div_mul_eq_div_div, div_self hjf]
            ring
  rw [hsum]
  ring

/-- Evaluation of the finite geometric-harmonic sum
$\sum_{j=0}^{n-1} \frac{1}{n - j} \left(\frac{\lambda}{\lambda - 1}\right)^j$ in terms of
$\mathfrak{D}_n(\lambda)$ and $\log \lambda$ for $\lambda > 0$, $\lambda \neq 1$. -/
theorem sum_div_pow_div_sub_one_eq_apostolDaeheeNumber {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≠ 1)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / ((n - j : ℕ) : ℝ)) * (lam / (lam - 1)) ^ j =
      (-1 : ℝ) ^ (n + 1) *
          ((lam - 1) * apostolDaeheeNumber n lam / ((n.factorial : ℝ) * lam ^ n)) +
        (lam / (lam - 1)) ^ n * Real.log lam := by
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hlamn : lam ^ n ≠ 0 := pow_ne_zero n hlam0
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcf := apostolDaeheeNumber_closed_form hlam hlam1 n
  have hsq_sign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpow : (lam ^ 2 / (lam - 1)) ^ n = lam ^ n * (lam / (lam - 1)) ^ n := by
    rw [show lam ^ 2 / (lam - 1) = lam * (lam / (lam - 1)) by ring, mul_pow]
  rw [hcf, hpow, pow_succ (-1 : ℝ) n]
  set S := ∑ j ∈ Finset.range n, (1 / ((n - j : ℕ) : ℝ)) * (lam / (lam - 1)) ^ j
  field_simp [hsub, hlamn, hnf]
  rw [hsq_sign]
  ring

/-! ### 3. Infinite series representation via negative higher-order Simsek sequences -/

private lemma negHigherSimsek_term_eq (j n : ℕ) (lam : ℝ) :
    (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekNumber j n lam / (n + 1 : ℝ)) =
      (j.factorial : ℝ) *
        ((-1 : ℝ) ^ n * ((n.choose j : ℝ) * lam ^ (2 * j) * (lam - 1) ^ (n - j) /
          (n + 1 : ℝ))) := by
  rw [negHigherSimsekNumber_eq]
  split_ifs with hjn
  · have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero n two_ne_zero)]
    calc
      (-1 : ℝ) ^ n *
          ((2 : ℝ) ^ n *
            ((2 : ℝ) ^ (-(n : ℤ)) * (j.factorial : ℝ) * (n.choose j : ℝ) *
              lam ^ (2 * j) * (lam - 1) ^ (n - j)) / (n + 1 : ℝ))
          = ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) * (j.factorial : ℝ) *
              ((-1 : ℝ) ^ n * ((n.choose j : ℝ) * lam ^ (2 * j) * (lam - 1) ^ (n - j) /
                (n + 1 : ℝ))) := by ring
      _ = (j.factorial : ℝ) *
            ((-1 : ℝ) ^ n * ((n.choose j : ℝ) * lam ^ (2 * j) * (lam - 1) ^ (n - j) /
              (n + 1 : ℝ))) := by rw [h2, one_mul]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hjn)]
    simp

private lemma negHigherSimsek_step_comb (j n : ℕ) (lam : ℝ) :
    let u := lam - 1
    let g := fun (k m : ℕ) ↦
      (-1 : ℝ) ^ m * ((m.choose k : ℝ) * lam ^ (2 * k) * u ^ (m - k) / (m + 1 : ℝ))
    u * g (j + 1) n + lam ^ 2 * g j n =
      (-1 : ℝ) ^ n * ((n.choose j : ℝ) * lam ^ (2 * j + 2) * u ^ (n - j) / (j + 1 : ℝ)) := by
  intro u g
  dsimp only [g]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  rcases lt_trichotomy n j with hnj | rfl | hjn
  · rw [Nat.choose_eq_zero_of_lt hnj, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hnj)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.choose_self, Nat.sub_self]
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add, Nat.cast_one, one_mul,
      pow_zero, mul_one]
    ring
  · have hupow : u * u ^ (n - (j + 1)) = u ^ (n - j) := by
      have hidx : n - j = (n - (j + 1)) + 1 := by omega
      rw [hidx, pow_succ']
    have hpascal : ((n.choose (j + 1) : ℝ) + (n.choose j : ℝ)) = ((n + 1).choose (j + 1) : ℝ) := by
      rw [← Nat.cast_add, add_comm, Nat.choose_succ_succ]
    have habsorb : ((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ) =
        ((n : ℝ) + 1) * (n.choose j : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq n j
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      linarith
    have hdiv : ((n.choose (j + 1) : ℝ) + (n.choose j : ℝ)) / (n + 1 : ℝ) =
        (n.choose j : ℝ) / (j + 1 : ℝ) := by
      rw [hpascal, div_eq_div_iff hn1 hj1]
      linarith
    have hpow2 : lam ^ (2 * (j + 1)) = lam ^ (2 * j + 2) := rfl
    have hpow_add : lam ^ 2 * lam ^ (2 * j) = lam ^ (2 * j + 2) := by rw [pow_add, mul_comm]
    calc
      u * ((-1 : ℝ) ^ n * ((n.choose (j + 1) : ℝ) * lam ^ (2 * (j + 1)) * u ^ (n - (j + 1)) /
            (n + 1 : ℝ))) +
          lam ^ 2 * ((-1 : ℝ) ^ n * ((n.choose j : ℝ) * lam ^ (2 * j) * u ^ (n - j) /
            (n + 1 : ℝ)))
          = (-1 : ℝ) ^ n * lam ^ (2 * j + 2) *
              ((n.choose (j + 1) : ℝ) * (u * u ^ (n - (j + 1))) / (n + 1 : ℝ) +
                (n.choose j : ℝ) * u ^ (n - j) / (n + 1 : ℝ)) := by
            rw [hpow2, ← hpow_add]; ring
      _ = (-1 : ℝ) ^ n * lam ^ (2 * j + 2) * u ^ (n - j) *
            (((n.choose (j + 1) : ℝ) + (n.choose j : ℝ)) / (n + 1 : ℝ)) := by
            rw [hupow]; ring
      _ = (-1 : ℝ) ^ n * ((n.choose j : ℝ) * lam ^ (2 * j + 2) * u ^ (n - j) / (j + 1 : ℝ)) := by
            rw [hdiv]; ring

/-- Convergent infinite series representation of the $\lambda$-Apostol--Daehee numbers
$\mathfrak{D}_j(\lambda) = \sum_{n=0}^{\infty} (-1)^n \frac{2^n Y_j^{(-n)}(\lambda)}{n + 1}$ on
$|\lambda - 1| < 1$. -/
theorem hasSum_negHigherSimsekNumber_apostolDaeheeNumber {lam : ℝ} (hlam : |lam - 1| < 1)
    (j : ℕ) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekNumber j n lam / (n + 1 : ℝ)))
      (apostolDaeheeNumber j lam) := by
  have hlam_pos : 0 < lam := by linarith [(abs_lt.mp hlam).1]
  by_cases hlam1 : lam = 1
  · subst hlam1
    have hfj :
        (-1 : ℝ) ^ j * ((2 : ℝ) ^ j * negHigherSimsekNumber j j 1 / (j + 1 : ℝ)) =
          apostolDaeheeNumber j 1 := by
      rw [negHigherSimsek_term_eq, apostolDaeheeNumber_one_right, daeheeNumber_def]
      push_cast
      simp
      ring
    rw [← hfj]
    refine hasSum_single j fun n hnj ↦ ?_
    rw [negHigherSimsek_term_eq]
    rcases lt_or_gt_of_ne hnj with hlt | hgt
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · simp [zero_pow (by omega : n - j ≠ 0)]
  · -- Case `lam ≠ 1`: prove divided form by induction on `j`
    let u := lam - 1
    have hu0 : u ≠ 0 := sub_ne_zero.mpr hlam1
    let g : ℕ → ℕ → ℝ := fun k n ↦
      (-1 : ℝ) ^ n * ((n.choose k : ℝ) * lam ^ (2 * k) * u ^ (n - k) / (n + 1 : ℝ))
    have hg_sum : ∀ k : ℕ, HasSum (g k) (apostolDaeheeNumber k lam / (k.factorial : ℝ)) := by
      intro k
      induction k with
      | zero =>
        rw [apostolDaeheeNumber_zero hlam_pos hlam1, Nat.factorial_zero, Nat.cast_one, div_one]
        have hd := Real.hasSum_daeheeNumber_div_factorial (t := u) hlam hu0
        rw [show 1 + u = lam by dsimp [u]; ring] at hd
        refine hd.congr_fun fun n ↦ (?_ : _ = _).symm
        have hdiv := congrArg (algebraMap ℚ ℝ) (daeheeNumber_div_factorial n)
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_natCast, Rat.cast_add] at hdiv
        dsimp [g]
        calc
          (daeheeNumber n : ℝ) * (u ^ n / (n.factorial : ℝ))
              = ((daeheeNumber n : ℝ) / (n.factorial : ℝ)) * u ^ n := by ring
          _ = (-1 : ℝ) ^ n * ((n.choose 0 : ℝ) * lam ^ (2 * 0) * u ^ (n - 0) / (n + 1 : ℝ)) := by
                rw [hdiv]; simp; ring
      | succ k ih =>
        have hgeom :
            HasSum (fun n : ℕ ↦
                (-1 : ℝ) ^ n * ((n.choose k : ℝ) * lam ^ (2 * k + 2) * u ^ (n - k) /
                  (k + 1 : ℝ)))
              ((-1 : ℝ) ^ k * lam ^ (k + 1) / (k + 1 : ℝ)) := by
          rw [← hasSum_nat_add_iff' k]
          have hlow : ∑ i ∈ Finset.range k,
              (-1 : ℝ) ^ i * ((i.choose k : ℝ) * lam ^ (2 * k + 2) * u ^ (i - k) /
                (k + 1 : ℝ)) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
          rw [hlow, sub_zero]
          have hbinom := (Real.hasSum_choose_mul_pow (-((k : ℝ) + 1)) hlam).mul_left
            ((-1 : ℝ) ^ k * lam ^ (2 * k + 2) / (k + 1 : ℝ))
          have hrpow : (1 + u) ^ (-((k : ℝ) + 1)) = (lam ^ (k + 1))⁻¹ := by
            rw [show 1 + u = lam by dsimp [u]; ring, Real.rpow_neg hlam_pos.le,
              show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
          have hlim :
              ((-1 : ℝ) ^ k * lam ^ (2 * k + 2) / (k + 1 : ℝ)) * (1 + u) ^ (-((k : ℝ) + 1)) =
                (-1 : ℝ) ^ k * lam ^ (k + 1) / (k + 1 : ℝ) := by
            rw [hrpow, show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]
            have hpow0 : lam ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hlam_pos.ne'
            field_simp [hpow0]
          rw [hlim] at hbinom
          refine hbinom.congr_fun fun r ↦ ?_
          rw [ring_choose_neg_succ k r, pow_add (-1 : ℝ) r k, Nat.add_sub_cancel]
          ring
        have hcomb : HasSum (fun n : ℕ ↦ u * g (k + 1) n + lam ^ 2 * g k n)
            (u * (apostolDaeheeNumber (k + 1) lam / ((k + 1).factorial : ℝ)) +
              lam ^ 2 * (apostolDaeheeNumber k lam / (k.factorial : ℝ))) := by
          rw [apostolDaeheeNumber_succ_rec hlam_pos k]
          exact hgeom.congr_fun fun n ↦ negHigherSimsek_step_comb k n lam
        have hsub_sum := hcomb.sub (ih.mul_left (lam ^ 2))
        rw [add_sub_cancel_right] at hsub_sum
        have hscaled := hsub_sum.mul_left u⁻¹
        rw [inv_mul_cancel_left₀ hu0] at hscaled
        refine hscaled.congr_fun fun n ↦ ?_
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ hu0]
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hmul := (hg_sum j).mul_left (j.factorial : ℝ)
    rw [mul_div_cancel₀ _ hjf] at hmul
    exact hmul.congr_fun fun n ↦ negHigherSimsek_term_eq j n lam

/-- `tsum` form $\mathfrak{D}_j(\lambda) = \sum_{n=0}^{\infty} (-1)^n
\frac{2^n Y_j^{(-n)}(\lambda)}{n + 1}$ for $|\lambda - 1| < 1$. -/
theorem apostolDaeheeNumber_eq_tsum_negHigherSimsekNumber {lam : ℝ} (hlam : |lam - 1| < 1)
    (j : ℕ) :
    apostolDaeheeNumber j lam =
      ∑' n : ℕ, (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekNumber j n lam / (n + 1 : ℝ)) :=
  (hasSum_negHigherSimsekNumber_apostolDaeheeNumber hlam j).tsum_eq.symm

/-- Convergent infinite series representation of the $\lambda$-Apostol--Daehee polynomials
$\mathfrak{D}_m(x; \lambda) = \sum_{n=0}^{\infty} (-1)^n \frac{2^n Q_m(x; \lambda, n)}{n + 1}$ on
$|\lambda - 1| < 1$ (valid both at $\lambda = 1$ and for $\lambda \in (0, 2) \setminus \{1\}$). -/
theorem hasSum_negHigherSimsekPolyFun_apostolDaeheePolyFun {lam : ℝ} (hlam : |lam - 1| < 1)
    (m : ℕ) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekPolyFun m x lam n / (n + 1 : ℝ)))
      (apostolDaeheePolyFun m x lam) := by
  rw [apostolDaeheePolyFun_eq_sum m x lam]
  have hlim :
      (∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * lam ^ (m - j) * (descPochhammer ℝ (m - j)).eval x) *
          apostolDaeheeNumber j lam) =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (m - j) *
            (descPochhammer ℝ (m - j)).eval x :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have hfin :
      HasSum
        (fun n : ℕ ↦
          ∑ j ∈ Finset.range (m + 1),
            ((m.choose j : ℝ) * lam ^ (m - j) * (descPochhammer ℝ (m - j)).eval x) *
              ((-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekNumber j n lam / (n + 1 : ℝ))))
        (∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * apostolDaeheeNumber j lam * lam ^ (m - j) *
            (descPochhammer ℝ (m - j)).eval x) := by
    rw [← hlim]
    exact hasSum_sum fun j _ ↦
      (hasSum_negHigherSimsekNumber_apostolDaeheeNumber hlam j).mul_left
        ((m.choose j : ℝ) * lam ^ (m - j) * (descPochhammer ℝ (m - j)).eval x)
  refine hfin.congr_fun fun n ↦ ?_
  rw [negHigherSimsekPolyFun_eq_sum m x lam n, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun j _ ↦ by ring).symm

/-- `tsum` form
$\mathfrak{D}_m(x; \lambda) = \sum_{n=0}^{\infty} (-1)^n \frac{2^n Q_m(x; \lambda, n)}{n + 1}$
for $|\lambda - 1| < 1$. -/
theorem apostolDaeheePolyFun_eq_tsum_negHigherSimsekPolyFun {lam : ℝ} (hlam : |lam - 1| < 1)
    (m : ℕ) (x : ℝ) :
    apostolDaeheePolyFun m x lam =
      ∑' n : ℕ, (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekPolyFun m x lam n / (n + 1 : ℝ)) :=
  (hasSum_negHigherSimsekPolyFun_apostolDaeheePolyFun hlam m x).tsum_eq.symm

/-! ### 4. Concrete joint intended-domain non-vacuity benchmark -/

private lemma apostolDaeheePolyFun_three_two_three_halves_lt_zero :
    apostolDaeheePolyFun 3 2 (3 / 2) < 0 := by
  have hpos : (0 : ℝ) < 3 / 2 := by norm_num
  have hne1 : (3 / 2 : ℝ) ≠ 1 := by norm_num
  have hp2 : (descPochhammer ℝ 2).eval (2 : ℝ) = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right]; norm_num [descPochhammer_one]
  have hp3 : (descPochhammer ℝ 3).eval (2 : ℝ) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right, Polynomial.eval_mul, hp2]
    norm_num
  have heval : apostolDaeheePolyFun 3 2 (3 / 2) = 783 / 4 - 486 * Real.log (3 / 2) := by
    rw [apostolDaeheePolyFun_eq_sum 3 2 (3 / 2)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [apostolDaeheeNumber_zero hpos hne1, apostolDaeheeNumber_one hpos hne1,
      apostolDaeheeNumber_two hpos hne1, apostolDaeheeNumber_three hpos hne1,
      show 3 - 0 = 3 from rfl, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      show 3 - 3 = 0 from rfl, hp3, hp2, descPochhammer_one, Polynomial.eval_X,
      descPochhammer_zero, Polynomial.eval_one]
    norm_num [Nat.choose]
    ring
  have hlog_sum :
      HasSum (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n / (n + 1 : ℝ)) (3 * Real.log (3 / 2)) := by
    have hd := Real.hasSum_daeheeNumber_div_factorial (t := (-1 / 3 : ℝ)) (by norm_num)
      (by norm_num)
    have hlim : Real.log (1 + (-1 / 3 : ℝ)) / (-1 / 3 : ℝ) = 3 * Real.log (3 / 2) := by
      have harg : (1 + (-1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ := by norm_num
      rw [harg, Real.log_inv]; ring
    rw [hlim] at hd
    refine hd.congr_fun fun n ↦ (?_ : _ = _).symm
    have hdiv := congrArg (algebraMap ℚ ℝ) (daeheeNumber_div_factorial n)
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_add] at hdiv
    calc
      (daeheeNumber n : ℝ) * ((-1 / 3 : ℝ) ^ n / (n.factorial : ℝ))
          = ((daeheeNumber n : ℝ) / (n.factorial : ℝ)) * ((-1 : ℝ) * (1 / 3 : ℝ)) ^ n := by ring
      _ = (1 / 3 : ℝ) ^ n / (n + 1 : ℝ) := by
            rw [hdiv, mul_pow, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]; norm_num
  have hbound : (131 / 108 : ℝ) ≤ 3 * Real.log (3 / 2) := by
    have hle := sum_le_hasSum (Finset.range 4) (fun n _ ↦ by positivity) hlog_sum
    norm_num [Finset.sum_range_succ] at hle
    exact hle
  rw [heval]
  linarith

/-- Joint intended-domain benchmark at $\lambda = 3 / 2$, $x = 2$, $y = 1$, $m = 3$, verifying
all standing hypotheses ($\lambda > 0$, $\lambda \neq 1$, $|\lambda - 1| < 1$, $m \ge 2$) and
instantiating the repaired binomial identity, the Simsek--Daehee polynomial formula, and the
negative higher-order Simsek infinite series representation simultaneously with non-zero values. -/
theorem apostolIdentities_joint_witness :
    let lam : ℝ := 3 / 2
    let x : ℝ := 2
    let y : ℝ := 1
    let m : ℕ := 3
    0 < lam ∧ lam ≠ 1 ∧ |lam - 1| < 1 ∧ 2 ≤ m ∧
      Ring.choose (x + y) m = 1 ∧
      Ring.choose (x + y) m =
        (m.factorial : ℝ)⁻¹ *
          (lam ^ (4 - (m : ℤ)) / Real.log lam ^ 2 * (m : ℝ) * ((m : ℝ) - 1) *
              apostolStirlingSumA (m - 2) x y lam +
            2 * lam ^ (2 - (m : ℤ)) * (lam - 1) / Real.log lam ^ 2 * (m : ℝ) *
              apostolStirlingSumA (m - 1) x y lam +
            lam ^ (-(m : ℤ)) * (lam - 1) ^ 2 / Real.log lam ^ 2 *
              apostolStirlingSumA m x y lam) ∧
      apostolDaeheePolyFun m x lam ≠ 0 ∧
      apostolDaeheePolyFun m x lam =
        Real.log lam / 2 * simsekPolyFun m x lam +
          (1 / 2 : ℝ) *
            ∑ j ∈ Finset.range m,
              (m : ℝ) * ((m - 1).choose j : ℝ) * lam ^ (m - j) *
                (daeheeNumber (m - j - 1) : ℝ) * simsekPolyFun j x lam ∧
      HasSum
        (fun n : ℕ ↦
          (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * negHigherSimsekPolyFun m x lam n / (n + 1 : ℝ)))
        (apostolDaeheePolyFun m x lam) := by
  dsimp only
  have hpos : (0 : ℝ) < 3 / 2 := by norm_num
  have hne1 : (3 / 2 : ℝ) ≠ 1 := by norm_num
  have habs : |(3 / 2 : ℝ) - 1| < 1 := by norm_num
  have hm : 2 ≤ (3 : ℕ) := by omega
  have hch : Ring.choose ((2 : ℝ) + 1) 3 = 1 := by
    have h := eval_descPochhammer_eq_factorial_mul_ring_choose ((2 : ℝ) + 1) 3
    rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right,
      show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right] at h
    norm_num [descPochhammer_one, Nat.factorial] at h ⊢
    exact h
  exact ⟨hpos, hne1, habs, hm, hch,
    choose_add_eq_apostolStirlingSumA hpos hne1 hm 2 1,
    apostolDaeheePolyFun_three_two_three_halves_lt_zero.ne,
    apostolDaeheePolyFun_eq_simsekPolyFun_daehee hpos hne1 3 2,
    hasSum_negHigherSimsekPolyFun_apostolDaeheePolyFun habs 3 2⟩

end Papers.arxiv_2012_09208

end
