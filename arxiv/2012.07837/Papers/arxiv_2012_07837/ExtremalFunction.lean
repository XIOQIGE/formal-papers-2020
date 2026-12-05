module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07837.HarmonicClass

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Auxiliary Logarithmic Series and Extremal Function $f_M$

This module establishes the complex and real logarithmic power series identities
$\sum_{n=0}^\infty \frac{z^{n+2}}{(n+2)(n+1)} = z + (1 - z)\ln(1 - z)$ and its alternating
counterpart on $[0, 1]$ (including the $r = 1$ identity $1 - 2\ln 2$), defines the extremal
holomorphic map $f_M(z) = z + 2M(z + (1 - z)\ln(1 - z))$ (extended continuously to $z = 1$ by
$1 + 2M$), and verifies its analyticity, derivatives, closed-disc continuity, Maclaurin
coefficients, and membership in $\mathcal{P}_{\mathcal{H}}^0(M)$ for all $M > 0$.

## Main declarations

* `Papers.arxiv_2012_07837.hasSum_complex_pow_div_nat_mul_log`,
  `Papers.arxiv_2012_07837.hasSum_pow_div_nat_mul_log`,
  `Papers.arxiv_2012_07837.tsum_pow_div_nat_mul_eq_log`,
  `Papers.arxiv_2012_07837.hasSum_alternating_div_nat_mul_log_two`,
  `Papers.arxiv_2012_07837.hasSum_alternating_pow_div_nat_mul_log`,
  `Papers.arxiv_2012_07837.tsum_alternating_pow_div_nat_mul_eq_log`: complex, real, and
  alternating logarithmic series identities on the unit disc and `[0, 1]`.
* `Papers.arxiv_2012_07837.extremalFunction`,
  `Papers.arxiv_2012_07837.hasSum_extremalFunction`,
  `Papers.arxiv_2012_07837.hasDerivAt_extremalFunction`,
  `Papers.arxiv_2012_07837.continuousOn_extremalFunction_closedBall`,
  `Papers.arxiv_2012_07837.isInHarmonicClassP0_extremalFunction`,
  `Papers.arxiv_2012_07837.analyticCoeff_extremalFunction`: the extremal function $f_M$, its
  power series, derivatives, closed-disc continuity, membership in $\mathcal{P}_{\mathcal{H}}^0(M)$,
  and Maclaurin coefficients.

## Source correspondence

In `Ahamed-Allu-Halder-P2.tex`:
* Extremal function  and : `extremalFunction`,
  `hasSum_extremalFunction`, `analyticCoeff_extremalFunction`, `coanalyticCoeff_extremalFunction`,
  `extremalFunction_neg_one`, `isInHarmonicClassP0_extremalFunction`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

private lemma partial_fraction_nat_succ (n : ℕ) :
    (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  push_cast
  ring

private lemma partial_fraction_complex_nat_succ (n : ℕ) :
    (1 : ℂ) / (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)) =
      1 / ((n + 1 : ℕ) : ℂ) - 1 / ((n + 2 : ℕ) : ℂ) := by
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  field_simp [h1, h2]
  push_cast
  ring

/-- Complex power series identity
$\sum_{n=0}^\infty \frac{z^{n+2}}{(n+2)(n+1)} = z + (1 - z) \log(1 - z)$ on `Metric.ball (0 : ℂ) 1`.
-/
theorem hasSum_complex_pow_div_nat_mul_log {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 2) / (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ)))
      (z + (1 - z) * Complex.log (1 - z)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hs1 : HasSum (fun n : ℕ ↦ z ^ (n + 2) / ((n + 1 : ℕ) : ℂ)) (-z * Complex.log (1 - z)) := by
    have h := (Complex.hasSum_taylorSeries_neg_log' hz1).mul_left z
    refine (h.congr_fun fun n ↦ ?_).trans_eq (by ring)
    rw [pow_succ', mul_div_assoc]
    push_cast
    rfl
  have hs2 : HasSum (fun n : ℕ ↦ z ^ (n + 2) / ((n + 2 : ℕ) : ℂ)) (-Complex.log (1 - z) - z) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log' hz1)
    refine (h.congr_fun fun n ↦ ?_).trans_eq (by simp)
    push_cast
    ring_nf
  refine ((hs1.sub hs2).congr_fun fun n ↦ ?_).trans_eq (by ring)
  have hpf := congrArg (z ^ (n + 2) * ·) (partial_fraction_complex_nat_succ n)
  simpa [mul_sub, div_eq_mul_inv] using hpf

/-- Real power series identity
$\sum_{n=0}^\infty \frac{r^{n+2}}{(n+2)(n+1)} = r + (1 - r) \ln(1 - r)$ for $|r| < 1$. -/
theorem hasSum_pow_div_nat_mul_log {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (r + (1 - r) * Real.log (1 - r)) := by
  have hs1 : HasSum (fun n : ℕ ↦ r ^ (n + 2) / ((n + 1 : ℕ) : ℝ)) (-r * Real.log (1 - r)) := by
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one hr).mul_left r
    refine (h.congr_fun fun n ↦ ?_).trans_eq (by ring)
    rw [pow_succ', mul_div_assoc]
    push_cast
    rfl
  have hs2 : HasSum (fun n : ℕ ↦ r ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) (-Real.log (1 - r) - r) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hr)
    refine (h.congr_fun fun n ↦ ?_).trans_eq (by simp)
    push_cast
    ring_nf
  refine ((hs1.sub hs2).congr_fun fun n ↦ ?_).trans_eq (by ring)
  have hpf := congrArg (r ^ (n + 2) * ·) (partial_fraction_nat_succ n)
  simpa [mul_sub, div_eq_mul_inv] using hpf

/-- Closed form of the `tsum` $\sum_{n=0}^\infty \frac{r^{n+2}}{(n+2)(n+1)}$ for $|r| < 1$. -/
theorem tsum_pow_div_nat_mul_eq_log {r : ℝ} (hr : |r| < 1) :
    (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) =
      r + (1 - r) * Real.log (1 - r) :=
  (hasSum_pow_div_nat_mul_log hr).tsum_eq

/-- Nonnegativity `0 ≤ r + (1 - r) * Real.log (1 - r)` for `r ∈ [0, 1)`. -/
theorem add_one_sub_mul_log_one_sub_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ r + (1 - r) * Real.log (1 - r) := by
  rw [← tsum_pow_div_nat_mul_eq_log (by rwa [abs_of_nonneg hr0])]
  exact tsum_nonneg fun n ↦ by positivity

/-- Strict positivity `0 < r + (1 - r) * Real.log (1 - r)` for `r ∈ (0, 1)`. -/
theorem add_one_sub_mul_log_one_sub_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r + (1 - r) * Real.log (1 - r) := by
  have h := Real.self_sub_one_lt_mul_log (x := 1 - r) (by linarith) (by linarith)
  linarith

/-- Derivative of `r ↦ r + (1 - r) * Real.log (1 - r)` at `r < 1` is `-Real.log (1 - r)`. -/
theorem hasDerivAt_add_one_sub_mul_log_one_sub {r : ℝ} (hr1 : r < 1) :
    HasDerivAt (fun t : ℝ ↦ t + (1 - t) * Real.log (1 - t)) (-Real.log (1 - r)) r := by
  have hne : 1 - r ≠ 0 := by linarith
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  have hmul : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((Real.log (1 - r) + 1) * (-1)) r :=
    (Real.hasDerivAt_mul_log hne).comp r hsub
  exact ((hasDerivAt_id r).add hmul).congr_deriv (by ring)

/-- Strict monotonicity of `r ↦ r + (1 - r) * Real.log (1 - r)` on `[0, 1]`. -/
theorem strictMonoOn_add_one_sub_mul_log_one_sub :
    StrictMonoOn (fun r : ℝ ↦ r + (1 - r) * Real.log (1 - r)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun r hr ↦ ?_
  · exact (continuous_id.add (Real.continuous_mul_log.comp (by fun_prop))).continuousOn
  · rw [interior_Icc] at hr
    rw [(hasDerivAt_add_one_sub_mul_log_one_sub hr.2).deriv, neg_pos]
    exact Real.log_neg (by linarith [hr.2]) (by linarith [hr.1])

/-- Alternating logarithmic series for `r ∈ [0, 1)`:
$\sum_{n=0}^\infty \frac{(-1)^{n+1} r^{n+2}}{(n+2)(n+1)} = r - (1 + r) \ln(1 + r)$. -/
theorem hasSum_alternating_pow_div_nat_mul_log_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (r - (1 + r) * Real.log (1 + r)) := by
  have hneg : |-r| < 1 := by rwa [abs_neg, abs_of_nonneg hr0]
  have hs := (hasSum_pow_div_nat_mul_log hneg).neg
  refine (hs.congr_fun fun n ↦ ?_).trans_eq (by ring)
  rw [neg_eq_neg_one_mul, mul_pow]
  ring_nf

/-- Absolute summability of `n ↦ (-1)^(n+1) / ((n+2)(n+1))`. -/
theorem summable_alternating_div_nat_mul :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have hp : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 := Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr h1).congr fun n ↦ by simp
  refine Summable.of_norm_bounded hp fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hn1.le
  exact one_div_le_one_div_of_le (sq_pos_of_pos hn1) hnle

/-- Alternating logarithmic series at `r = 1`:
$\sum_{n=0}^\infty \frac{(-1)^{n+1}}{(n+2)(n+1)} = 1 - 2 \ln 2$. -/
theorem hasSum_alternating_div_nat_mul_log_two :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (1 - 2 * Real.log 2) := by
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
  have hs_a : Summable a := summable_alternating_div_nat_mul
  have hpart : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 (∑' n : ℕ, a n)) :=
    hs_a.hasSum.tendsto_sum_nat
  have habel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 (∑' n : ℕ, a n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hpart
  have h_tendsto_rhs : Tendsto (fun r : ℝ ↦ r - (1 + r) * Real.log (1 + r))
      (𝓝[<] 1) (𝓝 (1 - 2 * Real.log 2)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r - (1 + r) * Real.log (1 + r)) 1 := by
      refine continuousAt_id.sub ((continuousAt_const.add continuousAt_id).mul ?_)
      exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
    have hval : (1 : ℝ) - (1 + 1) * Real.log (1 + 1) = 1 - 2 * Real.log 2 := by norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_tendsto_lhs : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ (n + 2))
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, a n)) := by
    have hmul : Tendsto (fun r : ℝ ↦ r ^ 2 * ∑' n : ℕ, a n * r ^ n)
        (𝓝[<] 1) (𝓝 (1 ^ 2 * ∑' n : ℕ, a n)) :=
      ((continuous_pow 2).continuousWithinAt.tendsto).mul habel
    rw [one_pow, one_mul] at hmul
    refine hmul.congr fun r ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have heq_on : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (∑' n : ℕ, a n * r ^ (n + 2)) = r - (1 + r) * Real.log (1 + r) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hs := hasSum_alternating_pow_div_nat_mul_log_lt_one hr.1.le hr.2
    have hts := hs.tsum_eq
    refine (tsum_congr fun n ↦ ?_).trans hts
    dsimp [a]; ring
  have htsum_eq : (∑' n : ℕ, a n) = 1 - 2 * Real.log 2 :=
    tendsto_nhds_unique (h_tendsto_lhs.congr' heq_on) h_tendsto_rhs
  rw [← htsum_eq]
  exact hs_a.hasSum

/-- Alternating logarithmic series on `r ∈ [0, 1]`:
$\sum_{n=0}^\infty \frac{(-1)^{n+1} r^{n+2}}{(n+2)(n+1)} = r - (1 + r) \ln(1 + r)$. -/
theorem hasSum_alternating_pow_div_nat_mul_log {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (r - (1 + r) * Real.log (1 + r)) := by
  rcases hr1.eq_or_lt with rfl | hlt
  · simpa [show (1 : ℝ) + 1 = 2 by norm_num, one_pow] using hasSum_alternating_div_nat_mul_log_two
  · exact hasSum_alternating_pow_div_nat_mul_log_lt_one hr0 hlt

/-- Closed form of the alternating logarithmic `tsum` on `r ∈ [0, 1]`. -/
theorem tsum_alternating_pow_div_nat_mul_eq_log {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) =
      r - (1 + r) * Real.log (1 + r) :=
  (hasSum_alternating_pow_div_nat_mul_log hr0 hr1).tsum_eq

/-- The extremal holomorphic function $f_M(z) = z + 2M(z + (1 - z)\ln(1 - z))$ on `ℂ`
(continuously extended at $z = 1$ by $1 + 2M$). -/
noncomputable def extremalFunction (M : ℝ) (z : ℂ) : ℂ :=
  if z = 1 then 1 + 2 * (M : ℂ) else z + 2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z))

/-- Definitional formula for `extremalFunction`. -/
theorem extremalFunction_def (M : ℝ) (z : ℂ) :
    extremalFunction M z =
      if z = 1 then 1 + 2 * (M : ℂ)
      else z + 2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z)) := rfl

/-- Evaluation of `extremalFunction` at `z ≠ 1`. -/
theorem extremalFunction_of_ne_one (M : ℝ) {z : ℂ} (hz : z ≠ 1) :
    extremalFunction M z = z + 2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z)) := by
  rw [extremalFunction_def, ite_eq_right hz]

/-- Evaluation of `extremalFunction` at `z = 0`. -/
@[simp, grind =]
theorem extremalFunction_zero (M : ℝ) : extremalFunction M 0 = 0 := by
  rw [extremalFunction_of_ne_one M zero_ne_one]
  simp

/-- Evaluation of `extremalFunction` at `z = 1`. -/
@[simp, grind =]
theorem extremalFunction_one (M : ℝ) : extremalFunction M 1 = 1 + 2 * (M : ℂ) := by
  rw [extremalFunction_def, ite_eq_left rfl]

/-- Evaluation of `extremalFunction` at `z = -1`. -/
theorem extremalFunction_neg_one (M : ℝ) :
    extremalFunction M (-1) = -((1 + 2 * M * (1 - 2 * Real.log 2) : ℝ) : ℂ) := by
  rw [extremalFunction_of_ne_one M (by norm_num)]
  have h1 : (1 - (-1 : ℂ)) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h1, ← Complex.ofReal_log (by norm_num)]
  push_cast
  ring

/-- Real evaluation of `extremalFunction M` on `r ∈ [0, 1)`. -/
theorem extremalFunction_ofReal_nonneg {M r : ℝ} (hr1 : r < 1) :
    extremalFunction M (r : ℂ) = ((r + 2 * M * (r + (1 - r) * Real.log (1 - r)) : ℝ) : ℂ) := by
  rw [extremalFunction_of_ne_one M (by exact_mod_cast hr1.ne)]
  have h1 : (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ← Complex.ofReal_log (by linarith)]
  push_cast
  ring

/-- Real evaluation of `extremalFunction M` at negative real argument `-(r : ℂ)` (`0 ≤ r`). -/
theorem extremalFunction_neg_ofReal {M r : ℝ} (hr0 : 0 ≤ r) :
    extremalFunction M (-(r : ℂ)) =
      -((r + 2 * M * (r - (1 + r) * Real.log (1 + r)) : ℝ) : ℂ) := by
  rw [extremalFunction_of_ne_one M (by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
    linarith)]
  have h1 : (1 - -(r : ℂ)) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ← Complex.ofReal_log (by linarith)]
  push_cast
  ring

/-- Power series expansion of `extremalFunction M` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_extremalFunction {M : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then (0 : ℂ)
          else if n = 1 then 1
          else 2 * (M : ℂ) / ((n : ℂ) * ((n : ℂ) - 1))) * z ^ n)
      (extremalFunction M z) := by
  have hne1 : z ≠ 1 := by
    intro h
    rw [h, mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [extremalFunction_of_ne_one M hne1]
  have hs_tail : HasSum (fun n : ℕ ↦
      (2 * (M : ℂ) / (((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ))) * z ^ (n + 2))
      (2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z))) := by
    have h := (hasSum_complex_pow_div_nat_mul_log hz).mul_left (2 * (M : ℂ))
    exact h.congr_fun fun n ↦ by ring
  have h_tot := (hasSum_ite_eq (1 : ℕ) z).add hs_tail
  have hs_fin : HasSum (fun n : ℕ ↦
      if n = 0 then (0 : ℂ)
      else if n = 1 then z
      else (2 * (M : ℂ) / ((n : ℂ) * ((n : ℂ) - 1))) * z ^ n)
      (z + 2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z))) := by
    rw [← hasSum_nat_add_iff' 2]
    have h_shift : HasSum (fun n : ℕ ↦
        if n + 2 = 0 then (0 : ℂ)
        else if n + 2 = 1 then z
        else (2 * (M : ℂ) / (((n + 2 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ) - 1))) * z ^ (n + 2))
        (2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z))) := by
      refine hs_tail.congr_fun fun n ↦ ?_
      simp only [show n + 2 ≠ 0 by omega, ↓reduceIte, show n + 2 ≠ 1 by omega]
      push_cast
      ring
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, add_comm] using h_shift
  exact hs_fin.congr_fun fun n ↦ by
    rcases n with _ | _ | n <;> simp

/-- `1 - z` lies in `Complex.slitPlane` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mem_slitPlane_of_mem_closedBall_ne_one {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hne : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  have hnorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  by_cases him : z.im = 0
  · left
    have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hnorm
    have hre_ne : z.re ≠ 1 := by
      intro hre
      apply hne
      exact Complex.ext hre him
    simp only [Complex.sub_re, Complex.one_re]
    linarith [lt_of_le_of_ne hre_le hre_ne]
  · right
    simp [him]

/-- Derivative of `extremalFunction M` when `1 - z ∈ Complex.slitPlane`. -/
theorem hasDerivAt_extremalFunction {M : ℝ} {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt (extremalFunction M) (1 - 2 * (M : ℂ) * Complex.log (1 - z)) z := by
  have hne1 : z ≠ 1 := by
    intro h
    rw [h, sub_self] at hz
    exact Complex.slitPlane_ne_zero hz rfl
  have h_ev : extremalFunction M =ᶠ[𝓝 z]
      fun w ↦ w + 2 * (M : ℂ) * (w + (1 - w) * Complex.log (1 - w)) := by
    filter_upwards [eventually_ne_nhds hne1] with w hw
    exact extremalFunction_of_ne_one M hw
  have h1w : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z := by
    have hd := (Complex.hasDerivAt_log hz).comp z h1w
    simpa [Function.comp_def, mul_neg, mul_one] using hd
  have hmul : HasDerivAt (fun w : ℂ ↦ (1 - w) * Complex.log (1 - w))
      ((-1) * Complex.log (1 - z) + (1 - z) * (-(1 - z)⁻¹)) z := h1w.mul hlog
  have hne_sub : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hmul' : HasDerivAt (fun w : ℂ ↦ (1 - w) * Complex.log (1 - w))
      (-Complex.log (1 - z) - 1) z := by
    refine hmul.congr_deriv ?_
    rw [mul_neg, mul_inv_cancel₀ hne_sub]
    ring
  have hd : HasDerivAt (fun w ↦ w + 2 * (M : ℂ) * (w + (1 - w) * Complex.log (1 - w)))
      (1 + 2 * (M : ℂ) * (1 + (-Complex.log (1 - z) - 1))) z :=
    (hasDerivAt_id z).add (((hasDerivAt_id z).add hmul').const_mul (2 * (M : ℂ)))
  exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq h_ev

/-- Derivative formula `deriv (extremalFunction M) z = 1 - 2 * M * Complex.log (1 - z)` when
`1 - z ∈ Complex.slitPlane`. -/
theorem deriv_extremalFunction {M : ℝ} {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    deriv (extremalFunction M) z = 1 - 2 * (M : ℂ) * Complex.log (1 - z) :=
  (hasDerivAt_extremalFunction hz).deriv

/-- Second derivative of `extremalFunction M` when `1 - z ∈ Complex.slitPlane`. -/
theorem hasDerivAt_deriv_extremalFunction {M : ℝ} {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt (deriv (extremalFunction M)) (2 * (M : ℂ) / (1 - z)) z := by
  have h_ev : deriv (extremalFunction M) =ᶠ[𝓝 z]
      fun w ↦ 1 - 2 * (M : ℂ) * Complex.log (1 - w) := by
    filter_upwards [(Complex.isOpen_slitPlane.preimage
      (continuous_const.sub continuous_id)).mem_nhds hz] with w hw
    exact deriv_extremalFunction hw
  have h1w : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z := by
    have hd := (Complex.hasDerivAt_log hz).comp z h1w
    simpa [Function.comp_def, mul_neg, mul_one] using hd
  have hd : HasDerivAt (fun w ↦ 1 - 2 * (M : ℂ) * Complex.log (1 - w))
      (0 - 2 * (M : ℂ) * (-(1 - z)⁻¹)) z :=
    (hasDerivAt_const z 1).sub (hlog.const_mul (2 * (M : ℂ)))
  exact (hd.congr_deriv (by rw [div_eq_mul_inv]; ring)).congr_of_eventuallyEq h_ev

/-- Second derivative formula `iteratedDeriv 2 (extremalFunction M) z = 2 * M / (1 - z)` when
`1 - z ∈ Complex.slitPlane`. -/
theorem iteratedDeriv_two_extremalFunction {M : ℝ} {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    iteratedDeriv 2 (extremalFunction M) z = 2 * (M : ℂ) / (1 - z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_extremalFunction hz).deriv

/-- `extremalFunction M` is complex-analytic on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_extremalFunction_slitPlane (M : ℝ) :
    AnalyticOnNhd ℂ (extremalFunction M) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_extremalFunction hz).differentiableAt.differentiableWithinAt)
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

/-- `extremalFunction M` is complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_extremalFunction (M : ℝ) :
    AnalyticOnNhd ℂ (extremalFunction M) (ball (0 : ℂ) 1) :=
  (analyticOnNhd_extremalFunction_slitPlane M).mono fun _ hz ↦
    one_sub_mem_slitPlane_of_mem_ball hz

/-- Continuity of `extremalFunction M` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_extremalFunction_closedBall (M : ℝ) :
    ContinuousOn (extremalFunction M) (closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    have hlim : Tendsto (fun w : ℂ ↦ (1 - w) * Complex.log (1 - w)) (𝓝[≠] 1) (𝓝 0) := by
      have hsub : Tendsto (fun w : ℂ ↦ 1 - w) (𝓝[≠] 1) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            |>.trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun w hw ↦ sub_ne_zero.mpr (Ne.symm hw)⟩
      have hmul : Tendsto (fun u : ℂ ↦ u * Complex.log u) (𝓝[≠] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hsqrt : Tendsto (fun r : ℝ ↦ r * Real.log r⁻¹ + Real.pi * r) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0) :=
            Real.continuous_mul_log.continuousWithinAt.tendsto.trans_eq (by simp)
          have h2 : Tendsto (fun r : ℝ ↦ Real.pi * r) (𝓝[>] 0) (𝓝 0) :=
            (continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans_eq (by simp)
          have h3 : (fun r : ℝ ↦ r * Real.log r⁻¹ + Real.pi * r) =
              fun r : ℝ ↦ -(r * Real.log r) + Real.pi * r := by
            ext r; rw [Real.log_inv]; ring
          simpa [h3] using h1.neg.add h2
        rw [Metric.tendsto_nhdsWithin_nhds] at hsqrt
        obtain ⟨δ, hδ, hδ_bound⟩ := hsqrt ε hε
        refine ⟨min δ 1, lt_min hδ zero_lt_one, fun u hu_ne hu_lt ↦ ?_⟩
        rw [dist_zero_right] at hu_lt ⊢
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hlog_bound : ‖Complex.log u‖ ≤ |Real.log ‖u‖| + Real.pi := by
          have heq : Complex.log u = (Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * Complex.I := by
            simp [Complex.log_re, Complex.log_im, Complex.ext_iff]
          rw [heq]
          calc
            ‖(Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * Complex.I‖
              ≤ ‖(Real.log ‖u‖ : ℂ)‖ + ‖(Complex.arg u : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |Real.log ‖u‖| + |Complex.arg u| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |Real.log ‖u‖| + Real.pi := by linarith [Complex.abs_arg_le_pi u]
        have hlog_neg : Real.log ‖u‖ ≤ 0 :=
          Real.log_nonpos hu_pos.le (hu_lt.trans_le (min_le_right _ _)).le
        have habs : |Real.log ‖u‖| = Real.log ‖u‖⁻¹ := by
          rw [abs_of_nonpos hlog_neg, Real.log_inv]
        have hsmall := hδ_bound hu_pos (by
          simpa [dist_zero_right, Real.norm_of_nonneg hu_pos.le] using
            lt_of_lt_of_le hu_lt (min_le_left _ _))
        rw [dist_zero_right, Real.norm_of_nonneg (by
          rw [← habs, abs_of_nonpos hlog_neg]
          nlinarith [Real.pi_pos, hu_pos, hlog_neg])] at hsmall
        calc
          ‖u * Complex.log u‖ = ‖u‖ * ‖Complex.log u‖ := norm_mul _ _
          _ ≤ ‖u‖ * (|Real.log ‖u‖| + Real.pi) := mul_le_mul_of_nonneg_left hlog_bound hu_pos.le
          _ = ‖u‖ * Real.log ‖u‖⁻¹ + Real.pi * ‖u‖ := by rw [habs]; ring
          _ < ε := hsmall
      exact hmul.comp hsub
    have hcont_w : Tendsto (fun w : ℂ ↦ w + 2 * (M : ℂ) * (w + (1 - w) * Complex.log (1 - w)))
        (𝓝[≠] 1) (𝓝 (1 + 2 * (M : ℂ))) := by
      have hid : Tendsto (fun w : ℂ ↦ w) (𝓝[≠] 1) (𝓝 1) :=
        continuous_id.continuousWithinAt.tendsto
      have hsum : Tendsto (fun w : ℂ ↦ w + 2 * (M : ℂ) * (w + (1 - w) * Complex.log (1 - w)))
          (𝓝[≠] 1) (𝓝 (1 + 2 * (M : ℂ) * (1 + 0))) :=
        hid.add (tendsto_const_nhds.mul (hid.add hlim))
      simpa using hsum
    have h_ev : extremalFunction M =ᶠ[𝓝[≠] (1 : ℂ)]
        fun w ↦ w + 2 * (M : ℂ) * (w + (1 - w) * Complex.log (1 - w)) :=
      eventually_nhdsWithin_of_forall fun w hw ↦ extremalFunction_of_ne_one M hw
    have ht_nhds : Tendsto (extremalFunction M) (𝓝[≠] 1) (𝓝 (1 + 2 * (M : ℂ))) :=
      hcont_w.congr' h_ev.symm
    have ht_all : ContinuousAt (extremalFunction M) 1 := by
      rw [continuousAt_iff_punctured_nhds]
      simpa [extremalFunction_one] using ht_nhds
    exact ht_all.continuousWithinAt
  · exact ((analyticOnNhd_extremalFunction_slitPlane M) z
      (one_sub_mem_slitPlane_of_mem_closedBall_ne_one hz hz1)).continuousAt.continuousWithinAt

/-- For `0 < M`, `extremalFunction M` belongs to $\mathcal{P}_{\mathcal{H}}^0(M)$. -/
theorem isInHarmonicClassP0_extremalFunction {M : ℝ} (hM : 0 < M) :
    IsInHarmonicClassP0 M (extremalFunction M) := by
  rw [isInHarmonicClassP0_iff_exists_decomposition]
  have han : AnalyticOnNhd ℂ (extremalFunction M) (ball (0 : ℂ) 1) :=
    analyticOnNhd_extremalFunction M
  have h1 : deriv (extremalFunction M) 0 = 1 := by
    rw [deriv_extremalFunction (one_sub_mem_slitPlane_of_mem_ball (mem_ball_self zero_lt_one))]
    simp
  refine ⟨hM, extremalFunction M, 0, han, analyticOnNhd_const, extremalFunction_zero M, h1, rfl,
    deriv_const 0 0, fun z _ ↦ by simp, fun z hz ↦ ?_⟩
  have h2 : iteratedDeriv 2 (extremalFunction M) z = 2 * (M : ℂ) / (1 - z) :=
    iteratedDeriv_two_extremalFunction (one_sub_mem_slitPlane_of_mem_ball hz)
  have h02 : iteratedDeriv 2 (0 : ℂ → ℂ) z = 0 := iteratedDeriv_const (n := 2) (c := (0 : ℂ))
  rw [h02, mul_zero, norm_zero, add_zero, h2]
  have hre_gt : -((1 : ℝ) / 2) < (z / (1 - z)).re := by
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_ne : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz_norm).ne_zero
    have hcal : 1 + 2 * (z / (1 - z)) = (1 + z) / (1 - z) := by
      field_simp [h1z_ne]; ring
    have hc_pos : 0 < ((1 + z) / (1 - z)).re := by
      simpa [Complex.cayleyCaratheodoryKernel_apply] using
        Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
    have hre := congrArg Complex.re hcal
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hre
    linarith
  have hmul_eq : z * (2 * (M : ℂ) / (1 - z)) = (2 * M : ℂ) * (z / (1 - z)) := by ring
  rw [hmul_eq, show (2 * M : ℂ) = ((2 * M : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  nlinarith

/-- Maclaurin coefficients of `extremalFunction M`. -/
theorem analyticCoeff_extremalFunction (M : ℝ) (n : ℕ) :
    analyticCoeff (extremalFunction M) n =
      if n = 0 then 0
      else if n = 1 then 1
      else 2 * (M : ℂ) / ((n : ℂ) * ((n : ℂ) - 1)) := by
  have heq := (eqOn_analyticPart_and_coanalyticPart_of_analyticOnNhd
    (analyticOnNhd_extremalFunction M)).1
  rw [analyticCoeff_def, Complex.taylorCoeffAtZero_congr heq n]
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else if k = 1 then 1 else 2 * (M : ℂ) / ((k : ℂ) * ((k : ℂ) - 1))
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt (extremalFunction M) p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds 0 zero_lt_one)
      (fun _ hz ↦ hasSum_extremalFunction hz)).mono fun z hz ↦ by
        rw [zero_add]
        exact hz.congr_fun fun k ↦ by
          dsimp [p]
          rw [FormalMultilinearSeries.coeff_ofScalars]
          simp [c, mul_comm]
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff n)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)
  have hl : Complex.taylorCoeffAtZero (extremalFunction M) n = c n := by
    simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using hcoeff
  rw [hl]

/-- Co-analytic coefficients of `extremalFunction M` all vanish. -/
@[simp, grind =]
theorem coanalyticCoeff_extremalFunction (M : ℝ) (n : ℕ) :
    coanalyticCoeff (extremalFunction M) n = 0 := by
  have heq := (eqOn_analyticPart_and_coanalyticPart_of_analyticOnNhd
    (analyticOnNhd_extremalFunction M)).2
  rw [coanalyticCoeff_def, Complex.taylorCoeffAtZero_congr heq n,
    show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, Complex.taylorCoeffAtZero_const]
  simp

/-- On `Metric.ball (0 : ℂ) 1`, `analyticPart (extremalFunction M)` agrees with
`extremalFunction M`. -/
theorem eqOn_analyticPart_extremalFunction (M : ℝ) :
    EqOn (analyticPart (extremalFunction M)) (extremalFunction M) (ball (0 : ℂ) 1) :=
  (eqOn_analyticPart_and_coanalyticPart_of_analyticOnNhd (analyticOnNhd_extremalFunction M)).1

/-- On `Metric.ball (0 : ℂ) 1`, `coanalyticPart (extremalFunction M)` vanishes. -/
theorem eqOn_coanalyticPart_extremalFunction (M : ℝ) :
    EqOn (coanalyticPart (extremalFunction M)) 0 (ball (0 : ℂ) 1) :=
  (eqOn_analyticPart_and_coanalyticPart_of_analyticOnNhd (analyticOnNhd_extremalFunction M)).2

end Papers.arxiv_2012_07837
