module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2006_00620.Hyperharmonic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

/-!
# Polylogarithm Generating Functions and Order Reduction for $H_n^{(p, q)}$

This module formalizes the polylogarithm generating functions, generating polynomials, and
order-reduction relation of Section 2 (through Lemma 1) of Mümün Can, Levent Kargın, Ayhan Dil,
and Gültekin Soylu, *"Euler sums of generalized harmonic numbers and connected extensions"*
(`arXiv:2006.00620v2`):
* integer-weight polylogarithm power series on $|t| < 1$ (`hasSum_polylog_int`,
  `hasSum_polylog_int_ofReal`) and closed-unit-disc convergence for $p > 1$;
* ordinary generating functions for $H_n^{(p, q)}$ across all $p, q \in \mathbb{Z}$ (Eq. `(9)`,
  both on the complex open unit disc $\|t\| < 1$ and on $|t| < 1$);
* finite generating polynomials $H_n^{(p, q)}(z)$ (`genHyperharmonicPoly`) and their ordinary
  generating series (Eq. `(11)` on both $\mathbb{C}$ and $\mathbb{R}$);
* the order-reduction relation Lemma 1 (`genHyperharmonic_reduction`, Eq. `(10)`) together with the
  differential recurrences Eq. `(12)` and Eq. `(13)`.

## Main declarations

- `Papers.arxiv_2006_00620.hasSum_polylog_int`, `hasSum_polylog_int_ofReal`,
  `summable_pow_div_zpow_of_abs_le_one`: integer-weight polylogarithm power series.
- `Papers.arxiv_2006_00620.hasSum_genHyperharmonic_mul_cpow`,
  `tsum_genHyperharmonic_mul_cpow`, `hasSum_genHyperharmonic_mul_pow`,
  `tsum_genHyperharmonic_mul_pow`: complex and real generating functions of $H_n^{(p, q)}$.
- `Papers.arxiv_2006_00620.genHyperharmonicPoly`, `genHyperharmonicPoly_def`,
  `coeff_genHyperharmonicPoly`, `eval_genHyperharmonicPoly`, `eval_one_genHyperharmonicPoly`,
  `hasSum_eval_genHyperharmonicPoly_mul_cpow`, `hasSum_eval_genHyperharmonicPoly_mul_pow`:
  generating polynomials and their generating series.
- `Papers.arxiv_2006_00620.genHyperharmonic_reduction`,
  `X_mul_derivative_genHyperharmonicPoly`, `eval_one_derivative_genHyperharmonicPoly`,
  `eval_one_derivative_genHyperharmonicPoly_eq_mul_sub`: Lemma 1 and differential recurrences.

## Source correspondence

- `arXiv:2006.00620v2`, Section 2, Preliminaries & Eq. `(9)` (`main.tex` lines 314–326):
  `hasSum_polylog_int`, `hasSum_polylog_int_ofReal`, `summable_pow_div_zpow_of_abs_le_one`,
  `hasSum_genHyperharmonic_mul_cpow`, `tsum_genHyperharmonic_mul_cpow`,
  `hasSum_genHyperharmonic_mul_pow`, `tsum_genHyperharmonic_mul_pow`.
- `arXiv:2006.00620v2`, Section 2, Lemma 1 (Eq. `(10)`) and Eqs. `(11)`–`(13)` (`main.tex` lines
  332–378): `genHyperharmonicPoly`, `hasSum_eval_genHyperharmonicPoly_mul_cpow`,
  `hasSum_eval_genHyperharmonicPoly_mul_pow`, `genHyperharmonic_reduction`,
  `X_mul_derivative_genHyperharmonicPoly`, `eval_one_derivative_genHyperharmonicPoly`,
  `eval_one_derivative_genHyperharmonicPoly_eq_mul_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2006_00620

open Harmonic

private lemma complex_polylog_neg_nat_eq_tauCeti (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.polylog (-(m : ℤ) : ℂ) w = TauCeti.Polylog.polylog (-(m : ℤ)) w := by
  induction m generalizing w with
  | zero =>
    simpa using Complex.polylog_zero_weight_eq_tauCeti hw
  | succ m ih =>
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hcongr :
        Complex.polylog (-(m : ℤ) : ℂ) =ᶠ[nhds w] TauCeti.Polylog.polylog (-(m : ℤ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball] with z hz
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hexp : (-((m + 1 : ℕ) : ℤ) : ℂ) = (-(m : ℤ) : ℂ) - 1 := by
      push_cast
      ring
    rw [TauCeti.Polylog.polylog_neg_nat_succ m w, ← hcongr.deriv_eq,
      Complex.mul_deriv_polylog (-(m : ℤ) : ℂ) hw, hexp]

/-- For every integer weight $p \in \mathbb{Z}$ and complex $t \in \mathbb{C}$ with $\|t\| < 1$,
the power series $\sum_{k=0}^\infty \frac{t^{k + 1}}{(k + 1)^p}$ converges to the principal
integer-weight polylogarithm `TauCeti.Polylog.polylog` $\mathrm{Li}_p(t)$. -/
theorem hasSum_polylog_int (p : ℤ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ t ^ (k + 1) / ((k + 1 : ℂ) ^ p))
      (TauCeti.Polylog.polylog p t) := by
  cases p with
  | ofNat r =>
    have h1 := Complex.hasSum_polylog (r : ℂ) ht
    have hbridge : Complex.polylog (r : ℂ) t = TauCeti.Polylog.polylog (r : ℤ) t := by
      rw [Complex.polylog_def]
      conv_lhs =>
        arg 1
        ext k
        rw [Complex.cpow_natCast]
      rw [← MultipleZeta.multiplePolylog_singleton r t,
        MultipleZeta.multiplePolylog_singleton_eq_tauCeti ht]
    rw [hbridge] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [Int.ofNat_eq_natCast, zpow_natCast, Complex.cpow_natCast]
  | negSucc r =>
    have hp_eq : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := Int.negSucc_eq r
    rw [hp_eq]
    have hc := Complex.hasSum_polylog (-((r + 1 : ℕ) : ℂ)) ht
    have hcast_exp : (-((r + 1 : ℕ) : ℂ)) = (-((r + 1 : ℕ) : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast_exp, complex_polylog_neg_nat_eq_tauCeti (r + 1) ht] at hc
    refine hc.congr_fun fun k ↦ ?_
    rw [← Int.cast_neg, Complex.cpow_intCast]

/-- For every integer weight $p \in \mathbb{Z}$ and real $t$ with $|t| < 1$, the power series
$\sum_{k=0}^\infty \frac{t^{k + 1}}{(k + 1)^p}$ converges to the real part of the principal
integer-weight polylogarithm $\mathrm{Li}_p(t)$. -/
theorem hasSum_polylog_int_ofReal (p : ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ p)
      (TauCeti.Polylog.polylog p (t : ℂ)).re := by
  cases p with
  | ofNat r =>
    have h1 := MultipleZeta.hasSum_polylog r ht
    rw [MultipleZeta.polylog_eq_re_tauCeti_polylog r ht] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [Int.ofNat_eq_natCast, zpow_natCast, Nat.cast_add, Nat.cast_one]
  | negSucc r =>
    have hp_eq : Int.negSucc r = -((r + 1 : ℕ) : ℤ) := Int.negSucc_eq r
    rw [hp_eq]
    have htc : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
    have hc := Complex.hasSum_polylog (-((r + 1 : ℕ) : ℂ)) htc
    have hcast_exp : (-((r + 1 : ℕ) : ℂ)) = (-((r + 1 : ℕ) : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast_exp, complex_polylog_neg_nat_eq_tauCeti (r + 1) htc] at hc
    have hre := Complex.reCLM.hasSum hc
    refine hre.congr_fun fun k ↦ ?_
    dsimp only [Complex.reCLM_apply]
    have hterm :
        (t : ℂ) ^ (k + 1) / ((k + 1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ) : ℂ)) =
          ((t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) : ℝ) : ℂ) := by
      rw [← Int.cast_neg, Complex.cpow_intCast]
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]

/-- For every integer weight $p > 1$ and real $t$ with $|t| \le 1$, the polylogarithm series
$\sum_{k=0}^\infty \frac{t^{k + 1}}{(k + 1)^p}$ is summable on the closed unit interval. -/
theorem summable_pow_div_zpow_of_abs_le_one {p : ℤ} (hp : 1 < p) {t : ℝ} (ht : |t| ≤ 1) :
    Summable (fun k : ℕ ↦ t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ p) := by
  lift p to ℕ using (by omega : 0 ≤ p)
  have hp_nat : 1 < p := by exact_mod_cast hp
  have hdom : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr hp_nat).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ p := by positivity
  rw [zpow_natCast, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hk_pos, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hk_pos.le) (pow_le_one₀ (abs_nonneg t) ht)

private lemma hasSum_sum_range_mul_pow_of_hasSum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : ℕ → 𝕜} {z t A : 𝕜}
    (ht : ‖t‖ < 1) (hf : HasSum (fun k : ℕ ↦ f k * (z * t) ^ k) A)
    (hfnorm : Summable (fun k : ℕ ↦ ‖f k * (z * t) ^ k‖)) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), f k * z ^ k) * t ^ n)
      (A / (1 - t)) := by
  have hgt : HasSum (fun m : ℕ ↦ t ^ m) (1 - t)⁻¹ := hasSum_geometric_of_norm_lt_one ht
  have hgnorm : Summable (fun m : ℕ ↦ ‖t ^ m‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg t) ht).congr fun m ↦ ?_
    exact (norm_pow t m).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hfnorm hgnorm
  rw [hf.tsum_eq, hgt.tsum_eq, ← div_eq_mul_inv] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, ← mul_assoc (f k) (z ^ k) (t ^ k), mul_assoc (f k * z ^ k) (t ^ k) (t ^ (n - k)),
    ← pow_add, Nat.add_sub_of_le hkn]

private lemma sum_Icc_one_eq_sum_range_of_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [hf0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_range_succ, ih]

private lemma hasSum_backwardDiff_succ_mul_pow {𝕜 : Type*} [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {f : ℕ → 𝕜} {t A : 𝕜}
    (hf0 : f 0 = 0) (hf : HasSum (fun n : ℕ ↦ f n * t ^ n) A) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else f n - f (n - 1)) * t ^ n) ((1 - t) * A) := by
  let g : ℕ → 𝕜 := fun n ↦ match n with
    | 0 => 0
    | k + 1 => f k * t ^ (k + 1)
  have hg_shift : HasSum (fun k : ℕ ↦ g (k + 1)) (t * A - ∑ i ∈ Finset.range 1, g i) := by
    have hsum0 : ∑ i ∈ Finset.range 1, g i = 0 := by simp [g]
    rw [hsum0, sub_zero]
    refine (hf.mul_left t).congr_fun fun k ↦ ?_
    dsimp only [g]
    rw [pow_succ]
    ring
  have hg : HasSum g (t * A) := (hasSum_nat_add_iff' 1).mp hg_shift
  refine (hf.sub hg).congr_fun ?_ |> fun h ↦ by convert h using 1; ring
  intro n
  cases n with
  | zero => simp [g, hf0]
  | succ k =>
    dsimp only [g]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma summable_norm_genHyperharmonic_mul_cpow (p q : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(genHyperharmonic p q n : ℂ) * w ^ n‖) := by
  have hbase : Summable (fun n : ℕ ↦ ‖(genHyperharmonic p 0 n : ℂ) * w ^ n‖) := by
    rw [← summable_nat_add_iff 1]
    refine (Complex.summable_norm_polylog_term (p : ℂ) hw).congr fun n ↦ ?_
    rw [genHyperharmonic_zero_mid, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zpow,
      Complex.ofReal_natCast, one_div_mul_eq_div, Complex.cpow_intCast]
    push_cast
    rfl
  cases q with
  | ofNat r =>
    induction r with
    | zero => exact hbase
    | succ r ih =>
      have hg : Summable (fun m : ℕ ↦ ‖w ^ m‖) :=
        (summable_geometric_of_lt_one (norm_nonneg w) hw).congr fun m ↦ (norm_pow w m).symm
      have hconv_norm := summable_norm_sum_mul_range_of_summable_norm ih hg
      refine hconv_norm.congr fun n ↦ ?_
      have hsum_k :
          (∑ k ∈ Finset.range (n + 1),
              ((genHyperharmonic p (r : ℤ) k : ℂ) * w ^ k) * w ^ (n - k)) =
            (genHyperharmonic p (Int.ofNat (r + 1)) n : ℂ) * w ^ n := by
        have hsum_base :
            ∑ k ∈ Finset.range (n + 1),
                ((genHyperharmonic p (r : ℤ) k : ℂ) * w ^ k) * w ^ (n - k) =
              (∑ k ∈ Finset.range (n + 1), (genHyperharmonic p (r : ℤ) k : ℂ)) * w ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
        rw [hsum_base, ← Complex.ofReal_sum,
          ← sum_Icc_one_eq_sum_range_of_zero (genHyperharmonic_zero_right p (r : ℤ)),
          ← genHyperharmonic_add_one_mid]
        rfl
      simpa only [Int.ofNat_eq_natCast] using congrArg norm hsum_k
  | negSucc d =>
    have hneg :
        ∀ m : ℕ, Summable (fun n : ℕ ↦ ‖(genHyperharmonic p (-(m : ℤ)) n : ℂ) * w ^ n‖) := by
      intro m
      induction m with
      | zero => simpa using hbase
      | succ m ih =>
        have ih_shift :
            Summable (fun n : ℕ ↦ ‖(if n = 0 then (0 : ℂ) else
                (genHyperharmonic p (-(m : ℤ)) (n - 1) : ℂ)) * w ^ n‖) := by
          rw [← summable_nat_add_iff 1]
          refine (ih.mul_left ‖w‖).congr fun k ↦ ?_
          simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, pow_succ', norm_mul]
          ring
        refine (ih.add ih_shift).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        have hrec : (genHyperharmonic p (-((m + 1 : ℕ) : ℤ)) n : ℂ) * w ^ n =
            (genHyperharmonic p (-(m : ℤ)) n : ℂ) * w ^ n -
              (if n = 0 then (0 : ℂ) else (genHyperharmonic p (-(m : ℤ)) (n - 1) : ℂ)) * w ^ n := by
          have hexp : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by push_cast; ring
          rw [hexp, genHyperharmonic_def p (-(m : ℤ) - 1) n]
          have hlt : -(m : ℤ) - 1 < 0 := by omega
          simp only [hlt.ne, not_lt.mpr hlt.le, ↓reduceIte, sub_add_cancel]
          cases n with
          | zero => simp
          | succ k => simp [sub_mul]
        rw [hrec]
        exact norm_sub_le _ _
    simpa [Int.negSucc_eq] using hneg (d + 1)

/-- Ordinary generating function of the generalized hyperharmonic numbers $H_n^{(p, q)}$ across all
integer weights $p \in \mathbb{Z}$ and integer orders $q \in \mathbb{Z}$ on the complex open unit
disc $\|t\| < 1$: $\sum_{n=0}^\infty H_n^{(p, q)} t^n = \frac{\mathrm{Li}_p(t)}{(1 - t)^q}$. -/
theorem hasSum_genHyperharmonic_mul_cpow (p q : ℤ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (genHyperharmonic p q n : ℂ) * t ^ n)
      (TauCeti.Polylog.polylog p t / (1 - t) ^ q) := by
  have h1t_ne : (1 : ℂ) - t ≠ 0 := by
    intro h
    have ht1 : t = 1 := (sub_eq_zero.mp h).symm
    subst ht1
    simp at ht
  have hbase : HasSum (fun n : ℕ ↦ (genHyperharmonic p 0 n : ℂ) * t ^ n)
      (TauCeti.Polylog.polylog p t) := by
    let f0 : ℕ → ℂ := fun n ↦ (genHyperharmonic p 0 n : ℂ) * t ^ n
    have hshift : HasSum (fun k : ℕ ↦ f0 (k + 1))
        (TauCeti.Polylog.polylog p t - ∑ i ∈ Finset.range 1, f0 i) := by
      have hf0_zero : ∑ i ∈ Finset.range 1, f0 i = 0 := by simp [f0]
      rw [hf0_zero, sub_zero]
      refine (hasSum_polylog_int p ht).congr_fun fun k ↦ ?_
      dsimp only [f0]
      rw [genHyperharmonic_zero_mid, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_zpow, Complex.ofReal_natCast, one_div_mul_eq_div]
      push_cast
      rfl
    exact (hasSum_nat_add_iff' 1).mp hshift
  cases q with
  | ofNat r =>
    induction r with
    | zero =>
      simpa using hbase
    | succ r ih =>
      have ih' :
          HasSum (fun n : ℕ ↦ (genHyperharmonic p (r : ℤ) n : ℂ) * ((1 : ℂ) * t) ^ n)
            (TauCeti.Polylog.polylog p t / (1 - t) ^ (r : ℤ)) := by
        simpa [Int.ofNat_eq_natCast] using ih
      have hfnorm :
          Summable (fun n : ℕ ↦ ‖(genHyperharmonic p (r : ℤ) n : ℂ) * ((1 : ℂ) * t) ^ n‖) := by
        simpa [Int.ofNat_eq_natCast] using summable_norm_genHyperharmonic_mul_cpow p (r : ℤ) ht
      have h1 := hasSum_sum_range_mul_pow_of_hasSum ht ih' hfnorm
      have hrhs :
          (TauCeti.Polylog.polylog p t / (1 - t) ^ (r : ℤ)) / (1 - t) =
            TauCeti.Polylog.polylog p t / (1 - t) ^ (Int.ofNat (r + 1)) := by
        rw [Int.ofNat_eq_natCast, Nat.cast_succ, div_div, zpow_add_one₀ h1t_ne]
      rw [hrhs] at h1
      refine h1.congr_fun fun n ↦ ?_
      simp_rw [one_pow, mul_one, ← Complex.ofReal_sum,
        ← sum_Icc_one_eq_sum_range_of_zero (genHyperharmonic_zero_right p (r : ℤ)),
        ← genHyperharmonic_add_one_mid]
      rfl
  | negSucc d =>
    have hneg : ∀ m : ℕ,
        HasSum (fun n : ℕ ↦ (genHyperharmonic p (-(m : ℤ)) n : ℂ) * t ^ n)
          (TauCeti.Polylog.polylog p t / (1 - t) ^ (-(m : ℤ))) := by
      intro m
      induction m with
      | zero =>
        rw [Nat.cast_zero, neg_zero, zpow_zero, div_one]
        exact hbase
      | succ m ih =>
        have hstep := hasSum_backwardDiff_succ_mul_pow (𝕜 := ℂ)
          (f := fun n ↦ (genHyperharmonic p (-(m : ℤ)) n : ℂ))
          (by simp) ih
        have hexp : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by push_cast; ring
        have hcongr :
            HasSum (fun n : ℕ ↦ (genHyperharmonic p (-((m + 1 : ℕ) : ℤ)) n : ℂ) * t ^ n)
              ((1 - t) * (TauCeti.Polylog.polylog p t / (1 - t) ^ (-(m : ℤ)))) := by
          refine hstep.congr_fun fun n ↦ ?_
          congr 1
          rw [hexp, genHyperharmonic_def p (-(m : ℤ) - 1) n]
          have hlt : -(m : ℤ) - 1 < 0 := by omega
          simp only [hlt.ne, not_lt.mpr hlt.le, ↓reduceIte, sub_add_cancel]
          cases n with
          | zero => simp
          | succ k => simp [Complex.ofReal_sub]
        convert hcongr using 1
        rw [hexp, zpow_sub_one₀ h1t_ne]
        field_simp [h1t_ne]
    simpa [Int.negSucc_eq] using hneg (d + 1)

/-- Complex `tsum` evaluation
$\sum_{n=0}^\infty H_n^{(p, q)} t^n = \frac{\mathrm{Li}_p(t)}{(1 - t)^q}$ for all
$p, q \in \mathbb{Z}$ and complex $t$ with $\|t\| < 1$. -/
theorem tsum_genHyperharmonic_mul_cpow (p q : ℤ) {t : ℂ} (ht : ‖t‖ < 1) :
    (∑' n : ℕ, (genHyperharmonic p q n : ℂ) * t ^ n) =
      TauCeti.Polylog.polylog p t / (1 - t) ^ q :=
  (hasSum_genHyperharmonic_mul_cpow p q ht).tsum_eq

/-- Ordinary generating function of the generalized hyperharmonic numbers $H_n^{(p, q)}$ across all
integer weights $p \in \mathbb{Z}$ and integer orders $q \in \mathbb{Z}$ on $|t| < 1$:
$\sum_{n=0}^\infty H_n^{(p, q)} t^n = \frac{\mathrm{Li}_p(t)}{(1 - t)^q}$. -/
theorem hasSum_genHyperharmonic_mul_pow (p q : ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ genHyperharmonic p q n * t ^ n)
      ((TauCeti.Polylog.polylog p (t : ℂ)).re / (1 - t) ^ q) := by
  have htc : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  have hc := Complex.reCLM.hasSum (hasSum_genHyperharmonic_mul_cpow p q htc)
  refine hc.congr_fun ?_ |>.trans_eq ?_
  · intro n
    dsimp only [Complex.reCLM_apply]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · dsimp only [Complex.reCLM_apply]
    have hpow : ((1 - (t : ℂ)) ^ q) = (((1 - t) ^ q : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_zpow]
    rw [hpow, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, ← div_eq_mul_inv]

/-- `tsum` evaluation $\sum_{n=0}^\infty H_n^{(p, q)} t^n = \frac{\mathrm{Li}_p(t)}{(1 - t)^q}$ for
all $p, q \in \mathbb{Z}$ and real $t$ with $|t| < 1$. -/
theorem tsum_genHyperharmonic_mul_pow (p q : ℤ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, genHyperharmonic p q n * t ^ n) =
      (TauCeti.Polylog.polylog p (t : ℂ)).re / (1 - t) ^ q :=
  (hasSum_genHyperharmonic_mul_pow p q ht).tsum_eq

/-- The finite generating polynomial
$H_n^{(p, q)}(z) = \sum_{k=0}^n H_k^{(p, q)} z^k \in \mathbb{R}[X]$. -/
@[expose]
noncomputable def genHyperharmonicPoly (p q : ℤ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (genHyperharmonic p q k) * Polynomial.X ^ k

/-- Unfolding identity for `genHyperharmonicPoly`. -/
theorem genHyperharmonicPoly_def (p q : ℤ) (n : ℕ) :
    genHyperharmonicPoly p q n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (genHyperharmonic p q k) * Polynomial.X ^ k :=
  rfl

/-- Coefficient formula for `genHyperharmonicPoly`: the $k$-th coefficient is
$H_k^{(p, q)}$ for $k \le n$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_genHyperharmonicPoly (p q : ℤ) (n k : ℕ) :
    (genHyperharmonicPoly p q n).coeff k =
      if k ≤ n then genHyperharmonic p q k else 0 := by
  rw [genHyperharmonicPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Pointwise evaluation formula $H_n^{(p, q)}(z) = \sum_{k=0}^n H_k^{(p, q)} z^k$. -/
theorem eval_genHyperharmonicPoly (p q : ℤ) (n : ℕ) (z : ℝ) :
    (genHyperharmonicPoly p q n).eval z =
      ∑ k ∈ Finset.range (n + 1), genHyperharmonic p q k * z ^ k := by
  rw [genHyperharmonicPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Evaluating $H_n^{(p, q)}(z)$ at $z = 1$ yields $H_n^{(p, q + 1)}$. -/
@[simp]
theorem eval_one_genHyperharmonicPoly (p q : ℤ) (n : ℕ) :
    (genHyperharmonicPoly p q n).eval 1 = genHyperharmonic p (q + 1) n := by
  rw [eval_genHyperharmonicPoly]
  simp_rw [one_pow, mul_one]
  rw [← sum_Icc_one_eq_sum_range_of_zero (genHyperharmonic_zero_right p q),
    genHyperharmonic_add_one_mid]

/-- Complex ordinary generating function of the polynomials $H_n^{(p, q)}(z)$ for $\|t\| < 1$ and
$\|z t\| < 1$:
$\sum_{n=0}^\infty H_n^{(p, q)}(z) t^n = \frac{\mathrm{Li}_p(z t)}{(1 - t)(1 - z t)^q}$. -/
theorem hasSum_eval_genHyperharmonicPoly_mul_cpow (p q : ℤ) {z t : ℂ}
    (ht : ‖t‖ < 1) (hzt : ‖z * t‖ < 1) :
    HasSum (fun n : ℕ ↦ ((genHyperharmonicPoly p q n).eval₂ Complex.ofRealHom z) * t ^ n)
      (TauCeti.Polylog.polylog p (z * t) / ((1 - t) * (1 - z * t) ^ q)) := by
  have hfnorm :
      Summable (fun k : ℕ ↦ ‖(genHyperharmonic p q k : ℂ) * (z * t) ^ k‖) :=
    summable_norm_genHyperharmonic_mul_cpow p q hzt
  have hcauchy := hasSum_sum_range_mul_pow_of_hasSum ht (hasSum_genHyperharmonic_mul_cpow p q hzt)
    hfnorm
  rw [div_div, mul_comm ((1 - z * t) ^ q) (1 - t)] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [genHyperharmonicPoly_def, Polynomial.eval₂_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

/-- Ordinary generating function of the polynomials $H_n^{(p, q)}(z)$ for $|t| < 1$ and
$|z t| < 1$:
$\sum_{n=0}^\infty H_n^{(p, q)}(z) t^n = \frac{\mathrm{Li}_p(z t)}{(1 - t)(1 - z t)^q}$. -/
theorem hasSum_eval_genHyperharmonicPoly_mul_pow (p q : ℤ) {z t : ℝ}
    (ht : |t| < 1) (hzt : |z * t| < 1) :
    HasSum (fun n : ℕ ↦ (genHyperharmonicPoly p q n).eval z * t ^ n)
      ((TauCeti.Polylog.polylog p ((z * t : ℝ) : ℂ)).re / ((1 - t) * (1 - z * t) ^ q)) := by
  have htr : ‖t‖ < 1 := by simpa [Real.norm_eq_abs] using ht
  have hztr : ‖((z * t : ℝ) : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hzt
  have hfnorm : Summable (fun k : ℕ ↦ ‖genHyperharmonic p q k * (z * t) ^ k‖) := by
    refine (summable_norm_genHyperharmonic_mul_cpow p q hztr).congr fun k ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real]
  have hcauchy := hasSum_sum_range_mul_pow_of_hasSum htr (hasSum_genHyperharmonic_mul_pow p q hzt)
    hfnorm
  rw [div_div, mul_comm ((1 - z * t) ^ q) (1 - t)] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [eval_genHyperharmonicPoly]

private noncomputable def reductionDefect (p q : ℤ) (m : ℕ) : ℝ :=
  (q : ℝ) * genHyperharmonic p (q + 1) m -
    ((m : ℝ) + (q : ℝ)) * genHyperharmonic p q m +
    genHyperharmonic (p - 1) q m

private lemma reductionDefect_zero_right (p q : ℤ) : reductionDefect p q 0 = 0 := by
  simp [reductionDefect]

private lemma reductionDefect_zero_mid (p : ℤ) (m : ℕ) : reductionDefect p 0 m = 0 := by
  cases m with
  | zero => exact reductionDefect_zero_right p 0
  | succ m =>
    dsimp only [reductionDefect]
    rw [Int.cast_zero, zero_mul, add_zero, zero_sub, genHyperharmonic_zero_mid,
      genHyperharmonic_zero_mid]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [zpow_sub_one₀ hm1]
    field_simp [hm1]
    ring

private lemma reductionDefect_step (p q : ℤ) (m : ℕ) :
    reductionDefect p q (m + 1) - reductionDefect p q m =
      reductionDefect p (q - 1) (m + 1) := by
  dsimp only [reductionDefect]
  have h1 := genHyperharmonic_succ_right p q m
  have h2 : genHyperharmonic p q m =
      genHyperharmonic p q (m + 1) - genHyperharmonic p (q - 1) (m + 1) := by
    linarith [genHyperharmonic_sub_one_succ p q m]
  have h3 : genHyperharmonic (p - 1) q m =
      genHyperharmonic (p - 1) q (m + 1) - genHyperharmonic (p - 1) (q - 1) (m + 1) := by
    linarith [genHyperharmonic_sub_one_succ (p - 1) q m]
  have h4 : (q - 1 : ℤ) + 1 = q := by ring
  rw [h4, h1, h2, h3]
  push_cast
  ring

private lemma reductionDefect_eq_zero (p q : ℤ) (m : ℕ) : reductionDefect p q m = 0 := by
  cases q with
  | ofNat r =>
    induction r generalizing m with
    | zero => exact reductionDefect_zero_mid p m
    | succ r ih =>
      induction m with
      | zero => exact reductionDefect_zero_right p (Int.ofNat (r + 1))
      | succ m ihm =>
        have hstep := reductionDefect_step p (Int.ofNat (r + 1)) m
        have hsub : Int.ofNat (r + 1) - 1 = Int.ofNat r := by
          simp only [Int.ofNat_eq_natCast, Nat.cast_succ, add_sub_cancel_right]
        rw [hsub, ih (m + 1), ihm] at hstep
        linarith
  | negSucc d =>
    have hneg : ∀ (k m : ℕ), reductionDefect p (-(k : ℤ)) m = 0 := by
      intro k
      induction k with
      | zero => intro m; simpa using reductionDefect_zero_mid p m
      | succ k ih =>
        intro m
        cases m with
        | zero => exact reductionDefect_zero_right p (-((k + 1 : ℕ) : ℤ))
        | succ m =>
          have hstep := reductionDefect_step p (-(k : ℤ)) m
          have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hexp, ih (m + 1), ih m] at hstep
          linarith
    simpa [Int.negSucc_eq] using hneg (d + 1) m

/-- Order-reduction recurrence for generalized hyperharmonic numbers across all
$p, q \in \mathbb{Z}$ and $n \in \mathbb{N}$:
$(q - 1) H_n^{(p, q)} = (n + q - 1) H_n^{(p, q - 1)} - H_n^{(p - 1, q - 1)}$. -/
theorem genHyperharmonic_reduction (p q : ℤ) (n : ℕ) :
    ((q : ℝ) - 1) * genHyperharmonic p q n =
      ((n : ℝ) + (q : ℝ) - 1) * genHyperharmonic p (q - 1) n -
        genHyperharmonic (p - 1) (q - 1) n := by
  have h := reductionDefect_eq_zero p (q - 1) n
  dsimp only [reductionDefect] at h
  have hq : (q - 1 : ℤ) + 1 = q := by ring
  rw [hq, Int.cast_sub, Int.cast_one] at h
  linarith

/-- Differential recurrence for the generating polynomial $H_n^{(p, q)}(z)$ ($n \ge 1$):
$z \frac{d}{dz} H_n^{(p, q)}(z) = H_n^{(p - 1, q)}(z) + q z H_{n - 1}^{(p, q + 1)}(z)$. -/
theorem X_mul_derivative_genHyperharmonicPoly (p q : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X * Polynomial.derivative (genHyperharmonicPoly p q n) =
      genHyperharmonicPoly (p - 1) q n +
        Polynomial.C (q : ℝ) * Polynomial.X * genHyperharmonicPoly p (q + 1) (n - 1) := by
  ext k
  cases k with
  | zero =>
    simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_add,
      mul_assoc (Polynomial.C (q : ℝ)) Polynomial.X _, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, coeff_genHyperharmonicPoly, coeff_genHyperharmonicPoly,
      coeff_genHyperharmonicPoly]
    by_cases hkn : k + 1 ≤ n
    · have hk_pred : k ≤ n - 1 := by omega
      simp only [hkn, hk_pred, ↓reduceIte]
      have hd := reductionDefect_eq_zero p q (k + 1)
      dsimp only [reductionDefect] at hd
      rw [genHyperharmonic_succ_right] at hd
      push_cast at hd ⊢
      linarith
    · have hk_pred : ¬ k ≤ n - 1 := by omega
      simp [hkn, hk_pred]

/-- Evaluation at $z = 1$ of the derivative of $H_n^{(p, q - 2)}(z)$:
$\left.\frac{d}{dz} H_n^{(p, q - 2)}(z)\right|_{z=1} = (n + 1) H_n^{(p, q - 1)} - H_n^{(p, q)}$. -/
theorem eval_one_derivative_genHyperharmonicPoly (p q : ℤ) (n : ℕ) :
    (Polynomial.derivative (genHyperharmonicPoly p (q - 2) n)).eval 1 =
      ((n : ℝ) + 1) * genHyperharmonic p (q - 1) n - genHyperharmonic p q n := by
  have heval : ∀ m : ℕ,
      (Polynomial.derivative (genHyperharmonicPoly p (q - 2) m)).eval 1 =
        ∑ k ∈ Finset.range (m + 1), (k : ℝ) * genHyperharmonic p (q - 2) k := by
    intro m
    rw [genHyperharmonicPoly_def, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.derivative_C_mul_X_pow]
      simp [mul_comm]
  rw [heval n]
  clear heval
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := genHyperharmonic_sub_one_succ p (q - 1) n
    have h2 := genHyperharmonic_sub_one_succ p q n
    have hq2 : q - 1 - 1 = q - 2 := by ring
    rw [hq2] at h1
    rw [h1]
    push_cast
    linarith

/-- Shifted-index form at $z = 1$ for $n \ge 1$:
$\left.\frac{d}{dz} H_n^{(p, q - 2)}(z)\right|_{z=1} = n H_n^{(p, q - 1)} - H_{n - 1}^{(p, q)}$. -/
theorem eval_one_derivative_genHyperharmonicPoly_eq_mul_sub (p q : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.derivative (genHyperharmonicPoly p (q - 2) n)).eval 1 =
      (n : ℝ) * genHyperharmonic p (q - 1) n - genHyperharmonic p q (n - 1) := by
  rw [eval_one_derivative_genHyperharmonicPoly]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have h := genHyperharmonic_sub_one_succ p q m
  push_cast
  linarith

end Papers.arxiv_2006_00620
