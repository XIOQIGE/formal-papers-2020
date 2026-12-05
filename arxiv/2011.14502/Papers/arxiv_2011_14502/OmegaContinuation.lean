module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hoelscher, Eyvindur Ari Palsson,
   "Counting Restricted Partitions of Integers into Fractions: Symmetry and Modes of the
   Generating Function and a Connection to $\omega(t)$", arXiv:2011.14502,
   https://arxiv.org/abs/2011.14502. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import PaperLib.NumberTheory.LSeries.Classical
public import PaperLib.NumberTheory.SelbergDelange.PrimeFactorWeights
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2011_14502.EvenPartitions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complex Continuation of $\omega(t)$ and Zeta-Ratio Series via Normalized Sinc

This module formalizes the analytic, contour-integral, and Dirichlet-series connection between
even-numerator fraction partitions and the prime omega function $\omega(t)$ in Lean with standard
axioms from Hoelscher and Palsson (`arXiv:2011.14502`).

Starting from the normalized sinc functions $\mathrm{sinc}_{\mathbb{R}}(x) = \mathrm{sinc}(\pi x)$
and $\mathrm{sinc}_{\mathbb{C}}(z) = \mathrm{sinc}(\pi z)$ (which are entire and evaluate to the
integer indicator $\mathbf{1}_{m = 0}$ on $m \in \mathbb{Z}$), we define the auxiliary polynomial
family $\Psi_t(x) = \prod_{y=1}^{t+1} (x^2 + x - y t)$ whose positive integral roots in
$[1, t]$ count relaxed even-numerator fraction-partition solutions, and relate that root count
$R(t)$ to unit-circle contour integrals $\frac{1}{2\pi i} \oint_{|z|=1} z^{\Psi_t(x) - 1}\,dz$
and to normalized sinc sums.

We then define the continuation $\omega_{\mathbb{C}}(z)$ (and its exponential precursor and real
specialization) across $\mathbb{C}$, prove agreement with $\omega(t)$ at all positive integers
$t \ge 1$ and analyticity on open vertical strips $n < \mathrm{Re}(z) < n + 1$ away from the
branch cut, derive the Pochhammer and Gamma-quotient representations of $\Psi_t(x)$ via removable
singularity cancellation and continuity of $1 / \Gamma$, establish absolute convergence for
$s > 2$, and prove the series identity equating the resulting normalized-sinc Dirichlet series to
$\zeta(s)^2 / \zeta(2s)$.

## Main declarations

* `Papers.arxiv_2011_14502.normSincReal` and `Papers.arxiv_2011_14502.normSincComplex`:
  normalized sinc functions on $\mathbb{R}$ and $\mathbb{C}$, entireness
  (`analyticAt_normSincComplex`), and integer indicator evaluations (`normSincReal_intCast`,
  `normSincComplex_intCast`).
* `Papers.arxiv_2011_14502.psiPoly`, `Papers.arxiv_2011_14502.psiRootSet`, and
  `Papers.arxiv_2011_14502.psiRootCount`: auxiliary polynomial family $\Psi_t$ of degree
  $2t + 2$ (`psiPoly_monic`, `psiPoly_natDegree`) and its root count $R(t)$ (`psiRootCount_le`),
  with bridges to `evenBoxPartitions`, `evenFracPartitions`, and $2^{\omega(t)}$, plus the
  explicit $t = 6$ polynomial expansion (`psiPoly_six_eq`) and root verification (`psiRootSet_six`).
* `Papers.arxiv_2011_14502.circleIntegral_zpow_sub_one`,
  `Papers.arxiv_2011_14502.psiRootCount_eq_sum_circleIntegral`, and
  `Papers.arxiv_2011_14502.two_pow_omega_eq_sum_normSinc`: unit-circle contour integral and
  normalized sinc representations of $R(t) = 2^{\omega(t)}$.
* `Papers.arxiv_2011_14502.omegaExpExt`, `Papers.arxiv_2011_14502.omegaComplexExt`, and
  `Papers.arxiv_2011_14502.omegaRealExt`: complex and real continuations of $\omega(t)$,
  positive-integer evaluations (`omegaComplexExt_natCast`, `omegaRealExt_natCast`), open vertical
  strip analyticity (`analyticAt_omegaExpExt_of_mem_strip`,
  `analyticAt_omegaComplexExt_of_mem_strip`), and a non-vacuity strip witness at $z = 3/4$.
* `Papers.arxiv_2011_14502.omegaPow_two_eq_zeta_mul_sqfree`,
  `Papers.arxiv_2011_14502.LSeriesSummable_omegaPow_two`, and
  `Papers.arxiv_2011_14502.LSeries_omegaPow_two`: Dirichlet convolution and $L$-series identity
  $\sum_{n=1}^{\infty} 2^{\omega(n)} n^{-s} = \zeta(s)^2 / \zeta(2s)$ on $\mathrm{Re}(s) > 1$.
* `Papers.arxiv_2011_14502.psiPoly_eval_eq_pochhammer`,
  `Papers.arxiv_2011_14502.tendsto_gamma_quotient_psiPoly`, and
  `Papers.arxiv_2011_14502.psiPoly_eval_eq_gamma_quotient`: Pochhammer and Gamma-quotient
  representations of $\Psi_t(x)$ proved via punctured limits and analytic continuation of
  $1 / \Gamma$.
* `Papers.arxiv_2011_14502.sincGammaTerm`, `Papers.arxiv_2011_14502.summable_sincGammaTerm`,
  `Papers.arxiv_2011_14502.tsum_sincGamma_eq_zeta_sq_div`,
  `Papers.arxiv_2011_14502.tsum_pnat_sum_normSinc_gamma_eq_zeta_sq_div`, and
  `Papers.arxiv_2011_14502.tsum_pnat_sum_normSinc_pochhammer_eq_zeta_sq_div`: explicit $p$-series
  comparison bound, summability for $s > 2$, and the $\zeta(s)^2 / \zeta(2s)$ series identities.

## Source correspondence

Source file:
`Counting_Restricted_Partitions_of_Integers_into_Fractions_arxiv.tex`
(`arXiv:2011.14502`).

* Section 1, lines 337–344, Corollary 0.6: `omegaExpExt`,
  `omegaComplexExt`, `omegaRealExt`, `omegaComplexExt_natCast`, `omegaRealExt_natCast`,
  `analyticAt_omegaExpExt_of_mem_strip`, `analyticAt_omegaComplexExt_of_mem_strip`.
* Section 1, lines 346–352, Corollary 0.7: `sincGammaTerm`,
  `summable_sincGammaTerm`, `tsum_sincGamma_eq_zeta_sq_div`,
  `tsum_pnat_sum_normSinc_gamma_eq_zeta_sq_div`,
  `tsum_pnat_sum_normSinc_pochhammer_eq_zeta_sq_div`.
* Section 6.2 (proof of Corollary 0.6, lines 758–839):
  `psiPoly`, `psiRootSet`, `psiRootCount`, `eval_psiPoly_eq_zero_iff_dvd`,
  `psiRootCount_eq_evenBoxPartitions`, `psiRootCount_eq_evenFracPartitions_add_two`,
  `psiRootCount_eq_two_pow_omega`, `psiPoly_six_eq`, `psiRootSet_six`,
  `circleIntegral_zpow_sub_one`, `psiRootCount_eq_sum_circleIntegral`,
  `two_pow_omega_eq_sum_normSinc`, `two_pow_omega_eq_sum_normSincReal`, `omegaExpExt_natCast`.
* Section 6.3 (proof of Corollary 0.7, lines 841–889):
  `psiPoly_monic`, `psiPoly_natDegree`, `psiRootCount_le`, `psiPoly_eval_eq_pochhammer`,
  `tendsto_gamma_quotient_psiPoly`, `psiPoly_eval_eq_gamma_quotient`, `sincGammaTerm_le`,
  `omegaPow_two_eq_zeta_mul_sqfree`, `LSeriesSummable_omegaPow_two`, `LSeries_omegaPow_two`,
  `tsum_sincGamma_eq_zeta_sq_div`.
-/

public section

namespace Papers.arxiv_2011_14502

open scoped ArithmeticFunction.omega ArithmeticFunction.zeta LSeries.notation Real Topology

/-! ### Normalized sinc functions on `ℝ` and `ℂ` -/

/-- Normalized real sinc function `normSincReal x = Real.sinc (π * x)`. -/
@[expose] noncomputable def normSincReal (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

/-- Definitional unfolding of `normSincReal`. -/
theorem normSincReal_def (x : ℝ) :
    normSincReal x = Real.sinc (Real.pi * x) :=
  rfl

/-- Normalized complex sinc function `normSincComplex z = PaperLib.Complex.sinc (π * z)`. -/
@[expose] noncomputable def normSincComplex (z : ℂ) : ℂ :=
  PaperLib.Complex.sinc ((Real.pi : ℂ) * z)

/-- Definitional unfolding of `normSincComplex`. -/
theorem normSincComplex_def (z : ℂ) :
    normSincComplex z = PaperLib.Complex.sinc ((Real.pi : ℂ) * z) :=
  rfl

/-- At `0`, `normSincReal 0 = 1`. -/
@[simp, grind =]
theorem normSincReal_zero : normSincReal 0 = 1 := by
  rw [normSincReal_def, mul_zero, Real.sinc_zero]

/-- At `0`, `normSincComplex 0 = 1`. -/
@[simp, grind =]
theorem normSincComplex_zero : normSincComplex 0 = 1 := by
  rw [normSincComplex_def, mul_zero, PaperLib.Complex.sinc_zero]

/-- Away from `0`, `normSincReal x` equals `Real.sin (π * x) / (π * x)`. -/
theorem normSincReal_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normSincReal x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  rw [normSincReal_def, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]

/-- Away from `0`, `normSincComplex z` equals `Complex.sin (π * z) / (π * z)`. -/
theorem normSincComplex_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    normSincComplex z = Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z) := by
  rw [normSincComplex_def,
    PaperLib.Complex.sinc_of_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz)]

/-- `normSincReal` is an even function on `ℝ`. -/
@[simp]
theorem normSincReal_neg (x : ℝ) : normSincReal (-x) = normSincReal x := by
  rw [normSincReal_def, normSincReal_def, mul_neg, Real.sinc_neg]

/-- `normSincComplex` is an even function on `ℂ`. -/
@[simp]
theorem normSincComplex_neg (z : ℂ) : normSincComplex (-z) = normSincComplex z := by
  rw [normSincComplex_def, normSincComplex_def, mul_neg, PaperLib.Complex.sinc_neg]

/-- Uniform upper bound `normSincReal x ≤ 1` for all `x : ℝ`. -/
theorem normSincReal_le_one (x : ℝ) : normSincReal x ≤ 1 := by
  rw [normSincReal_def]
  exact Real.sinc_le_one (Real.pi * x)

/-- Absolute bound `|normSincReal x| ≤ 1` for all `x : ℝ`. -/
theorem abs_normSincReal_le_one (x : ℝ) : |normSincReal x| ≤ 1 := by
  rw [normSincReal_def]
  exact Real.abs_sinc_le_one (Real.pi * x)

/-- On the real axis, `normSincComplex` restricts to `normSincReal`. -/
@[simp]
theorem normSincComplex_ofReal (x : ℝ) :
    normSincComplex (x : ℂ) = (normSincReal x : ℂ) := by
  rw [normSincComplex_def, normSincReal_def, ← Complex.ofReal_mul, PaperLib.Complex.sinc_ofReal]

/-- `normSincComplex` is complex analytic at every point of `ℂ`. -/
@[fun_prop]
theorem analyticAt_normSincComplex (z : ℂ) : AnalyticAt ℂ normSincComplex z := by
  have hfun : normSincComplex = fun w : ℂ ↦ PaperLib.Complex.sinc ((Real.pi : ℂ) * w) := by
    ext w
    exact normSincComplex_def w
  rw [hfun]
  exact (PaperLib.Complex.analyticAt_sinc ((Real.pi : ℂ) * z)).comp
    (analyticAt_const.mul analyticAt_id)

/-- `normSincComplex` is complex differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_normSincComplex : Differentiable ℂ normSincComplex :=
  fun z ↦ (analyticAt_normSincComplex z).differentiableAt

/-- `normSincComplex` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_normSincComplex : Continuous normSincComplex :=
  differentiable_normSincComplex.continuous

/-- On the integers, `normSincReal` acts as the indicator of `0`. -/
theorem normSincReal_intCast (m : ℤ) :
    normSincReal (m : ℝ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [normSincReal_of_ne_zero (Int.cast_ne_zero.mpr hm), mul_comm Real.pi (m : ℝ),
      Real.sin_int_mul_pi, zero_div, ite_eq_right hm]

/-- On the integers, `normSincComplex` acts as the indicator of `0`. -/
theorem normSincComplex_intCast (m : ℤ) :
    normSincComplex (m : ℂ) = if m = 0 then 1 else 0 := by
  have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by simp
  rw [hcast, normSincComplex_ofReal, normSincReal_intCast]
  split_ifs <;> simp

/-! ### Auxiliary polynomial family `Ψ_t` and unit-circle contour integrals -/

/-- Auxiliary polynomial `Ψ_t(x) = ∏_{y=1}^{t+1} (x ^ 2 + x - y * t)` over `ℤ` encoding relaxed
even-numerator fraction partitions of `t`. -/
@[expose] noncomputable def psiPoly (t : ℕ) : Polynomial ℤ :=
  ∏ y ∈ Finset.Icc 1 (t + 1), (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((y * t : ℕ) : ℤ))

/-- Definitional unfolding of `psiPoly`. -/
theorem psiPoly_def (t : ℕ) :
    psiPoly t =
      ∏ y ∈ Finset.Icc 1 (t + 1),
        (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((y * t : ℕ) : ℤ)) :=
  rfl

/-- Evaluation of `psiPoly t` at an integer `z : ℤ`. -/
theorem eval_psiPoly (t : ℕ) (z : ℤ) :
    (psiPoly t).eval z =
      ∏ y ∈ Finset.Icc 1 (t + 1), (z ^ 2 + z - ((y * t : ℕ) : ℤ)) := by
  rw [psiPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  simp

/-- Finite set of positive integral roots `x ∈ [1, t]` of `psiPoly t`. -/
@[expose] noncomputable def psiRootSet (t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 t).filter (fun x : ℕ ↦ (psiPoly t).eval (x : ℤ) = 0)

/-- Definitional unfolding of `psiRootSet`. -/
theorem psiRootSet_def (t : ℕ) :
    psiRootSet t = (Finset.Icc 1 t).filter (fun x : ℕ ↦ (psiPoly t).eval (x : ℤ) = 0) :=
  rfl

/-- Membership characterization for `psiRootSet t`. -/
@[simp, grind =]
theorem mem_psiRootSet {t x : ℕ} :
    x ∈ psiRootSet t ↔ 1 ≤ x ∧ x ≤ t ∧ (psiPoly t).eval (x : ℤ) = 0 := by
  simp [psiRootSet_def, Finset.mem_Icc, and_assoc]

/-- Count `R(t)` of integral roots of `psiPoly t` in `[1, t]`. -/
@[expose] noncomputable def psiRootCount (t : ℕ) : ℕ :=
  (psiRootSet t).card

/-- Definitional unfolding of `psiRootCount`. -/
theorem psiRootCount_def (t : ℕ) :
    psiRootCount t = (psiRootSet t).card :=
  rfl

/-- For `0 < t` and `x ∈ [1, t]`, `psiPoly t` vanishes at `x` if and only if `t ∣ x ^ 2 + x`. -/
theorem eval_psiPoly_eq_zero_iff_dvd {t x : ℕ} (ht : 0 < t) (hx : x ∈ Finset.Icc 1 t) :
    (psiPoly t).eval (x : ℤ) = 0 ↔ t ∣ x ^ 2 + x := by
  rw [eval_psiPoly, Finset.prod_eq_zero_iff]
  have hiff :
      (∃ y ∈ Finset.Icc 1 (t + 1), (x : ℤ) ^ 2 + (x : ℤ) - ((y * t : ℕ) : ℤ) = 0) ↔
        ∃ y ∈ Finset.Icc 1 (t + 1), x ^ 2 + x = t * y := by
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    rw [sub_eq_zero]
    constructor
    · intro h
      have h' : ((x ^ 2 + x : ℕ) : ℤ) = ((t * y : ℕ) : ℤ) := by
        rw [mul_comm t y]
        push_cast
        exact h
      exact Nat.cast_injective h'
    · intro h
      have h' : ((x ^ 2 + x : ℕ) : ℤ) = ((y * t : ℕ) : ℤ) := by
        rw [mul_comm y t, h]
      push_cast at h'
      exact h'
  exact hiff.trans (exists_mem_Icc_mul_eq_iff_dvd ht hx)

/-- For `0 < t`, `psiRootSet t` coincides with `{x ∈ [1, t] | t ∣ x ^ 2 + x}`. -/
theorem psiRootSet_eq_filter_dvd {t : ℕ} (ht : 0 < t) :
    psiRootSet t = (Finset.Icc 1 t).filter (fun x ↦ t ∣ x ^ 2 + x) := by
  rw [psiRootSet_def]
  exact Finset.filter_congr fun x hx ↦ eval_psiPoly_eq_zero_iff_dvd ht hx

/-- For `0 < t`, `psiRootCount t` equals `evenBoxPartitions t`. -/
theorem psiRootCount_eq_evenBoxPartitions {t : ℕ} (ht : 0 < t) :
    psiRootCount t = evenBoxPartitions t := by
  rw [psiRootCount_def, psiRootSet_eq_filter_dvd ht, evenBoxPartitions_eq_card_dvd ht]

/-- For `t ≥ 2`, `psiRootCount t` exceeds `evenFracPartitions t` by `2`. -/
theorem psiRootCount_eq_evenFracPartitions_add_two {t : ℕ} (ht : 2 ≤ t) :
    psiRootCount t = evenFracPartitions t + 2 := by
  rw [psiRootCount_eq_evenBoxPartitions (by omega),
    evenBoxPartitions_eq_evenFracPartitions_add_two ht]

/-- For every positive integer `t`, `psiRootCount t = 2 ^ ω(t)`. -/
theorem psiRootCount_eq_two_pow_omega {t : ℕ} (ht : 0 < t) :
    psiRootCount t = 2 ^ ArithmeticFunction.cardDistinctFactors t := by
  rw [psiRootCount_eq_evenBoxPartitions ht, evenBoxPartitions_eq_two_pow_omega ht]

/-- Every factor `X ^ 2 + X - C c` of `psiPoly t` is monic of degree `2`. -/
private lemma monic_X_sq_add_X_sub_C (c : ℤ) :
    (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c).Monic := by
  rw [add_sub_assoc]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  calc
    (Polynomial.X - Polynomial.C c).degree ≤ max Polynomial.X.degree (Polynomial.C c).degree :=
      Polynomial.degree_sub_le _ _
    _ ≤ 1 := max_le Polynomial.degree_X.le (Polynomial.degree_C_le.trans zero_le_one)
    _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow]
      decide

private lemma natDegree_X_sq_add_X_sub_C (c : ℤ) :
    (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c).natDegree = 2 := by
  rw [add_sub_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h1 : (Polynomial.X - Polynomial.C c).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa using Nat.lt_succ_of_le h1

/-- For every `t : ℕ`, `psiPoly t` is monic. -/
theorem psiPoly_monic (t : ℕ) : (psiPoly t).Monic := by
  rw [psiPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun y _ ↦ monic_X_sq_add_X_sub_C _

/-- For every `t : ℕ`, `psiPoly t` has degree `2 * t + 2`. -/
theorem psiPoly_natDegree (t : ℕ) : (psiPoly t).natDegree = 2 * t + 2 := by
  rw [psiPoly_def,
    Polynomial.natDegree_prod _ _ fun y _ ↦ (monic_X_sq_add_X_sub_C _).ne_zero]
  simp_rw [natDegree_X_sq_add_X_sub_C]
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  omega

/-- Explicit degree-14 expansion of `psiPoly 6`. -/
theorem psiPoly_six_eq :
    psiPoly 6 =
      Polynomial.X ^ 14 + 7 * Polynomial.X ^ 13 - 147 * Polynomial.X ^ 12 -
        973 * Polynomial.X ^ 11 + 9107 * Polynomial.X ^ 10 + 54621 * Polynomial.X ^ 9 -
        309953 * Polynomial.X ^ 8 - 1578527 * Polynomial.X ^ 7 + 6290256 * Polynomial.X ^ 6 +
        24636024 * Polynomial.X ^ 5 - 76219920 * Polynomial.X ^ 4 -
        195456240 * Polynomial.X ^ 3 + 507586176 * Polynomial.X ^ 2 +
        609700608 * Polynomial.X - 1410877440 := by
  rw [psiPoly_def, show 6 + 1 = 7 by rfl]
  iterate 6 rw [Finset.prod_Icc_succ_top (by norm_num)]
  rw [Finset.Icc_self, Finset.prod_singleton]
  norm_num [Polynomial.C_eq_intCast]
  ring

/-- Concrete root verification for `t = 6`: the roots of `psiPoly 6` in `[1, 6]` are
`{2, 3, 5, 6}`. -/
theorem psiRootSet_six : psiRootSet 6 = {2, 3, 5, 6} := by
  rw [psiRootSet_eq_filter_dvd (by decide)]
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx1, hx6⟩, hdvd⟩
    interval_cases x <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Concrete root count for `t = 6`: `psiRootCount 6 = 4`. -/
theorem psiRootCount_six : psiRootCount 6 = 4 := by
  rw [psiRootCount_def, psiRootSet_six]
  decide

/-- At most `t` positive integers in `[1, t]` are roots of `psiPoly t`. -/
theorem psiRootCount_le (t : ℕ) : psiRootCount t ≤ t := by
  rw [psiRootCount_def, psiRootSet_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])

/-- Unit-circle contour integral evaluation of `(2πi)⁻¹ ∮_{|z|=1} z ^ (m - 1) dz` for `m : ℤ`. -/
theorem circleIntegral_zpow_sub_one (m : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, 1), z ^ (m - 1)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    have hfun : (fun z : ℂ ↦ z ^ ((0 : ℤ) - 1)) = fun z : ℂ ↦ (z - 0)⁻¹ := by
      ext z
      simp
    rw [hfun, circleIntegral.integral_sub_center_inv 0 one_ne_zero,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, ite_eq_left rfl]
  · have hm1 : m - 1 ≠ -1 := by omega
    have hfun : (fun z : ℂ ↦ z ^ (m - 1)) = fun z : ℂ ↦ (z - 0) ^ (m - 1) := by
      ext z
      simp
    rw [hfun, circleIntegral.integral_sub_zpow_of_ne hm1 0 0 1, mul_zero, ite_eq_right hm]

/-- The unit-circle contour integral `(2πi)⁻¹ ∮_{|z|=1} z ^ (m - 1) dz` agrees with
`normSincComplex (m : ℂ)` for every integer `m : ℤ`. -/
theorem circleIntegral_zpow_sub_one_eq_normSincComplex (m : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, 1), z ^ (m - 1)) =
      normSincComplex (m : ℂ) := by
  rw [circleIntegral_zpow_sub_one, normSincComplex_intCast]

/-- Unit-circle contour integral representation of the root count `psiRootCount t` for `0 < t`. -/
theorem psiRootCount_eq_sum_circleIntegral {t : ℕ} (_ht : 0 < t) :
    (psiRootCount t : ℂ) =
      ∑ x ∈ Finset.Icc 1 t,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ z in C(0, 1), z ^ ((psiPoly t).eval (x : ℤ) - 1)) := by
  rw [psiRootCount_def, psiRootSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [circleIntegral_zpow_sub_one]
  split_ifs <;> simp

/-- Equality between the unit-circle contour integral sum and the normalized complex sinc sum of
`psiPoly t`. -/
theorem sum_circleIntegral_eq_sum_normSincComplex (t : ℕ) :
    ∑ x ∈ Finset.Icc 1 t,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, 1), z ^ ((psiPoly t).eval (x : ℤ) - 1)) =
      ∑ x ∈ Finset.Icc 1 t, normSincComplex (((psiPoly t).eval (x : ℤ) : ℤ) : ℂ) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact circleIntegral_zpow_sub_one_eq_normSincComplex _

/-- Normalized complex sinc sum formula for `2 ^ ω(t)` valid for all positive integers `t`. -/
theorem two_pow_omega_eq_sum_normSinc {t : ℕ} (ht : 0 < t) :
    (2 : ℂ) ^ ArithmeticFunction.cardDistinctFactors t =
      ∑ x ∈ Finset.Icc 1 t, normSincComplex (((psiPoly t).eval (x : ℤ) : ℤ) : ℂ) := by
  have hcast : ((psiRootCount t : ℕ) : ℂ) = (2 : ℂ) ^ ArithmeticFunction.cardDistinctFactors t := by
    rw [psiRootCount_eq_two_pow_omega ht]
    push_cast
    rfl
  rw [← hcast, psiRootCount_eq_sum_circleIntegral ht, sum_circleIntegral_eq_sum_normSincComplex]

/-- Normalized real sinc sum formula for `2 ^ ω(t)` valid for all positive integers `t`. -/
theorem two_pow_omega_eq_sum_normSincReal {t : ℕ} (ht : 0 < t) :
    (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors t =
      ∑ x ∈ Finset.Icc 1 t, normSincReal (((psiPoly t).eval (x : ℤ) : ℤ) : ℝ) := by
  have hC := two_pow_omega_eq_sum_normSinc ht
  have hr :
      (∑ x ∈ Finset.Icc 1 t, normSincComplex (((psiPoly t).eval (x : ℤ) : ℤ) : ℂ)) =
        ((∑ x ∈ Finset.Icc 1 t, normSincReal (((psiPoly t).eval (x : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hre : (((psiPoly t).eval (x : ℤ) : ℤ) : ℂ) =
        ((((psiPoly t).eval (x : ℤ) : ℤ) : ℝ) : ℂ) := by
      simp
    rw [hre, normSincComplex_ofReal]
  rw [hr, show (2 : ℂ) ^ ArithmeticFunction.cardDistinctFactors t =
    (((2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors t : ℝ) : ℂ) by push_cast; rfl] at hC
  exact Complex.ofReal_injective hC

/-! ### Complex and real continuations of `ω(z)` and strip analyticity -/

private lemma finset_Icc_natCast_int (a b : ℕ) :
    Finset.Icc (a : ℤ) (b : ℤ) = (Finset.Icc a b).map Nat.castEmbedding := by
  ext z
  simp only [Finset.mem_Icc, Finset.mem_map, Nat.castEmbedding_apply]
  constructor
  · rintro ⟨haz, hzb⟩
    lift z to ℕ using le_trans (Int.natCast_nonneg a) haz
    exact ⟨z, ⟨Int.ofNat_le.mp haz, Int.ofNat_le.mp hzb⟩, rfl⟩
  · rintro ⟨n, ⟨han, hnb⟩, rfl⟩
    exact ⟨Int.ofNat_le.mpr han, Int.ofNat_le.mpr hnb⟩

/-- Exponential continuation `2 ^ ω_ext(z)` defined on `ℂ` via ceiling-truncated normalized
complex sinc sums. -/
@[expose] noncomputable def omegaExpExt (z : ℂ) : ℂ :=
  ∑ x ∈ Finset.Icc (1 : ℤ) ⌈z.re⌉,
    normSincComplex (∏ y ∈ Finset.Icc (1 : ℤ) (⌈z.re⌉ + 1), ((x : ℂ) ^ 2 + (x : ℂ) - (y : ℂ) * z))

/-- Definitional unfolding of `omegaExpExt`. -/
theorem omegaExpExt_def (z : ℂ) :
    omegaExpExt z =
      ∑ x ∈ Finset.Icc (1 : ℤ) ⌈z.re⌉,
        normSincComplex
          (∏ y ∈ Finset.Icc (1 : ℤ) (⌈z.re⌉ + 1), ((x : ℂ) ^ 2 + (x : ℂ) - (y : ℂ) * z)) :=
  rfl

/-- Complex continuation of the prime omega function `ω(z)` via `Complex.log (omegaExpExt z) /
Complex.log 2`. -/
@[expose] noncomputable def omegaComplexExt (z : ℂ) : ℂ :=
  Complex.log (omegaExpExt z) / Complex.log 2

/-- Definitional unfolding of `omegaComplexExt`. -/
theorem omegaComplexExt_def (z : ℂ) :
    omegaComplexExt z = Complex.log (omegaExpExt z) / Complex.log 2 :=
  rfl

/-- Real specialization of the prime omega continuation via `Real.logb 2`. -/
@[expose] noncomputable def omegaRealExt (r : ℝ) : ℝ :=
  Real.logb 2
    (∑ x ∈ Finset.Icc (1 : ℤ) ⌈r⌉,
      normSincReal (∏ y ∈ Finset.Icc (1 : ℤ) (⌈r⌉ + 1), ((x : ℝ) ^ 2 + (x : ℝ) - (y : ℝ) * r)))

/-- Definitional unfolding of `omegaRealExt`. -/
theorem omegaRealExt_def (r : ℝ) :
    omegaRealExt r =
      Real.logb 2
        (∑ x ∈ Finset.Icc (1 : ℤ) ⌈r⌉,
          normSincReal
            (∏ y ∈ Finset.Icc (1 : ℤ) (⌈r⌉ + 1), ((x : ℝ) ^ 2 + (x : ℝ) - (y : ℝ) * r))) :=
  rfl

/-- On the real axis, `omegaExpExt (r : ℂ)` equals the cast of the real normalized-sinc sum. -/
theorem omegaExpExt_ofReal (r : ℝ) :
    omegaExpExt (r : ℂ) =
      ((∑ x ∈ Finset.Icc (1 : ℤ) ⌈r⌉,
        normSincReal
          (∏ y ∈ Finset.Icc (1 : ℤ) (⌈r⌉ + 1), ((x : ℝ) ^ 2 + (x : ℝ) - (y : ℝ) * r)) : ℝ) :
        ℂ) := by
  rw [omegaExpExt_def, Complex.ofReal_re, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod :
      (∏ y ∈ Finset.Icc (1 : ℤ) (⌈r⌉ + 1), ((x : ℂ) ^ 2 + (x : ℂ) - (y : ℂ) * (r : ℂ))) =
        ((∏ y ∈ Finset.Icc (1 : ℤ) (⌈r⌉ + 1), ((x : ℝ) ^ 2 + (x : ℝ) - (y : ℝ) * r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    push_cast
    rfl
  rw [hprod, normSincComplex_ofReal]

/-- On positive-sum real points, `omegaComplexExt (r : ℂ)` agrees with `(omegaRealExt r : ℂ)`. -/
theorem omegaComplexExt_ofReal_of_pos {r : ℝ} (hr : 0 < (omegaExpExt (r : ℂ)).re) :
    omegaComplexExt (r : ℂ) = (omegaRealExt r : ℂ) := by
  have hre := omegaExpExt_ofReal r
  have hpos :
      0 < ∑ x ∈ Finset.Icc (1 : ℤ) ⌈r⌉,
        normSincReal
          (∏ y ∈ Finset.Icc (1 : ℤ) (⌈r⌉ + 1), ((x : ℝ) ^ 2 + (x : ℝ) - (y : ℝ) * r)) := by
    simpa [hre] using hr
  rw [omegaComplexExt_def, hre, ← Complex.ofReal_log hpos.le,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
    ← Complex.ofReal_div, omegaRealExt_def, Real.logb]

/-- At every positive integer `t`, `omegaExpExt (t : ℂ)` recovers `2 ^ ω(t)`. -/
theorem omegaExpExt_natCast {t : ℕ} (ht : 0 < t) :
    omegaExpExt (t : ℂ) = (2 : ℂ) ^ ArithmeticFunction.cardDistinctFactors t := by
  have hIcc1 : Finset.Icc (1 : ℤ) (t : ℤ) = (Finset.Icc 1 t).map Nat.castEmbedding := by
    simpa only [Nat.cast_one] using finset_Icc_natCast_int 1 t
  have hIcc2 : Finset.Icc (1 : ℤ) ((t : ℤ) + 1) = (Finset.Icc 1 (t + 1)).map Nat.castEmbedding := by
    simpa only [Nat.cast_one, Nat.cast_add] using finset_Icc_natCast_int 1 (t + 1)
  rw [omegaExpExt_def, Complex.natCast_re, Int.ceil_natCast, hIcc1, hIcc2, Finset.sum_map,
    two_pow_omega_eq_sum_normSinc ht]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_map]
  congr 1
  rw [eval_psiPoly, Int.cast_prod]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  simp only [Nat.castEmbedding_apply, Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_pow,
    Nat.cast_mul, Int.cast_mul]

/-- At every positive integer `t`, `omegaComplexExt (t : ℂ)` recovers `ω(t)`. -/
theorem omegaComplexExt_natCast {t : ℕ} (ht : 0 < t) :
    omegaComplexExt (t : ℂ) = (ArithmeticFunction.cardDistinctFactors t : ℂ) := by
  rw [omegaComplexExt_def, omegaExpExt_natCast ht]
  have h2pow :
      (2 : ℂ) ^ ArithmeticFunction.cardDistinctFactors t =
        (((2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors t : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2pow, ← Complex.ofReal_log (pow_pos (by norm_num : (0 : ℝ) < 2) _).le, Real.log_pow,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  push_cast
  have hlog2 : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  rw [mul_div_cancel_right₀ _ hlog2]

/-- At every positive integer `t`, `omegaRealExt (t : ℝ)` recovers `ω(t)`. -/
theorem omegaRealExt_natCast {t : ℕ} (ht : 0 < t) :
    omegaRealExt (t : ℝ) = (ArithmeticFunction.cardDistinctFactors t : ℝ) := by
  have hC := (omegaExpExt_ofReal (t : ℝ)).symm.trans
    (by simpa using omegaExpExt_natCast ht)
  have hR :
      (∑ x ∈ Finset.Icc (1 : ℤ) ⌈(t : ℝ)⌉,
        normSincReal
          (∏ y ∈ Finset.Icc (1 : ℤ) (⌈(t : ℝ)⌉ + 1),
            ((x : ℝ) ^ 2 + (x : ℝ) - (y : ℝ) * (t : ℝ)))) =
        (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors t := by
    refine Complex.ofReal_injective ?_
    rw [hC]
    push_cast
    rfl
  rw [omegaRealExt_def, hR, Real.logb, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- On any open vertical strip `n < Re(z) < n + 1`, `omegaExpExt` is complex analytic. -/
theorem analyticAt_omegaExpExt_of_mem_strip {z : ℂ} {n : ℤ}
    (h1 : (n : ℝ) < z.re) (h2 : z.re < (n : ℝ) + 1) :
    AnalyticAt ℂ omegaExpExt z := by
  let S : Set ℂ := { w : ℂ | (n : ℝ) < w.re ∧ w.re < (n : ℝ) + 1 }
  have hS_open : IsOpen S := by
    have hpre : S = Complex.re ⁻¹' Set.Ioo (n : ℝ) ((n : ℝ) + 1) := rfl
    rw [hpre]
    exact isOpen_Ioo.preimage Complex.continuous_re
  have hceil : ∀ w ∈ S, ⌈w.re⌉ = n + 1 := by
    intro w hw
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith [hw.1], hw.2.le⟩
  let g : ℂ → ℂ := fun w ↦
    ∑ x ∈ Finset.Icc (1 : ℤ) (n + 1),
      normSincComplex
        (∏ y ∈ Finset.Icc (1 : ℤ) (n + 1 + 1), ((x : ℂ) ^ 2 + (x : ℂ) - (y : ℂ) * w))
  have heq : omegaExpExt =ᶠ[𝓝 z] g := by
    refine Filter.eventually_of_mem (hS_open.mem_nhds ⟨h1, h2⟩) fun w hw ↦ ?_
    simp only [omegaExpExt_def, g, hceil w hw]
  have hg : AnalyticAt ℂ g z := by
    refine Finset.analyticAt_fun_sum _ fun x _ ↦ ?_
    refine (analyticAt_normSincComplex _).comp ?_
    refine Finset.analyticAt_fun_prod _ fun y _ ↦ ?_
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  exact hg.congr heq.symm

/-- On any open vertical strip `n < Re(z) < n + 1` where `omegaExpExt z` lies in the slit plane,
`omegaComplexExt` is complex analytic at `z`. -/
theorem analyticAt_omegaComplexExt_of_mem_strip {z : ℂ} {n : ℤ}
    (h1 : (n : ℝ) < z.re) (h2 : z.re < (n : ℝ) + 1) (hslit : omegaExpExt z ∈ Complex.slitPlane) :
    AnalyticAt ℂ omegaComplexExt z := by
  have hfun : omegaComplexExt = fun w ↦ Complex.log (omegaExpExt w) / Complex.log 2 := by
    ext w
    exact omegaComplexExt_def w
  rw [hfun]
  exact ((analyticAt_omegaExpExt_of_mem_strip h1 h2).clog hslit).div_const

/-- On any open unit interval `(n, n + 1)` where the inner real sinc sum is positive,
`omegaRealExt` is real analytic. -/
theorem analyticAt_omegaRealExt_of_mem_Ioo {r : ℝ} {n : ℤ}
    (h1 : (n : ℝ) < r) (h2 : r < (n : ℝ) + 1) (hpos : 0 < (omegaExpExt (r : ℂ)).re) :
    AnalyticAt ℝ omegaRealExt r := by
  have hC : AnalyticAt ℂ omegaExpExt (r : ℂ) :=
    analyticAt_omegaExpExt_of_mem_strip (by simpa using h1) (by simpa using h2)
  have hre : AnalyticAt ℝ (fun t : ℝ ↦ (omegaExpExt (t : ℂ)).re) r := hC.re_ofReal
  have hlog : AnalyticAt ℝ (fun t : ℝ ↦ Real.log (omegaExpExt (t : ℂ)).re / Real.log 2) r :=
    (hre.log hpos).div_const
  have heq :
      (fun t : ℝ ↦ Real.log (omegaExpExt (t : ℂ)).re / Real.log 2) = omegaRealExt := by
    ext t
    rw [omegaExpExt_ofReal, Complex.ofReal_re, omegaRealExt_def, Real.logb]
  rwa [heq] at hlog

/-- Non-vacuity witness inside the vertical strip `0 < Re(z) < 1`: at `z = 3 / 4`, `omegaExpExt`
takes the positive real value `normSincReal (5 / 8) > 0`. -/
theorem omegaExpExt_three_fourths_pos :
    0 < (omegaExpExt ((3 / 4 : ℝ) : ℂ)).re := by
  rw [omegaExpExt_ofReal, Complex.ofReal_re]
  have hceil : ⌈(3 / 4 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
  rw [hceil, Finset.Icc_self, Finset.sum_singleton, Int.Icc_eq_pair,
    Finset.prod_pair (by norm_num : (1 : ℤ) ≠ 1 + 1)]
  norm_num
  rw [normSincReal_def]
  exact Real.sinc_pos (by rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_pos])

/-- Analyticity witness in the strip `0 < Re(z) < 1`: `omegaComplexExt` is complex analytic at
`z = 3 / 4`. -/
theorem analyticAt_omegaComplexExt_three_fourths :
    AnalyticAt ℂ omegaComplexExt ((3 / 4 : ℝ) : ℂ) := by
  have hpos := omegaExpExt_three_fourths_pos
  have hslit : omegaExpExt ((3 / 4 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [omegaExpExt_ofReal] at hpos ⊢
    rw [Complex.ofReal_re] at hpos
    exact Complex.ofReal_mem_slitPlane.mpr hpos
  exact analyticAt_omegaComplexExt_of_mem_strip (n := 0) (by norm_num) (by norm_num) hslit

/-- Real analyticity witness in the open interval `(0, 1)`: `omegaRealExt` is real analytic at
`r = 3 / 4`. -/
theorem analyticAt_omegaRealExt_three_fourths :
    AnalyticAt ℝ omegaRealExt (3 / 4 : ℝ) :=
  analyticAt_omegaRealExt_of_mem_Ioo (n := 0) (by norm_num) (by norm_num)
    omegaExpExt_three_fourths_pos

/-! ### Dirichlet series for `2 ^ ω(n)` and Pochhammer / Gamma representations -/

/-- Dirichlet convolution identity `omegaPow 2 = ζ * sqfree` in `ArithmeticFunction ℕ`. -/
theorem omegaPow_two_eq_zeta_mul_sqfree :
    ArithmeticFunction.omegaPow (2 : ℕ) = ArithmeticFunction.zeta * ArithmeticFunction.sqfree := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_omegaPow (2 : ℕ)) _
    (ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_sqfree)]
  intro p i hp
  rcases i with _ | k
  · simp [ArithmeticFunction.omegaPow_one,
      (ArithmeticFunction.isMultiplicative_zeta.mul
        ArithmeticFunction.isMultiplicative_sqfree).map_one]
  · rw [ArithmeticFunction.omegaPow_prime_pow 2 hp (Nat.succ_ne_zero k),
      ArithmeticFunction.zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ']
    rcases k with _ | m
    · rw [Finset.sum_range_one, zero_add, pow_zero, pow_one,
        ArithmeticFunction.isMultiplicative_sqfree.map_one,
        ArithmeticFunction.sqfree_apply_prime hp]
      norm_num
    · rw [Finset.sum_range_succ']
      have hzero :
          ∑ j ∈ Finset.range (m + 1), ArithmeticFunction.sqfree (p ^ (j + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [ArithmeticFunction.sqfree_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
      rw [hzero, zero_add, pow_zero, pow_one, ArithmeticFunction.isMultiplicative_sqfree.map_one,
        ArithmeticFunction.sqfree_apply_prime hp]
      norm_num

private lemma natCoe_omegaPow_two_eq :
    ((ArithmeticFunction.omegaPow (2 : ℕ) : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) =
      ArithmeticFunction.omegaPow (2 : ℂ) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.omegaPow_apply_of_ne_zero 2 hn,
      ArithmeticFunction.omegaPow_apply_of_ne_zero (2 : ℂ) hn]
    push_cast
    rfl

private lemma omegaPow_two_complex_eq_zeta_mul_sqfree :
    ArithmeticFunction.omegaPow (2 : ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.sqfree : ArithmeticFunction ℂ) := by
  rw [← natCoe_omegaPow_two_eq, omegaPow_two_eq_zeta_mul_sqfree, ArithmeticFunction.natCoe_mul]

/-- Absolute convergence of the Dirichlet series `∑ 2 ^ ω(n) / n ^ s` for `1 < Re(s)`. -/
theorem LSeriesSummable_omegaPow_two {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(ArithmeticFunction.omegaPow (2 : ℂ)) s := by
  rw [omegaPow_two_complex_eq_zeta_mul_sqfree]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
    (ArithmeticFunction.LSeriesSummable_sqfree_iff.mpr hs)

/-- Exact evaluation of the Dirichlet series `∑ 2 ^ ω(n) / n ^ s = ζ(s) ^ 2 / ζ(2s)` for
`1 < Re(s)`. -/
theorem LSeries_omegaPow_two {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(ArithmeticFunction.omegaPow (2 : ℂ)) s =
      riemannZeta s ^ 2 / riemannZeta (2 * s) := by
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (ArithmeticFunction.zeta : ArithmeticFunction ℂ))
    (g := (ArithmeticFunction.sqfree : ArithmeticFunction ℂ))
    (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)
    (ArithmeticFunction.LSeriesSummable_sqfree_iff.mpr hs)
  rw [← omegaPow_two_complex_eq_zeta_mul_sqfree] at hmul
  have hLζ : LSeries ↗(ArithmeticFunction.zeta : ArithmeticFunction ℂ) s = riemannZeta s := by
    rw [LSeries_congr (fun {_} _ ↦ by rw [ArithmeticFunction.natCoe_apply]) s,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
  have hLsq : LSeries ↗(ArithmeticFunction.sqfree : ArithmeticFunction ℂ) s =
      riemannZeta s / riemannZeta (2 * s) := by
    rw [LSeries_congr (fun {_} _ ↦ by rw [ArithmeticFunction.natCoe_apply]) s,
      ArithmeticFunction.LSeries_sqfree hs]
  rw [hmul, hLζ, hLsq]
  ring

private lemma ascPochhammer_eval_eq_prod_range (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ Finset.range n, (a + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Pochhammer representation of `psiPoly t` evaluated at `x : ℕ` for `0 < t`. -/
theorem psiPoly_eval_eq_pochhammer {t : ℕ} (ht : 0 < t) (x : ℕ) :
    (((psiPoly t).eval (x : ℤ) : ℤ) : ℝ) =
      (-(t : ℝ)) ^ (t + 1) *
        (ascPochhammer ℝ (t + 1)).eval (-(x : ℝ) ^ 2 / (t : ℝ) - (x : ℝ) / (t : ℝ) + 1) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [ascPochhammer_eval_eq_prod_range, eval_psiPoly, Int.cast_prod]
  have hpow : (-(t : ℝ)) ^ (t + 1) = ∏ _j ∈ Finset.range (t + 1), (-(t : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_mul_distrib]
  have hIcc : Finset.Icc 1 (t + 1) = (Finset.range (t + 1)).map (addLeftEmbedding 1) := by
    ext y
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨hy1, hyt⟩
      exact ⟨y - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hIcc, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [addLeftEmbedding_apply]
  push_cast
  field_simp [ht0]
  ring

/-- Argument `1 - (x ^ 2 + x) / t` entering the Gamma quotient representation of `psiPoly t`. -/
@[expose] noncomputable def gammaArg (t x : ℕ) : ℝ :=
  -(x : ℝ) ^ 2 / (t : ℝ) - (x : ℝ) / (t : ℝ) + 1

/-- Definitional unfolding of `gammaArg`. -/
theorem gammaArg_def (t x : ℕ) :
    gammaArg t x = -(x : ℝ) ^ 2 / (t : ℝ) - (x : ℝ) / (t : ℝ) + 1 :=
  rfl

/-- For `0 < t` and `x ∈ [1, t]`, the shifted argument `gammaArg t x + t + 1` is at least `1` and
hence strictly positive. -/
theorem gammaArg_add_nat_pos {t x : ℕ} (ht : 0 < t) (hx : x ∈ Finset.Icc 1 t) :
    0 < gammaArg t x + (t : ℝ) + 1 := by
  rw [Finset.mem_Icc] at hx
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hxle : (x : ℝ) ≤ t := by exact_mod_cast hx.2
  have hxsq : (x : ℝ) ^ 2 + (x : ℝ) ≤ (t : ℝ) * ((t : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) x]
  have hdiv : ((x : ℝ) ^ 2 + (x : ℝ)) / (t : ℝ) ≤ (t : ℝ) + 1 := by
    rw [div_le_iff₀ htpos]
    nlinarith
  have halg : gammaArg t x + (t : ℝ) + 1 = (t : ℝ) + 2 - ((x : ℝ) ^ 2 + (x : ℝ)) / (t : ℝ) := by
    rw [gammaArg_def]
    ring
  linarith

/-- On a punctured neighborhood of any real number `a`, `Real.Gamma` is eventually nonzero. -/
theorem eventually_gamma_ne_zero_nhdsWithin (a : ℝ) :
    ∀ᶠ w in nhdsWithin a {a}ᶜ, Real.Gamma w ≠ 0 := by
  rw [_root_.eventually_nhdsWithin_iff]
  let N : ℕ := ⌊1 - a⌋₊ + 1
  have hIoo : ∀ᶠ w in 𝓝 a, w ∈ Set.Ioo (a - 1) (a + 1) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hne : ∀ᶠ w in 𝓝 a, ∀ m ∈ Finset.range N, -(m : ℝ) ≠ a → w ≠ -(m : ℝ) := by
    rw [Finset.eventually_all]
    intro m _
    by_cases hm : -(m : ℝ) = a
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hm).elim
    · exact (eventually_ne_nhds (Ne.symm hm)).mono fun _ hw _ ↦ hw
  refine (hIoo.and hne).mono fun w ⟨⟨hw1, _⟩, hwm⟩ hwa hΓ ↦ ?_
  obtain ⟨m, rfl⟩ := (Real.Gamma_eq_zero_iff w).mp hΓ
  have hm_lt : (m : ℝ) < (N : ℝ) := by
    have hlt1 : (m : ℝ) < 1 - a := by linarith
    have hlt2 : 1 - a < (⌊1 - a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 - a)
    have hN : (N : ℝ) = (⌊1 - a⌋₊ : ℝ) + 1 := by push_cast [N]; rfl
    linarith
  have hmN : m ∈ Finset.range N := Finset.mem_range.mpr (by exact_mod_cast hm_lt)
  exact hwm m hmN hwa rfl

private lemma gamma_add_nat_div_gamma_eq (w : ℝ) (hw : ∀ k : ℕ, w ≠ -(k : ℝ)) :
    ∀ n : ℕ, Real.Gamma (w + (n : ℝ)) / Real.Gamma w = (ascPochhammer ℝ n).eval w
  | 0 => by
    have hΓ : Real.Gamma w ≠ 0 := fun h ↦ by
      obtain ⟨k, hk⟩ := (Real.Gamma_eq_zero_iff w).mp h
      exact hw k hk
    simp [div_self hΓ]
  | n + 1 => by
    have hne : w + (n : ℝ) ≠ 0 := fun h ↦ hw n (by linarith)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, mul_div_assoc,
      gamma_add_nat_div_gamma_eq w hw n, ascPochhammer_succ_eval, mul_comm]

private lemma continuous_inv_Gamma : Continuous (fun w : ℝ ↦ (Real.Gamma w)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : ∀ m : ℕ, a ≠ -(m : ℝ)
  · have hΓ : Real.Gamma a ≠ 0 := fun h ↦ by
      obtain ⟨m, hm⟩ := (Real.Gamma_eq_zero_iff a).mp h
      exact ha m hm
    exact (Real.differentiableAt_Gamma ha).continuousAt.inv₀ hΓ
  · simp only [not_forall, not_ne_iff] at ha
    obtain ⟨m, rfl⟩ := ha
    have hΓ0 : Real.Gamma (-(m : ℝ)) = 0 := (Real.Gamma_eq_zero_iff _).mpr ⟨m, rfl⟩
    let g : ℝ → ℝ := fun w ↦
      (ascPochhammer ℝ (m + 1)).eval w / Real.Gamma (w + ((m + 1 : ℕ) : ℝ))
    have hshift_eq : -(m : ℝ) + ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    have hΓ1_ne : Real.Gamma (-(m : ℝ) + ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
      rw [hshift_eq, Real.Gamma_one]
      exact one_ne_zero
    have hshift_ne : ∀ k : ℕ, -(m : ℝ) + ((m + 1 : ℕ) : ℝ) ≠ -(k : ℝ) := by
      intro k hk
      rw [hshift_eq] at hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hg_cont : ContinuousAt g (-(m : ℝ)) := by
      refine ContinuousAt.div (Polynomial.continuous _).continuousAt ?_ hΓ1_ne
      exact ContinuousAt.comp (g := Real.Gamma) (f := fun w : ℝ ↦ w + ((m + 1 : ℕ) : ℝ))
        (Real.differentiableAt_Gamma hshift_ne).continuousAt
        (continuous_id.add continuous_const).continuousAt
    have hg0 : g (-(m : ℝ)) = 0 := by
      dsimp only [g]
      rw [ascPochhammer_eval_eq_prod_range,
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) (by ring), zero_div]
    have hev_pos : ∀ᶠ w in nhdsWithin (-(m : ℝ)) {-(m : ℝ)}ᶜ,
        0 < w + ((m + 1 : ℕ) : ℝ) := by
      have hIoo : ∀ᶠ w in 𝓝 (-(m : ℝ)), w ∈ Set.Ioo (-(m : ℝ) - 1) (-(m : ℝ) + 1) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      exact eventually_nhdsWithin_of_eventually_nhds <| hIoo.mono fun w ⟨hw1, _⟩ ↦ by
        push_cast; linarith
    have hev : (fun w : ℝ ↦ (Real.Gamma w)⁻¹) =ᶠ[nhdsWithin (-(m : ℝ)) {-(m : ℝ)}ᶜ] g := by
      refine ((eventually_gamma_ne_zero_nhdsWithin (-(m : ℝ))).and hev_pos).mono
        fun w ⟨hΓw, hpos⟩ ↦ ?_
      have hne : ∀ k : ℕ, w ≠ -(k : ℝ) := fun k hk ↦
        hΓw ((Real.Gamma_eq_zero_iff w).mpr ⟨k, hk⟩)
      have hΓs : Real.Gamma (w + ((m + 1 : ℕ) : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
      dsimp only [g]
      rw [← gamma_add_nat_div_gamma_eq w hne (m + 1), div_right_comm, div_self hΓs, one_div]
    have h_within :
        Filter.Tendsto (fun w : ℝ ↦ (Real.Gamma w)⁻¹)
          (nhdsWithin (-(m : ℝ)) {-(m : ℝ)}ᶜ) (𝓝 0) := by
      have ht : Filter.Tendsto g (nhdsWithin (-(m : ℝ)) {-(m : ℝ)}ᶜ) (𝓝 (g (-(m : ℝ)))) :=
        (hg_cont.continuousWithinAt (s := {-(m : ℝ)}ᶜ)).tendsto
      rw [hg0] at ht
      exact ht.congr' hev.symm
    rw [ContinuousAt, hΓ0, inv_zero, Filter.tendsto_def]
    intro s hs
    have hmem : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
    have hfilt : ∀ᶠ w in 𝓝 (-(m : ℝ)), w ≠ -(m : ℝ) → (Real.Gamma w)⁻¹ ∈ s := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        _root_.eventually_nhdsWithin_iff.mp (Filter.tendsto_def.mp h_within s hs)
    exact hfilt.mono fun w hw ↦ by
      by_cases hwa : w = -(m : ℝ)
      · subst hwa
        simpa [hΓ0] using hmem
      · exact hw hwa

/-- Punctured removable-singularity limit establishing that the Gamma quotient approaches
`psiPoly t` evaluated at `x` without relying on pole division conventions. -/
theorem tendsto_gamma_quotient_psiPoly {t x : ℕ} (ht : 0 < t) (_hx : x ∈ Finset.Icc 1 t) :
    Filter.Tendsto
      (fun w : ℝ ↦ ((-(t : ℝ)) ^ (t + 1) * Real.Gamma (w + (t : ℝ) + 1)) / Real.Gamma w)
      (nhdsWithin (gammaArg t x) {gammaArg t x}ᶜ)
      (nhds (((psiPoly t).eval (x : ℤ) : ℤ) : ℝ)) := by
  have hev :
      (fun w : ℝ ↦ ((-(t : ℝ)) ^ (t + 1) * Real.Gamma (w + (t : ℝ) + 1)) / Real.Gamma w) =ᶠ[
        nhdsWithin (gammaArg t x) {gammaArg t x}ᶜ]
        fun w : ℝ ↦ (-(t : ℝ)) ^ (t + 1) * (ascPochhammer ℝ (t + 1)).eval w := by
    refine (eventually_gamma_ne_zero_nhdsWithin (gammaArg t x)).mono fun w hw ↦ ?_
    have hne : ∀ k : ℕ, w ≠ -(k : ℝ) := fun k hk ↦
      hw ((Real.Gamma_eq_zero_iff w).mpr ⟨k, hk⟩)
    dsimp only
    rw [mul_div_assoc, show w + (t : ℝ) + 1 = w + ((t + 1 : ℕ) : ℝ) by push_cast; ring,
      gamma_add_nat_div_gamma_eq w hne (t + 1)]
  have hcont :
      Filter.Tendsto (fun w : ℝ ↦ (-(t : ℝ)) ^ (t + 1) * (ascPochhammer ℝ (t + 1)).eval w)
        (nhdsWithin (gammaArg t x) {gammaArg t x}ᶜ)
        (nhds ((-(t : ℝ)) ^ (t + 1) * (ascPochhammer ℝ (t + 1)).eval (gammaArg t x))) :=
    ((continuous_const.mul (Polynomial.continuous _)).continuousAt.continuousWithinAt).tendsto
  rw [psiPoly_eval_eq_pochhammer ht x, ← gammaArg_def]
  exact hcont.congr' hev.symm

/-- Gamma-quotient formula for `psiPoly t` evaluated at `x ∈ [1, t]`, deduced from continuity of
the reciprocal Gamma function and uniqueness of limits on the punctured neighborhood. -/
theorem psiPoly_eval_eq_gamma_quotient {t x : ℕ} (ht : 0 < t) (hx : x ∈ Finset.Icc 1 t) :
    ((-(t : ℝ)) ^ (t + 1) *
      Real.Gamma (-(x : ℝ) ^ 2 / (t : ℝ) - (x : ℝ) / (t : ℝ) + (t : ℝ) + 2)) /
        Real.Gamma (-(x : ℝ) ^ 2 / (t : ℝ) - (x : ℝ) / (t : ℝ) + 1) =
      (((psiPoly t).eval (x : ℤ) : ℤ) : ℝ) := by
  let F : ℝ → ℝ := fun w ↦
    ((-(t : ℝ)) ^ (t + 1) * Real.Gamma (w + (t : ℝ) + 1)) / Real.Gamma w
  have hshift_pos : 0 < gammaArg t x + (t : ℝ) + 1 := gammaArg_add_nat_pos ht hx
  have hΓ_ne : ∀ m : ℕ, gammaArg t x + (t : ℝ) + 1 ≠ -(m : ℝ) := fun m hm ↦ by
    have hm_le : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith
  have hcont_add : Continuous fun w : ℝ ↦ w + (t : ℝ) + 1 :=
    (continuous_id.add continuous_const).add continuous_const
  have hΓ_cont : ContinuousAt (fun w : ℝ ↦ Real.Gamma (w + (t : ℝ) + 1)) (gammaArg t x) :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun w : ℝ ↦ w + (t : ℝ) + 1)
      (Real.differentiableAt_Gamma hΓ_ne).continuousAt hcont_add.continuousAt
  have hinv_cont : ContinuousAt (fun w : ℝ ↦ (Real.Gamma w)⁻¹) (gammaArg t x) :=
    continuous_inv_Gamma.continuousAt
  have hF_cont : ContinuousAt F (gammaArg t x) := by
    have hF_eq : F = fun w : ℝ ↦
        ((-(t : ℝ)) ^ (t + 1) * Real.Gamma (w + (t : ℝ) + 1)) * (Real.Gamma w)⁻¹ := by
      ext w
      exact div_eq_mul_inv _ _
    rw [hF_eq]
    exact (continuousAt_const.mul hΓ_cont).mul hinv_cont
  have h_eq : F (gammaArg t x) = (((psiPoly t).eval (x : ℤ) : ℤ) : ℝ) :=
    tendsto_nhds_unique (hF_cont.continuousWithinAt (s := {gammaArg t x}ᶜ)).tendsto
      (tendsto_gamma_quotient_psiPoly ht hx)
  have harg :
      gammaArg t x + (t : ℝ) + 1 =
        -(x : ℝ) ^ 2 / (t : ℝ) - (x : ℝ) / (t : ℝ) + (t : ℝ) + 2 := by
    rw [gammaArg_def]
    ring
  dsimp only [F] at h_eq
  rw [harg, gammaArg_def] at h_eq
  exact h_eq

/-! ### Summability and zeta-ratio series identity -/

/-- The `t`-th term (`t : ℕ+`) of the normalized-sinc Gamma Dirichlet series. -/
@[expose] noncomputable def sincGammaTerm (s : ℝ) (t : ℕ+) : ℝ :=
  (∑ x ∈ Finset.Icc 1 (t : ℕ),
    normSincReal
      (((-((t : ℕ) : ℝ)) ^ ((t : ℕ) + 1) *
        Real.Gamma
          (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + ((t : ℕ) : ℝ) + 2)) /
        Real.Gamma (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + 1))) /
    ((t : ℕ) : ℝ) ^ s

/-- Definitional unfolding of `sincGammaTerm`. -/
theorem sincGammaTerm_def (s : ℝ) (t : ℕ+) :
    sincGammaTerm s t =
      (∑ x ∈ Finset.Icc 1 (t : ℕ),
        normSincReal
          (((-((t : ℕ) : ℝ)) ^ ((t : ℕ) + 1) *
            Real.Gamma
              (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + ((t : ℕ) : ℝ) + 2)) /
            Real.Gamma (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + 1))) /
        ((t : ℕ) : ℝ) ^ s :=
  rfl

/-- Evaluation of `sincGammaTerm s t` as `2 ^ ω(t) / t ^ s`. -/
theorem sincGammaTerm_eq_two_pow_omega_div (s : ℝ) (t : ℕ+) :
    sincGammaTerm s t =
      (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors (t : ℕ) / ((t : ℕ) : ℝ) ^ s := by
  rw [sincGammaTerm_def]
  congr 1
  rw [two_pow_omega_eq_sum_normSincReal t.pos]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [psiPoly_eval_eq_gamma_quotient t.pos hx]

/-- Nonnegativity of every term `sincGammaTerm s t`. -/
theorem sincGammaTerm_nonneg (s : ℝ) (t : ℕ+) : 0 ≤ sincGammaTerm s t := by
  rw [sincGammaTerm_eq_two_pow_omega_div]
  positivity

/-- Explicit `p`-series comparison bound `sincGammaTerm s t ≤ t ^ (1 - s)` for every `t : ℕ+`. -/
theorem sincGammaTerm_le {s : ℝ} (t : ℕ+) :
    sincGammaTerm s t ≤ ((t : ℕ) : ℝ) ^ (1 - s) := by
  have htpos : (0 : ℝ) < ((t : ℕ) : ℝ) := Nat.cast_pos.mpr t.pos
  rw [sincGammaTerm_def]
  have hsum :
      (∑ x ∈ Finset.Icc 1 (t : ℕ),
        normSincReal
          (((-((t : ℕ) : ℝ)) ^ ((t : ℕ) + 1) *
            Real.Gamma
              (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + ((t : ℕ) : ℝ) + 2)) /
            Real.Gamma (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + 1))) ≤
        ((t : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ Finset.Icc 1 (t : ℕ), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ normSincReal_le_one _
      _ = ((t : ℕ) : ℝ) := by
        simp [Nat.card_Icc]
  calc
    _ ≤ ((t : ℕ) : ℝ) / ((t : ℕ) : ℝ) ^ s :=
      div_le_div_of_nonneg_right hsum (Real.rpow_nonneg htpos.le s)
    _ = ((t : ℕ) : ℝ) ^ (1 - s) := by
      rw [Real.rpow_sub htpos, Real.rpow_one]

/-- Absolute convergence of `∑' t : ℕ+, sincGammaTerm s t` for real `s > 2`. -/
theorem summable_sincGammaTerm {s : ℝ} (hs : 2 < s) :
    Summable (sincGammaTerm s) := by
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (1 - s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hpnat : Summable (fun t : ℕ+ ↦ ((t : ℕ) : ℝ) ^ (1 - s)) :=
    hnat.comp_injective PNat.coe_injective
  exact hpnat.of_nonneg_of_le (sincGammaTerm_nonneg s) (fun t ↦ sincGammaTerm_le t)

/-- Evaluation of `∑' t : ℕ+, sincGammaTerm s t` as `ζ(s) ^ 2 / ζ(2s)` for real `s > 2`. -/
theorem tsum_sincGamma_eq_zeta_sq_div {s : ℝ} (hs : 2 < s) :
    ((∑' t : ℕ+, sincGammaTerm s t : ℝ) : ℂ) =
      riemannZeta (s : ℂ) ^ 2 / riemannZeta (2 * (s : ℂ)) := by
  have hsum_c :
      ((∑' t : ℕ+, sincGammaTerm s t : ℝ) : ℂ) =
        ∑' t : ℕ+, (sincGammaTerm s t : ℂ) := by
    have h := (summable_sincGammaTerm hs).hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    exact h.tsum_eq.symm
  have hterm :
      (fun t : ℕ+ ↦ (sincGammaTerm s t : ℂ)) =
        fun t : ℕ+ ↦ LSeries.term ↗(ArithmeticFunction.omegaPow (2 : ℂ)) (s : ℂ) (t : ℕ) := by
    ext t
    rw [sincGammaTerm_eq_two_pow_omega_div, LSeries.term_of_ne_zero t.ne_zero,
      ArithmeticFunction.omegaPow_apply_of_ne_zero (2 : ℂ) t.ne_zero]
    rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [hsum_c, hterm, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
  exact LSeries_omegaPow_two (by simpa using (by linarith : (1 : ℝ) < s))

/-- Series identity equating the normalized-sinc Gamma Dirichlet series over `t : ℕ+` to
`ζ(s) ^ 2 / ζ(2s)` for all real `s > 2`. -/
theorem tsum_pnat_sum_normSinc_gamma_eq_zeta_sq_div {s : ℝ} (hs : 2 < s) :
    ((∑' t : ℕ+,
      (∑ x ∈ Finset.Icc 1 (t : ℕ),
        normSincReal
          (((-((t : ℕ) : ℝ)) ^ ((t : ℕ) + 1) *
            Real.Gamma
              (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + ((t : ℕ) : ℝ) + 2)) /
            Real.Gamma (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + 1))) /
        ((t : ℕ) : ℝ) ^ s : ℝ) : ℂ) =
      riemannZeta (s : ℂ) ^ 2 / riemannZeta (2 * (s : ℂ)) :=
  tsum_sincGamma_eq_zeta_sq_div hs

/-- Pochhammer form of the zeta-ratio series identity over `t : ℕ+` for all real `s > 2`. -/
theorem tsum_pnat_sum_normSinc_pochhammer_eq_zeta_sq_div {s : ℝ} (hs : 2 < s) :
    ((∑' t : ℕ+,
      (∑ x ∈ Finset.Icc 1 (t : ℕ),
        normSincReal
          ((-((t : ℕ) : ℝ)) ^ ((t : ℕ) + 1) *
            (ascPochhammer ℝ ((t : ℕ) + 1)).eval
              (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + 1))) /
        ((t : ℕ) : ℝ) ^ s : ℝ) : ℂ) =
      riemannZeta (s : ℂ) ^ 2 / riemannZeta (2 * (s : ℂ)) := by
  have heq :
      (∑' t : ℕ+,
        (∑ x ∈ Finset.Icc 1 (t : ℕ),
          normSincReal
            ((-((t : ℕ) : ℝ)) ^ ((t : ℕ) + 1) *
              (ascPochhammer ℝ ((t : ℕ) + 1)).eval
                (-(x : ℝ) ^ 2 / ((t : ℕ) : ℝ) - (x : ℝ) / ((t : ℕ) : ℝ) + 1))) /
          ((t : ℕ) : ℝ) ^ s) =
        ∑' t : ℕ+, sincGammaTerm s t := by
    refine tsum_congr fun t ↦ ?_
    rw [sincGammaTerm_def]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← psiPoly_eval_eq_pochhammer t.pos x, psiPoly_eval_eq_gamma_quotient t.pos hx]
  rw [heq]
  exact tsum_sincGamma_eq_zeta_sq_div hs

end Papers.arxiv_2011_14502
