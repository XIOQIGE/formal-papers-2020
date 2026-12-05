module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Mező, "An integral representation
   for the Lambert W function", arXiv:2012.02480 (v2), https://arxiv.org/abs/2012.02480v2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import PaperLib.Analysis.SpecialFunctions.LambertWSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2012_02480.NuttallBouwkamp

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral Representation for the Principal Lambert $W$ Function and the $\Omega$ Constant

This module formalizes the Lambert $W$ Maclaurin expansion, the Kalugin--Jeffrey--Corless / Mező
integral representation for the principal branch $W_0(x)$, its holomorphic continuation to the cut
complex plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$, its extension to the full real domain
$[-e^{-1}, \infty)$ including the branch point $x = -e^{-1}$, and the resulting integral formula
for the $\Omega = W_0(1)$ constant from István Mező, *An integral representation for the Lambert
$W$ function*, `arXiv:2012.02480v2`:
$$W_0(x) = \frac{1}{\pi} \int_0^\pi \log\left(1 + x \frac{\sin t}{t} e^{t \cot t}\right) dt
  \quad (x \ge -e^{-1}),$$
$$\Omega = W_0(1) =
  \frac{1}{\pi} \int_0^\pi \log\left(1 + \frac{\sin t}{t} e^{t \cot t}\right) dt.$$

Starting from the integer specialization of the Nuttall--Bouwkamp integral
(`nuttall_bouwkamp_integral_nat`) and the Maclaurin series of `Real.lambertW` on
$|x| < 1 / e$, we first prove the integral representation for $|x| < 1 / e$ by termwise series
integration via Lebesgue dominated convergence. To establish the identity outside the radius of
convergence of the Taylor series (including $x = 1$ for the $\Omega$ constant), we introduce the
complex integral `complexLambertWIntegral` on `lambertWCutPlane`
($\mathbb{C} \setminus (-\infty, -e^{-1}]$), prove its analyticity via parametric differentiation
under the integral sign, deduce the functional equation $I(z) e^{I(z)} = z$ across the cut plane
by the identity principle for analytic functions, match the real integral with `Real.lambertW` on
$(-e^{-1}, \infty)$, and pass to the branch point $x = -e^{-1}$ by monotone convergence.

## Main declarations

* `Papers.arxiv_2012_02480.summable_lambertW_taylor`,
  `Papers.arxiv_2012_02480.hasSum_lambertW_taylor`,
  `Papers.arxiv_2012_02480.lambertW_eq_tsum_taylor`: Maclaurin series
  $W_0(x) = \sum_{n=0}^\infty \frac{(-(n+1))^n}{(n+1)!} x^{n+1}$ for $|x| < 1 / e$.
* `Papers.arxiv_2012_02480.nuttall_bouwkamp_term_eq_taylor_term`,
  `Papers.arxiv_2012_02480.lambertW_eq_integral_kernel_of_abs_lt`,
  `Papers.arxiv_2012_02480.lambertW_eq_integral_of_abs_lt`: termwise Nuttall--Bouwkamp
  evaluation and series proof of the integral representation on $|x| < 1 / e$.
* `Papers.arxiv_2012_02480.lambertWCutPlane`,
  `Papers.arxiv_2012_02480.complexLambertWIntegral`,
  `Papers.arxiv_2012_02480.isOpen_lambertWCutPlane`,
  `Papers.arxiv_2012_02480.isPreconnected_lambertWCutPlane`,
  `Papers.arxiv_2012_02480.analyticOnNhd_complexLambertWIntegral`,
  `Papers.arxiv_2012_02480.complexLambertWIntegral_mul_exp`,
  `Papers.arxiv_2012_02480.complexLambertWIntegral_ofReal`: holomorphic continuation and
  functional equation $I(z) e^{I(z)} = z$ on $\mathbb{C} \setminus (-\infty, -e^{-1}]$.
* `Papers.arxiv_2012_02480.intervalIntegrable_log_one_add_mul_kernel`,
  `Papers.arxiv_2012_02480.intervalIntegrable_log_one_add_mul`,
  `Papers.arxiv_2012_02480.lambertW_eq_integral_kernel`,
  `Papers.arxiv_2012_02480.lambertW_eq_integral`: interval integrability and the integral
  representation for `Real.lambertW` across the full real branch domain $x \ge -e^{-1}$.
* `Papers.arxiv_2012_02480.omegaConstant`,
  `Papers.arxiv_2012_02480.omegaConstant_mul_exp`,
  `Papers.arxiv_2012_02480.omegaConstant_pos`,
  `Papers.arxiv_2012_02480.omegaConstant_lt_one`,
  `Papers.arxiv_2012_02480.intervalIntegrable_log_one_add`,
  `Papers.arxiv_2012_02480.lambertW_one_eq_integral`,
  `Papers.arxiv_2012_02480.omegaConstant_eq_integral`: the $\Omega = W_0(1)$ constant and its
  integral representation.
* `Papers.arxiv_2012_02480.lambertW_quarter_taylor_and_integral`,
  `Papers.arxiv_2012_02480.lambertW_exp_one_integral`,
  `Papers.arxiv_2012_02480.lambertW_neg_exp_neg_one_integral`,
  `Papers.arxiv_2012_02480.complexLambertWIntegral_I_mul_exp`,
  `Papers.arxiv_2012_02480.exists_neg_integrand_of_lt_neg_exp_neg_one`: concrete special-value
  witnesses and sharpness of the real domain threshold $x \ge -e^{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2012.02480v2`):
  - : `summable_lambertW_taylor`, `hasSum_lambertW_taylor`,
    `lambertW_eq_tsum_taylor`.
  - Section 2 series proof and complex continuation discussion:
    `nuttall_bouwkamp_term_eq_taylor_term`, `lambertW_eq_integral_kernel_of_abs_lt`,
    `lambertW_eq_integral_of_abs_lt`, `lambertWCutPlane`, `complexLambertWIntegral`,
    `analyticOnNhd_complexLambertWIntegral`, `complexLambertWIntegral_mul_exp`,
    `complexLambertWIntegral_ofReal`.
  - : `intervalIntegrable_log_one_add_mul_kernel`,
    `intervalIntegrable_log_one_add_mul`, `lambertW_eq_integral_kernel`, `lambertW_eq_integral`.
  - : `omegaConstant`, `omegaConstant_def`, `omegaConstant_mul_exp`,
    `omegaConstant_pos`, `omegaConstant_lt_one`, `intervalIntegrable_log_one_add`,
    `lambertW_one_eq_integral`, `omegaConstant_eq_integral`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_02480

/-! ### 1. Maclaurin series of `Real.lambertW` on `|x| < 1 / e` -/

private lemma one_div_exp_one_eq_exp_neg_one : 1 / Real.exp 1 = Real.exp (-1) := by
  rw [one_div, Real.exp_neg]

private lemma exp_one_mul_exp_neg_one : Real.exp 1 * Real.exp (-1) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma abs_lt_exp_neg_one_of_abs_lt_one_div {x : ℝ} (hx : |x| < 1 / Real.exp 1) :
    |x| < Real.exp (-1) := by
  rwa [one_div_exp_one_eq_exp_neg_one] at hx

/-- For $|x| < 1 / e$, the shifted Maclaurin series
$\sum_{n=0}^\infty \frac{(-(n+1))^n}{(n+1)!} x^{n+1}$ of `Real.lambertW` is summable. -/
theorem summable_lambertW_taylor {x : ℝ} (hx : |x| < 1 / Real.exp 1) :
    Summable (fun n : ℕ ↦ ((-(n + 1 : ℝ)) ^ n / ((n + 1).factorial : ℝ)) * x ^ (n + 1)) := by
  have hsum := (summable_nat_add_iff 1).mpr
    (Real.summable_lambertWSeriesTerm (abs_lt_exp_neg_one_of_abs_lt_one_div hx))
  exact hsum.congr (fun n ↦ Real.lambertWSeriesTerm_succ n x)

/-- Maclaurin expansion of the principal Lambert $W$ branch on $|x| < 1 / e$:
`HasSum` form of $W_0(x) = \sum_{n=1}^\infty \frac{(-n)^{n-1}}{n!} x^n$. -/
theorem hasSum_lambertW_taylor {x : ℝ} (hx : |x| < 1 / Real.exp 1) :
    HasSum (fun n : ℕ ↦ ((-(n + 1 : ℝ)) ^ n / ((n + 1).factorial : ℝ)) * x ^ (n + 1))
      (Real.lambertW x) := by
  have h0 : HasSum (fun m : ℕ ↦ Real.lambertWSeriesTerm m x)
      (Real.lambertW x + ∑ i ∈ Finset.range 1, Real.lambertWSeriesTerm i x) := by
    simpa [Finset.sum_range_one, Real.lambertWSeriesTerm_zero] using
      Real.hasSum_lambertWSeriesTerm (abs_lt_exp_neg_one_of_abs_lt_one_div hx)
  have hshift := (hasSum_nat_add_iff (f := fun m : ℕ ↦ Real.lambertWSeriesTerm m x) 1).mpr h0
  exact hshift.congr_fun (fun n ↦ (Real.lambertWSeriesTerm_succ n x).symm)

/-- Maclaurin series representation of the principal Lambert $W$ branch for $|x| < 1 / e$:
$$W_0(x) = \sum_{n=0}^\infty \frac{(-(n+1))^n}{(n+1)!} x^{n+1}.$$ -/
theorem lambertW_eq_tsum_taylor {x : ℝ} (hx : |x| < 1 / Real.exp 1) :
    Real.lambertW x =
      ∑' n : ℕ, ((-(n + 1 : ℝ)) ^ n / ((n + 1).factorial : ℝ)) * x ^ (n + 1) :=
  (hasSum_lambertW_taylor hx).tsum_eq.symm

/-! ### 2. Termwise Nuttall--Bouwkamp integration on `|x| < 1 / e` -/

private lemma ae_mem_Ioo_of_mem_uIoc :
    ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 Real.pi → t ∈ Ioo 0 Real.pi := by
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ Real.pi := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht_ne ht_mem
  rw [uIoc_of_le Real.pi_pos.le] at ht_mem
  exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩

private lemma mul_kernel_eq_expanded (x t : ℝ) :
    x * (Real.sin t / t) * Real.exp (t * Real.cot t) = x * nuttallBouwkampKernel t := by
  rw [nuttallBouwkampKernel_def, mul_assoc]

/-- Termwise identity linking the $(n + 1)$-st Nuttall--Bouwkamp moment to the $(n + 1)$-st
coefficient of the Lambert $W$ Maclaurin series:
$$\frac{(-1)^n x^{n+1}}{n + 1} \int_0^\pi K(t)^{n+1} \, dt
  = \pi \frac{(-(n+1))^n}{(n+1)!} x^{n+1}.$$ -/
theorem nuttall_bouwkamp_term_eq_taylor_term (n : ℕ) (x : ℝ) :
    ((-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1 : ℝ)) *
        (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ (n + 1)) =
      Real.pi * (((-(n + 1 : ℝ)) ^ n / ((n + 1).factorial : ℝ)) * x ^ (n + 1)) := by
  rw [nuttall_bouwkamp_integral_nat (n + 1)]
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  have hneg_pow : (-(n + 1 : ℝ)) ^ n = (-1 : ℝ) ^ n * (n + 1 : ℝ) ^ n := by
    rw [show -(n + 1 : ℝ) = (-1 : ℝ) * (n + 1 : ℝ) by ring, mul_pow]
  rw [hcast, pow_succ (n + 1 : ℝ) n, hneg_pow]
  field_simp [hn1_pos.ne', hfac_pos.ne']

private lemma hasSum_log_one_add_of_abs_lt_one {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * u ^ (n + 1) / (n + 1 : ℝ)) (Real.log (1 + u)) := by
  have h1 : |-u| < 1 := by simpa only [abs_neg] using hu
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one h1).neg
  rw [neg_neg, sub_neg_eq_add] at hlog
  refine hlog.congr_fun (fun n ↦ ?_)
  have hpow : (-u) ^ (n + 1) = -((-1 : ℝ) ^ n * u ^ (n + 1)) := by
    rw [show -u = (-1 : ℝ) * u by ring, mul_pow, pow_succ (-1 : ℝ) n]
    ring
  rw [hpow]
  ring

/-- Integral representation of `Real.lambertW` in terms of `nuttallBouwkampKernel` inside the
Maclaurin convergence disk $|x| < 1 / e$. -/
theorem lambertW_eq_integral_kernel_of_abs_lt {x : ℝ} (hx : |x| < 1 / Real.exp 1) :
    Real.lambertW x =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t) := by
  let r : ℝ := |x| * Real.exp 1
  have hr_nonneg : 0 ≤ r := mul_nonneg (abs_nonneg x) (Real.exp_pos 1).le
  have hr_lt_one : r < 1 := by
    have hmul := mul_lt_mul_of_pos_right hx (Real.exp_pos 1)
    rwa [one_div_mul_cancel (Real.exp_pos 1).ne'] at hmul
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ((-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1 : ℝ)) * nuttallBouwkampKernel t ^ (n + 1)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (uIoc 0 Real.pi)) := by
    intro n
    have hint := (intervalIntegrable_nuttallBouwkampKernel_pow (n + 1)).const_mul
      ((-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1 : ℝ))
    rw [uIoc_of_le Real.pi_pos.le]
    exact hint.1.aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 Real.pi → ‖F n t‖ ≤ r ^ (n + 1) := by
    intro n
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht_imp ht_mem
    have ht : t ∈ Ioo 0 Real.pi := ht_imp ht_mem
    have hK_pos : 0 < nuttallBouwkampKernel t := nuttallBouwkampKernel_pos ht
    have hK_le : nuttallBouwkampKernel t ≤ Real.exp 1 := (nuttallBouwkampKernel_lt_exp_one ht).le
    have hu_le : |x * nuttallBouwkampKernel t| ≤ r := by
      rw [abs_mul, abs_of_pos hK_pos]
      exact mul_le_mul_of_nonneg_left hK_le (abs_nonneg x)
    have hn1_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hF_eq : F n t = (-1 : ℝ) ^ n * (x * nuttallBouwkampKernel t) ^ (n + 1) / (n + 1 : ℝ) := by
      dsimp only [F]
      rw [mul_pow]
      ring
    rw [hF_eq, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
    calc |x * nuttallBouwkampKernel t| ^ (n + 1) / (n + 1 : ℝ)
        ≤ |x * nuttallBouwkampKernel t| ^ (n + 1) / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) zero_lt_one hn1_ge
      _ = |x * nuttallBouwkampKernel t| ^ (n + 1) := div_one _
      _ ≤ r ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hu_le (n + 1)
  have h_summable : Summable (fun n : ℕ ↦ r ^ (n + 1)) := by
    rw [summable_nat_add_iff 1]
    exact summable_geometric_of_lt_one hr_nonneg hr_lt_one
  have h_lim : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 Real.pi →
      HasSum (fun n : ℕ ↦ F n t) (Real.log (1 + x * nuttallBouwkampKernel t)) := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht_imp ht_mem
    have ht : t ∈ Ioo 0 Real.pi := ht_imp ht_mem
    have hK_pos : 0 < nuttallBouwkampKernel t := nuttallBouwkampKernel_pos ht
    have hK_lt : nuttallBouwkampKernel t < Real.exp 1 := nuttallBouwkampKernel_lt_exp_one ht
    have hu_lt : |x * nuttallBouwkampKernel t| < 1 := by
      rw [abs_mul, abs_of_pos hK_pos]
      calc |x| * nuttallBouwkampKernel t ≤ |x| * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hK_lt.le (abs_nonneg x)
        _ < 1 := hr_lt_one
    refine (hasSum_log_one_add_of_abs_lt_one hu_lt).congr_fun (fun n ↦ ?_)
    dsimp only [F]
    rw [mul_pow]
    ring
  have h_int_sum : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..Real.pi, F n t)
      (∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ r ^ (n + 1)) hF_meas h_bound
      (Eventually.of_forall fun _ _ ↦ h_summable) intervalIntegrable_const h_lim
  have h_taylor_sum : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..Real.pi, F n t)
      (Real.pi * Real.lambertW x) := by
    refine ((hasSum_lambertW_taylor hx).mul_left Real.pi).congr_fun (fun n ↦ ?_)
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, nuttall_bouwkamp_term_eq_taylor_term]
  have heq : (∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t)) =
      Real.pi * Real.lambertW x :=
    h_int_sum.unique h_taylor_sum
  rw [heq]
  field_simp [Real.pi_ne_zero]

/-- Expanded-kernel integral representation of `Real.lambertW` on $|x| < 1 / e$. -/
theorem lambertW_eq_integral_of_abs_lt {x : ℝ} (hx : |x| < 1 / Real.exp 1) :
    Real.lambertW x =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        Real.log (1 + x * (Real.sin t / t) * Real.exp (t * Real.cot t)) := by
  simp_rw [mul_kernel_eq_expanded]
  exact lambertW_eq_integral_kernel_of_abs_lt hx

/-! ### 3. Holomorphic continuation on the cut complex plane -/

/-- The cut complex plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$ on which the principal branch
integral representation defines a single-valued holomorphic function. -/
def lambertWCutPlane : Set ℂ :=
  {z : ℂ | z.im ≠ 0 ∨ -Real.exp (-1) < z.re}

/-- Definitional unfolding of `lambertWCutPlane`. -/
theorem lambertWCutPlane_def :
    lambertWCutPlane = {z : ℂ | z.im ≠ 0 ∨ -Real.exp (-1) < z.re} := by
  rfl

/-- Membership characterization for `lambertWCutPlane`. -/
@[simp, grind =]
theorem mem_lambertWCutPlane_iff {z : ℂ} :
    z ∈ lambertWCutPlane ↔ z.im ≠ 0 ∨ -Real.exp (-1) < z.re :=
  Iff.rfl

/-- A real number $x$ coerced to $\mathbb{C}$ lies in `lambertWCutPlane` if and only if
$-e^{-1} < x$. -/
theorem ofReal_mem_lambertWCutPlane_iff {x : ℝ} :
    (x : ℂ) ∈ lambertWCutPlane ↔ -Real.exp (-1) < x := by
  simp [mem_lambertWCutPlane_iff]

/-- The complex integral representation
$$I(z) = \frac{1}{\pi} \int_0^\pi \log\bigl(1 + z K(t)\bigr) \, dt$$
extending `Real.lambertW` to `lambertWCutPlane`. -/
def complexLambertWIntegral (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) *
    ∫ t in (0 : ℝ)..Real.pi, Complex.log (1 + z * (nuttallBouwkampKernel t : ℂ))

/-- Definitional unfolding of `complexLambertWIntegral`. -/
theorem complexLambertWIntegral_def (z : ℂ) :
    complexLambertWIntegral z =
      (1 / (Real.pi : ℂ)) *
        ∫ t in (0 : ℝ)..Real.pi, Complex.log (1 + z * (nuttallBouwkampKernel t : ℂ)) := by
  rfl

/-- At $z = 0$, `complexLambertWIntegral 0 = 0`. -/
@[simp, grind =]
theorem complexLambertWIntegral_zero : complexLambertWIntegral 0 = 0 := by
  simp [complexLambertWIntegral_def]

/-- The cut plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$ is open in $\mathbb{C}$. -/
theorem isOpen_lambertWCutPlane : IsOpen lambertWCutPlane := by
  rw [lambertWCutPlane_def]
  exact (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma starConvex_lambertWCutPlane : StarConvex ℝ (1 : ℂ) lambertWCutPlane := by
  intro z hz a b ha hb hab
  rw [mem_lambertWCutPlane_iff] at hz ⊢
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · right
    have ha1 : a = 1 := by linarith
    subst ha1
    simp [neg_lt_zero.mpr hexp_pos, zero_lt_one.trans']
  · rcases hz with hzim | hzre
    · left
      have him : (a • (1 : ℂ) + b • z).im = b * z.im := by simp
      rw [him]
      exact mul_ne_zero hb_pos.ne' hzim
    · right
      have hre : (a • (1 : ℂ) + b • z).re = a + b * z.re := by simp
      rw [hre]
      have h1 : -a * Real.exp (-1) ≤ a := by nlinarith
      have h2 : -b * Real.exp (-1) < b * z.re := by nlinarith
      have hsum : -(a + b) * Real.exp (-1) < a + b * z.re := by linarith
      rwa [hab, neg_one_mul] at hsum

/-- The cut plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$ is preconnected. -/
theorem isPreconnected_lambertWCutPlane : IsPreconnected lambertWCutPlane := by
  have h1 : (1 : ℂ) ∈ lambertWCutPlane := by
    rw [mem_lambertWCutPlane_iff]
    right
    simp [neg_lt_zero.mpr (Real.exp_pos (-1)), zero_lt_one.trans']
  exact (starConvex_lambertWCutPlane.isPathConnected h1).isConnected.isPreconnected

private lemma abs_log_le_of_Icc {x c C : ℝ} (hc : 0 < c) (hx_lo : c ≤ x) (hx_hi : x ≤ C) :
    |Real.log x| ≤ max |Real.log c| |Real.log C| := by
  have h1 : Real.log c ≤ Real.log x := Real.log_le_log hc hx_lo
  have h2 : Real.log x ≤ Real.log C := Real.log_le_log (hc.trans_le hx_lo) hx_hi
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
     by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩

private lemma one_add_mul_ge_min_of_gt {r u : ℝ} (hu_pos : 0 < u) (hu_lt : u < Real.exp 1) :
    min 1 (1 + Real.exp 1 * r) ≤ 1 + u * r := by
  rcases le_or_gt 0 r with hr | hr
  · exact (min_le_left _ _).trans (by nlinarith)
  · have hmul : Real.exp 1 * r < u * r := mul_lt_mul_of_neg_right hu_lt hr
    exact (min_le_right _ _).trans (by linarith)

private lemma min_one_add_exp_mul_pos {r : ℝ} (hr : -Real.exp (-1) < r) :
    0 < min 1 (1 + Real.exp 1 * r) := by
  refine lt_min zero_lt_one ?_
  have hmul : -1 < Real.exp 1 * r := by
    calc -1 = -(Real.exp 1 * Real.exp (-1)) := by rw [exp_one_mul_exp_neg_one]
      _ = Real.exp 1 * (-Real.exp (-1)) := by ring
      _ < Real.exp 1 * r := mul_lt_mul_of_pos_left hr (Real.exp_pos 1)
  linarith

private lemma one_add_mul_kernel_mem_slitPlane {z : ℂ} (hz : z ∈ lambertWCutPlane)
    {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    1 + z * (nuttallBouwkampKernel t : ℂ) ∈ Complex.slitPlane := by
  have hu_pos : 0 < nuttallBouwkampKernel t := nuttallBouwkampKernel_pos ht
  have hu_lt : nuttallBouwkampKernel t < Real.exp 1 := nuttallBouwkampKernel_lt_exp_one ht
  rw [Complex.mem_slitPlane_iff]
  rcases mem_lambertWCutPlane_iff.mp hz with hzim | hzre
  · right
    have him : (1 + z * (nuttallBouwkampKernel t : ℂ)).im = nuttallBouwkampKernel t * z.im := by
      simp [mul_comm]
    rw [him]
    exact mul_ne_zero hu_pos.ne' hzim
  · left
    have hre : (1 + z * (nuttallBouwkampKernel t : ℂ)).re = 1 + nuttallBouwkampKernel t * z.re := by
      simp [mul_comm]
    rw [hre]
    exact (min_one_add_exp_mul_pos hzre).trans_le (one_add_mul_ge_min_of_gt hu_pos hu_lt)

private lemma continuousOn_clog_one_add_mul_kernel {z : ℂ} (hz : z ∈ lambertWCutPlane) :
    ContinuousOn (fun t : ℝ ↦ Complex.log (1 + z * (nuttallBouwkampKernel t : ℂ)))
      (Ioo 0 Real.pi) := by
  intro t ht
  have hk : ContinuousWithinAt (fun s : ℝ ↦ (nuttallBouwkampKernel s : ℂ)) (Ioo 0 Real.pi) t :=
    Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (continuousOn_nuttallBouwkampKernel t ht)
  have hinner : ContinuousWithinAt
      (fun s : ℝ ↦ 1 + z * (nuttallBouwkampKernel s : ℂ)) (Ioo 0 Real.pi) t :=
    continuousWithinAt_const.add (hk.const_mul z)
  exact (Complex.differentiableAt_log
    (one_add_mul_kernel_mem_slitPlane hz ht)).continuousAt.tendsto.comp hinner

private lemma norm_one_add_mul_ge {z : ℂ} {u : ℝ} (hu : 0 ≤ u) :
    min (1 / 2) (|z.im| / (2 * (‖z‖ + 1))) ≤ ‖1 + z * (u : ℂ)‖ := by
  let u₀ : ℝ := 1 / (2 * (‖z‖ + 1))
  have hden_pos : 0 < 2 * (‖z‖ + 1) := by positivity
  rcases le_or_gt u u₀ with hu_le | hu_gt
  · have hzu : ‖z * (u : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
      have h1 : ‖z‖ * u ≤ (‖z‖ + 1) * u₀ :=
        mul_le_mul (by linarith) hu_le hu (by positivity)
      have h2 : (‖z‖ + 1) * u₀ = 1 / 2 := by
        dsimp only [u₀]
        field_simp [hden_pos.ne']
      linarith
    have hrev : 1 - ‖z * (u : ℂ)‖ ≤ ‖1 + z * (u : ℂ)‖ := by
      have htri := norm_sub_le (1 + z * (u : ℂ)) (z * (u : ℂ))
      rw [add_sub_cancel_right, norm_one] at htri
      linarith
    exact (min_le_left _ _).trans (by linarith)
  · have him_eq : |(1 + z * (u : ℂ)).im| = u * |z.im| := by
      have h : (1 + z * (u : ℂ)).im = u * z.im := by simp [mul_comm]
      rw [h, abs_mul, abs_of_nonneg hu]
    have him_le : |(1 + z * (u : ℂ)).im| ≤ ‖1 + z * (u : ℂ)‖ :=
      Complex.abs_im_le_norm _
    have hprod : |z.im| / (2 * (‖z‖ + 1)) ≤ u * |z.im| := by
      have h1 : u₀ * |z.im| ≤ u * |z.im| :=
        mul_le_mul_of_nonneg_right hu_gt.le (abs_nonneg _)
      simpa only [u₀, one_div, inv_mul_eq_div] using h1
    exact (min_le_right _ _).trans (hprod.trans (him_eq ▸ him_le))

/-- For every $z \in \mathbb{C} \setminus (-\infty, -e^{-1}]$, the integrand
$t \mapsto \log(1 + z K(t))$ is interval integrable on $[0, \pi]$. -/
theorem intervalIntegrable_clog_one_add_mul_kernel {z : ℂ} (hz : z ∈ lambertWCutPlane) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.log (1 + z * (nuttallBouwkampKernel t : ℂ)))
      volume 0 Real.pi := by
  let c : ℝ :=
    if h : z.im ≠ 0 then min (1 / 2) (|z.im| / (2 * (‖z‖ + 1)))
    else min 1 (1 + Real.exp 1 * z.re)
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with h
    · exact lt_min (by norm_num) (div_pos (abs_pos.mpr h) (by positivity))
    · rcases mem_lambertWCutPlane_iff.mp hz with hzim | hzre
      · exact absurd hzim h
      · exact min_one_add_exp_mul_pos hzre
  let C : ℝ := 1 + ‖z‖ * Real.exp 1
  let M : ℝ := max |Real.log c| |Real.log C| + Real.pi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioo 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp intervalIntegrable_const
  refine hconst.mono'
    ((continuousOn_clog_one_add_mul_kernel hz).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  set u : ℝ := nuttallBouwkampKernel t
  have hu_pos : 0 < u := nuttallBouwkampKernel_pos ht
  have hu_lt : u < Real.exp 1 := nuttallBouwkampKernel_lt_exp_one ht
  set w : ℂ := 1 + z * (u : ℂ)
  have hw_lo : c ≤ ‖w‖ := by
    dsimp only [c]
    split_ifs with h
    · exact norm_one_add_mul_ge hu_pos.le
    · rcases mem_lambertWCutPlane_iff.mp hz with hzim | hzre
      · exact absurd hzim h
      · have hre_eq : w.re = 1 + u * z.re := by simp [w, mul_comm]
        have hre_ge : min 1 (1 + Real.exp 1 * z.re) ≤ w.re := by
          rw [hre_eq]
          exact one_add_mul_ge_min_of_gt hu_pos hu_lt
        exact hre_ge.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_hi : ‖w‖ ≤ C := by
    calc ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖z * (u : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖z‖ * u := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      _ ≤ 1 + ‖z‖ * Real.exp 1 := by gcongr
  have hlog_bound : |Real.log ‖w‖| ≤ max |Real.log c| |Real.log C| :=
    abs_log_le_of_Icc hc_pos hw_lo hw_hi
  have harg_bound : |w.arg| ≤ Real.pi := Complex.abs_arg_le_pi w
  calc ‖Complex.log w‖
      = ‖((Real.log ‖w‖ : ℝ) : ℂ) + (w.arg : ℂ) * Complex.I‖ := by
        rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
    _ ≤ ‖((Real.log ‖w‖ : ℝ) : ℂ)‖ + ‖(w.arg : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖w‖| + |w.arg| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ max |Real.log c| |Real.log C| + Real.pi := add_le_add hlog_bound harg_bound

/-- The complex integral representation `complexLambertWIntegral` is complex-differentiable on
`lambertWCutPlane`. -/
theorem differentiableOn_complexLambertWIntegral :
    DifferentiableOn ℂ complexLambertWIntegral lambertWCutPlane := by
  intro z₀ hz₀
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.log (1 + z * (nuttallBouwkampKernel t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (nuttallBouwkampKernel t : ℂ) / (1 + z * (nuttallBouwkampKernel t : ℂ))
  have hexists_ball : ∃ δ > 0, ∃ M : ℝ,
      Metric.ball z₀ δ ⊆ lambertWCutPlane ∧
      ∀ t ∈ Ioo 0 Real.pi, ∀ z ∈ Metric.ball z₀ δ, ‖F' z t‖ ≤ M := by
    rcases mem_lambertWCutPlane_iff.mp hz₀ with hzim | hzre
    · let δ : ℝ := |z₀.im| / 2
      have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hzim)
      have hzim_ball : ∀ z ∈ Metric.ball z₀ δ, δ < |z.im| := by
        intro z hz
        have hdist : ‖z - z₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        have him_le : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
        have him_diff : |z.im - z₀.im| < δ := him_le.trans_lt hdist
        have htri := abs_sub_abs_le_abs_sub z₀.im z.im
        rw [abs_sub_comm] at htri
        dsimp only [δ] at him_diff ⊢
        linarith
      refine ⟨δ, hδ_pos, 2 / |z₀.im|, fun z hz ↦
        mem_lambertWCutPlane_iff.mpr (Or.inl (abs_pos.mp (hδ_pos.trans (hzim_ball z hz)))), ?_⟩
      intro t ht z hz
      have hu_pos : 0 < nuttallBouwkampKernel t := nuttallBouwkampKernel_pos ht
      have hden_ge : nuttallBouwkampKernel t * δ ≤
          ‖1 + z * (nuttallBouwkampKernel t : ℂ)‖ := by
        have him_eq : |(1 + z * (nuttallBouwkampKernel t : ℂ)).im| =
            nuttallBouwkampKernel t * |z.im| := by
          have h : (1 + z * (nuttallBouwkampKernel t : ℂ)).im =
              nuttallBouwkampKernel t * z.im := by simp [mul_comm]
          rw [h, abs_mul, abs_of_pos hu_pos]
        calc nuttallBouwkampKernel t * δ
            ≤ nuttallBouwkampKernel t * |z.im| :=
              mul_le_mul_of_nonneg_left (hzim_ball z hz).le hu_pos.le
          _ = |(1 + z * (nuttallBouwkampKernel t : ℂ)).im| := him_eq.symm
          _ ≤ ‖1 + z * (nuttallBouwkampKernel t : ℂ)‖ := Complex.abs_im_le_norm _
      dsimp only [F']
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc nuttallBouwkampKernel t / ‖1 + z * (nuttallBouwkampKernel t : ℂ)‖
          ≤ nuttallBouwkampKernel t / (nuttallBouwkampKernel t * δ) :=
            div_le_div_of_nonneg_left hu_pos.le (mul_pos hu_pos hδ_pos) hden_ge
        _ = 2 / |z₀.im| := by dsimp only [δ]; field_simp [hu_pos.ne', (abs_pos.mpr hzim).ne']
    · let δ : ℝ := (z₀.re + Real.exp (-1)) / 2
      have hδ_pos : 0 < δ := half_pos (by linarith)
      let c₀ : ℝ := min 1 (Real.exp 1 * δ)
      have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (mul_pos (Real.exp_pos 1) hδ_pos)
      have hzre_ball : ∀ z ∈ Metric.ball z₀ δ, -Real.exp (-1) + δ < z.re := by
        intro z hz
        have hdist : ‖z - z₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
        have hre_diff : |z.re - z₀.re| < δ := hre_le.trans_lt hdist
        rw [abs_lt] at hre_diff
        dsimp only [δ] at hre_diff ⊢
        linarith
      refine ⟨δ, hδ_pos, Real.exp 1 / c₀, fun z hz ↦
        mem_lambertWCutPlane_iff.mpr (Or.inr (by linarith [hzre_ball z hz])), ?_⟩
      intro t ht z hz
      have hu_pos : 0 < nuttallBouwkampKernel t := nuttallBouwkampKernel_pos ht
      have hu_lt : nuttallBouwkampKernel t < Real.exp 1 := nuttallBouwkampKernel_lt_exp_one ht
      have hzre_gt : -Real.exp (-1) + δ < z.re := hzre_ball z hz
      have hc₀_eq : min 1 (1 + Real.exp 1 * (-Real.exp (-1) + δ)) = c₀ := by
        dsimp only [c₀]
        congr 1
        calc 1 + Real.exp 1 * (-Real.exp (-1) + δ)
            = 1 - Real.exp 1 * Real.exp (-1) + Real.exp 1 * δ := by ring
          _ = Real.exp 1 * δ := by rw [exp_one_mul_exp_neg_one]; ring
      have hden_ge : c₀ ≤ ‖1 + z * (nuttallBouwkampKernel t : ℂ)‖ := by
        have hre_eq : (1 + z * (nuttallBouwkampKernel t : ℂ)).re =
            1 + nuttallBouwkampKernel t * z.re := by simp [mul_comm]
        have h1 : c₀ ≤ 1 + nuttallBouwkampKernel t * (-Real.exp (-1) + δ) := by
          rw [← hc₀_eq]
          exact one_add_mul_ge_min_of_gt hu_pos hu_lt
        have h2 : 1 + nuttallBouwkampKernel t * (-Real.exp (-1) + δ) ≤
            1 + nuttallBouwkampKernel t * z.re := by nlinarith
        exact (h1.trans h2).trans (hre_eq ▸ (le_abs_self _).trans (Complex.abs_re_le_norm _))
      dsimp only [F']
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc nuttallBouwkampKernel t / ‖1 + z * (nuttallBouwkampKernel t : ℂ)‖
          ≤ Real.exp 1 / ‖1 + z * (nuttallBouwkampKernel t : ℂ)‖ :=
            div_le_div_of_nonneg_right hu_lt.le (norm_nonneg _)
        _ ≤ Real.exp 1 / c₀ :=
            div_le_div_of_nonneg_left (Real.exp_pos 1).le hc₀_pos hden_ge
  obtain ⟨δ, hδ_pos, M, hB_sub, hB_bound⟩ := hexists_ball
  let B : Set ℂ := Metric.ball z₀ δ
  have hB_nhds : B ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ_pos
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (uIoc 0 Real.pi)) := by
    filter_upwards [hB_nhds] with z hz
    rw [uIoc_of_le Real.pi_pos.le]
    exact (intervalIntegrable_clog_one_add_mul_kernel (hB_sub hz)).1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 Real.pi)) := by
    rw [uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcont : ContinuousOn (F' z₀) (Ioo 0 Real.pi) := by
      intro t ht
      have hk : ContinuousWithinAt (fun s : ℝ ↦ (nuttallBouwkampKernel s : ℂ)) (Ioo 0 Real.pi) t :=
        Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousOn_nuttallBouwkampKernel t ht)
      have hden_ne : 1 + z₀ * (nuttallBouwkampKernel t : ℂ) ≠ 0 :=
        Complex.slitPlane_ne_zero (one_add_mul_kernel_mem_slitPlane hz₀ ht)
      exact hk.div (continuousWithinAt_const.add (hk.const_mul z₀)) hden_ne
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_bound_ae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 Real.pi → ∀ z ∈ B, ‖F' z t‖ ≤ M := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht_imp ht_mem z hz
    exact hB_bound t (ht_imp ht_mem) z hz
  have h_diff_ae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 Real.pi →
      ∀ z ∈ B, HasDerivAt (fun w : ℂ ↦ F w t) (F' z t) z := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc] with t ht_imp ht_mem z hz
    have ht : t ∈ Ioo 0 Real.pi := ht_imp ht_mem
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + w * (nuttallBouwkampKernel t : ℂ))
        (nuttallBouwkampKernel t : ℂ) z := by
      simpa using ((hasDerivAt_id z).mul_const (nuttallBouwkampKernel t : ℂ)).const_add (1 : ℂ)
    exact hlin.clog (one_add_mul_kernel_mem_slitPlane (hB_sub hz) ht)
  have hderiv_int : HasDerivAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..Real.pi, F z t)
      (∫ t in (0 : ℝ)..Real.pi, F' z₀ t) z₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M) hB_nhds hF_meas
      (intervalIntegrable_clog_one_add_mul_kernel hz₀) hF'_meas
      h_bound_ae intervalIntegrable_const h_diff_ae).2
  have hderiv_full : HasDerivAt complexLambertWIntegral
      ((1 / (Real.pi : ℂ)) * ∫ t in (0 : ℝ)..Real.pi, F' z₀ t) z₀ := by
    have hfun : complexLambertWIntegral =
        fun z : ℂ ↦ (1 / (Real.pi : ℂ)) * ∫ t in (0 : ℝ)..Real.pi, F z t :=
      funext complexLambertWIntegral_def
    rw [hfun]
    exact hderiv_int.const_mul (1 / (Real.pi : ℂ))
  exact hderiv_full.differentiableAt.differentiableWithinAt

/-- The complex integral representation `complexLambertWIntegral` is analytic on neighborhoods
throughout the cut plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$. -/
theorem analyticOnNhd_complexLambertWIntegral :
    AnalyticOnNhd ℂ complexLambertWIntegral lambertWCutPlane :=
  differentiableOn_complexLambertWIntegral.analyticOnNhd isOpen_lambertWCutPlane

/-- The complex integral representation `complexLambertWIntegral` is continuous on
`lambertWCutPlane`. -/
theorem continuousOn_complexLambertWIntegral :
    ContinuousOn complexLambertWIntegral lambertWCutPlane :=
  differentiableOn_complexLambertWIntegral.continuousOn

/-- For every real $x > -e^{-1}$, the real integrand $t \mapsto \log(1 + x K(t))$ is interval
integrable on $[0, \pi]$. -/
theorem intervalIntegrable_log_one_add_mul_kernel_of_gt {x : ℝ} (hx : -Real.exp (-1) < x) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 + x * nuttallBouwkampKernel t))
      volume 0 Real.pi := by
  let c : ℝ := min 1 (1 + Real.exp 1 * x)
  have hc_pos : 0 < c := min_one_add_exp_mul_pos hx
  let C : ℝ := 1 + max 0 x * Real.exp 1
  let M : ℝ := max |Real.log c| |Real.log C|
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + x * nuttallBouwkampKernel t))
      (Ioo 0 Real.pi) := by
    intro t ht
    have hpos : 0 < 1 + x * nuttallBouwkampKernel t := by
      rw [mul_comm x]
      exact hc_pos.trans_le
        (one_add_mul_ge_min_of_gt (nuttallBouwkampKernel_pos ht)
          (nuttallBouwkampKernel_lt_exp_one ht))
    have hinner : ContinuousWithinAt
        (fun s : ℝ ↦ 1 + x * nuttallBouwkampKernel s) (Ioo 0 Real.pi) t :=
      continuousWithinAt_const.add ((continuousOn_nuttallBouwkampKernel t ht).const_mul x)
    exact (Real.continuousAt_log hpos.ne').tendsto.comp hinner
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioo 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp intervalIntegrable_const
  refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hu_pos : 0 < nuttallBouwkampKernel t := nuttallBouwkampKernel_pos ht
  have hu_lt : nuttallBouwkampKernel t < Real.exp 1 := nuttallBouwkampKernel_lt_exp_one ht
  have hlo : c ≤ 1 + x * nuttallBouwkampKernel t := by
    rw [mul_comm x]
    exact one_add_mul_ge_min_of_gt hu_pos hu_lt
  have hhi : 1 + x * nuttallBouwkampKernel t ≤ C := by
    dsimp only [C]
    have h1 : x * nuttallBouwkampKernel t ≤ max 0 x * nuttallBouwkampKernel t :=
      mul_le_mul_of_nonneg_right (le_max_right 0 x) hu_pos.le
    have h2 : max 0 x * nuttallBouwkampKernel t ≤ max 0 x * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hu_lt.le (le_max_left 0 x)
    linarith
  rw [Real.norm_eq_abs]
  exact abs_log_le_of_Icc hc_pos hlo hhi

/-- On the real half-line $(-e^{-1}, \infty)$, `complexLambertWIntegral (x : ℂ)` coincides with the
coerced real interval integral. -/
theorem complexLambertWIntegral_ofReal_of_gt {x : ℝ} (hx : -Real.exp (-1) < x) :
    complexLambertWIntegral (x : ℂ) =
      (((1 / Real.pi) *
        ∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t) : ℝ) : ℂ) := by
  rw [complexLambertWIntegral_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    ← intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)
  have hc_pos : 0 < min 1 (1 + Real.exp 1 * x) := min_one_add_exp_mul_pos hx
  have hpos : 0 < 1 + x * nuttallBouwkampKernel t := by
    rw [mul_comm x]
    exact hc_pos.trans_le
      (one_add_mul_ge_min_of_gt (nuttallBouwkampKernel_pos ht)
        (nuttallBouwkampKernel_lt_exp_one ht))
  rw [show (1 : ℂ) + (x : ℂ) * (nuttallBouwkampKernel t : ℂ) =
      ((1 + x * nuttallBouwkampKernel t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log hpos.le]

/-- **Complex functional equation on the cut plane**: for every
$z \in \mathbb{C} \setminus (-\infty, -e^{-1}]$,
$$I(z) e^{I(z)} = z.$$ -/
theorem complexLambertWIntegral_mul_exp {z : ℂ} (hz : z ∈ lambertWCutPlane) :
    complexLambertWIntegral z * Complex.exp (complexLambertWIntegral z) = z := by
  let G : ℂ → ℂ := fun w ↦
    complexLambertWIntegral w * Complex.exp (complexLambertWIntegral w) - w
  have hG_diff : DifferentiableOn ℂ G lambertWCutPlane :=
    (differentiableOn_complexLambertWIntegral.mul
      (Complex.differentiable_exp.comp_differentiableOn
        differentiableOn_complexLambertWIntegral)).sub differentiableOn_id
  have hG_ana : AnalyticOnNhd ℂ G lambertWCutPlane :=
    hG_diff.analyticOnNhd isOpen_lambertWCutPlane
  have h0_mem : (0 : ℂ) ∈ lambertWCutPlane := by
    rw [mem_lambertWCutPlane_iff]
    right
    simpa using neg_lt_zero.mpr (Real.exp_pos (-1))
  have h_closure : (0 : ℂ) ∈ closure ({w : ℂ | G w = 0} \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min (ε / 2) (1 / (2 * Real.exp 1))
    have hx_pos : 0 < x := lt_min (half_pos hε) (by positivity)
    have hx_lt : |x| < 1 / Real.exp 1 := by
      rw [abs_of_pos hx_pos]
      have hle : x ≤ 1 / (2 * Real.exp 1) := min_le_right _ _
      have hlt : 1 / (2 * Real.exp 1) < 1 / Real.exp 1 :=
        one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
      exact hle.trans_lt hlt
    have hx_gt : -Real.exp (-1) < x :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).trans hx_pos
    have hGx : G (x : ℂ) = 0 := by
      dsimp only [G]
      rw [complexLambertWIntegral_ofReal_of_gt hx_gt, ← lambertW_eq_integral_kernel_of_abs_lt hx_lt,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Real.lambertW_mul_exp hx_gt.le, sub_self]
    refine ⟨(x : ℂ), ⟨hGx, ?_⟩, ?_⟩
    · intro h_eq
      exact hx_pos.ne' (Complex.ofReal_eq_zero.mp h_eq)
    · rw [Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hzero : EqOn G (fun _ ↦ 0) lambertWCutPlane :=
    hG_ana.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
      isPreconnected_lambertWCutPlane h0_mem h_closure
  exact sub_eq_zero.mp (hzero hz)

/-- Integral representation of `Real.lambertW` on the open half-line $(-e^{-1}, \infty)$. -/
theorem lambertW_eq_integral_kernel_of_gt {x : ℝ} (hx : -Real.exp (-1) < x) :
    Real.lambertW x =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t) := by
  rcases lt_or_ge x 0 with hx_neg | hx_nonneg
  · have habs : |x| < 1 / Real.exp 1 := by
      rw [abs_of_neg hx_neg, one_div_exp_one_eq_exp_neg_one]
      linarith
    exact lambertW_eq_integral_kernel_of_abs_lt habs
  · set I : ℝ :=
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t)
    have hI_nonneg : 0 ≤ I := by
      dsimp only [I]
      refine mul_nonneg (by positivity) ?_
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_nonneg measurableSet_Ioo (fun t ht ↦ ?_)
      refine Real.log_nonneg ?_
      have hmul : 0 ≤ x * nuttallBouwkampKernel t :=
        mul_nonneg hx_nonneg (nuttallBouwkampKernel_pos ht).le
      linarith
    have hfeq_c := complexLambertWIntegral_mul_exp (ofReal_mem_lambertWCutPlane_iff.mpr hx)
    rw [complexLambertWIntegral_ofReal_of_gt hx] at hfeq_c
    change (I : ℂ) * Complex.exp (I : ℂ) = (x : ℂ) at hfeq_c
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul] at hfeq_c
    have hfeq : I * Real.exp I = x := Complex.ofReal_inj.mp hfeq_c
    exact (Real.lambertW_eq_iff hx.le (by linarith)).mpr hfeq

/-- For every real $x > -e^{-1}$, `complexLambertWIntegral (x : ℂ) = (Real.lambertW x : ℂ)`. -/
theorem complexLambertWIntegral_ofReal {x : ℝ} (hx : -Real.exp (-1) < x) :
    complexLambertWIntegral (x : ℂ) = (Real.lambertW x : ℂ) := by
  rw [complexLambertWIntegral_ofReal_of_gt hx, ← lambertW_eq_integral_kernel_of_gt hx]

/-! ### 4. Extension to the branch point `x = -e⁻¹` and full real domain `x ≥ -e⁻¹` -/

private lemma branch_point_monotone_limit :
    IntegrableOn (fun t : ℝ ↦ -Real.log (1 - Real.exp (-1) * nuttallBouwkampKernel t))
      (Ioo 0 Real.pi) volume ∧
    (∫ t in Ioo 0 Real.pi, -Real.log (1 - Real.exp (-1) * nuttallBouwkampKernel t)) =
      Real.pi := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 Real.pi)
  let xk : ℕ → ℝ := fun k ↦ -Real.exp (-1) * (1 - 1 / ((k : ℝ) + 2))
  let gk : ℕ → ℝ → ℝ := fun k t ↦ -Real.log (1 + xk k * nuttallBouwkampKernel t)
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - Real.exp (-1) * nuttallBouwkampKernel t)
  have hxk_gt : ∀ k : ℕ, -Real.exp (-1) < xk k := by
    intro k
    dsimp only [xk]
    have hpos : 0 < Real.exp (-1) * (1 / ((k : ℝ) + 2)) := by positivity
    linarith
  have hxk_neg : ∀ k : ℕ, xk k < 0 := by
    intro k
    dsimp only [xk]
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos (-1))) (by linarith)
  have h1_sub_pos : ∀ t ∈ Ioo 0 Real.pi, 0 < 1 - Real.exp (-1) * nuttallBouwkampKernel t := by
    intro t ht
    have hlt : Real.exp (-1) * nuttallBouwkampKernel t < Real.exp (-1) * Real.exp 1 :=
      mul_lt_mul_of_pos_left (nuttallBouwkampKernel_lt_exp_one ht) (Real.exp_pos (-1))
    rw [mul_comm (Real.exp (-1)) (Real.exp 1), exp_one_mul_exp_neg_one] at hlt
    linarith
  have h1_xk_pos : ∀ (k : ℕ) {t : ℝ}, t ∈ Ioo 0 Real.pi →
      0 < 1 + xk k * nuttallBouwkampKernel t := by
    intro k t ht
    have hle : -Real.exp (-1) * nuttallBouwkampKernel t ≤ xk k * nuttallBouwkampKernel t :=
      mul_le_mul_of_nonneg_right (hxk_gt k).le (nuttallBouwkampKernel_pos ht).le
    linarith [h1_sub_pos t ht]
  have hgk_nonneg : ∀ (k : ℕ) {t : ℝ}, t ∈ Ioo 0 Real.pi → 0 ≤ gk k t := by
    intro k t ht
    dsimp only [gk]
    rw [neg_nonneg]
    refine Real.log_nonpos (h1_xk_pos k ht).le ?_
    have hmul : xk k * nuttallBouwkampKernel t < 0 :=
      mul_neg_of_neg_of_pos (hxk_neg k) (nuttallBouwkampKernel_pos ht)
    linarith
  have hg_nonneg : ∀ t ∈ Ioo 0 Real.pi, 0 ≤ g t := by
    intro t ht
    dsimp only [g]
    rw [neg_nonneg]
    refine Real.log_nonpos (h1_sub_pos t ht).le ?_
    have hmul : 0 < Real.exp (-1) * nuttallBouwkampKernel t :=
      mul_pos (Real.exp_pos (-1)) (nuttallBouwkampKernel_pos ht)
    linarith
  have hg_cont : ContinuousOn g (Ioo 0 Real.pi) := by
    intro t ht
    have hinner : ContinuousWithinAt
        (fun s : ℝ ↦ 1 - Real.exp (-1) * nuttallBouwkampKernel s) (Ioo 0 Real.pi) t :=
      continuousWithinAt_const.sub
        ((continuousOn_nuttallBouwkampKernel t ht).const_mul (Real.exp (-1)))
    have hlog : ContinuousWithinAt
        (fun s : ℝ ↦ Real.log (1 - Real.exp (-1) * nuttallBouwkampKernel s)) (Ioo 0 Real.pi) t :=
      (Real.continuousAt_log (h1_sub_pos t ht).ne').tendsto.comp hinner
    exact hlog.neg
  have hg_meas : AEStronglyMeasurable g μ := hg_cont.aestronglyMeasurable measurableSet_Ioo
  have hgk_int : ∀ k : ℕ, Integrable (gk k) μ := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
      (intervalIntegrable_log_one_add_mul_kernel_of_gt (hxk_gt k)).neg
  have hfk_meas : ∀ k : ℕ, AEMeasurable (fun t ↦ ENNReal.ofReal (gk k t)) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hgk_int k).aestronglyMeasurable.aemeasurable
  have hfk_mono : ∀ᵐ t ∂μ, Monotone (fun k : ℕ ↦ ENNReal.ofReal (gk k t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht i j hij
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [gk]
    rw [neg_le_neg_iff]
    refine Real.log_le_log (h1_xk_pos j ht) ?_
    have hxk_anti : xk j ≤ xk i := by
      dsimp only [xk]
      have hdiv : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
      nlinarith [Real.exp_pos (-1)]
    have hmul := mul_le_mul_of_nonneg_right hxk_anti (nuttallBouwkampKernel_pos ht).le
    linarith
  have hxk_tendsto : Tendsto xk atTop (𝓝 (-Real.exp (-1))) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        (fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring)
    have hsub : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa only [sub_zero, mul_one] using hsub.const_mul (-Real.exp (-1))
  have hfk_tendsto : ∀ᵐ t ∂μ,
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (gk k t)) atTop (𝓝 (ENNReal.ofReal (g t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hinner : Tendsto (fun k : ℕ ↦ 1 + xk k * nuttallBouwkampKernel t) atTop
        (𝓝 (1 - Real.exp (-1) * nuttallBouwkampKernel t)) := by
      have hm := hxk_tendsto.mul_const (nuttallBouwkampKernel t)
      simpa only [neg_mul, sub_eq_add_neg] using tendsto_const_nhds.add hm
    have hlog := ((Real.continuousAt_log (h1_sub_pos t ht).ne').tendsto.comp hinner).neg
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlog
  have hlin_tendsto := lintegral_tendsto_of_tendsto_of_monotone hfk_meas hfk_mono hfk_tendsto
  have hgk_lintegral : ∀ k : ℕ,
      (∫⁻ t, ENNReal.ofReal (gk k t) ∂μ) = ENNReal.ofReal (-Real.pi * Real.lambertW (xk k)) := by
    intro k
    have hnn : 0 ≤ᵐ[μ] gk k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hgk_nonneg k ht
    rw [← ofReal_integral_eq_lintegral_ofReal (hgk_int k) hnn]
    congr 1
    have hint_eq : (∫ t, gk k t ∂μ) =
        -(∫ t in (0 : ℝ)..Real.pi, Real.log (1 + xk k * nuttallBouwkampKernel t)) := by
      dsimp only [μ, gk]
      rw [integral_neg, intervalIntegral.integral_of_le Real.pi_pos.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hW := lambertW_eq_integral_kernel_of_gt (hxk_gt k)
    have hval : (∫ t in (0 : ℝ)..Real.pi, Real.log (1 + xk k * nuttallBouwkampKernel t)) =
        Real.pi * Real.lambertW (xk k) := by
      rw [hW]
      field_simp [Real.pi_ne_zero]
    rw [hint_eq, hval, neg_mul]
  have hW_tendsto : Tendsto (fun k : ℕ ↦ Real.lambertW (xk k)) atTop (𝓝 (-1)) := by
    have hnhds : Tendsto xk atTop (𝓝[≥] (-Real.exp (-1))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxk_tendsto, Eventually.of_forall fun k ↦ (hxk_gt k).le⟩
    have hc := (Real.continuousOn_lambertW (-Real.exp (-1)) self_mem_Ici).tendsto.comp hnhds
    simpa only [Function.comp_def, Real.lambertW_neg_exp_neg_one] using hc
  have hrhs_tendsto : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (-Real.pi * Real.lambertW (xk k)))
      atTop (𝓝 (ENNReal.ofReal Real.pi)) := by
    have hm : Tendsto (fun k : ℕ ↦ -Real.pi * Real.lambertW (xk k)) atTop
        (𝓝 (-Real.pi * (-1))) := hW_tendsto.const_mul (-Real.pi)
    rw [mul_neg_one, neg_neg] at hm
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm
  have hlin_eq : (∫⁻ t, ENNReal.ofReal (g t) ∂μ) = ENNReal.ofReal Real.pi := by
    refine tendsto_nhds_unique hlin_tendsto ?_
    simpa only [hgk_lintegral] using hrhs_tendsto
  have hg_nn_ae : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hg_nonneg t ht
  have hg_fin : HasFiniteIntegral g μ := by
    rw [hasFiniteIntegral_iff_ofReal hg_nn_ae, hlin_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hg_meas, hg_fin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn_ae hg_meas, hlin_eq,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Interval integrability of $t \mapsto \log(1 + x K(t))$ on $[0, \pi]$ for all $x \ge -e^{-1}$,
including the branch point $x = -e^{-1}$. -/
theorem intervalIntegrable_log_one_add_mul_kernel {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 + x * nuttallBouwkampKernel t))
      volume 0 Real.pi := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    have hint := branch_point_monotone_limit.1.neg
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    rw [Pi.neg_apply]
    ring_nf
  · exact intervalIntegrable_log_one_add_mul_kernel_of_gt hx_gt

/-- Interval integrability of the expanded Lambert $W$ integrand on $[0, \pi]$ for all
$x \ge -e^{-1}$. -/
theorem intervalIntegrable_log_one_add_mul {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.log (1 + x * (Real.sin t / t) * Real.exp (t * Real.cot t)))
      volume 0 Real.pi := by
  simp_rw [mul_kernel_eq_expanded]
  exact intervalIntegrable_log_one_add_mul_kernel hx

/-- Integral representation of `Real.lambertW` in terms of `nuttallBouwkampKernel` across the
full real branch domain $x \ge -e^{-1}$. -/
theorem lambertW_eq_integral_kernel {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    Real.lambertW x =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.log (1 + x * nuttallBouwkampKernel t) := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · rw [Real.lambertW_neg_exp_neg_one, intervalIntegral.integral_of_le Real.pi_pos.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have heq : (∫ t in Ioo 0 Real.pi, Real.log (1 + -Real.exp (-1) * nuttallBouwkampKernel t)) =
        -(∫ t in Ioo 0 Real.pi, -Real.log (1 - Real.exp (-1) * nuttallBouwkampKernel t)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ ?_)
      ring_nf
    rw [heq, branch_point_monotone_limit.2]
    field_simp [Real.pi_ne_zero]
  · exact lambertW_eq_integral_kernel_of_gt hx_gt

/-- **Integral Representation for the Principal Lambert $W$ Branch**: for every real
$x \ge -e^{-1}$,
$$W_0(x) = \frac{1}{\pi} \int_0^\pi
  \log\left(1 + x \frac{\sin t}{t} \exp(t \cot t)\right) dt.$$ -/
theorem lambertW_eq_integral {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    Real.lambertW x =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        Real.log (1 + x * (Real.sin t / t) * Real.exp (t * Real.cot t)) := by
  simp_rw [mul_kernel_eq_expanded]
  exact lambertW_eq_integral_kernel hx

/-! ### 5. The $\Omega = W_0(1)$ constant and its integral representation -/

/-- The $\Omega$ constant $\Omega = W_0(1)$, the unique real solution of $\Omega e^\Omega = 1$. -/
def omegaConstant : ℝ :=
  Real.lambertW 1

/-- Definitional unfolding of `omegaConstant`. -/
theorem omegaConstant_def : omegaConstant = Real.lambertW 1 := by
  rfl

/-- Defining transcendental equation $\Omega e^\Omega = 1$ of `omegaConstant`. -/
theorem omegaConstant_mul_exp : omegaConstant * Real.exp omegaConstant = 1 := by
  rw [omegaConstant_def]
  exact Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])

/-- Strict positivity $0 < \Omega$. -/
theorem omegaConstant_pos : 0 < omegaConstant := by
  rw [omegaConstant_def]
  exact Real.lambertW_one_pos

/-- Strict upper bound $\Omega < 1$. -/
theorem omegaConstant_lt_one : omegaConstant < 1 := by
  have h1 : (1 : ℝ) ∈ Ici (-Real.exp (-1)) := by
    change -Real.exp (-1) ≤ 1
    linarith [Real.exp_pos (-1)]
  have he : Real.exp 1 ∈ Ici (-Real.exp (-1)) := by
    change -Real.exp (-1) ≤ Real.exp 1
    linarith [Real.exp_pos (-1), Real.exp_pos 1]
  have hlt : Real.lambertW 1 < Real.lambertW (Real.exp 1) :=
    Real.lambertW_strictMonoOn h1 he (Real.one_lt_exp_iff.mpr zero_lt_one)
  rwa [← omegaConstant_def, Real.lambertW_exp_one] at hlt

/-- Interval integrability of the $\Omega$-constant integrand on $[0, \pi]$. -/
theorem intervalIntegrable_log_one_add :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.log (1 + (Real.sin t / t) * Real.exp (t * Real.cot t)))
      volume 0 Real.pi := by
  simpa only [one_mul] using
    intervalIntegrable_log_one_add_mul (x := 1) (by linarith [Real.exp_pos (-1)])

/-- Integral evaluation of `Real.lambertW 1`. -/
theorem lambertW_one_eq_integral :
    Real.lambertW 1 =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        Real.log (1 + (Real.sin t / t) * Real.exp (t * Real.cot t)) := by
  simpa only [one_mul] using
    lambertW_eq_integral (x := 1) (by linarith [Real.exp_pos (-1)])

/-- **Integral Representation for the $\Omega$ Constant**:
$$\Omega = \frac{1}{\pi} \int_0^\pi
  \log\left(1 + \frac{\sin t}{t} \exp(t \cot t)\right) dt.$$ -/
theorem omegaConstant_eq_integral :
    omegaConstant =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        Real.log (1 + (Real.sin t / t) * Real.exp (t * Real.cot t)) := by
  rw [omegaConstant_def]
  exact lambertW_one_eq_integral

/-! ### 6. Concrete special-value witnesses and domain sharpness -/

/-- Joint intended-domain witness at $x = 1 / 4 \in (0, 1 / e)$: both the Maclaurin series and the
integral representation simultaneously converge to `Real.lambertW (1 / 4) > 0`. -/
theorem lambertW_quarter_taylor_and_integral :
    |(1 / 4 : ℝ)| < 1 / Real.exp 1 ∧
      -Real.exp (-1) ≤ (1 / 4 : ℝ) ∧
      0 < Real.lambertW (1 / 4) ∧
      Real.lambertW (1 / 4) =
        ∑' n : ℕ, ((-(n + 1 : ℝ)) ^ n / ((n + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ (n + 1) ∧
      Real.lambertW (1 / 4) =
        (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
          Real.log (1 + (1 / 4 : ℝ) * (Real.sin t / t) * Real.exp (t * Real.cot t)) := by
  have hexp_lt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have habs_lt : |(1 / 4 : ℝ)| < 1 / Real.exp 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp_lt
  have hge : -Real.exp (-1) ≤ (1 / 4 : ℝ) := by linarith [Real.exp_pos (-1)]
  exact ⟨habs_lt, hge, Real.lambertW_pos (by norm_num),
    lambertW_eq_tsum_taylor habs_lt, lambertW_eq_integral hge⟩

/-- Concrete evaluation at $x = e$ (strictly outside the Taylor disk $|x| < 1 / e$):
$$\frac{1}{\pi} \int_0^\pi \log\left(1 + e \frac{\sin t}{t} \exp(t \cot t)\right) dt = 1.$$ -/
theorem lambertW_exp_one_integral :
    (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi,
      Real.log (1 + Real.exp 1 * (Real.sin t / t) * Real.exp (t * Real.cot t))) = 1 := by
  rw [← lambertW_eq_integral (by linarith [Real.exp_pos (-1), Real.exp_pos 1]),
    Real.lambertW_exp_one]

/-- Concrete evaluation at the branch point $x = -e^{-1}$:
$$\frac{1}{\pi} \int_0^\pi \log\left(1 - e^{-1} \frac{\sin t}{t} \exp(t \cot t)\right) dt = -1.$$ -/
theorem lambertW_neg_exp_neg_one_integral :
    (1 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi,
      Real.log (1 - Real.exp (-1) * (Real.sin t / t) * Real.exp (t * Real.cot t))) = -1 := by
  have heq : (fun t : ℝ ↦
      Real.log (1 - Real.exp (-1) * (Real.sin t / t) * Real.exp (t * Real.cot t))) =
      fun t : ℝ ↦
        Real.log (1 + (-Real.exp (-1)) * (Real.sin t / t) * Real.exp (t * Real.cot t)) := by
    ext t
    ring_nf
  rw [heq, ← lambertW_eq_integral le_rfl, Real.lambertW_neg_exp_neg_one]

/-- Concrete non-real cut-plane witness at $z = i \in \mathbb{C} \setminus (-\infty, -e^{-1}]$:
`complexLambertWIntegral Complex.I` solves $w e^w = i$. -/
theorem complexLambertWIntegral_I_mul_exp :
    Complex.I ∈ lambertWCutPlane ∧
      complexLambertWIntegral Complex.I * Complex.exp (complexLambertWIntegral Complex.I) =
        Complex.I := by
  have hI : Complex.I ∈ lambertWCutPlane := mem_lambertWCutPlane_iff.mpr (Or.inl (by simp))
  exact ⟨hI, complexLambertWIntegral_mul_exp hI⟩

/-- Sharpness of the real domain threshold $x \ge -e^{-1}$: for every $x < -e^{-1}$, the equation
$w e^w = x$ has no real solution and the logarithm argument $1 + x K(t)$ is strictly negative on a
nonempty open interval $(0, \delta) \subseteq (0, \pi)$ adjacent to $t = 0$. -/
theorem exists_neg_integrand_of_lt_neg_exp_neg_one {x : ℝ} (hx : x < -Real.exp (-1)) :
    (¬ ∃ w : ℝ, w * Real.exp w = x) ∧
      ∃ δ ∈ Ioo 0 Real.pi, ∀ t ∈ Ioo 0 δ, 1 + x * nuttallBouwkampKernel t < 0 := by
  refine ⟨Real.not_exists_mul_exp_eq_of_lt hx, ?_⟩
  have hlim_neg : 1 + x * Real.exp 1 < 0 := by
    have hmul : x * Real.exp 1 < -Real.exp (-1) * Real.exp 1 :=
      mul_lt_mul_of_pos_right hx (Real.exp_pos 1)
    rw [neg_mul, mul_comm (Real.exp (-1)) (Real.exp 1), exp_one_mul_exp_neg_one] at hmul
    linarith
  have htend : Tendsto (fun t : ℝ ↦ 1 + x * nuttallBouwkampKernel t)
      (𝓝[>] 0) (𝓝 (1 + x * Real.exp 1)) :=
    tendsto_const_nhds.add (tendsto_nuttallBouwkampKernel_nhdsGT_zero.const_mul x)
  have hev : {t : ℝ | 1 + x * nuttallBouwkampKernel t < 0} ∈ 𝓝[>] (0 : ℝ) :=
    htend (Iio_mem_nhds hlim_neg)
  obtain ⟨ε, hε_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := min ε (Real.pi / 2)
  have hδ_mem : δ ∈ Ioo 0 Real.pi :=
    ⟨lt_min hε_pos (half_pos Real.pi_pos),
     (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)⟩
  refine ⟨δ, hδ_mem, fun t ht ↦ hsub ⟨?_, ht.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2.trans_le (min_le_left _ _)

end Papers.arxiv_2012_02480
