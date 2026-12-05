module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Matsoukas, "The Smoluchowski
   Ensemble: Statistical Mechanics of Aggregation", arXiv:2009.07017 (v1),
   https://arxiv.org/abs/2009.07017, DOI: https://doi.org/10.3390/e22101181. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Coagulation.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2009_07017.GibbsUniqueness
public import Papers.arxiv_2009_07017.PhaseTransition
public import Papers.arxiv_2009_07017.SumProdKernels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Limit of the Smoluchowski Ensemble and Formalization Notes

This module formalizes the continuous-mass thermodynamic limit, continuous Second Law and
Smoluchowski operator evaluation, continuous sum- and product-kernel Stirling asymptotics, and
formal counterexamples and repairs for Themis Matsoukas, *The Smoluchowski Ensemble: Statistical
Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under standard Lean
axioms.

## Main declarations

- `continuousMPD`, `continuousMeanKernel`, `contLogOmega`, `contBeta`, `contQ`,
  `contLogOmega_eq_euler`, `hasDerivAt_contLogOmega`, `hasDerivAt_log_contQ_of_euler`,
  `hasDerivAt_log_contQ_const`, `contSelectionDerivRate`, `contSelectionDerivRate_const`:
  continuous thermodynamic formalism.
- `continuous_second_law_le`, `continuous_const_kernel_identities`, `continuous_const_max_entropy`,
  `continuous_const_max_entropy_eq`, `smoluchowskiOp_constContinuousMPD`,
  `continuousMeanKernel_constContinuousMPD`: continuous Second Law and constant-kernel evaluation.
- `sumContinuousMPD`, `sumContinuousMPDRepaired`, `prodContinuousMPD`, `prodContinuousMPDRepaired`,
  `sumKernelMPD_eq_sumContinuousMPD_div_stirling`, `tendsto_sumKernelMPD_div_repaired`,
  `prodKernelMPD_eq_prodContinuousMPD_div_stirling`, `tendsto_prodKernelMPD_div_repaired`:
  Stirling asymptotics for the sum- and product-kernel MPDs.
- `erratum_sumKernelMPD_printed_unnormalized`, `erratum_partitionFn_upper_limit_counterexample`,
  `erratum_recursion_Omega_W_counterexample`, `erratum_prodMean_counterexample`,
  `erratum_constMean_counterexample`, `erratum_constBeta_missing_log_counterexample`,
  `erratum_solGel_unweighted_counterexample`, `erratum_continuousMPD_missing_exp_counterexample`,
  `erratum_smoluchowski_unweighted_counterexample`, `erratum_beta_ratio_counterexample`: verified
  counterexamples for documented source discrepancies.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 7 (line 1568): Eq. (97) (line 1587), Eq. (100) (line 1618), Eq. (101) (line 1630),
  Eq. (102) (line 1639), Eq. (103) (line 1648), Eq. (104) (line 1659), Eq. (105) (line 1662),
  repaired Eq. (107) ($1/x \mapsto 1/\bar{x}$, lines 1684–1691), Eq. (108) (line 1697),
  Eqs. (109)–(112) (lines 1703–1739), and Eq. (1) (line 103).
- Chapter 5 continuous scaling limits: Eq. (71) (lines 1076–1080) and Eq. (82) (lines 1273–1279).

## Formalization notes

All ten discrepancies documented in `README.md` (`## Formalization Notes`) are verified here:
- Formalization Note 1 (Eq. (70), line 1068; Table 3, line 1133):
  `erratum_sumKernelMPD_printed_unnormalized`.
- Formalization Note 2 (Eq. (32), line 597): `erratum_partitionFn_upper_limit_counterexample`.
- Formalization Note 3 (Eq. (29), lines 551–560; App. A.2, Eq. (A12), line 1958):
  `erratum_recursion_Omega_W_counterexample`.
- Formalization Note 4 (Eq. (78), lines 1213–1228): `erratum_prodMean_counterexample`.
- Formalization Note 5 (Eq. (62), line 986): `erratum_constMean_counterexample`.
- Formalization Note 6 (Eq. (60), lines 971–974): `erratum_constBeta_missing_log_counterexample`.
- Formalization Note 7 (Eq. (89), lines 1402–1413): `erratum_solGel_unweighted_counterexample`.
- Formalization Note 8 (Eq. (71), lines 1076–1080; Eq. (82), lines 1273–1279):
  `erratum_continuousMPD_missing_exp_counterexample`.
- Formalization Note 9 (Eq. (14), lines 367–376; Eq. (16), lines 392–399; App. A.1,
  Eqs. (A5)–(A6), lines 1861–1884): `erratum_smoluchowski_unweighted_counterexample`.
- Formalization Note 10 (Eq. (68), lines 1052–1055; Eq. (79), line 1249):
  `erratum_beta_ratio_counterexample`.
-/

public section

namespace Papers.arxiv_2009_07017

open MeasureTheory Set
open scoped Topology

noncomputable section

private lemma sumKernelMPD_of_ne_zero {θ : ℝ} {k : ℕ} (hk : k ≠ 0) :
    sumKernelMPD θ k = sumClusterWeight k * θ ^ (k - 1) * Real.exp (-(k : ℝ) * θ) := by
  rw [sumKernelMPD_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma prodKernelMPD_of_two_le {θ : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    prodKernelMPD θ k = ((2 * θ * (k : ℝ)) ^ (k - 2) / (k.factorial : ℝ)) *
      (2 * θ / (1 - θ)) * Real.exp (-2 * θ * (k : ℝ)) := by
  rw [prodKernelMPD_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-! ### Section 1: Continuous Thermodynamic Formalism -/

/-- Continuous most probable distribution $f(x) = w(x) \frac{e^{-x \beta}}{q}$. -/
def continuousMPD (w : ℝ → ℝ) (β q x : ℝ) : ℝ := w x * Real.exp (-x * β) / q

lemma continuousMPD_def (w : ℝ → ℝ) (β q x : ℝ) :
    continuousMPD w β q x = w x * Real.exp (-x * β) / q := by
  unfold continuousMPD; rfl

lemma continuousMPD_pos {w : ℝ → ℝ} {β q x : ℝ} (hw : 0 < w x) (hq : 0 < q) :
    0 < continuousMPD w β q x :=
  div_pos (mul_pos hw (Real.exp_pos _)) hq

lemma log_continuousMPD_div {w : ℝ → ℝ} {β q x : ℝ} (hw : 0 < w x) (hq : 0 < q) :
    Real.log (continuousMPD w β q x / w x) = -x * β - Real.log q := by
  have hw_ne : w x ≠ 0 := hw.ne'
  have hdiv : continuousMPD w β q x / w x = Real.exp (-x * β) / q := by
    rw [continuousMPD_def]; field_simp [hw_ne]
  rw [hdiv, Real.log_div (Real.exp_ne_zero _) hq.ne', Real.log_exp]

/-- Continuous mean aggregation kernel $\bar{K}[f] = \int_0^\infty \int_0^\infty K(x, y)
f(x) f(y)\,dy\,dx$. -/
def continuousMeanKernel (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), K x y * f x * f y

lemma continuousMeanKernel_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    continuousMeanKernel K f = ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), K x y * f x * f y := by
  unfold continuousMeanKernel; rfl

/-- Log intensive partition function $\log \omega(\bar{x}) = 1 + \log \bar{x} +
\bar{x} \int_0^{\bar{x}} \frac{\log \bar{K}(y)}{y^2}\,dy$. -/
def contLogOmega (Kbar : ℝ → ℝ) (xbar : ℝ) : ℝ :=
  1 + Real.log xbar + xbar * ∫ y in (0 : ℝ)..xbar, Real.log (Kbar y) / y ^ 2

lemma contLogOmega_def (Kbar : ℝ → ℝ) (xbar : ℝ) :
    contLogOmega Kbar xbar =
      1 + Real.log xbar + xbar * ∫ y in (0 : ℝ)..xbar, Real.log (Kbar y) / y ^ 2 := by
  unfold contLogOmega; rfl

/-- Intensive Lagrange multiplier $\beta(\bar{x}) = \frac{1}{\bar{x}} +
\frac{\log \bar{K}(\bar{x})}{\bar{x}} + \int_0^{\bar{x}} \frac{\log \bar{K}(y)}{y^2}\,dy$. -/
def contBeta (Kbar : ℝ → ℝ) (xbar : ℝ) : ℝ :=
  1 / xbar + Real.log (Kbar xbar) / xbar + ∫ y in (0 : ℝ)..xbar, Real.log (Kbar y) / y ^ 2

lemma contBeta_def (Kbar : ℝ → ℝ) (xbar : ℝ) :
    contBeta Kbar xbar =
      1 / xbar + Real.log (Kbar xbar) / xbar +
        ∫ y in (0 : ℝ)..xbar, Real.log (Kbar y) / y ^ 2 := by
  unfold contBeta; rfl

/-- Intensive canonical partition function $q(\bar{x}) = \frac{\bar{x}}{\bar{K}(\bar{x})}$. -/
def contQ (Kbar : ℝ → ℝ) (xbar : ℝ) : ℝ := xbar / Kbar xbar

lemma contQ_def (Kbar : ℝ → ℝ) (xbar : ℝ) : contQ Kbar xbar = xbar / Kbar xbar := by
  unfold contQ; rfl

/-- Intensive Euler fundamental identity $\log \omega(\bar{x}) = \beta(\bar{x})\bar{x} +
\log q(\bar{x})$ for $\bar{x} > 0$ and $\bar{K}(\bar{x}) > 0$. -/
theorem contLogOmega_eq_euler (Kbar : ℝ → ℝ) {xbar : ℝ} (hx : 0 < xbar)
    (hK : 0 < Kbar xbar) :
    contLogOmega Kbar xbar = contBeta Kbar xbar * xbar + Real.log (contQ Kbar xbar) := by
  rw [contLogOmega_def, contBeta_def, contQ_def, Real.log_div hx.ne' hK.ne']
  field_simp [hx.ne']; ring

/-- Derivative identity $\frac{d\log\omega}{d\bar{x}} = \beta(\bar{x})$ via the Fundamental
Theorem of Calculus. -/
theorem hasDerivAt_contLogOmega (Kbar : ℝ → ℝ) {xbar : ℝ} (hx : 0 < xbar)
    (hint : IntervalIntegrable (fun y ↦ Real.log (Kbar y) / y ^ 2) volume 0 xbar)
    (hmeas : StronglyMeasurableAtFilter (fun y ↦ Real.log (Kbar y) / y ^ 2) (𝓝 xbar))
    (hcont : ContinuousAt (fun y ↦ Real.log (Kbar y) / y ^ 2) xbar) :
    HasDerivAt (contLogOmega Kbar) (contBeta Kbar xbar) xbar := by
  have hd_log : HasDerivAt (fun x ↦ 1 + Real.log x) (1 / xbar) xbar := by
    simpa [one_div] using (Real.hasDerivAt_log hx.ne').const_add (1 : ℝ)
  have hd_int : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, Real.log (Kbar y) / y ^ 2)
      (Real.log (Kbar xbar) / xbar ^ 2) xbar :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hd_prod : HasDerivAt (fun x ↦ x * ∫ y in (0 : ℝ)..x, Real.log (Kbar y) / y ^ 2)
      (1 * (∫ y in (0 : ℝ)..xbar, Real.log (Kbar y) / y ^ 2) +
        xbar * (Real.log (Kbar xbar) / xbar ^ 2)) xbar :=
    (hasDerivAt_id xbar).mul hd_int
  have hfun : contLogOmega Kbar =
      fun x ↦ (1 + Real.log x) + x * ∫ y in (0 : ℝ)..x, Real.log (Kbar y) / y ^ 2 := by
    ext x; exact contLogOmega_def Kbar x
  rw [hfun]
  convert hd_log.add hd_prod using 1
  rw [contBeta_def]; field_simp [hx.ne']; ring

/-- Selection-functional derivative rate $\frac{d\log W[f]}{d\bar{x}} =
\log\left(\frac{1}{\bar{x}} \int_0^\infty f(x) \int_0^x K(x - y, y)\,dy\,dx\right)$. -/
def contSelectionDerivRate (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (xbar : ℝ) : ℝ :=
  Real.log ((1 / xbar) * ∫ x in Ioi (0 : ℝ), f x * ∫ y in (0 : ℝ)..x, K (x - y) y)

lemma contSelectionDerivRate_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (xbar : ℝ) :
    contSelectionDerivRate K f xbar =
      Real.log ((1 / xbar) * ∫ x in Ioi (0 : ℝ), f x * ∫ y in (0 : ℝ)..x, K (x - y) y) := by
  unfold contSelectionDerivRate; rfl

/-- For the constant kernel $K(x, y) = 1$, $\frac{d\log W[f]}{d\bar{x}} = 0$ for every
distribution $f$ with mean $\bar{x} > 0$. -/
theorem contSelectionDerivRate_const {f : ℝ → ℝ} {xbar : ℝ} (hx : 0 < xbar)
    (hmean : ∫ x in Ioi (0 : ℝ), x * f x = xbar) :
    contSelectionDerivRate (Coagulation.constKernel 1) f xbar = 0 := by
  rw [contSelectionDerivRate_def]
  have hinner : ∀ x : ℝ,
      f x * ∫ y in (0 : ℝ)..x, Coagulation.constKernel 1 (x - y) y = x * f x :=
    fun x ↦ by simp [Coagulation.constKernel_apply, mul_comm]
  simp_rw [hinner, hmean]
  rw [one_div_mul_cancel hx.ne', Real.log_one]

/-! ### Section 2: Continuous Second Law and Constant-Kernel Verification -/

/-- Continuous Second Law / Variational Inequality: among all normalized densities $p \ge 0$ on
$(0, \infty)$ with mean $\int_0^\infty x p(x)\,dx = \bar{x}$, the continuous most probable
distribution $f(x) = w(x) e^{-x\beta}/q$ maximizes $-\int_0^\infty p(x)\log(p(x)/w(x))\,dx$ with
maximum $\beta \bar{x} + \log q$. -/
theorem continuous_second_law_le {w p : ℝ → ℝ} {β q xbar : ℝ} (hq : 0 < q)
    (hw : ∀ x ∈ Ioi (0 : ℝ), 0 < w x)
    (hp_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ p x)
    (hp_int : IntegrableOn p (Ioi 0))
    (hxp_int : IntegrableOn (fun x ↦ x * p x) (Ioi 0))
    (hplog_int : IntegrableOn (fun x ↦ p x * Real.log (p x / w x)) (Ioi 0))
    (hf_int : IntegrableOn (continuousMPD w β q) (Ioi 0))
    (hf_sum : ∫ x in Ioi (0 : ℝ), continuousMPD w β q x = 1)
    (hp_sum : ∫ x in Ioi (0 : ℝ), p x = 1)
    (hp_mean : ∫ x in Ioi (0 : ℝ), x * p x = xbar) :
    -∫ x in Ioi (0 : ℝ), p x * Real.log (p x / w x) ≤ β * xbar + Real.log q := by
  let f := continuousMPD w β q
  let g : ℝ → ℝ := fun x ↦ f x - p x - p x * (-x * β - Real.log q) + p x * Real.log (p x / w x)
  have hg_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦ by
    have hfx : 0 < f x := continuousMPD_pos (hw x hx) hq
    have hpx : 0 ≤ p x := hp_nn x hx
    rcases eq_or_lt_of_le hpx with hpx0 | hpx_pos
    · dsimp [g]; rw [← hpx0]; simp [hfx.le]
    · have hdiv : p x / w x = (p x / f x) * (f x / w x) := by field_simp [(hw x hx).ne', hfx.ne']
      have hlog : Real.log (p x / w x) = Real.log (p x / f x) + (-x * β - Real.log q) := by
        rw [hdiv, Real.log_mul (div_pos hpx_pos hfx).ne' (div_pos hfx (hw x hx)).ne',
          log_continuousMPD_div (hw x hx) hq]
      have hkl := Real.negMulLog_le_one_sub_self (div_pos hpx_pos hfx).le
      rw [Real.negMulLog_def] at hkl
      have hmul := mul_le_mul_of_nonneg_left hkl hfx.le
      have hmul' : -(p x * Real.log (p x / f x)) ≤ f x * (1 - p x / f x) := by
        calc -(p x * Real.log (p x / f x))
            = f x * (-(p x / f x) * Real.log (p x / f x)) := by field_simp [hfx.ne']
          _ ≤ f x * (1 - p x / f x) := hmul
      calc 0 ≤ f x * (1 - p x / f x) + p x * Real.log (p x / f x) := by linarith
        _ = g x := by
          dsimp [g]; rw [hlog]; field_simp [hfx.ne']; ring
  have hlin_int : IntegrableOn (fun x ↦ p x * (-x * β - Real.log q)) (Ioi 0) := by
    have h1 : (fun x ↦ p x * (-x * β - Real.log q)) =
        fun x ↦ (-β) * (x * p x) - Real.log q * p x := funext fun x ↦ by ring
    rw [h1]; exact (hxp_int.const_mul (-β)).sub (hp_int.const_mul (Real.log q))
  have hg_int : IntegrableOn g (Ioi 0) :=
    ((hf_int.sub hp_int).sub hlin_int).add hplog_int
  have hg_nonneg : 0 ≤ ∫ x in Ioi (0 : ℝ), g x :=
    setIntegral_nonneg measurableSet_Ioi hg_nn
  have hlin_val : ∫ x in Ioi (0 : ℝ), p x * (-x * β - Real.log q) = -(β * xbar + Real.log q) := by
    have h1 : (fun x ↦ p x * (-x * β - Real.log q)) =
        fun x ↦ (-β) * (x * p x) - Real.log q * p x := funext fun x ↦ by ring
    rw [h1, integral_sub (hxp_int.const_mul (-β)) (hp_int.const_mul (Real.log q)),
      integral_const_mul, integral_const_mul, hp_mean, hp_sum]; ring
  have hg_val : ∫ x in Ioi (0 : ℝ), g x =
      β * xbar + Real.log q + ∫ x in Ioi (0 : ℝ), p x * Real.log (p x / w x) := by
    have hsub1 : ∫ x in Ioi (0 : ℝ), g x =
        (∫ x in Ioi (0 : ℝ),
          ((continuousMPD w β q - p) x - p x * (-x * β - Real.log q))) +
        ∫ x in Ioi (0 : ℝ), p x * Real.log (p x / w x) :=
      integral_add ((hf_int.sub hp_int).sub hlin_int) hplog_int
    rw [hsub1, integral_sub (hf_int.sub hp_int) hlin_int]
    simp only [Pi.sub_apply]
    rw [integral_sub hf_int hp_int, hf_sum, hp_sum, hlin_val]; ring
  calc -∫ x in Ioi (0 : ℝ), p x * Real.log (p x / w x)
      = (β * xbar + Real.log q) - ∫ x in Ioi (0 : ℝ), g x := by rw [hg_val]; ring
    _ ≤ (β * xbar + Real.log q) - 0 := sub_le_sub_left hg_nonneg _
    _ = β * xbar + Real.log q := sub_zero _

/-- Continuous constant-kernel evaluation: for $\bar{K}(y) = 1$,
$\log \omega(\bar{x}) = 1 + \log \bar{x}$, $\beta(\bar{x}) = 1 / \bar{x}$, $q(\bar{x}) = \bar{x}$,
and $f(x) = e^{-x / \bar{x}} / \bar{x}$. -/
theorem continuous_const_kernel_identities (xbar : ℝ) :
    contLogOmega (fun _ ↦ 1) xbar = 1 + Real.log xbar ∧
      contBeta (fun _ ↦ 1) xbar = 1 / xbar ∧
      contQ (fun _ ↦ 1) xbar = xbar ∧
      continuousMPD (fun _ ↦ 1) (1 / xbar) xbar = constContinuousMPD xbar := by
  refine ⟨by simp [contLogOmega_def], by simp [contBeta_def], by simp [contQ_def], ?_⟩
  ext x; rw [continuousMPD_def, constContinuousMPD_def, one_mul]; congr 2; ring

/-- Gibbs–Duhem derivative identity $\frac{d\log q(\bar{x})}{d\bar{x}} =
-\bar{x} \frac{d\beta(\bar{x})}{d\bar{x}}$ along the continuous thermodynamic curve on
$(0, \infty)$, applying `hasDerivAt_logQ_of_euler_intensive` via local neighborhood Euler equality.
-/
theorem hasDerivAt_log_contQ_of_euler {Kbar : ℝ → ℝ} {xbar dβ : ℝ} (hx : 0 < xbar)
    (hK : ∀ᶠ x in 𝓝 xbar, 0 < Kbar x)
    (hint : IntervalIntegrable (fun y ↦ Real.log (Kbar y) / y ^ 2) volume 0 xbar)
    (hmeas : StronglyMeasurableAtFilter (fun y ↦ Real.log (Kbar y) / y ^ 2) (𝓝 xbar))
    (hcont : ContinuousAt (fun y ↦ Real.log (Kbar y) / y ^ 2) xbar)
    (hβ : HasDerivAt (contBeta Kbar) dβ xbar) :
    HasDerivAt (fun x ↦ Real.log (contQ Kbar x)) (-xbar * dβ) xbar := by
  have heuler : ∀ᶠ x in 𝓝 xbar,
      contLogOmega Kbar x = contBeta Kbar x * x + Real.log (contQ Kbar x) := by
    filter_upwards [eventually_gt_nhds hx, hK] with x hx_pos hKx
    exact contLogOmega_eq_euler Kbar hx_pos hKx
  exact hasDerivAt_logQ_of_euler_intensive heuler
    (hasDerivAt_contLogOmega Kbar hx hint hmeas hcont) hβ

/-- Concrete witness for `hasDerivAt_logQ_of_euler_intensive` on `(0, ∞)` (where the Euler
identity fails at `x = 0`): for the constant kernel $\bar{K}(y) = 1$,
$\frac{d}{d\bar{x}} \log q(\bar{x}) = 1 / \bar{x}$ at every $\bar{x} > 0$. -/
theorem hasDerivAt_log_contQ_const {xbar : ℝ} (hx : 0 < xbar) :
    HasDerivAt (fun x ↦ Real.log (contQ (fun _ ↦ 1) x)) (1 / xbar) xbar := by
  have hzero : (fun y : ℝ ↦ Real.log (1 : ℝ) / y ^ 2) = fun _ ↦ 0 :=
    funext fun _ ↦ by rw [Real.log_one, zero_div]
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.log (1 : ℝ) / y ^ 2) volume 0 xbar := by
    rw [hzero]; exact intervalIntegrable_const
  have hmeas : StronglyMeasurableAtFilter (fun y : ℝ ↦ Real.log (1 : ℝ) / y ^ 2) (𝓝 xbar) := by
    rw [hzero]; exact stronglyMeasurable_const.stronglyMeasurableAtFilter
  have hcont : ContinuousAt (fun y : ℝ ↦ Real.log (1 : ℝ) / y ^ 2) xbar := by
    rw [hzero]; exact continuousAt_const
  have hβ : HasDerivAt (contBeta (fun _ ↦ 1)) (-1 / xbar ^ 2) xbar := by
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / xbar ^ 2) xbar := by
      simpa only [one_div, neg_div] using hasDerivAt_inv hx.ne'
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (continuous_const_kernel_identities x).2.1
  have hres := hasDerivAt_log_contQ_of_euler hx (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    hint hmeas hcont hβ
  have hval : -xbar * (-1 / xbar ^ 2) = 1 / xbar := by field_simp [hx.ne']
  rwa [hval] at hres

/-- Continuous maximum-entropy inequality: among all probability densities $p \ge 0$ on
$(0, \infty)$ with mean $\bar{x} > 0$, the exponential distribution maximizes Shannon entropy with
maximum $1 + \log \bar{x}$. -/
theorem continuous_const_max_entropy {p : ℝ → ℝ} {xbar : ℝ} (hx : 0 < xbar)
    (hp_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ p x)
    (hp_int : IntegrableOn p (Ioi 0))
    (hxp_int : IntegrableOn (fun x ↦ x * p x) (Ioi 0))
    (hplog_int : IntegrableOn (fun x ↦ p x * Real.log (p x)) (Ioi 0))
    (hp_sum : ∫ x in Ioi (0 : ℝ), p x = 1)
    (hp_mean : ∫ x in Ioi (0 : ℝ), x * p x = xbar) :
    -∫ x in Ioi (0 : ℝ), p x * Real.log (p x) ≤ 1 + Real.log xbar := by
  have hconst := continuous_const_kernel_identities xbar
  have h1 := continuous_second_law_le (w := fun _ ↦ 1) (p := p) (β := 1 / xbar)
    (q := xbar) (xbar := xbar) hx (fun _ _ ↦ zero_lt_one) hp_nn hp_int hxp_int
    (by simpa using hplog_int) (hconst.2.2.2 ▸ integrableOn_constContinuousMPD hx)
    (hconst.2.2.2 ▸ integral_constContinuousMPD hx) hp_sum hp_mean
  have hrhs : (1 / xbar) * xbar + Real.log xbar = 1 + Real.log xbar := by
    rw [one_div_mul_cancel hx.ne', add_comm]
  rw [hrhs] at h1
  simpa only [div_one] using h1

/-- Exact Shannon entropy of the exponential distribution $f(x) = e^{-x / \bar{x}} / \bar{x}$ on
$(0, \infty)$: $-\int_0^\infty f(x) \log f(x)\,dx = 1 + \log \bar{x}$. -/
theorem continuous_const_max_entropy_eq {xbar : ℝ} (hx : 0 < xbar) :
    -∫ x in Ioi (0 : ℝ), constContinuousMPD xbar x * Real.log (constContinuousMPD xbar x) =
      1 + Real.log xbar := by
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      constContinuousMPD xbar x * Real.log (constContinuousMPD xbar x) =
        (-(1 / xbar) * (x * constContinuousMPD xbar x)) -
          Real.log xbar * constContinuousMPD xbar x := fun x _ ↦ by
    rw [constContinuousMPD_def, Real.log_div (Real.exp_ne_zero _) hx.ne', Real.log_exp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_sub ((integrableOn_mul_constContinuousMPD hx).const_mul (-(1 / xbar)))
      ((integrableOn_constContinuousMPD hx).const_mul (Real.log xbar)),
    integral_const_mul, integral_const_mul, integral_mul_constContinuousMPD hx,
    integral_constContinuousMPD hx]
  field_simp [hx.ne']; ring

/-- Evaluation of the continuous Smoluchowski coagulation operator `Coagulation.smoluchowskiOp` on
the exponential distribution $f(x) = e^{-x / \bar{x}} / \bar{x}$ under the constant kernel
$K(x, y) = 1$. -/
theorem smoluchowskiOp_constContinuousMPD {xbar x : ℝ} (hxbar : 0 < xbar) (hx : 0 < x) :
    Coagulation.smoluchowskiOp (Coagulation.constKernel 1) (constContinuousMPD xbar) x =
      ((x - 2 * xbar) / (2 * xbar ^ 2)) * Real.exp (-x / xbar) := by
  rw [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply, Coagulation.lossOp_apply,
    Coagulation.lossRate_apply]
  have hgain_integrand : ∀ w : ℝ,
      Coagulation.constKernel 1 (x - w) w * constContinuousMPD xbar (x - w) *
        constContinuousMPD xbar w = Real.exp (-x / xbar) / xbar ^ 2 := fun w ↦ by
    rw [Coagulation.constKernel_apply, constContinuousMPD_def, constContinuousMPD_def]
    have hexp : Real.exp (-(x - w) / xbar) * Real.exp (-w / xbar) = Real.exp (-x / xbar) := by
      rw [← Real.exp_add]; congr 1; field_simp [hxbar.ne']; ring
    calc 1 * (Real.exp (-(x - w) / xbar) / xbar) * (Real.exp (-w / xbar) / xbar)
        = (Real.exp (-(x - w) / xbar) * Real.exp (-w / xbar)) / xbar ^ 2 := by ring
      _ = Real.exp (-x / xbar) / xbar ^ 2 := by rw [hexp]
  have hgain : (1 / 2 : ℝ) * ∫ w in Ioo (0 : ℝ) x,
      Coagulation.constKernel 1 (x - w) w * constContinuousMPD xbar (x - w) *
        constContinuousMPD xbar w = (x / (2 * xbar ^ 2)) * Real.exp (-x / xbar) := by
    simp_rw [hgain_integrand, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le), sub_zero, smul_eq_mul]
    ring
  have hloss : constContinuousMPD xbar x *
      ∫ w in Ioi (0 : ℝ), Coagulation.constKernel 1 x w * constContinuousMPD xbar w =
      Real.exp (-x / xbar) / xbar := by
    simp_rw [Coagulation.constKernel_apply, one_mul]
    rw [integral_constContinuousMPD hxbar, mul_one, constContinuousMPD_def]
  rw [hgain, hloss]; field_simp [hxbar.ne']

/-- For the constant kernel $K(x, y) = 1$ and the exponential distribution
$f(x) = e^{-x / \bar{x}} / \bar{x}$ with $\bar{x} > 0$, the continuous mean kernel equals `1`. -/
theorem continuousMeanKernel_constContinuousMPD {xbar : ℝ} (hxbar : 0 < xbar) :
    continuousMeanKernel (Coagulation.constKernel 1) (constContinuousMPD xbar) = 1 := by
  rw [continuousMeanKernel_def]
  have hinner : ∀ x : ℝ,
      ∫ y in Ioi (0 : ℝ),
        Coagulation.constKernel 1 x y * constContinuousMPD xbar x *
          constContinuousMPD xbar y =
        constContinuousMPD xbar x := fun x ↦ by
    simp_rw [Coagulation.constKernel_apply, one_mul]
    rw [integral_const_mul, integral_constContinuousMPD hxbar, mul_one]
  simp_rw [hinner, integral_constContinuousMPD hxbar]

/-! ### Section 3: Continuous Sum- and Product-Kernel MPDs -/

/-- Uncorrected continuous scaling-limit formula for the sum kernel
$f_{\mathrm{print}}(x) = \frac{\theta^{x-1}}{\sqrt{2\pi}} \frac{e^{-x\theta}}{x^{3/2}}$
(the naive continuum substitution omitting the $e^x$ factor from Stirling's $(k/e)^k$). -/
def sumContinuousMPD (θ x : ℝ) : ℝ :=
  (θ ^ (x - 1) / Real.sqrt (2 * Real.pi)) * (Real.exp (-x * θ) / x ^ ((3 : ℝ) / 2))

/-- Repaired continuous Stirling asymptotic for the sum-kernel MPD:
$f_{\mathrm{sum}}(x) = \frac{\theta^{x-1}}{\sqrt{2\pi}} \frac{e^{x(1 - \theta)}}{x^{3/2}}$. -/
def sumContinuousMPDRepaired (θ x : ℝ) : ℝ := sumContinuousMPD θ x * Real.exp x

/-- Uncorrected continuous scaling-limit formula for the product kernel
$f_{\mathrm{print}}(x) = \frac{2^x e^{-2\theta x} \theta^{x-1}}{\sqrt{8\pi}(1-\theta) x^{5/2}}$
(the naive continuum substitution omitting the $e^x$ factor from Stirling's $(k/e)^k$). -/
def prodContinuousMPD (θ x : ℝ) : ℝ :=
  ((2 : ℝ) ^ x * Real.exp (x * (-2 * θ)) * θ ^ (x - 1)) /
    (Real.sqrt (8 * Real.pi) * (1 - θ) * x ^ ((5 : ℝ) / 2))

/-- Repaired continuous Stirling asymptotic for the product-kernel MPD:
$f_{\mathrm{prod}}(x) = \frac{2^x e^{x(1 - 2\theta)} \theta^{x-1}}{\sqrt{8\pi}(1-\theta)
x^{5/2}}$. -/
def prodContinuousMPDRepaired (θ x : ℝ) : ℝ := prodContinuousMPD θ x * Real.exp x

private lemma factorial_eq_stirling_mul {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) =
      Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
      (pow_ne_zero k (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Real.exp_ne_zero 1)))
  unfold Stirling.stirlingSeq; rw [mul_assoc]; exact (div_mul_cancel₀ _ hden).symm

/-- Exact Stirling-ratio relation between the discrete sum-kernel MPD and `sumContinuousMPD`:
for $k \ge 1$ and $\theta > 0$,
$p_k^* = f_{\mathrm{print}}(k) \sqrt{\pi} e^k / \mathrm{stirlingSeq}(k)$. -/
theorem sumKernelMPD_eq_sumContinuousMPD_div_stirling {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hk : 1 ≤ k) :
    sumKernelMPD θ k =
      sumContinuousMPD θ k * Real.sqrt Real.pi * Real.exp (k : ℝ) / Stirling.stirlingSeq k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hst_ne : Stirling.stirlingSeq k ≠ 0 := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [factorial_eq_stirling_mul hk] at hfac; exact left_ne_zero_of_mul (left_ne_zero_of_mul hfac)
  rw [sumKernelMPD_of_ne_zero (by omega), sumClusterWeight_def, factorial_eq_stirling_mul hk]
  unfold sumContinuousMPD
  have hrpow1 : θ ^ ((k : ℝ) - 1) = θ ^ (k - 1) := by
    rw [← Real.rpow_natCast θ (k - 1), Nat.cast_sub hk, Nat.cast_one]
  have hrpow2 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hk_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt2k : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hkpow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hexp1 : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  rw [hrpow1, hrpow2, hsqrt2pi, hsqrt2k, hexp1, hkpow, Real.exp_neg]
  field_simp [hst_ne, hk_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne',
    Real.exp_ne_zero (k : ℝ)]

/-- Asymptotic equivalence $p_k^* / f_{\mathrm{sum}}(k) \to 1$ as $k \to \infty$ for the repaired
continuous sum-kernel MPD (`sumContinuousMPDRepaired`). -/
theorem tendsto_sumKernelMPD_div_repaired {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (fun k : ℕ ↦ sumKernelMPD θ k / sumContinuousMPDRepaired θ k)
      Filter.atTop (𝓝 1) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt Real.pi / Stirling.stirlingSeq k)
      Filter.atTop (𝓝 1) := by
    rw [← div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
      Stirling.tendsto_stirlingSeq_sqrt_pi (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hf_pos : 0 < sumContinuousMPD θ k := by
    unfold sumContinuousMPD
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hθ _) (Real.sqrt_pos.mpr (by positivity)))
      (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hk_pos _))
  rw [sumKernelMPD_eq_sumContinuousMPD_div_stirling hθ hk, sumContinuousMPDRepaired]
  field_simp [hf_pos.ne', Real.exp_ne_zero (k : ℝ)]

/-- Exact Stirling-ratio relation between the discrete product-kernel MPD and `prodContinuousMPD`:
for $k \ge 2$ and $\theta \in (0, 1)$,
$p_k^* = f_{\mathrm{print}}(k) \sqrt{\pi} e^k / \mathrm{stirlingSeq}(k)$. -/
theorem prodKernelMPD_eq_prodContinuousMPD_div_stirling {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : 2 ≤ k) :
    prodKernelMPD θ k =
      prodContinuousMPD θ k * Real.sqrt Real.pi * Real.exp (k : ℝ) / Stirling.stirlingSeq k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1θ : 1 - θ ≠ 0 := by linarith
  have hst_ne : Stirling.stirlingSeq k ≠ 0 := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [factorial_eq_stirling_mul (by omega)] at hfac
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hfac)
  rw [prodKernelMPD_of_two_le hk, factorial_eq_stirling_mul (by omega)]
  unfold prodContinuousMPD
  have hrpow_θ : θ ^ ((k : ℝ) - 1) = θ ^ (k - 1) := by
    rw [← Real.rpow_natCast θ (k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hrpow_2 : (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have hrpow52 : (k : ℝ) ^ ((5 : ℝ) / 2) = (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) := by
    have h52 : (5 : ℝ) / 2 = 2 + 1 / 2 := by norm_num
    rw [h52, Real.rpow_add hk_pos, Real.rpow_two, Real.sqrt_eq_rpow]
  have hsqrt8pi : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt 2 * Real.sqrt Real.pi := by
    have h8 : 8 * Real.pi = 2 ^ 2 * 2 * Real.pi := by ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsqrt2k : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hkpow : (k : ℝ) ^ k = (k : ℝ) ^ 2 * (k : ℝ) ^ (k - 2) := by
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have h2pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) * (2 : ℝ) ^ (k - 2) := by
    rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
  have hθpow : θ ^ (k - 1) = θ * θ ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hexp1 : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_mul_inv]
  rw [hrpow_θ, hrpow_2, hrpow52, hsqrt8pi, hsqrt2k, hexp1, hkpow, h2pow, hθpow, mul_pow, mul_pow,
    Real.exp_neg]
  have hexp_eq : (k : ℝ) * (-2 * θ) = -2 * θ * (k : ℝ) := by ring
  rw [hexp_eq]
  field_simp [hst_ne, hk_pos.ne', h1θ, hθ0.ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hk_pos).ne',
    Real.exp_ne_zero (k : ℝ)]

/-- Asymptotic equivalence $p_k^* / f_{\mathrm{prod}}(k) \to 1$ as $k \to \infty$ for the
repaired continuous product-kernel MPD (`prodContinuousMPDRepaired`). -/
theorem tendsto_prodKernelMPD_div_repaired {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Filter.Tendsto (fun k : ℕ ↦ prodKernelMPD θ k / prodContinuousMPDRepaired θ k)
      Filter.atTop (𝓝 1) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt Real.pi / Stirling.stirlingSeq k)
      Filter.atTop (𝓝 1) := by
    rw [← div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
      Stirling.tendsto_stirlingSeq_sqrt_pi (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hf_pos : 0 < prodContinuousMPD θ k := by
    unfold prodContinuousMPD
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hθ0 _))
      (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (sub_pos.mpr hθ1))
        (Real.rpow_pos_of_pos hk_pos _))
  rw [prodKernelMPD_eq_prodContinuousMPD_div_stirling hθ0 hθ1 hk, prodContinuousMPDRepaired]
  field_simp [hf_pos.ne', Real.exp_ne_zero (k : ℝ)]

/-! ### Section 4: Formalization Note Counterexamples and Repairs -/

/-- **Formalization Note 1 (`README.md`, `## Formalization Notes`)**:
Printing the sum-kernel MPD with $+k\theta$ in the exponential instead of $-k\theta$ causes the
$k = 1$ term at $\theta = 1/2$ to equal $e^{1/2} > 1$, so the non-negative series cannot sum to
$1$ (`hasSum_sumKernelMPD` proves the repaired distribution sums to $1$). -/
theorem erratum_sumKernelMPD_printed_unnormalized :
    let printed : ℕ → ℝ := fun k ↦
      if k = 0 then 0
      else sumClusterWeight k * ((1 / 2 : ℝ)) ^ (k - 1) * Real.exp ((k : ℝ) * (1 / 2))
    ¬ HasSum printed 1 := by
  intro printed hsum
  have hle : printed 1 ≤ 1 := by
    calc printed 1 ≤ ∑' k, printed k := hsum.summable.le_tsum 1 fun k _ ↦ by
          cases k with
          | zero => simp [printed]
          | succ m => dsimp [printed]; rw [sumClusterWeight_def]; positivity
      _ = 1 := hsum.tsum_eq
  have h1 : printed 1 = Real.exp (1 / 2) := by
    dsimp [printed]; simp [sumClusterWeight_def]
  have hexp_gt : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- **Formalization Note 2 (`README.md`, `## Formalization Notes`)**:
Extending the partition-function product over $\gamma = 0, \dots, M - N + 1$ ($3$ factors at
$M = 4, N = 3$, all keeping $4 - \gamma \in \{4, 3, 2\}$ strictly inside the binary-collision
domain $N' \ge 2$) instead of $\gamma = 0, \dots, M - N - 1$ ($1$ factor) gives $8 \ne 3 =
\Omega_{4,3}$ for `AggKernel.sum`. -/
theorem erratum_partitionFn_upper_limit_counterexample :
    (Finset.range (4 - 3 + 1 + 1)).card = 3 ∧ (Finset.range (4 - 3)).card = 1 ∧
      (∀ γ ∈ Finset.range (4 - 3 + 1 + 1), 2 ≤ 4 - γ) ∧
      (unbiasedPartitionFn 4 3 : ℝ) *
        ∏ γ ∈ Finset.range (4 - 3 + 1 + 1), meanEnsembleKernel AggKernel.sum 4 (4 - γ) = 8 ∧
      partitionFn AggKernel.sum 4 3 = 3 := by
  have hcard : (Finset.range (4 - 3 + 1 + 1)).card = 3 ∧ (Finset.range (4 - 3)).card = 1 := by
    simp
  have hdom : ∀ γ ∈ Finset.range (4 - 3 + 1 + 1), 2 ≤ 4 - γ := fun γ hγ ↦ by
    have := Finset.mem_range.mp hγ; omega
  have hZ : partitionFn AggKernel.sum 4 3 = 3 := by
    rw [partitionFn_sum_eq (by decide) (by decide), sumPartitionFn_def]; norm_num [Nat.factorial]
  have hK4 : meanEnsembleKernel AggKernel.sum 4 4 = 1 := by
    rw [meanEnsembleKernel_sum_eq (by decide) (by decide)]; norm_num
  have hK3 : meanEnsembleKernel AggKernel.sum 4 3 = 4 / 3 := by
    rw [meanEnsembleKernel_sum_eq (by decide) (by decide)]; norm_num
  have hK2 : meanEnsembleKernel AggKernel.sum 4 2 = 2 := by
    rw [meanEnsembleKernel_sum_eq (by decide) (by decide)]; norm_num
  have hprod : (unbiasedPartitionFn 4 3 : ℝ) *
      ∏ γ ∈ Finset.range (4 - 3 + 1 + 1), meanEnsembleKernel AggKernel.sum 4 (4 - γ) = 8 := by
    rw [show 4 - 3 + 1 + 1 = 3 by rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul, show 4 - 0 = 4 by rfl,
      show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, hK4, hK3, hK2, unbiasedPartitionFn_def]
    norm_num
  exact ⟨hcard.1, hcard.2, hdom, hprod, hZ⟩

/-- **Formalization Note 3 (`README.md`, `## Formalization Notes`)**:
Dividing by $\langle K \rangle_{M,N+1}$ twice in the combined selection recursion gives
$8/9 \ne 4/3$ for `AggKernel.sum` at $M = 3, N = 1$, and retaining a prefactor $2$ in front of the
ordered double sum gives $2 \ne 1$ for `AggKernel.const` at $M = 3, N = 1$. -/
theorem erratum_recursion_Omega_W_counterexample :
    let n := singleClusterDist 3 (by decide)
    let rhs23 := (((3 : ℝ) - (1 : ℝ)) / (1 : ℝ) *
        (1 / meanEnsembleKernel AggKernel.sum 3 2)) *
      ∑ i ∈ Finset.Icc 2 3, ((n.1 i : ℝ) / ((3 : ℝ) - (1 : ℝ))) *
        ∑ j ∈ Finset.Icc 1 (i - 1),
          (AggKernel.sum.rate (i - j) j / meanEnsembleKernel AggKernel.sum 3 2) *
            (selectionFunctional AggKernel.sum 3 1 (unmerge n.1 (i - j) j) /
              selectionFunctional AggKernel.sum 3 2 n.1)
    let rhsA2 := (2 / ((1 : ℝ) * meanEnsembleKernel AggKernel.const 3 2)) *
      ∑ i ∈ Finset.Icc 2 3, ∑ j ∈ Finset.Icc 1 (i - 1),
        (n.1 i : ℝ) * AggKernel.const.rate (i - j) j *
          (selectionFunctional AggKernel.const 3 1 (unmerge n.1 (i - j) j) /
            partitionFn AggKernel.const 3 2)
    rhs23 = 8 / 9 ∧
      partitionFn AggKernel.sum 3 2 / partitionFn AggKernel.sum 3 1 = 4 / 3 ∧
      rhsA2 = 2 ∧
      selectionFunctional AggKernel.const 3 2 n.1 / partitionFn AggKernel.const 3 1 = 1 := by
  intro n rhs23 rhsA2
  have hK32 : meanEnsembleKernel AggKernel.sum 3 2 = 3 / 2 := by
    rw [meanEnsembleKernel_sum_eq (by decide) (by decide)]; norm_num
  have hKC32 : meanEnsembleKernel AggKernel.const 3 2 = 1 := by
    rw [meanEnsembleKernel_def]
    have hm : ∀ m : FeasibleDist 3 2, meanKernel AggKernel.const 2 m.1 = 1 := fun m ↦ by
      rw [meanKernel_def, parentRate_const m (by decide) (by decide)]; norm_num
    rw [Finset.sum_congr rfl fun m _ ↦ by rw [hm m], ← Finset.sum_mul,
      sum_ensembleProb_eq_one AggKernel.const (by decide) (by decide), one_mul]
  have hsum_ratio : partitionFn AggKernel.sum 3 2 / partitionFn AggKernel.sum 3 1 = 4 / 3 := by
    rw [partitionFn_sum_eq (by decide) (by decide), partitionFn_sum_eq (by decide) (by decide),
      sumPartitionFn_def, sumPartitionFn_def]; norm_num
  have hconst_ratio :
      selectionFunctional AggKernel.const 3 2 n.1 / partitionFn AggKernel.const 3 1 = 1 := by
    rw [selectionFunctional_const (by decide : 2 < 3) n,
      partitionFn_const_eq (by decide) (by decide)]; norm_num
  have hrhs23 : rhs23 = 8 / 9 := by
    have hW1 := selectionFunctional_recursion_ratio AggKernel.sum (M := 3) (N := 1)
      (by decide) (by decide) n
    have hinner_eq : (∑ i ∈ Finset.Icc 2 3, ((n.1 i : ℝ) / ((3 : ℝ) - (1 : ℝ))) *
        ∑ j ∈ Finset.Icc 1 (i - 1),
          (AggKernel.sum.rate (i - j) j / meanEnsembleKernel AggKernel.sum 3 2) *
            (selectionFunctional AggKernel.sum 3 1 (unmerge n.1 (i - j) j) /
              selectionFunctional AggKernel.sum 3 2 n.1)) =
        1 / meanEnsembleKernel AggKernel.sum 3 2 := by
      have hfactor : ∀ i ∈ Finset.Icc 2 3, ((n.1 i : ℝ) / ((3 : ℝ) - (1 : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (i - 1),
            (AggKernel.sum.rate (i - j) j / meanEnsembleKernel AggKernel.sum 3 2) *
              (selectionFunctional AggKernel.sum 3 1 (unmerge n.1 (i - j) j) /
                selectionFunctional AggKernel.sum 3 2 n.1) =
          (1 / meanEnsembleKernel AggKernel.sum 3 2) *
            (((n.1 i : ℝ) / ((3 : ℝ) - (1 : ℝ))) * ∑ j ∈ Finset.Icc 1 (i - 1),
              (selectionFunctional AggKernel.sum 3 1 (unmerge n.1 (i - j) j) /
                selectionFunctional AggKernel.sum 3 2 n.1) *
                AggKernel.sum.rate (i - j) j) := fun i _ ↦ by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      simpa using congrArg ((1 / meanEnsembleKernel AggKernel.sum 3 2) * ·) hW1
    dsimp only [rhs23]; rw [hinner_eq, hK32]; norm_num
  have hrhsA2 : rhsA2 = 2 := by
    have hZ32 : partitionFn AggKernel.const 3 2 = 2 := by
      rw [partitionFn_const_eq (by decide) (by decide)]; norm_num
    have hW1_12 : selectionFunctional AggKernel.const 3 1 (unmerge n.1 2 1) = 1 := by
      obtain ⟨hfeas, _⟩ := unmerge_properties n (a := 2) (b := 1) (by decide) (by decide) (by
        simp only [n, singleClusterDist_val]; rw [Finsupp.single_eq_same])
      exact selectionFunctional_const (by decide : 1 < 3)
        ⟨unmerge n.1 2 1, hfeas.1, by rw [show 3 - 1 = 1 + 1 by rfl]; exact hfeas.2.1, hfeas.2.2⟩
    have hW1_21 : selectionFunctional AggKernel.const 3 1 (unmerge n.1 1 2) = 1 := by
      rw [unmerge_symm]; exact hW1_12
    dsimp only [rhsA2]
    rw [hKC32, hZ32, show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide),
      show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton,
      show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
    rw [AggKernel.const_rate, AggKernel.const_rate, AggKernel.const_rate, hW1_12, hW1_21]
    simp only [n, singleClusterDist_val, Finsupp.single_apply]
    norm_num
  exact ⟨hrhs23, hsum_ratio, hrhsA2, hconst_ratio⟩

/-- **Formalization Note 4 (`README.md`, `## Formalization Notes`)**:
At $M = 4, N = 2, k = 1$, the printed quasi-Gibbs product-kernel mean formula evaluates to
$81 / 128$, whereas the exact substitution of $w_k$ and $\Omega_{M,N}$ into the Gibbs mean
identity equals $27 / 64$ (`prod_quasiGibbs_meanClusterCount_ratio`). -/
theorem erratum_prodMean_counterexample :
    prodClusterWeight 1 *
        (((4 - 1 : ℕ) : ℝ) ^ (2 * (4 - 2 - 1 + 1)) * ((4 : ℕ).factorial : ℝ) *
          ((4 - 2).factorial : ℝ) /
          ((2 : ℝ) * (4 : ℝ) ^ (2 * (4 - 2)) * ((4 - 1).factorial : ℝ) *
            ((4 - 2 - 1 + 1).factorial : ℝ))) = 81 / 128 ∧
      prodClusterWeight 1 * (prodPartitionFn (4 - 1) (2 - 1) / prodPartitionFn 4 2) = 27 / 64 := by
  constructor
  · rw [prodClusterWeight_def]; norm_num [Nat.factorial]
  · rw [prodClusterWeight_def, prodPartitionFn_def, prodPartitionFn_def]; norm_num [Nat.factorial]

/-- **Formalization Note 5 (`README.md`, `## Formalization Notes`)**:
Using $n_k^* / k$ instead of $n_k^* / N$ on the left-hand side of the constant-kernel MPD gives
total weight $k \cdot (1 - \theta)\theta^{k-1}$, which sums to $2 \ne 1$ at $\theta = 1/2$. -/
theorem erratum_constMean_counterexample :
    ¬ HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * constKernelMPD (1 / 2) (k + 1)) 1 := by
  intro h1
  have h2 := hasSum_constKernelMPD_mean (θ := 1 / 2) (by norm_num) (by norm_num)
  have heq := h1.unique h2
  norm_num at heq

/-- **Formalization Note 6 (`README.md`, `## Formalization Notes`)**:
Omitting the logarithm from $\frac{M}{M - N + 1} \to \frac{1}{\theta}$ gives $1 / \theta = 2 \ne
\log 2 = \beta_{\mathrm{const}}(1/2)$ at $\theta = 1/2$. -/
theorem erratum_constBeta_missing_log_counterexample :
    (1 : ℝ) / (1 / 2 : ℝ) ≠ powerLawBeta 0 (1 / 2) := by
  rw [powerLawBeta_zero, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hlog : Real.log 2 < 2 :=
    (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans (by norm_num)
  exact hlog.ne'

/-- **Formalization Note 7 (`README.md`, `## Formalization Notes`)**:
Omitting the cluster mass weight $k$ inside $\sum n_k$ in $\phi_{\mathrm{sol}}$ and
$\phi_{\mathrm{gel}}$ yields $2 / 3 \ne 1$ at $M = 3, N = 2$. -/
theorem erratum_solGel_unweighted_counterexample :
    let n₀ : FeasibleDist 3 2 := extremeClusterDist 3 2 (by decide) (by decide)
    let P : FeasibleDist 3 2 → ℝ := fun n ↦ if n = n₀ then 1 else 0
    let kmax := maxClusterMass 3 2
    let k' := (kmax + 1) / 2
    let printedSol :=
      (1 / (3 : ℝ)) * ∑ n ∈ ensembleFinset 3 2, P n * ∑ k ∈ Finset.Icc 1 k', (n.1 k : ℝ)
    let printedGel := (1 / (3 : ℝ)) * ∑ n ∈ ensembleFinset 3 2,
      P n * ∑ k ∈ Finset.Icc (k' + 1) kmax, (n.1 k : ℝ)
    printedSol + printedGel = 2 / 3 ∧ solMassFraction P + gelMassFraction P = 1 := by
  intro n₀ P kmax k' printedSol printedGel
  have hP : ∑ n ∈ ensembleFinset 3 2, P n = 1 := by
    rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ by simp [P, hne])
      (fun hnot ↦ absurd ((mem_ensembleFinset_iff 3 2 n₀).mpr trivial) hnot)]
    simp [P]
  have hrep : solMassFraction P + gelMassFraction P = 1 :=
    solMassFraction_add_gelMassFraction_eq_one (by decide) (by decide) hP
  have hsum : printedSol + printedGel = 2 / 3 := by
    have hsplit : ∑ k ∈ Finset.Icc 1 k', (n₀.1 k : ℝ) +
        ∑ k ∈ Finset.Icc (k' + 1) kmax, (n₀.1 k : ℝ) = (2 : ℝ) := by
      have hk : kmax = 2 ∧ k' = 1 := by simp [kmax, k', maxClusterMass_def]
      rw [hk.1, hk.2, show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 2 2 = {2} by decide,
        Finset.sum_singleton, Finset.sum_singleton]
      exact_mod_cast (by
        have hc := n₀.sum_count
        have hsupp : n₀.1.support ⊆ {1, 2} := by
          simpa [show Finset.Icc 1 (3 - 2 + 1) = {1, 2} by decide] using n₀.support_subset_Icc
        simpa [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] using
          (n₀.1.sum_of_support_subset hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans hc :
        n₀.1 1 + n₀.1 2 = 2)
    have h1 : printedSol = (1 / (3 : ℝ)) * ∑ k ∈ Finset.Icc 1 k', (n₀.1 k : ℝ) := by
      dsimp only [printedSol]
      rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ by simp [P, hne])
        (fun hnot ↦ absurd ((mem_ensembleFinset_iff 3 2 n₀).mpr trivial) hnot)]
      simp [P]
    have h2 : printedGel = (1 / (3 : ℝ)) * ∑ k ∈ Finset.Icc (k' + 1) kmax, (n₀.1 k : ℝ) := by
      dsimp only [printedGel]
      rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ by simp [P, hne])
        (fun hnot ↦ absurd ((mem_ensembleFinset_iff 3 2 n₀).mpr trivial) hnot)]
      simp [P]
    rw [h1, h2, ← mul_add, hsplit]; norm_num
  exact ⟨hsum, hrep⟩

/-- **Formalization Note 8 (`README.md`, `## Formalization Notes`)**:
Both uncorrected continuous MPDs omit $e^x$ from Stirling's $k! \sim \sqrt{2\pi k} (k/e)^k$, so the
ratio $p_k^* / f_{\mathrm{print}}(k)$ diverges to $+\infty$ as $k \to \infty$ (whereas the
repaired asymptotics satisfy $p_k^* / f_{\mathrm{rep}}(k) \to 1$). -/
theorem erratum_continuousMPD_missing_exp_counterexample :
    Filter.Tendsto (fun k : ℕ ↦ sumKernelMPD (1 / 2) k / sumContinuousMPD (1 / 2) k)
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun k : ℕ ↦ prodKernelMPD (1 / 3) k / prodContinuousMPD (1 / 3) k)
      Filter.atTop Filter.atTop := by
  have hratio_stirling : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt Real.pi / Stirling.stirlingSeq k)
      Filter.atTop (𝓝 1) := by
    rw [← div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
      Stirling.tendsto_stirlingSeq_sqrt_pi (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hprod_div : Filter.Tendsto
      (fun k : ℕ ↦ (Real.sqrt Real.pi / Stirling.stirlingSeq k) * Real.exp (k : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop (by positivity) hratio_stirling hexp
  constructor
  · refine hprod_div.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hf_pos : 0 < sumContinuousMPD (1 / 2) k := by
      unfold sumContinuousMPD
      exact mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.sqrt_pos.mpr (by positivity)))
        (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hk_pos _))
    rw [sumKernelMPD_eq_sumContinuousMPD_div_stirling (by norm_num) hk]
    field_simp [hf_pos.ne']
  · refine hprod_div.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hf_pos : 0 < prodContinuousMPD (1 / 3) k := by
      unfold prodContinuousMPD
      exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.exp_pos _))
        (Real.rpow_pos_of_pos (by norm_num) _))
        (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num))
          (Real.rpow_pos_of_pos hk_pos _))
    rw [prodKernelMPD_eq_prodContinuousMPD_div_stirling (by norm_num) (by norm_num) hk]
    field_simp [hf_pos.ne']

private lemma multinomial_pair_eq {f : ℕ →₀ ℕ} {a b : ℕ} (hab : a ≠ b)
    (hsupp : f.support ⊆ {a, b}) :
    Nat.factorial (f a) * Nat.factorial (f b) * f.multinomial = Nat.factorial (f a + f b) := by
  rw [Finsupp.multinomial_eq_of_support_subset hsupp]
  simpa [Finset.prod_pair hab, Finset.sum_pair hab] using
    Nat.multinomial_spec ({a, b} : Finset ℕ) f

private lemma gibbsW_prod_five (f : ℕ →₀ ℕ) (hf5 : f 5 = 0) :
    gibbsSelectionFunctional prodClusterWeight 5 f =
      (1 : ℝ) ^ f 1 * (1 : ℝ) ^ f 2 * (2 : ℝ) ^ f 3 * (16 / 3 : ℝ) ^ f 4 := by
  rw [gibbsSelectionFunctional_def, show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    hf5, pow_zero, mul_one]
  have hw1 : prodClusterWeight 1 = 1 := by rw [prodClusterWeight_def]; norm_num
  have hw2 : prodClusterWeight 2 = 1 := by rw [prodClusterWeight_def]; norm_num
  have hw3 : prodClusterWeight 3 = 2 := by rw [prodClusterWeight_def]; norm_num [Nat.factorial]
  have hw4 : prodClusterWeight 4 = 16 / 3 := by
    rw [prodClusterWeight_def]; norm_num [Nat.factorial]
  rw [hw1, hw2, hw3, hw4]; ring

/-- **Formalization Note 9 (`README.md`, `## Formalization Notes`)**:
For a non-uniform kernel such as `AggKernel.prod` at $M = 5, N = 2, k = 1$, the rate-weighted
parent average in `meanClusterCount_sub_rateWeightedParent` equals $18 / 11$ rather than
$\langle n'_1 \rangle_{5,3} = 5 / 3$, so the unweighted parent difference equals $-31 / 33$ whereas
the discrete Smoluchowski right-hand side equals $-10 / 11$. -/
theorem erratum_smoluchowski_unweighted_counterexample :
    let lhs := meanClusterCount AggKernel.prod 5 2 1 - meanClusterCount AggKernel.prod 5 3 1
    let rhs := (2 / ((2 : ℝ) * ((2 : ℝ) + 1) * meanEnsembleKernel AggKernel.prod 5 3)) *
      ∑ n' ∈ ensembleFinset 5 3,
        ensembleProb AggKernel.prod 5 3 n' * discreteSmoluchowskiStep AggKernel.prod 5 n'.1 1
    lhs = -31 / 33 ∧ rhs = -10 / 11 ∧ lhs ≠ rhs := by
  intro lhs rhs
  let d53A : FeasibleDist 5 3 := ⟨Finsupp.single 1 2 + Finsupp.single 3 1, by simp,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp [Finsupp.sum_single_index],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp [Finsupp.sum_single_index]⟩
  let d53B : FeasibleDist 5 3 := ⟨Finsupp.single 1 1 + Finsupp.single 2 2, by simp,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp [Finsupp.sum_single_index],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp [Finsupp.sum_single_index]⟩
  let d52A : FeasibleDist 5 2 := ⟨Finsupp.single 1 1 + Finsupp.single 4 1, by simp,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp [Finsupp.sum_single_index],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp [Finsupp.sum_single_index]⟩
  let d52B : FeasibleDist 5 2 := ⟨Finsupp.single 2 1 + Finsupp.single 3 1, by simp,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp [Finsupp.sum_single_index],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp [Finsupp.sum_single_index]⟩
  have hne53 : d53A ≠ d53B := fun h ↦ by
    have h2 := DFunLike.congr_fun (congrArg Subtype.val h) 2
    simp [d53A, d53B] at h2
  have hne52 : d52A ≠ d52B := fun h ↦ by
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h) 1
    simp [d52A, d52B] at h1
  have hE53 : ensembleFinset 5 3 = {d53A, d53B} := by
    ext n; simp only [mem_ensembleFinset_iff, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsupp := n.support_subset_Icc
    have hsub : n.1.support ⊆ {1, 2, 3} := hsupp.trans (by decide)
    have hhi : ∀ k : ℕ, 4 ≤ k → n.1 k = 0 := fun k hk ↦
      Finsupp.notMem_support_iff.mp fun hs ↦ by
        have := (Finset.mem_Icc.mp (hsupp hs)).2; omega
    have hc : n.1 1 + n.1 2 + n.1 3 = 3 := by
      have h := (n.1.sum_of_support_subset hsub (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans
        n.sum_count
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at h
      omega
    have hm : 1 * n.1 1 + 2 * n.1 2 + 3 * n.1 3 = 5 := by
      have h := (n.1.sum_of_support_subset hsub (fun i c ↦ i * c)
        (fun _ _ ↦ by simp)).symm.trans n.sum_mass
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at h
      omega
    rcases (by omega :
        (n.1 1 = 2 ∧ n.1 2 = 0 ∧ n.1 3 = 1) ∨ (n.1 1 = 1 ∧ n.1 2 = 2 ∧ n.1 3 = 0)) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; refine Subtype.ext (Finsupp.ext fun k ↦ ?_)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with
        rfl | rfl | rfl | rfl | hk
      · rw [n.apply_zero, d53A.apply_zero]
      · simp [d53A, h1]
      · simp [d53A, h2]
      · simp [d53A, h3]
      · simp [d53A, hhi k hk, show (1 : ℕ) ≠ k by omega, show (3 : ℕ) ≠ k by omega]
    · right; refine Subtype.ext (Finsupp.ext fun k ↦ ?_)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with
        rfl | rfl | rfl | rfl | hk
      · rw [n.apply_zero, d53B.apply_zero]
      · simp [d53B, h1]
      · simp [d53B, h2]
      · simp [d53B, h3]
      · simp [d53B, hhi k hk, show (1 : ℕ) ≠ k by omega, show (2 : ℕ) ≠ k by omega]
  have hE52 : ensembleFinset 5 2 = {d52A, d52B} := by
    ext n; simp only [mem_ensembleFinset_iff, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsupp := n.support_subset_Icc
    have hsub : n.1.support ⊆ {1, 2, 3, 4} := hsupp.trans (by decide)
    have hhi : ∀ k : ℕ, 5 ≤ k → n.1 k = 0 := fun k hk ↦
      Finsupp.notMem_support_iff.mp fun hs ↦ by
        have := (Finset.mem_Icc.mp (hsupp hs)).2; omega
    have hc : n.1 1 + n.1 2 + n.1 3 + n.1 4 = 2 := by
      have h := (n.1.sum_of_support_subset hsub (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans
        n.sum_count
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      omega
    have hm : 1 * n.1 1 + 2 * n.1 2 + 3 * n.1 3 + 4 * n.1 4 = 5 := by
      have h := (n.1.sum_of_support_subset hsub (fun i c ↦ i * c)
        (fun _ _ ↦ by simp)).symm.trans n.sum_mass
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      omega
    rcases (by omega :
        (n.1 1 = 1 ∧ n.1 2 = 0 ∧ n.1 3 = 0 ∧ n.1 4 = 1) ∨
        (n.1 1 = 0 ∧ n.1 2 = 1 ∧ n.1 3 = 1 ∧ n.1 4 = 0)) with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; refine Subtype.ext (Finsupp.ext fun k ↦ ?_)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk
      · rw [n.apply_zero, d52A.apply_zero]
      · simp [d52A, h1]
      · simp [d52A, h2]
      · simp [d52A, h3]
      · simp [d52A, h4]
      · simp [d52A, hhi k hk, show (1 : ℕ) ≠ k by omega, show (4 : ℕ) ≠ k by omega]
    · right; refine Subtype.ext (Finsupp.ext fun k ↦ ?_)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk
      · rw [n.apply_zero, d52B.apply_zero]
      · simp [d52B, h1]
      · simp [d52B, h2]
      · simp [d52B, h3]
      · simp [d52B, h4]
      · simp [d52B, hhi k hk, show (2 : ℕ) ≠ k by omega, show (3 : ℕ) ≠ k by omega]
  have hm53A : d53A.1.multinomial = 3 := by
    have hs : d53A.1.support ⊆ {1, 3} := fun i hi ↦ by
      simp only [d53A, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply] at hi
      by_cases h1 : i = 1
      · simp [h1]
      · by_cases h3 : i = 3
        · simp [h3]
        · simp [Ne.symm h1, Ne.symm h3] at hi
    have h := multinomial_pair_eq (by decide : (1 : ℕ) ≠ 3) hs
    rw [show d53A.1 1 = 2 by simp [d53A], show d53A.1 3 = 1 by simp [d53A]] at h
    change 2 * d53A.1.multinomial = 6 at h; omega
  have hm53B : d53B.1.multinomial = 3 := by
    have hs : d53B.1.support ⊆ {1, 2} := fun i hi ↦ by
      simp only [d53B, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply] at hi
      by_cases h1 : i = 1
      · simp [h1]
      · by_cases h2 : i = 2
        · simp [h2]
        · simp [Ne.symm h1, Ne.symm h2] at hi
    have h := multinomial_pair_eq (by decide : (1 : ℕ) ≠ 2) hs
    rw [show d53B.1 1 = 1 by simp [d53B], show d53B.1 2 = 2 by simp [d53B]] at h
    change 2 * d53B.1.multinomial = 6 at h; omega
  have hm52A : d52A.1.multinomial = 2 := by
    have hs : d52A.1.support ⊆ {1, 4} := fun i hi ↦ by
      simp only [d52A, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply] at hi
      by_cases h1 : i = 1
      · simp [h1]
      · by_cases h4 : i = 4
        · simp [h4]
        · simp [Ne.symm h1, Ne.symm h4] at hi
    have h := multinomial_pair_eq (by decide : (1 : ℕ) ≠ 4) hs
    simp only [d52A, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h
    norm_num [Nat.factorial] at h; omega
  have hm52B : d52B.1.multinomial = 2 := by
    have hs : d52B.1.support ⊆ {2, 3} := fun i hi ↦ by
      simp only [d52B, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply] at hi
      by_cases h2 : i = 2
      · simp [h2]
      · by_cases h3 : i = 3
        · simp [h3]
        · simp [Ne.symm h2, Ne.symm h3] at hi
    have h := multinomial_pair_eq (by decide : (2 : ℕ) ≠ 3) hs
    simp only [d52B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h
    norm_num [Nat.factorial] at h; omega
  have hW53A : gibbsSelectionFunctional prodClusterWeight 5 d53A.1 = 2 := by
    rw [gibbsW_prod_five d53A.1 (by simp [d53A])]
    simp only [d53A, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hW53B : gibbsSelectionFunctional prodClusterWeight 5 d53B.1 = 1 := by
    rw [gibbsW_prod_five d53B.1 (by simp [d53B])]
    simp only [d53B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hW52A : gibbsSelectionFunctional prodClusterWeight 5 d52A.1 = 16 / 3 := by
    rw [gibbsW_prod_five d52A.1 (by simp [d52A])]
    simp only [d52A, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hW52B : gibbsSelectionFunctional prodClusterWeight 5 d52B.1 = 2 := by
    rw [gibbsW_prod_five d52B.1 (by simp [d52B])]
    simp only [d52B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hZ53 : gibbsPartitionFn prodClusterWeight 5 3 = 9 := by
    rw [gibbsPartitionFn_def, hE53, Finset.sum_pair hne53, hm53A, hm53B, hW53A, hW53B]
    norm_num
  have hZ52 : gibbsPartitionFn prodClusterWeight 5 2 = 44 / 3 := by
    rw [gibbsPartitionFn_def, hE52, Finset.sum_pair hne52, hm52A, hm52B, hW52A, hW52B]
    norm_num
  have hP53A : ensembleProb AggKernel.prod 5 3 d53A = 2 / 3 := by
    rw [ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight isGibbsClusterWeight_prod
      (by decide) (by decide), gibbsEnsembleProb_def, hm53A, hW53A, hZ53]; norm_num
  have hP53B : ensembleProb AggKernel.prod 5 3 d53B = 1 / 3 := by
    rw [ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight isGibbsClusterWeight_prod
      (by decide) (by decide), gibbsEnsembleProb_def, hm53B, hW53B, hZ53]; norm_num
  have hP52A : ensembleProb AggKernel.prod 5 2 d52A = 8 / 11 := by
    rw [ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight isGibbsClusterWeight_prod
      (by decide) (by decide), gibbsEnsembleProb_def, hm52A, hW52A, hZ52]; norm_num
  have hP52B : ensembleProb AggKernel.prod 5 2 d52B = 3 / 11 := by
    rw [ensembleProb_eq_gibbsEnsembleProb_of_isGibbsClusterWeight isGibbsClusterWeight_prod
      (by decide) (by decide), gibbsEnsembleProb_def, hm52B, hW52B, hZ52]; norm_num
  have hR53A : parentRate AggKernel.prod d53A.1 = 7 := by
    have hK := meanKernel_prod_eq_moments (M := 5) (N := 3) (by decide) (by decide) d53A
    rw [meanKernel_def] at hK; simp only [Nat.cast_ofNat] at hK
    have hsq : ∑ i ∈ Finset.Icc (1 : ℕ) 5, (i : ℝ) ^ 2 * (d53A.1 i : ℝ) / (3 : ℝ) = 11 / 3 := by
      rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [d53A, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
    rw [hsq] at hK; linarith
  have hR53B : parentRate AggKernel.prod d53B.1 = 8 := by
    have hK := meanKernel_prod_eq_moments (M := 5) (N := 3) (by decide) (by decide) d53B
    rw [meanKernel_def] at hK; simp only [Nat.cast_ofNat] at hK
    have hsq : ∑ i ∈ Finset.Icc (1 : ℕ) 5, (i : ℝ) ^ 2 * (d53B.1 i : ℝ) / (3 : ℝ) = 3 := by
      rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [d53B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
    rw [hsq] at hK; linarith
  have hRavg : meanParentRate AggKernel.prod 5 3 = 22 / 3 := by
    rw [meanParentRate_def, hE53, Finset.sum_pair hne53, hP53A, hP53B, hR53A, hR53B]; norm_num
  have hn53 : meanClusterCount AggKernel.prod 5 3 1 = 5 / 3 := by
    rw [meanClusterCount_def, hE53, Finset.sum_pair hne53, hP53A, hP53B]
    simp only [d53A, d53B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hn52 : meanClusterCount AggKernel.prod 5 2 1 = 8 / 11 := by
    rw [meanClusterCount_def, hE52, Finset.sum_pair hne52, hP52A, hP52B]
    simp only [d52A, d52B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hrw : (∑ n' ∈ ensembleFinset 5 3,
      ensembleProb AggKernel.prod 5 3 n' * parentRate AggKernel.prod n'.1 * (n'.1 1 : ℝ)) /
      meanParentRate AggKernel.prod 5 3 = 18 / 11 := by
    rw [hE53, Finset.sum_pair hne53, hP53A, hP53B, hR53A, hR53B, hRavg]
    simp only [d53A, d53B, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; norm_num
  have hlhs : lhs = -31 / 33 := by
    dsimp only [lhs]; rw [hn52, hn53]; norm_num
  have hrhs : rhs = -10 / 11 := by
    have hbal := meanClusterCount_sub_rateWeightedParent AggKernel.prod (M := 5) (N := 2)
      (by decide) (by decide) 1
    have hbal' : rhs = meanClusterCount AggKernel.prod 5 2 1 - (∑ n' ∈ ensembleFinset 5 3,
        ensembleProb AggKernel.prod 5 3 n' * parentRate AggKernel.prod n'.1 * (n'.1 1 : ℝ)) /
        meanParentRate AggKernel.prod 5 3 := by
      simpa only [Nat.cast_ofNat] using hbal.symm
    rw [hbal', hn52, hrw]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- **Formalization Note 10 (`README.md`, `## Formalization Notes`)**:
Refutes the printed sum- and product-kernel $M$-ratio $\beta$ formulas (Eq. (68),
`arxiv.tex:1052–1055`, and Eq. (79), `arxiv.tex:1249`):
1. At $M = 4, N = 2$, $\Omega_{5,2} / \Omega_{4,2} = 25 / 12 \ne \log(25 / 12)$ (sum) and
   $\Omega_{5,2} / \Omega_{4,2} = 625 / 192 \ne \log(625 / 192)$ (product), showing the printed
   $M$-ratios omit $\log$.
2. For every $\theta > 0$, the unlogged sum-kernel $M$-ratio limit satisfies
   $e^\theta / \theta \ne \theta - \log \theta$.
3. At $\theta = 1 / 2$ (and for every $\theta \in (0, 1)$ with $\theta e^\theta \ne 1$), the
   printed product-kernel $\beta$ formula $\theta - 2 \log \theta$ disagrees with
   `powerLawBeta 2 θ = 2 θ - log θ` (Table 3, line 1122). -/
theorem erratum_beta_ratio_counterexample :
    (sumPartitionFn 5 2 / sumPartitionFn 4 2 = 25 / 12 ∧
      sumPartitionFn 5 2 / sumPartitionFn 4 2 ≠
        Real.log (sumPartitionFn 5 2 / sumPartitionFn 4 2)) ∧
    (prodPartitionFn 5 2 / prodPartitionFn 4 2 = 625 / 192 ∧
      prodPartitionFn 5 2 / prodPartitionFn 4 2 ≠
        Real.log (prodPartitionFn 5 2 / prodPartitionFn 4 2)) ∧
    (∀ θ : ℝ, 0 < θ → Real.exp θ / θ ≠ θ - Real.log θ) ∧
    ((1 / 2 : ℝ) - 2 * Real.log (1 / 2) ≠ powerLawBeta 2 (1 / 2) ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1, θ * Real.exp θ ≠ 1 →
        θ - 2 * Real.log θ ≠ powerLawBeta 2 θ) := by
  have hsum_val : sumPartitionFn 5 2 / sumPartitionFn 4 2 = 25 / 12 := by
    rw [sumPartitionFn_ratio_M (by decide) (by decide)]; norm_num
  have hsum_ne : sumPartitionFn 5 2 / sumPartitionFn 4 2 ≠
      Real.log (sumPartitionFn 5 2 / sumPartitionFn 4 2) := by
    rw [hsum_val]
    have hlog : Real.log (25 / 12 : ℝ) < 25 / 12 :=
      (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans (by norm_num)
    exact hlog.ne'
  have hprod_val : prodPartitionFn 5 2 / prodPartitionFn 4 2 = 625 / 192 := by
    rw [prodPartitionFn_ratio_M (by decide) (by decide)]; norm_num
  have hprod_ne : prodPartitionFn 5 2 / prodPartitionFn 4 2 ≠
      Real.log (prodPartitionFn 5 2 / prodPartitionFn 4 2) := by
    rw [hprod_val]
    have hlog : Real.log (625 / 192 : ℝ) < 625 / 192 :=
      (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans (by norm_num)
    exact hlog.ne'
  have hsum_asymp : ∀ θ : ℝ, 0 < θ → Real.exp θ / θ ≠ θ - Real.log θ := by
    intro θ hθ heq
    have hmul : Real.exp θ = θ ^ 2 - θ * Real.log θ := by
      have := congrArg (· * θ) heq
      field_simp [hθ.ne'] at this ⊢
      linarith
    have hexp_gt_sq : θ ^ 2 < Real.exp θ := by
      have hsum4 := Real.sum_le_exp_of_nonneg hθ.le 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum4
      simp only [pow_zero, pow_one, Nat.factorial] at hsum4
      norm_num at hsum4
      have hpoly : θ ^ 2 < 1 + θ + θ ^ 2 / 2 + θ ^ 3 / 6 := by
        have hpos : 0 < θ * (θ - 3 / 2) ^ 2 + (15 / 4) * θ + 6 := by positivity
        linarith
      exact hpoly.trans_le hsum4
    rcases le_or_gt 1 θ with h1 | h1
    · have hlog_nn : 0 ≤ Real.log θ := Real.log_nonneg h1
      have hle : θ ^ 2 - θ * Real.log θ ≤ θ ^ 2 := by nlinarith
      linarith
    · have hlog_inv : -Real.log θ ≤ 1 / θ - 1 := by
        simpa [one_div, Real.log_inv] using Real.log_le_sub_one_of_pos (one_div_pos.mpr hθ)
      have hmul_log : -θ * Real.log θ ≤ 1 - θ := by
        calc -θ * Real.log θ = θ * (-Real.log θ) := by ring
          _ ≤ θ * (1 / θ - 1) := mul_le_mul_of_nonneg_left hlog_inv hθ.le
          _ = 1 - θ := by field_simp [hθ.ne']
      have hsq_le : θ ^ 2 - θ * Real.log θ ≤ 1 := by nlinarith
      have h1_lt : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr hθ
      linarith
  have hprod_gen : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, θ * Real.exp θ ≠ 1 →
      θ - 2 * Real.log θ ≠ powerLawBeta 2 θ := by
    intro θ hθ hne heq
    rw [powerLawBeta_two] at heq
    have hlog0 : Real.log (θ * Real.exp θ) = 0 := by
      rw [Real.log_mul hθ.1.ne' (Real.exp_ne_zero _), Real.log_exp]; linarith
    have hpos : 0 < θ * Real.exp θ := mul_pos hθ.1 (Real.exp_pos _)
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · linarith
    · exact hne h1
    · linarith
  have hprod_half : (1 / 2 : ℝ) - 2 * Real.log (1 / 2) ≠ powerLawBeta 2 (1 / 2) := by
    refine hprod_gen (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    intro h1
    have hexp_eq : Real.exp (1 / 2 : ℝ) = 2 := by linarith
    have hsq : Real.exp 1 = 4 := by
      calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + 1 / 2) := by norm_num
        _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
        _ = 4 := by rw [hexp_eq]; norm_num
    have hlt := Real.exp_one_lt_d9
    linarith
  exact ⟨⟨hsum_val, hsum_ne⟩, ⟨hprod_val, hprod_ne⟩, hsum_asymp, ⟨hprod_half, hprod_gen⟩⟩

end

end Papers.arxiv_2009_07017
