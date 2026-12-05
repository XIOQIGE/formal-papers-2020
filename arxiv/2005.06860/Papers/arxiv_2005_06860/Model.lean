module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Calviño, "Inference for a Step-Stress
   Model With Type-II and Progressive Type-II Censoring and Lognormally Distributed Lifetimes",
   arXiv:2005.06860 (v1), https://arxiv.org/abs/2005.06860. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogNormal.Quantile

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Cumulative Exposure Model for Lognormal Multiple Step-Stress Life Testing

Formalization of Sections I and II (Eqs. (1)–(5)) of Aida Calviño, *Inference for a Step-Stress
Model With Type-II and Progressive Type-II Censoring and Lognormally Distributed Lifetimes*
(`arXiv:2005.06860v1`).

## Main declarations

- `Papers.arxiv_2005_06860.stdNormCdf`, `Papers.arxiv_2005_06860.stdNormPdf`:
  standard normal CDF $\Phi$ and PDF $\phi$ built on `ProbabilityTheory.gaussianReal 0 1` and
  `gaussianPDFReal 0 1`.
- `Papers.arxiv_2005_06860.logNormalStepMeasure`, `Papers.arxiv_2005_06860.logNormalStepCdf`,
  `Papers.arxiv_2005_06860.logNormalStepPdf`: lognormal law, CDF $F_i$, and PDF $f_i$ under the
  linear link function $\mu_i = \gamma_0 + \gamma_1 x_i$ (Eqs. (1)–(3)).
- `Papers.arxiv_2005_06860.arrheniusStress`, `Papers.arxiv_2005_06860.inversePowerStress`:
  Arrhenius and inverse-power physical life-stress transformations recovering the linear link.
- `Papers.arxiv_2005_06860.StepStressDesign`: $m$-step accelerated life test design with stress
  covariates $x_1, \dots, x_m$ and strictly increasing change times
  $0 = \tau_0 < \tau_1 < \dots < \tau_{m-1}$.
- `Papers.arxiv_2005_06860.StepStressDesign.equivStartTime`: equivalent prior exposure time
  $s_{i-1}$ (Eq. (4)), proved to satisfy the recurrence and uniquely solve the cumulative
  exposure continuity equation.
- `Papers.arxiv_2005_06860.StepStressDesign.cumExposureCdf`,
  `Papers.arxiv_2005_06860.StepStressDesign.cumExposurePdf`,
  `Papers.arxiv_2005_06860.StepStressDesign.cumExposureMeasure`: global cumulative exposure CDF
  $G(t)$ (Eq. (5)), PDF $g(t)$, continuity across step boundaries, piecewise differentiability
  $G'(t) = g(t)$, strict monotonicity on $[0, \infty)$, and probability-measure identification.

## Source correspondence

Compiled source `StepStressCalvino.tex` (`arXiv:2005.06860v1`):
- Section I (Section 1; Eq. (3) and Arrhenius / inverse-power equations): `linearLink`,
  `arrheniusStress`, `inversePowerStress`, `exp_linearLink_inversePower`,
  `exp_linearLink_arrhenius`.
- Section II (Section 2; Eqs. (1)–(5), Fig. 1): `logNormalStepCdf`, `logNormalStepPdf`,
  `equivStartTime`, `equivStartTime_succ`, `logNormalStepCdf_equivStartTime_eq`,
  `equivStartTime_unique_of_eq`, `cumExposureCdf`, `cumExposurePdf`, `continuous_cumExposureCdf`,
  `hasDerivAt_cumExposureCdf`, `strictMonoOn_cumExposureCdf`, `cdf_cumExposureMeasure_eq`.

## Formalization notes

- Section II prose (line 91) writes half-open intervals $[\tau_{i-1}, \tau_i)$ while Eq. (5)
  writes $(\tau_{i-1}, \tau_i]$; the formalization follows Eq. (5) consistently (differing only
  on measure-zero boundary points where $G$ is continuous).
- `StepStressDesign` leaves the stress covariate sequence `stress : Fin m → ℝ` unconstrained
  (generalizing Section II's $x_1 < \dots < x_m$ notation) so that both increasing covariates
  (such as inverse-power $x_i = \log V_i$) and strictly decreasing Arrhenius covariates
  $x_i = 1 / (k V_i)$ (Section I and Section V footnote 4) are supported directly.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2005_06860

/-! ### Standard normal and step-level lognormal distributions -/

section StepDistributions

/-- Standard normal cumulative distribution function $\Phi(z)$. -/
def stdNormCdf (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

/-- Standard normal probability density function $\phi(z) = (2\pi)^{-1/2} \exp(-z^2/2)$. -/
def stdNormPdf (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z

/-- Variance parameter $\sigma^2 \in \mathbb{R}_{\ge 0}$ associated with scale $\sigma$. -/
def scaleSq (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

@[simp]
theorem coe_scaleSq (σ : ℝ) : ((scaleSq σ : ℝ≥0) : ℝ) = σ ^ 2 := by
  unfold scaleSq
  rfl

theorem scaleSq_ne_zero {σ : ℝ} (hσ : 0 < σ) : scaleSq σ ≠ 0 := by
  intro h
  have : σ ^ 2 = 0 := congrArg NNReal.toReal h
  linarith [sq_pos_of_pos hσ]

/-- Linear link function $\mu(x) = \gamma_0 + \gamma_1 x$ (Eq. (3)). -/
def linearLink (γ₀ γ₁ x : ℝ) : ℝ :=
  γ₀ + γ₁ * x

@[simp]
theorem linearLink_apply (γ₀ γ₁ x : ℝ) : linearLink γ₀ γ₁ x = γ₀ + γ₁ * x := by
  unfold linearLink; rfl

/-- Lognormal lifetime law at stress level $x$ under linear link $\mu = \gamma_0 + \gamma_1 x$
and scale $\sigma$. -/
def logNormalStepMeasure (γ₀ γ₁ σ x : ℝ) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure (linearLink γ₀ γ₁ x) (scaleSq σ)

theorem logNormalStepMeasure_def (γ₀ γ₁ σ x : ℝ) :
    logNormalStepMeasure γ₀ γ₁ σ x =
      TauCeti.Probability.logNormalMeasure (linearLink γ₀ γ₁ x) (scaleSq σ) := by
  unfold logNormalStepMeasure; rfl

/-- Cumulative distribution function $F_i(t; \mu_i, \sigma)$ of a lognormal lifetime at stress level
$x$ (Eq. (1)). -/
def logNormalStepCdf (γ₀ γ₁ σ x t : ℝ) : ℝ :=
  cdf (logNormalStepMeasure γ₀ γ₁ σ x) t

/-- Probability density function $f_i(t; \mu_i, \sigma)$ of a lognormal lifetime at stress level
$x$ (Eq. (2)). -/
def logNormalStepPdf (γ₀ γ₁ σ x t : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (linearLink γ₀ γ₁ x) (scaleSq σ) t

/-- Closed-form expression for $\phi(z)$. -/
theorem stdNormPdf_eq (z : ℝ) :
    stdNormPdf z = (√(2 * π))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  simp [stdNormPdf, gaussianPDFReal]

/-- Positivity of $\phi(z)$. -/
theorem stdNormPdf_pos (z : ℝ) : 0 < stdNormPdf z :=
  gaussianPDFReal_pos 0 1 z one_ne_zero

/-- Derivative $\phi'(z) = -z \phi(z)$ of the standard normal PDF. -/
theorem hasDerivAt_stdNormPdf (z : ℝ) :
    HasDerivAt stdNormPdf (-z * stdNormPdf z) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-z) z := by
    convert (((hasDerivAt_pow 2 z).neg).div_const (2 : ℝ)) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2))
      ((√(2 * π))⁻¹ * (Real.exp (-z ^ 2 / 2) * (-z))) z :=
    (Real.hasDerivAt_exp _ |>.comp z h1).const_mul _
  have hfun : stdNormPdf = fun u : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) :=
    funext stdNormPdf_eq
  rw [hfun]
  convert h2 using 1
  ring

/-- Derivative $\Phi'(z) = \phi(z)$ of the standard normal CDF. -/
theorem hasDerivAt_stdNormCdf (z : ℝ) :
    HasDerivAt stdNormCdf (stdNormPdf z) z :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z

/-- Continuity of $\Phi$ on $\mathbb{R}$. -/
theorem continuous_stdNormCdf : Continuous stdNormCdf :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_stdNormCdf z).continuousAt

/-- Strict monotonicity of $\Phi$ on $\mathbb{R}$. -/
theorem strictMono_stdNormCdf : StrictMono stdNormCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Positivity $0 < \Phi(z)$. -/
theorem stdNormCdf_pos (z : ℝ) : 0 < stdNormCdf z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- Upper bound $\Phi(z) < 1$. -/
theorem stdNormCdf_lt_one (z : ℝ) : stdNormCdf z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-- Symmetry $\Phi(-z) = 1 - \Phi(z)$. -/
theorem stdNormCdf_neg (z : ℝ) : stdNormCdf (-z) = 1 - stdNormCdf z :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

/-- Standardization of step-level lognormal CDF:
$F_i(t; \mu_i, \sigma) = \Phi((\log t - \mu_i)/\sigma)$ for `0 < σ` and `0 < t` (Eq. (1)). -/
theorem logNormalStepCdf_eq_stdNormCdf {γ₀ γ₁ σ x t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    logNormalStepCdf γ₀ γ₁ σ x t = stdNormCdf ((Real.log t - linearLink γ₀ γ₁ x) / σ) := by
  have hv : scaleSq σ ≠ 0 := scaleSq_ne_zero hσ
  have hsqrt : √(2 * ((scaleSq σ : ℝ≥0) : ℝ)) = √2 * σ := by
    rw [coe_scaleSq, Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  rw [logNormalStepCdf, logNormalStepMeasure,
    TauCeti.Probability.cdf_logNormalMeasure_eq _ hv t, ite_eq_right (not_le.mpr ht),
    stdNormCdf, TauCeti.Probability.cdf_gaussianReal_zero_one, hsqrt, div_div, mul_comm √2 σ]

/-- Standardization of step-level lognormal PDF:
$f_i(t; \mu_i, \sigma) = (\sigma t)^{-1} \phi((\log t - \mu_i)/\sigma)$ for `0 < σ` and `0 < t`
(Eq. (2)). -/
theorem logNormalStepPdf_eq_stdNormPdf {γ₀ γ₁ σ x t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    logNormalStepPdf γ₀ γ₁ σ x t =
      (σ * t)⁻¹ * stdNormPdf ((Real.log t - linearLink γ₀ γ₁ x) / σ) := by
  rw [logNormalStepPdf, TauCeti.Probability.logNormalPDFReal_of_pos ht, stdNormPdf_eq,
    coe_scaleSq, show 2 * π * σ ^ 2 = (2 * π) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpow : -((Real.log t - linearLink γ₀ γ₁ x) / σ) ^ 2 / 2 =
      -(Real.log t - linearLink γ₀ γ₁ x) ^ 2 / (2 * σ ^ 2) := by
    field_simp
  rw [hpow, mul_inv, mul_inv]
  ring

/-- Derivative of $t \mapsto F_i(t; \mu_i, \sigma)$ at any `t > 0` equals
$f_i(t; \mu_i, \sigma)$. -/
theorem hasDerivAt_logNormalStepCdf
    {γ₀ γ₁ σ x t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    HasDerivAt (logNormalStepCdf γ₀ γ₁ σ x)
      (logNormalStepPdf γ₀ γ₁ σ x t) t := by
  have hz :
      HasDerivAt (fun u : ℝ ↦ (Real.log u - linearLink γ₀ γ₁ x) / σ) ((σ * t)⁻¹) t := by
    have hlog := (Real.hasDerivAt_log ht.ne').sub_const (linearLink γ₀ γ₁ x)
    convert hlog.div_const σ using 1
    field_simp
  have hcomp := (hasDerivAt_stdNormCdf ((Real.log t - linearLink γ₀ γ₁ x) / σ)).comp t hz
  have hev : logNormalStepCdf γ₀ γ₁ σ x =ᶠ[𝓝 t]
      fun u : ℝ ↦ stdNormCdf ((Real.log u - linearLink γ₀ γ₁ x) / σ) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact logNormalStepCdf_eq_stdNormCdf hσ hu
  refine (HasDerivAt.congr_of_eventuallyEq hcomp hev).congr_deriv ?_
  rw [logNormalStepPdf_eq_stdNormPdf hσ ht]
  ring

end StepDistributions

/-! ### Physical life-stress link transformations (Section 1) -/

section PhysicalLinks

/-- Transformed stress covariate $x = \log V$ for the inverse-power law $T = A V^\eta$. -/
def inversePowerStress (V : ℝ) : ℝ :=
  Real.log V

@[simp]
theorem inversePowerStress_apply (V : ℝ) : inversePowerStress V = Real.log V := by
  unfold inversePowerStress; rfl

/-- Transformed stress covariate $x = 1 / (k V)$ for the Arrhenius law $T = A \exp(E / (k V))$. -/
def arrheniusStress (k V : ℝ) : ℝ :=
  1 / (k * V)

@[simp]
theorem arrheniusStress_apply (k V : ℝ) : arrheniusStress k V = 1 / (k * V) := by
  unfold arrheniusStress; rfl

/-- Under the inverse-power transformation $x = \log V$, $\gamma_0 = \log A$, $\gamma_1 = \eta$,
the linear link satisfies $\exp(\gamma_0 + \gamma_1 x) = A V^\eta$ for `0 < A` and `0 < V`. -/
theorem exp_linearLink_inversePower {A η V : ℝ} (hA : 0 < A) (hV : 0 < V) :
    Real.exp (linearLink (Real.log A) η (inversePowerStress V)) = A * V ^ η := by
  rw [linearLink, inversePowerStress, Real.exp_add, Real.exp_log hA, mul_comm η,
    Real.rpow_def_of_pos hV]

/-- Under the Arrhenius transformation $x = 1/(k V)$, $\gamma_0 = \log A$, $\gamma_1 = E$,
the linear link satisfies $\exp(\gamma_0 + \gamma_1 x) = A \exp(E / (k V))$ for `0 < A`. -/
theorem exp_linearLink_arrhenius {A E k V : ℝ} (hA : 0 < A) :
    Real.exp (linearLink (Real.log A) E (arrheniusStress k V)) = A * Real.exp (E / (k * V)) := by
  rw [linearLink, arrheniusStress, Real.exp_add, Real.exp_log hA]
  ring_nf

end PhysicalLinks

/-! ### Multiple step-stress design and cumulative exposure model (Section 2) -/

section CumulativeExposure

/-- A multiple step-stress experimental design with `m ≥ 1` steps, stress covariate values
`x_1, ..., x_m` (supporting both increasing covariates such as inverse-power `log V_i` and
decreasing Kelvin Arrhenius covariates `1 / (k * V_i)` from Sections I, V, and VI), and strictly
increasing stress change times `0 = τ_0 < τ_1 < ... < τ_{m-1}`. Indices are `0`-based. -/
@[ext]
structure StepStressDesign (m : ℕ) where
  /-- Positivity of the number of stress steps (`m ≥ 1`). -/
  hm : 1 ≤ m
  /-- Stress covariate levels $x_1, x_2, \dots, x_m$. -/
  stress : Fin m → ℝ
  /-- Stress change times $\tau_0, \tau_1, \dots, \tau_{m-1}$ with $\tau_0 = 0$. -/
  changeTime : Fin m → ℝ
  /-- Initial experiment start time $\tau_0 = 0$. -/
  changeTime_zero : changeTime ⟨0, hm⟩ = 0
  /-- Strict monotonicity of stress change times. -/
  strictMono_changeTime : StrictMono changeTime

namespace StepStressDesign

variable {m : ℕ} (d : StepStressDesign m)

/-- Every stress change time is nonnegative (`0 ≤ τ_i`), and strictly positive for `i > 0`. -/
theorem changeTime_nonneg (i : Fin m) : 0 ≤ d.changeTime i := by
  rw [← d.changeTime_zero]
  exact d.strictMono_changeTime.monotone (Nat.zero_le i.val)

/-- Strict positivity of stress change times for `i > 0`. -/
theorem changeTime_pos {i : Fin m} (hi : 0 < i.val) : 0 < d.changeTime i := by
  rw [← d.changeTime_zero]
  exact d.strictMono_changeTime hi

/-- Equivalent prior exposure time $s_{i-1}$ at the start of step `i` (`0`-indexed), given by the
closed-form sum $\sum_{h=1}^{i} (\tau_h - \tau_{h-1}) \exp(\gamma_1 (x_i - x_{h-1}))$
(Section II, Eq. (5) discussion). -/
def equivStartTime (γ₁ : ℝ) (i : Fin m) : ℝ :=
  ∑ h ∈ (Finset.Iio i).attach,
    (d.changeTime ⟨h.1.val + 1,
      Nat.lt_of_le_of_lt (Fin.lt_def.mp (Finset.mem_Iio.mp h.property)) i.isLt⟩ -
      d.changeTime h.1) * Real.exp (γ₁ * (d.stress i - d.stress h.1))

theorem equivStartTime_def (γ₁ : ℝ) (i : Fin m) :
    d.equivStartTime γ₁ i =
      ∑ h ∈ (Finset.Iio i).attach,
        (d.changeTime ⟨h.1.val + 1,
          Nat.lt_of_le_of_lt (Fin.lt_def.mp (Finset.mem_Iio.mp h.property)) i.isLt⟩ -
          d.changeTime h.1) * Real.exp (γ₁ * (d.stress i - d.stress h.1)) := by
  unfold equivStartTime; rfl

/-- Initial equivalent start time vanishes: $s_0 = 0$. -/
@[simp]
theorem equivStartTime_zero (γ₁ : ℝ) : d.equivStartTime γ₁ ⟨0, d.hm⟩ = 0 := by
  rw [equivStartTime]
  have hempty : (Finset.Iio (⟨0, d.hm⟩ : Fin m)).attach = ∅ := by
    ext ⟨h, hh⟩
    simp only [Finset.mem_Iio, Fin.lt_def] at hh
    omega
  rw [hempty, Finset.sum_empty]

/-- Nonnegativity of equivalent prior exposure times $s_{i-1} \ge 0$. -/
theorem equivStartTime_nonneg (γ₁ : ℝ) (i : Fin m) : 0 ≤ d.equivStartTime γ₁ i := by
  refine Finset.sum_nonneg fun h _ ↦ ?_
  have hlt : h.1.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp h.property)
  have hτ : 0 ≤ d.changeTime ⟨h.1.val + 1, Nat.lt_of_le_of_lt hlt i.isLt⟩ - d.changeTime h.1 :=
    sub_nonneg.mpr (d.strictMono_changeTime.monotone (Nat.le_succ h.1.val))
  exact mul_nonneg hτ (Real.exp_nonneg _)

/-- Recurrence relation $s_i = (\tau_{i+1} + s_{i-1} - \tau_i) \exp(\mu_{i+1} - \mu_i)$
connecting consecutive equivalent start times (Section II, Eq. (5) discussion). -/
theorem equivStartTime_succ (γ₀ γ₁ : ℝ) {k : ℕ} (hk : k + 1 < m) :
    d.equivStartTime γ₁ ⟨k + 1, hk⟩ =
      (d.changeTime ⟨k + 1, hk⟩ + d.equivStartTime γ₁ ⟨k, Nat.lt_of_succ_lt hk⟩ -
        d.changeTime ⟨k, Nat.lt_of_succ_lt hk⟩) *
      Real.exp (linearLink γ₀ γ₁ (d.stress ⟨k + 1, hk⟩) -
        linearLink γ₀ γ₁ (d.stress ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  let ik : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
  let ik1 : Fin m := ⟨k + 1, hk⟩
  let emb : {x : Fin m // x ∈ Finset.Iio ik} ↪ {x : Fin m // x ∈ Finset.Iio ik1} :=
    ⟨fun h ↦ ⟨h.1, Finset.mem_Iio.mpr
        (lt_trans (Finset.mem_Iio.mp h.property) (Nat.lt_succ_self k))⟩,
     fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
  have hsplit : (Finset.Iio ik1).attach =
      insert ⟨ik, Finset.mem_Iio.mpr (Nat.lt_succ_self k)⟩ ((Finset.Iio ik).attach.map emb) := by
    ext ⟨h, hh⟩
    simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_map,
      Subtype.mk.injEq, Fin.ext_iff, emb, ik, ik1]
    simp only [Finset.mem_Iio, Fin.lt_def, ik1] at hh
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
    · right
      exact ⟨⟨h, Finset.mem_Iio.mpr hlt⟩, trivial, rfl⟩
    · left; rfl
  have hnotmem :
      (⟨ik, Finset.mem_Iio.mpr (Nat.lt_succ_self k)⟩ : {x : Fin m // x ∈ Finset.Iio ik1}) ∉
        (Finset.Iio ik).attach.map emb := by
    simp only [Finset.mem_map, Finset.mem_attach,
      true_and, not_exists, emb]
    intro h hh
    have hlt := Fin.lt_def.mp (Finset.mem_Iio.mp h.property)
    have hval : h.1 = ik := congrArg Subtype.val hh
    rw [hval] at hlt
    exact Nat.lt_irrefl k hlt
  have hμ : linearLink γ₀ γ₁ (d.stress ik1) - linearLink γ₀ γ₁ (d.stress ik) =
      γ₁ * (d.stress ik1 - d.stress ik) := by
    simp only [linearLink]; ring
  rw [equivStartTime, hsplit, Finset.sum_insert hnotmem, Finset.sum_map, hμ]
  have hsum :
      (∑ h ∈ (Finset.Iio ik).attach,
        (d.changeTime ⟨(emb h).1.val + 1, Nat.lt_of_le_of_lt
          (Fin.lt_def.mp (Finset.mem_Iio.mp (emb h).property)) ik1.isLt⟩ - d.changeTime (emb h).1) *
          Real.exp (γ₁ * (d.stress ik1 - d.stress (emb h).1))) =
      d.equivStartTime γ₁ ik * Real.exp (γ₁ * (d.stress ik1 - d.stress ik)) := by
    rw [equivStartTime, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hemb_val : (emb h).1 = h.1 := rfl
    simp only [hemb_val]
    have hexp : γ₁ * (d.stress ik1 - d.stress h.1) =
        γ₁ * (d.stress ik - d.stress h.1) + γ₁ * (d.stress ik1 - d.stress ik) := by ring
    rw [hexp, Real.exp_add, mul_assoc]
  rw [hsum]
  dsimp only [ik, ik1]
  ring

/-- Strict positivity of $s_{i-1}$ for every step after the first (`0 < i.val`). -/
theorem equivStartTime_pos (γ₁ : ℝ) {i : Fin m} (hi : 0 < i.val) :
    0 < d.equivStartTime γ₁ i := by
  rcases i with ⟨_ | k, hi_lt⟩
  · exact (Nat.lt_irrefl 0 hi).elim
  · rw [d.equivStartTime_succ 0 γ₁ hi_lt]
    have hτ : 0 < d.changeTime ⟨k + 1, hi_lt⟩ - d.changeTime ⟨k, Nat.lt_of_succ_lt hi_lt⟩ :=
      sub_pos.mpr (d.strictMono_changeTime (Nat.lt_succ_self k))
    have hs := d.equivStartTime_nonneg γ₁ ⟨k, Nat.lt_of_succ_lt hi_lt⟩
    exact mul_pos (by linarith) (Real.exp_pos _)

/-- **Cumulative exposure continuity equation (Eq. (4))**:
$F_{i+1}(s_i; \mu_{i+1}, \sigma) = F_i(\tau_{i+1} + s_{i-1} - \tau_i; \mu_i, \sigma)$. -/
theorem logNormalStepCdf_equivStartTime_eq (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} (hk : k + 1 < m) :
    logNormalStepCdf γ₀ γ₁ σ (d.stress ⟨k + 1, hk⟩) (d.equivStartTime γ₁ ⟨k + 1, hk⟩) =
      logNormalStepCdf γ₀ γ₁ σ (d.stress ⟨k, Nat.lt_of_succ_lt hk⟩)
        (d.changeTime ⟨k + 1, hk⟩ + d.equivStartTime γ₁ ⟨k, Nat.lt_of_succ_lt hk⟩ -
          d.changeTime ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  let ik : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
  let ik1 : Fin m := ⟨k + 1, hk⟩
  have hs1 : 0 < d.equivStartTime γ₁ ik1 := d.equivStartTime_pos γ₁ (Nat.succ_pos k)
  have hΔ : 0 < d.changeTime ik1 + d.equivStartTime γ₁ ik - d.changeTime ik := by
    have hτ : 0 < d.changeTime ik1 - d.changeTime ik :=
      sub_pos.mpr (d.strictMono_changeTime (Nat.lt_succ_self k))
    linarith [d.equivStartTime_nonneg γ₁ ik]
  rw [logNormalStepCdf_eq_stdNormCdf hσ hs1, logNormalStepCdf_eq_stdNormCdf hσ hΔ]
  congr 1
  rw [d.equivStartTime_succ γ₀ γ₁ hk, Real.log_mul hΔ.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **Uniqueness of the equivalent start time (Eq. (4))**: any positive $s > 0$ solving
$F_{i+1}(s; \mu_{i+1}, \sigma) = F_i(\tau_{i+1} + s_{i-1} - \tau_i; \mu_i, \sigma)$ equals $s_i$. -/
theorem equivStartTime_unique_of_eq (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} (hk : k + 1 < m) {s : ℝ} (hs : 0 < s)
    (heq : logNormalStepCdf γ₀ γ₁ σ (d.stress ⟨k + 1, hk⟩) s =
      logNormalStepCdf γ₀ γ₁ σ (d.stress ⟨k, Nat.lt_of_succ_lt hk⟩)
        (d.changeTime ⟨k + 1, hk⟩ + d.equivStartTime γ₁ ⟨k, Nat.lt_of_succ_lt hk⟩ -
          d.changeTime ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    s = d.equivStartTime γ₁ ⟨k + 1, hk⟩ := by
  rw [← d.logNormalStepCdf_equivStartTime_eq γ₀ γ₁ hσ hk] at heq
  have hs1 : 0 < d.equivStartTime γ₁ ⟨k + 1, hk⟩ := d.equivStartTime_pos γ₁ (Nat.succ_pos k)
  rw [logNormalStepCdf_eq_stdNormCdf hσ hs, logNormalStepCdf_eq_stdNormCdf hσ hs1] at heq
  have hinj := strictMono_stdNormCdf.injective heq
  have hlog : Real.log s = Real.log (d.equivStartTime γ₁ ⟨k + 1, hk⟩) := by
    have : (Real.log s - linearLink γ₀ γ₁ (d.stress ⟨k + 1, hk⟩)) / σ * σ =
        (Real.log (d.equivStartTime γ₁ ⟨k + 1, hk⟩) -
          linearLink γ₀ γ₁ (d.stress ⟨k + 1, hk⟩)) / σ * σ := by rw [hinj]
    simp only [div_mul_cancel₀ _ hσ.ne'] at this
    linarith
  exact Real.log_injOn_pos hs hs1 hlog

/-- Time interval $(\tau_i, \tau_{i+1}]$ (or $(\tau_{m-1}, \infty)$ for $i = m - 1$) on which
step `i` is active (Eq. (5)). -/
def stepInterval (i : Fin m) : Set ℝ :=
  if h : i.val + 1 < m then
    Set.Ioc (d.changeTime i) (d.changeTime ⟨i.val + 1, h⟩)
  else
    Set.Ioi (d.changeTime i)

theorem measurableSet_stepInterval (i : Fin m) : MeasurableSet (d.stepInterval i) := by
  rw [stepInterval]
  split_ifs <;> measurability

theorem pos_of_mem_stepInterval {i : Fin m} {t : ℝ} (ht : t ∈ d.stepInterval i) : 0 < t := by
  rw [stepInterval] at ht
  split_ifs at ht with h
  · exact lt_of_le_of_lt (d.changeTime_nonneg i) ht.1
  · exact lt_of_le_of_lt (d.changeTime_nonneg i) ht

/-- Active step index `i : Fin m` at time `t : ℝ`: for `t > 0`, the unique step with
`t ∈ stepInterval d i`; defaults to `0` for `t ≤ 0`. -/
def activeStep (t : ℝ) : Fin m := by
  classical
  exact if ht : 0 < t then
    (Finset.univ.filter (fun i : Fin m ↦ d.changeTime i < t)).max'
      ⟨⟨0, d.hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [d.changeTime_zero]⟩⟩
  else
    ⟨0, d.hm⟩

/-- For `t > 0`, the active step satisfies `τ_{activeStep d t} < t`. -/
theorem changeTime_activeStep_lt {t : ℝ} (ht : 0 < t) :
    d.changeTime (d.activeStep t) < t := by
  classical
  have hmem : d.activeStep t ∈ Finset.univ.filter (fun i : Fin m ↦ d.changeTime i < t) := by
    rw [activeStep, dite_eq_left ht]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- For `t > 0` and any step `j > activeStep d t`, we have `t ≤ τ_j`. -/
theorem le_changeTime_of_activeStep_lt {t : ℝ} (ht : 0 < t) {j : Fin m}
    (hj : d.activeStep t < j) : t ≤ d.changeTime j := by
  classical
  rw [activeStep, dite_eq_left ht] at hj
  by_contra hlt
  push Not at hlt
  have hmem : j ∈ Finset.univ.filter (fun i : Fin m ↦ d.changeTime i < t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
  exact not_le.mpr hj (Finset.le_max' _ j hmem)

/-- Characterization of `activeStep d t = i` for `t > 0`: `τ_i < t` and (if `i + 1 < m`)
`t ≤ τ_{i+1}`. -/
theorem activeStep_eq_iff {t : ℝ} (ht : 0 < t) (i : Fin m) :
    d.activeStep t = i ↔
      d.changeTime i < t ∧ ∀ (h : i.val + 1 < m), t ≤ d.changeTime ⟨i.val + 1, h⟩ := by
  constructor
  · rintro rfl
    exact ⟨d.changeTime_activeStep_lt ht, fun h ↦ d.le_changeTime_of_activeStep_lt ht
      (Nat.lt_succ_self _)⟩
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hi1 : i.val + 1 < m := Nat.lt_of_le_of_lt hgt (d.activeStep t).2
      have hle := hhi hi1
      have hlt : d.changeTime ⟨i.val + 1, hi1⟩ ≤ d.changeTime (d.activeStep t) :=
        d.strictMono_changeTime.monotone hgt
      linarith [d.changeTime_activeStep_lt ht]
    · classical
      rw [activeStep, dite_eq_left ht]
      exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlo⟩)

/-- Membership in `stepInterval d i` characterizes `0 < t ∧ activeStep d t = i`. -/
theorem mem_stepInterval_iff {t : ℝ} {i : Fin m} :
    t ∈ d.stepInterval i ↔ 0 < t ∧ d.activeStep t = i := by
  constructor
  · intro hm
    have ht : 0 < t := d.pos_of_mem_stepInterval hm
    refine ⟨ht, (d.activeStep_eq_iff ht i).mpr ?_⟩
    rw [stepInterval] at hm
    split_ifs at hm with h
    · exact ⟨hm.1, fun _ ↦ hm.2⟩
    · exact ⟨hm, fun h' ↦ (h h').elim⟩
  · rintro ⟨ht, rfl⟩
    rw [stepInterval]
    split_ifs with h
    · exact ⟨d.changeTime_activeStep_lt ht,
        d.le_changeTime_of_activeStep_lt ht (Nat.lt_succ_self _)⟩
    · exact d.changeTime_activeStep_lt ht

/-- Shifted effective lifetime $t + s_{i-1} - \tau_{i-1}$ at step `i` (Eq. (5)). -/
def shiftedTime (γ₁ : ℝ) (i : Fin m) (t : ℝ) : ℝ :=
  t + d.equivStartTime γ₁ i - d.changeTime i

@[simp]
theorem shiftedTime_apply (γ₁ : ℝ) (i : Fin m) (t : ℝ) :
    d.shiftedTime γ₁ i t = t + d.equivStartTime γ₁ i - d.changeTime i := by
  unfold shiftedTime; rfl

/-- Shifted effective lifetime is strictly positive whenever `τ_i < t`. -/
theorem shiftedTime_pos (γ₁ : ℝ) {i : Fin m} {t : ℝ} (ht : d.changeTime i < t) :
    0 < d.shiftedTime γ₁ i t := by
  rw [shiftedTime]
  linarith [d.equivStartTime_nonneg γ₁ i]

/-- Global cumulative exposure CDF $G(t)$ of a test unit under the multiple step-stress model
(Eq. (5)), equal to `0` for `t ≤ 0` and $F_i(t + s_{i-1} - \tau_{i-1}; \mu_i, \sigma)$
on step `i`. -/
def cumExposureCdf (γ₀ γ₁ σ t : ℝ) : ℝ :=
  if 0 < t then
    let i := d.activeStep t
    logNormalStepCdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i t)
  else 0

/-- Global cumulative exposure PDF $g(t)$ of a test unit under the multiple step-stress model
(derivative of Eq. (5)), equal to `0` for `t ≤ 0` and
$f_i(t + s_{i-1} - \tau_{i-1}; \mu_i, \sigma)$ on step `i`. -/
def cumExposurePdf (γ₀ γ₁ σ t : ℝ) : ℝ :=
  if 0 < t then
    let i := d.activeStep t
    logNormalStepPdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i t)
  else 0

/-- Evaluation of `cumExposureCdf` on the nonpositive half-line `t ≤ 0`. -/
@[simp]
theorem cumExposureCdf_of_nonpos (γ₀ γ₁ σ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    d.cumExposureCdf γ₀ γ₁ σ t = 0 := by
  rw [cumExposureCdf, ite_eq_right (not_lt.mpr ht)]

/-- Evaluation of `cumExposurePdf` on the nonpositive half-line `t ≤ 0`. -/
@[simp]
theorem cumExposurePdf_of_nonpos (γ₀ γ₁ σ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    d.cumExposurePdf γ₀ γ₁ σ t = 0 := by
  rw [cumExposurePdf, ite_eq_right (not_lt.mpr ht)]

/-- Indicator-sum decomposition of `cumExposureCdf` across steps `i : Fin m`. -/
theorem cumExposureCdf_eq_sum_indicator (γ₀ γ₁ σ t : ℝ) :
    d.cumExposureCdf γ₀ γ₁ σ t =
      ∑ i : Fin m, (d.stepInterval i).indicator
        (fun u ↦ logNormalStepCdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i u)) t := by
  by_cases ht : 0 < t
  · rw [cumExposureCdf, ite_eq_left ht, Finset.sum_eq_single (d.activeStep t)]
    · rw [Set.indicator_of_mem (d.mem_stepInterval_iff.mpr ⟨ht, rfl⟩)]
    · intro i _ hi
      rw [Set.indicator_of_notMem]
      intro hm
      exact hi (d.mem_stepInterval_iff.mp hm).2.symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [cumExposureCdf, ite_eq_right ht]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Set.indicator_of_notMem]
    intro hm
    exact ht (d.pos_of_mem_stepInterval hm)

/-- Indicator-sum decomposition of `cumExposurePdf` across steps `i : Fin m`. -/
theorem cumExposurePdf_eq_sum_indicator (γ₀ γ₁ σ t : ℝ) :
    d.cumExposurePdf γ₀ γ₁ σ t =
      ∑ i : Fin m, (d.stepInterval i).indicator
        (fun u ↦ logNormalStepPdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i u)) t := by
  by_cases ht : 0 < t
  · rw [cumExposurePdf, ite_eq_left ht, Finset.sum_eq_single (d.activeStep t)]
    · rw [Set.indicator_of_mem (d.mem_stepInterval_iff.mpr ⟨ht, rfl⟩)]
    · intro i _ hi
      rw [Set.indicator_of_notMem]
      intro hm
      exact hi (d.mem_stepInterval_iff.mp hm).2.symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [cumExposurePdf, ite_eq_right ht]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Set.indicator_of_notMem]
    intro hm
    exact ht (d.pos_of_mem_stepInterval hm)

/-- Evaluation of `cumExposureCdf` inside step `i` (`τ_i < t` and `t ≤ τ_{i+1}` if `i + 1 < m`). -/
theorem cumExposureCdf_eq_on_step (γ₀ γ₁ σ : ℝ) {i : Fin m} {t : ℝ}
    (hlo : d.changeTime i < t) (hhi : ∀ (h : i.val + 1 < m), t ≤ d.changeTime ⟨i.val + 1, h⟩) :
    d.cumExposureCdf γ₀ γ₁ σ t = logNormalStepCdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i t) := by
  have ht : 0 < t := lt_of_le_of_lt (d.changeTime_nonneg i) hlo
  rw [cumExposureCdf, ite_eq_left ht, (d.activeStep_eq_iff ht i).mpr ⟨hlo, hhi⟩]

/-- Evaluation of `cumExposurePdf` inside step `i` (`τ_i < t` and `t ≤ τ_{i+1}` if `i + 1 < m`). -/
theorem cumExposurePdf_eq_on_step (γ₀ γ₁ σ : ℝ) {i : Fin m} {t : ℝ}
    (hlo : d.changeTime i < t) (hhi : ∀ (h : i.val + 1 < m), t ≤ d.changeTime ⟨i.val + 1, h⟩) :
    d.cumExposurePdf γ₀ γ₁ σ t = logNormalStepPdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i t) := by
  have ht : 0 < t := lt_of_le_of_lt (d.changeTime_nonneg i) hlo
  rw [cumExposurePdf, ite_eq_left ht, (d.activeStep_eq_iff ht i).mpr ⟨hlo, hhi⟩]

/-- Right-hand limit consistency of $G(t)$ at step change time $\tau_{k+1}$:
$G(\tau_{k+1}) = F_{k+1}(s_k; \mu_{k+1}, \sigma)$. -/
theorem cumExposureCdf_changeTime_succ (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} (hk : k + 1 < m) :
    d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨k + 1, hk⟩) =
      logNormalStepCdf γ₀ γ₁ σ (d.stress ⟨k + 1, hk⟩) (d.equivStartTime γ₁ ⟨k + 1, hk⟩) := by
  let ik : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
  let ik1 : Fin m := ⟨k + 1, hk⟩
  have hlo : d.changeTime ik < d.changeTime ik1 := d.strictMono_changeTime (Nat.lt_succ_self k)
  have hhi : ∀ (h : ik.val + 1 < m), d.changeTime ik1 ≤ d.changeTime ⟨ik.val + 1, h⟩ :=
    fun _ ↦ le_rfl
  rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hlo hhi, d.logNormalStepCdf_equivStartTime_eq γ₀ γ₁ hσ hk]
  rfl

/-- Bounds `0 ≤ G(t)` for all `t : ℝ`. -/
theorem cumExposureCdf_nonneg (γ₀ γ₁ σ t : ℝ) : 0 ≤ d.cumExposureCdf γ₀ γ₁ σ t := by
  rw [cumExposureCdf]
  split_ifs with ht
  · exact cdf_nonneg _ _
  · exact le_rfl

/-- Strict upper bound `G(t) < 1` for all `t : ℝ` when `0 < σ`. -/
theorem cumExposureCdf_lt_one (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    d.cumExposureCdf γ₀ γ₁ σ t < 1 := by
  rw [cumExposureCdf]
  split_ifs with ht
  · let i := d.activeStep t
    have hpos : 0 < d.shiftedTime γ₁ i t := d.shiftedTime_pos γ₁ (d.changeTime_activeStep_lt ht)
    rw [logNormalStepCdf_eq_stdNormCdf hσ hpos]
    exact stdNormCdf_lt_one _
  · exact zero_lt_one

/-- Strict positivity `0 < G(t)` for `t > 0` and `0 < σ`. -/
theorem cumExposureCdf_pos (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    0 < d.cumExposureCdf γ₀ γ₁ σ t := by
  rw [cumExposureCdf, ite_eq_left ht]
  let i := d.activeStep t
  have hpos : 0 < d.shiftedTime γ₁ i t := d.shiftedTime_pos γ₁ (d.changeTime_activeStep_lt ht)
  rw [logNormalStepCdf_eq_stdNormCdf hσ hpos]
  exact stdNormCdf_pos _

/-- Nonnegativity of `cumExposurePdf`. -/
theorem cumExposurePdf_nonneg (γ₀ γ₁ σ t : ℝ) : 0 ≤ d.cumExposurePdf γ₀ γ₁ σ t := by
  rw [cumExposurePdf]
  split_ifs with ht
  · exact TauCeti.Probability.logNormalPDFReal_nonneg _ _ _
  · exact le_rfl

/-- Strict positivity of `cumExposurePdf` for `t > 0` and `σ > 0`. -/
theorem cumExposurePdf_pos (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    0 < d.cumExposurePdf γ₀ γ₁ σ t := by
  rw [cumExposurePdf, ite_eq_left ht]
  exact TauCeti.Probability.logNormalPDFReal_pos _ (scaleSq_ne_zero hσ)
    (d.shiftedTime_pos γ₁ (d.changeTime_activeStep_lt ht))

/-- Measurability of `cumExposurePdf`. -/
@[fun_prop]
theorem measurable_cumExposurePdf (γ₀ γ₁ σ : ℝ) : Measurable (d.cumExposurePdf γ₀ γ₁ σ) := by
  have hfun : d.cumExposurePdf γ₀ γ₁ σ = fun t : ℝ ↦
      ∑ i : Fin m, (d.stepInterval i).indicator
        (fun u ↦ logNormalStepPdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i u)) t :=
    funext (d.cumExposurePdf_eq_sum_indicator γ₀ γ₁ σ)
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine Measurable.indicator ?_ (d.measurableSet_stepInterval i)
  unfold logNormalStepPdf shiftedTime
  fun_prop

/-- **Piecewise differentiability of $G(t)$ (Eq. (5))**: inside every open step interval
$(\tau_i, \tau_{i+1})$ (or $(\tau_{m-1}, \infty)$), $G'(t) = g(t)$. -/
theorem hasDerivAt_cumExposureCdf (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) {i : Fin m} {t : ℝ}
    (hlo : d.changeTime i < t) (hlt : ∀ (h : i.val + 1 < m), t < d.changeTime ⟨i.val + 1, h⟩) :
    HasDerivAt (d.cumExposureCdf γ₀ γ₁ σ) (d.cumExposurePdf γ₀ γ₁ σ t) t := by
  have hshift : HasDerivAt (d.shiftedTime γ₁ i) 1 t := by
    unfold shiftedTime
    simpa using ((hasDerivAt_id' t).add_const (d.equivStartTime γ₁ i)).sub_const (d.changeTime i)
  have hstep := (hasDerivAt_logNormalStepCdf (γ₀ := γ₀) (γ₁ := γ₁) (x := d.stress i) hσ
    (d.shiftedTime_pos γ₁ hlo)).comp t hshift
  rw [mul_one] at hstep
  have hev : d.cumExposureCdf γ₀ γ₁ σ =ᶠ[𝓝 t]
      fun u ↦ logNormalStepCdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i u) := by
    by_cases hi1 : i.val + 1 < m
    · filter_upwards [Ioo_mem_nhds hlo (hlt hi1)] with u hu
      exact d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hu.1 (fun _ ↦ hu.2.le)
    · filter_upwards [eventually_gt_nhds hlo] with u hu
      exact d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hu (fun h ↦ (hi1 h).elim)
  refine (HasDerivAt.congr_of_eventuallyEq hstep hev).congr_deriv ?_
  rw [d.cumExposurePdf_eq_on_step γ₀ γ₁ σ hlo (fun h ↦ (hlt h).le)]

/-- Helper: patching left- and right-hand continuity at a point on `ℝ`. -/
private lemma continuousAt_of_tendsto_Iic_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hlo : Tendsto f (𝓝[≤] a) (𝓝 (f a))) (hhi : Tendsto f (𝓝[>] a) (𝓝 (f a))) :
    ContinuousAt f a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlo ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hhi ε hε
  refine Filter.mem_of_superset (Metric.ball_mem_nhds a (lt_min hδ₁ hδ₂)) fun x hx ↦ ?_
  rw [Metric.mem_ball, lt_min_iff] at hx
  rcases le_or_gt x a with hle | hgt
  · exact h1 hle hx.1
  · exact h2 hgt hx.2

/-- **Global continuity of the cumulative exposure CDF $G(t)$** across all step change points
$\tau_0, \tau_1, \dots, \tau_{m-1}$ on $\mathbb{R}$ (Fig. 1, Eq. (5)). -/
theorem continuous_cumExposureCdf (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (d.cumExposureCdf γ₀ γ₁ σ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : d.cumExposureCdf γ₀ γ₁ σ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with u hu
      exact d.cumExposureCdf_of_nonpos γ₀ γ₁ σ hu.le
    rw [continuousAt_congr hev]
    exact continuousAt_const
  · refine continuousAt_of_tendsto_Iic_Ioi ?_ ?_
    · rw [d.cumExposureCdf_of_nonpos γ₀ γ₁ σ le_rfl]
      have hev : d.cumExposureCdf γ₀ γ₁ σ =ᶠ[𝓝[≤] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact d.cumExposureCdf_of_nonpos γ₀ γ₁ σ hu
      exact tendsto_const_nhds.congr' hev.symm
    · rw [d.cumExposureCdf_of_nonpos γ₀ γ₁ σ le_rfl]
      let i0 : Fin m := ⟨0, d.hm⟩
      have htend : Tendsto
          (fun u : ℝ ↦ stdNormCdf ((Real.log u - linearLink γ₀ γ₁ (d.stress i0)) / σ))
          (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
        have h2 : Tendsto (fun u : ℝ ↦ (Real.log u - linearLink γ₀ γ₁ (d.stress i0)) / σ)
            (𝓝[>] 0) atBot := by
          have hsub : Tendsto (fun u : ℝ ↦ Real.log u + -linearLink γ₀ γ₁ (d.stress i0))
              (𝓝[>] 0) atBot :=
            tendsto_atBot_add_const_right (𝓝[>] 0) (-linearLink γ₀ γ₁ (d.stress i0)) h1
          simpa only [sub_eq_add_neg] using Tendsto.atBot_div_const hσ hsub
        have h3 : Tendsto stdNormCdf atBot (𝓝 0) :=
          ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)
        exact h3.comp h2
      refine htend.congr' ?_
      by_cases hm1 : 1 < m
      · have hτ1 : 0 < d.changeTime ⟨1, hm1⟩ := d.changeTime_pos Nat.zero_lt_one
        filter_upwards [Ioo_mem_nhdsGT hτ1] with u hu
        have hlo0 : d.changeTime i0 < u := by rw [d.changeTime_zero]; exact hu.1
        rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hlo0 (fun _ ↦ hu.2.le),
          logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos γ₁ hlo0)]
        simp [shiftedTime, i0, d.changeTime_zero]
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hlo0 : d.changeTime i0 < u := by rw [d.changeTime_zero]; exact hu
        rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hlo0 (fun h ↦ (hm1 h).elim),
          logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos γ₁ hlo0)]
        simp [shiftedTime, i0, d.changeTime_zero]
  · let i := d.activeStep t
    have hlo : d.changeTime i < t := d.changeTime_activeStep_lt ht
    by_cases heq_upper : ∃ (h : i.val + 1 < m), t = d.changeTime ⟨i.val + 1, h⟩
    · obtain ⟨hi1, ht_eq⟩ := heq_upper
      let ik1 : Fin m := ⟨i.val + 1, hi1⟩
      have ht_eq' : t = d.changeTime ik1 := ht_eq
      rw [ht_eq']
      have hlo' : d.changeTime i < d.changeTime ik1 := by rwa [← ht_eq']
      refine continuousAt_of_tendsto_Iic_Ioi ?_ ?_
      · have hcont : ContinuousAt
            (fun u ↦ logNormalStepCdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i u))
            (d.changeTime ik1) := by
          refine (hasDerivAt_logNormalStepCdf (γ₀ := γ₀) (γ₁ := γ₁) (x := d.stress i) hσ
            (d.shiftedTime_pos γ₁ hlo')).continuousAt.comp ?_
          unfold shiftedTime; fun_prop
        have hval : logNormalStepCdf γ₀ γ₁ σ (d.stress i) (d.shiftedTime γ₁ i (d.changeTime ik1)) =
            d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ik1) :=
          (d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hlo' (fun _ ↦ le_rfl)).symm
        rw [← hval]
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioc_mem_nhdsLE hlo'] with u hu
        exact (d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hu.1 (fun _ ↦ hu.2)).symm
      · have hs1 : 0 < d.equivStartTime γ₁ ik1 := d.equivStartTime_pos γ₁ (Nat.succ_pos i.val)
        have hshift_at : d.shiftedTime γ₁ ik1 (d.changeTime ik1) = d.equivStartTime γ₁ ik1 := by
          simp [shiftedTime]
        have hcont : ContinuousAt
            (fun u ↦ logNormalStepCdf γ₀ γ₁ σ (d.stress ik1) (d.shiftedTime γ₁ ik1 u))
            (d.changeTime ik1) := by
          refine (hasDerivAt_logNormalStepCdf (γ₀ := γ₀) (γ₁ := γ₁) (x := d.stress ik1) hσ
            (by rwa [hshift_at])).continuousAt.comp ?_
          unfold shiftedTime; fun_prop
        have hval :
            logNormalStepCdf γ₀ γ₁ σ (d.stress ik1) (d.shiftedTime γ₁ ik1 (d.changeTime ik1)) =
              d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ik1) := by
          rw [hshift_at, ← d.cumExposureCdf_changeTime_succ γ₀ γ₁ hσ hi1]
        rw [← hval]
        by_cases hi2 : ik1.val + 1 < m
        · have hτ2 : d.changeTime ik1 < d.changeTime ⟨ik1.val + 1, hi2⟩ :=
            d.strictMono_changeTime (Nat.lt_succ_self _)
          refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hτ2] with u hu
          exact (d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hu.1 (fun _ ↦ hu.2.le)).symm
        · refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hu (fun h ↦ (hi2 h).elim)).symm
    · push Not at heq_upper
      have hlt : ∀ (h : i.val + 1 < m), t < d.changeTime ⟨i.val + 1, h⟩ := fun h ↦
        lt_of_le_of_ne (d.le_changeTime_of_activeStep_lt ht (Nat.lt_succ_self _)) (heq_upper h)
      exact (d.hasDerivAt_cumExposureCdf γ₀ γ₁ hσ hlo hlt).continuousAt

/-- Lebesgue measure weighted by `cumExposurePdf`: the probability law of a test unit under the
cumulative exposure model. -/
def cumExposureMeasure (γ₀ γ₁ σ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ t)

/-- Uniform upper bound on `logNormalPDFReal m v x` for `v ≠ 0`:
$f(x) \le (\sqrt{2\pi v})^{-1} \exp(v/2 - m)$ for all $x \in \mathbb{R}$. -/
private lemma logNormalPDFReal_le_exp (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    TauCeti.Probability.logNormalPDFReal m v x ≤
      (√(2 * π * (v : ℝ)))⁻¹ * Real.exp ((v : ℝ) / 2 - m) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hx]
    positivity
  · rw [TauCeti.Probability.logNormalPDFReal_of_pos hx, mul_inv, mul_comm x⁻¹]
    have hx_inv : x⁻¹ = Real.exp (-Real.log x) := by
      rw [Real.exp_neg, Real.exp_log hx]
    rw [hx_inv, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : 0 ≤ (Real.log x - m + (v : ℝ)) ^ 2 / (2 * (v : ℝ)) := by positivity
    rw [le_sub_iff_add_le]
    have hiden :
        -(Real.log x - m) ^ 2 / (2 * (v : ℝ)) + -Real.log x + m =
          (v : ℝ) / 2 - (Real.log x - m + (v : ℝ)) ^ 2 / (2 * (v : ℝ)) := by
      field_simp
      ring
    linarith

/-- **Fundamental theorem of cumulative exposure**: integrating `cumExposurePdf` over `(-∞, t]`
recovers `cumExposureCdf γ₀ γ₁ σ t` for every `t : ℝ` when `0 < σ`. -/
theorem integral_Iic_cumExposurePdf (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ u in Set.Iic t, d.cumExposurePdf γ₀ γ₁ σ u = d.cumExposureCdf γ₀ γ₁ σ t := by
  have hpdf_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖d.cumExposurePdf γ₀ γ₁ σ u‖ ≤ C := by
    let B : Fin m → ℝ := fun i ↦
      (√(2 * π * ((scaleSq σ : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (((scaleSq σ : ℝ≥0) : ℝ) / 2 - linearLink γ₀ γ₁ (d.stress i))
    refine ⟨∑ i : Fin m, B i, Finset.sum_nonneg fun i _ ↦ by positivity, fun u ↦ ?_⟩
    rw [Real.norm_of_nonneg (d.cumExposurePdf_nonneg γ₀ γ₁ σ u), cumExposurePdf]
    split_ifs with hu
    · refine le_trans (logNormalPDFReal_le_exp _ (scaleSq_ne_zero hσ) _) ?_
      exact Finset.single_le_sum (fun i _ ↦ show 0 ≤ B i by positivity)
        (Finset.mem_univ (d.activeStep u))
    · exact Finset.sum_nonneg fun i _ ↦ show 0 ≤ B i by positivity
  have hint_ab (a b : ℝ) : IntervalIntegrable (d.cumExposurePdf γ₀ γ₁ σ) volume a b := by
    obtain ⟨C, _, hC⟩ := hpdf_bdd
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top
      (d.measurable_cumExposurePdf γ₀ γ₁ σ).aestronglyMeasurable C
      (ae_of_all _ hC)
  have hstep_int (i : Fin m) (a b : ℝ) (hab : a ≤ b)
      (hlo : d.changeTime i ≤ a) (hhi : ∀ (h : i.val + 1 < m), b ≤ d.changeTime ⟨i.val + 1, h⟩) :
      (∫ u in a..b, d.cumExposurePdf γ₀ γ₁ σ u) =
        d.cumExposureCdf γ₀ γ₁ σ b - d.cumExposureCdf γ₀ γ₁ σ a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      · exact (d.continuous_cumExposureCdf γ₀ γ₁ hσ).continuousOn
      · intro u hu
        exact d.hasDerivAt_cumExposureCdf γ₀ γ₁ hσ (lt_of_le_of_lt hlo hu.1)
          (fun h ↦ lt_of_lt_of_le hu.2 (hhi h))
      · exact hint_ab a b
  have hzero_to (x : ℝ) (hx : 0 ≤ x) :
      (∫ u in (0 : ℝ)..x, d.cumExposurePdf γ₀ γ₁ σ u) = d.cumExposureCdf γ₀ γ₁ σ x := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · let k := (d.activeStep x).val
      have hk_lt : k < m := (d.activeStep x).2
      have hprefix : ∀ j ≤ k, ∀ (hj : j < m),
          (∫ u in (0 : ℝ)..(d.changeTime ⟨j, hj⟩), d.cumExposurePdf γ₀ γ₁ σ u) =
            d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨j, hj⟩) := by
        intro j
        induction j with
        | zero =>
          intro _ hj
          have h0 : d.changeTime ⟨0, hj⟩ = 0 := d.changeTime_zero
          simp [h0]
        | succ j ih =>
          intro hjk hj
          have hj0 : j < m := Nat.lt_of_succ_lt hj
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (a := 0) (b := d.changeTime ⟨j, hj0⟩) (c := d.changeTime ⟨j + 1, hj⟩)
            (hint_ab _ _) (hint_ab _ _)
          rw [← hsplit, ih (Nat.le_of_succ_le hjk) hj0,
            hstep_int ⟨j, hj0⟩ (d.changeTime ⟨j, hj0⟩) (d.changeTime ⟨j + 1, hj⟩)
              (d.strictMono_changeTime.monotone (Nat.le_succ j)) le_rfl (fun _ ↦ le_rfl)]
          ring
      have hlast := intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := d.changeTime (d.activeStep x)) (c := x)
        (hint_ab _ _) (hint_ab _ _)
      rw [← hlast, hprefix k le_rfl hk_lt,
        hstep_int (d.activeStep x) (d.changeTime (d.activeStep x)) x
          (d.changeTime_activeStep_lt hxpos).le le_rfl
          (fun h ↦ d.le_changeTime_of_activeStep_lt hxpos (Nat.lt_succ_self _))]
      ring
  rcases le_or_gt t 0 with ht | ht
  · rw [d.cumExposureCdf_of_nonpos γ₀ γ₁ σ ht]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact d.cumExposurePdf_of_nonpos γ₀ γ₁ σ (le_trans hu ht)
  · have hsplit_iic : Set.Iic t = Set.Iic 0 ∪ Set.Ioc 0 t :=
      (Set.Iic_union_Ioc_eq_Iic ht.le).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 t) := Set.Iic_disjoint_Ioc le_rfl
    have hint_ioc : IntegrableOn (d.cumExposurePdf γ₀ γ₁ σ) (Set.Ioc 0 t) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      exact hint_ab 0 t
    have hint_iic0 : IntegrableOn (d.cumExposurePdf γ₀ γ₁ σ) (Set.Iic 0) := by
      refine IntegrableOn.congr_fun integrableOn_zero (fun u hu ↦ ?_) measurableSet_Iic
      exact (d.cumExposurePdf_of_nonpos γ₀ γ₁ σ hu).symm
    rw [hsplit_iic, setIntegral_union hdisj measurableSet_Ioc hint_iic0 hint_ioc,
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ d.cumExposurePdf_of_nonpos γ₀ γ₁ σ hu,
      zero_add, ← intervalIntegral.integral_of_le ht.le, hzero_to t ht.le]

/-- **Normalization of `cumExposurePdf`**: $\int_{-\infty}^\infty g(u)\,du = 1$ for `0 < σ`,
and `cumExposureMeasure` is a probability measure whose `cdf` equals `cumExposureCdf`. -/
theorem isProbabilityMeasure_cumExposureMeasure (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (d.cumExposureMeasure γ₀ γ₁ σ) := by
  refine ⟨?_⟩
  rw [cumExposureMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm_sub : m - 1 < m := Nat.sub_lt d.hm zero_lt_one
  let ilast : Fin m := ⟨m - 1, hm_sub⟩
  have hno_succ : ∀ (h : ilast.val + 1 < m), False := by
    intro h
    have : m - 1 + 1 < m := h
    omega
  have htend_cdf : Tendsto (d.cumExposureCdf γ₀ γ₁ σ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Real.log (d.shiftedTime γ₁ ilast t) -
        linearLink γ₀ γ₁ (d.stress ilast)) / σ) atTop atTop := by
      have hs : Tendsto (d.shiftedTime γ₁ ilast) atTop atTop := by
        unfold shiftedTime
        exact tendsto_atTop_add_const_right atTop _
          (tendsto_atTop_add_const_right atTop _ tendsto_id)
      exact Tendsto.atTop_div_const hσ
        (tendsto_atTop_add_const_right atTop _ (Real.tendsto_log_atTop.comp hs))
    have h2 : Tendsto stdNormCdf atTop (𝓝 1) :=
      ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)
    refine (h2.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop (d.changeTime ilast)] with t ht
    change stdNormCdf ((Real.log (d.shiftedTime γ₁ ilast t) -
      linearLink γ₀ γ₁ (d.stress ilast)) / σ) = d.cumExposureCdf γ₀ γ₁ σ t
    rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ ht (fun h ↦ (hno_succ h).elim),
      logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos γ₁ ht)]
  have hmon : Tendsto (fun n : ℕ ↦ ∫⁻ u in Set.Iic (n : ℝ),
      ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ u)) atTop
      (𝓝 (∫⁻ u, ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ u))) := by
    have hrew : (fun n : ℕ ↦ ∫⁻ u in Set.Iic (n : ℝ),
        ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ u)) =
        fun n : ℕ ↦ ∫⁻ u, (Set.Iic (n : ℝ)).indicator
          (fun x ↦ ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ x)) u := by
      ext n; rw [lintegral_indicator measurableSet_Iic]
    have hsup_pt : ∀ x, (⨆ n : ℕ, (Set.Iic (n : ℝ)).indicator
        (fun x ↦ ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ x))) x =
        ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ x) := by
      intro x
      rw [iSup_apply]
      obtain ⟨n, hn⟩ := exists_nat_ge x
      apply le_antisymm
      · exact iSup_le fun k ↦ Set.indicator_le_self _ _ x
      · exact le_iSup_of_le n (by rw [Set.indicator_of_mem (Set.mem_Iic.mpr hn)])
    have hrhs : (∫⁻ u, ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ u)) =
        ∫⁻ u, ⨆ n : ℕ, (Set.Iic (n : ℝ)).indicator
          (fun x ↦ ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ x)) u :=
      lintegral_congr fun x ↦ by rw [← hsup_pt x, iSup_apply]
    simp only [hrew]
    rw [hrhs, MeasureTheory.lintegral_iSup]
    · exact tendsto_atTop_iSup fun i j hij ↦
        MeasureTheory.lintegral_mono fun x ↦
          Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
            (fun _ ↦ bot_le) _
    · intro n
      exact ((d.measurable_cumExposurePdf γ₀ γ₁ σ).ennreal_ofReal).indicator measurableSet_Iic
    · intro i j hij x
      exact Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
        (fun _ ↦ bot_le) x
  have hmon_eq : (fun n : ℕ ↦ ∫⁻ u in Set.Iic (n : ℝ),
      ENNReal.ofReal (d.cumExposurePdf γ₀ γ₁ σ u)) =
      fun n : ℕ ↦ ENNReal.ofReal (d.cumExposureCdf γ₀ γ₁ σ n) := by
    ext n
    have hint_n : IntegrableOn (d.cumExposurePdf γ₀ γ₁ σ) (Set.Iic (n : ℝ)) := by
      have hsplit : Set.Iic (n : ℝ) = Set.Iic 0 ∪ Set.Ioc 0 (n : ℝ) :=
        (Set.Iic_union_Ioc_eq_Iic (Nat.cast_nonneg n)).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · refine IntegrableOn.congr_fun integrableOn_zero (fun u hu ↦ ?_) measurableSet_Iic
        exact (d.cumExposurePdf_of_nonpos γ₀ γ₁ σ hu).symm
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
        have : IntervalIntegrable (d.cumExposurePdf γ₀ γ₁ σ) volume 0 (n : ℝ) := by
          rw [intervalIntegrable_iff]
          let B : Fin m → ℝ := fun i ↦
            (√(2 * π * ((scaleSq σ : ℝ≥0) : ℝ)))⁻¹ *
              Real.exp (((scaleSq σ : ℝ≥0) : ℝ) / 2 - linearLink γ₀ γ₁ (d.stress i))
          exact IntegrableOn.of_bound measure_Ioc_lt_top
            (d.measurable_cumExposurePdf γ₀ γ₁ σ).aestronglyMeasurable (∑ i : Fin m, B i)
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_of_nonneg (d.cumExposurePdf_nonneg γ₀ γ₁ σ u), cumExposurePdf]
              split_ifs with hu
              · refine le_trans (logNormalPDFReal_le_exp _ (scaleSq_ne_zero hσ) _) ?_
                exact Finset.single_le_sum (fun i _ ↦ show 0 ≤ B i by positivity)
                  (Finset.mem_univ (d.activeStep u))
              · exact Finset.sum_nonneg fun i _ ↦ show 0 ≤ B i by positivity)
        exact this
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_of_all _ fun u ↦ d.cumExposurePdf_nonneg γ₀ γ₁ σ u),
      d.integral_Iic_cumExposurePdf γ₀ γ₁ hσ n]
  rw [hmon_eq] at hmon
  have hlim1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (d.cumExposureCdf γ₀ γ₁ σ n)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp (htend_cdf.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique hmon hlim1

/-- **Cumulative exposure distribution identification**: the `ProbabilityTheory.cdf` of
`cumExposureMeasure` coincides everywhere on `ℝ` with `cumExposureCdf`, and its `survivalFun`
(`PaperLib.Statistics.Survival.Defs`) equals `1 - cumExposureCdf`. -/
theorem cdf_cumExposureMeasure_eq (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cdf (d.cumExposureMeasure γ₀ γ₁ σ) t = d.cumExposureCdf γ₀ γ₁ σ t := by
  have := d.isProbabilityMeasure_cumExposureMeasure γ₀ γ₁ hσ
  rw [cdf_eq_real, measureReal_def, cumExposureMeasure, withDensity_apply _ measurableSet_Iic]
  have hint_t : IntegrableOn (d.cumExposurePdf γ₀ γ₁ σ) (Set.Iic t) := by
    rcases le_or_gt t 0 with ht | ht
    · refine IntegrableOn.congr_fun integrableOn_zero (fun u hu ↦ ?_) measurableSet_Iic
      exact (d.cumExposurePdf_of_nonpos γ₀ γ₁ σ (le_trans hu ht)).symm
    · have hsplit : Set.Iic t = Set.Iic 0 ∪ Set.Ioc 0 t :=
        (Set.Iic_union_Ioc_eq_Iic ht.le).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · refine IntegrableOn.congr_fun integrableOn_zero (fun u hu ↦ ?_) measurableSet_Iic
        exact (d.cumExposurePdf_of_nonpos γ₀ γ₁ σ hu).symm
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
        rw [intervalIntegrable_iff]
        let B : Fin m → ℝ := fun i ↦
          (√(2 * π * ((scaleSq σ : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (((scaleSq σ : ℝ≥0) : ℝ) / 2 - linearLink γ₀ γ₁ (d.stress i))
        exact IntegrableOn.of_bound measure_Ioc_lt_top
          (d.measurable_cumExposurePdf γ₀ γ₁ σ).aestronglyMeasurable (∑ i : Fin m, B i)
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (d.cumExposurePdf_nonneg γ₀ γ₁ σ u), cumExposurePdf]
            split_ifs with hu
            · refine le_trans (logNormalPDFReal_le_exp _ (scaleSq_ne_zero hσ) _) ?_
              exact Finset.single_le_sum (fun i _ ↦ show 0 ≤ B i by positivity)
                (Finset.mem_univ (d.activeStep u))
            · exact Finset.sum_nonneg fun i _ ↦ show 0 ≤ B i by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    (ae_of_all _ fun u ↦ d.cumExposurePdf_nonneg γ₀ γ₁ σ u),
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ d.cumExposurePdf_nonneg γ₀ γ₁ σ u),
    d.integral_Iic_cumExposurePdf γ₀ γ₁ hσ t]

/-- Strict monotonicity of the cumulative exposure CDF $G(t)$ on `[0, ∞)` for `0 < σ`. -/
theorem strictMonoOn_cumExposureCdf (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (d.cumExposureCdf γ₀ γ₁ σ) (Set.Ici 0) := by
  have hstep_mono : ∀ (i : Fin m) {u v : ℝ}, d.changeTime i < u → u < v →
      (∀ (h : i.val + 1 < m), v ≤ d.changeTime ⟨i.val + 1, h⟩) →
      d.cumExposureCdf γ₀ γ₁ σ u < d.cumExposureCdf γ₀ γ₁ σ v := by
    intro i u v hu huv hv
    rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hu (fun h ↦ le_trans huv.le (hv h)),
      d.cumExposureCdf_eq_on_step γ₀ γ₁ σ (lt_trans hu huv) hv,
      logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos γ₁ hu),
      logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos γ₁ (lt_trans hu huv))]
    refine strictMono_stdNormCdf (div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) hσ)
    refine Real.log_lt_log (d.shiftedTime_pos γ₁ hu) ?_
    simp only [shiftedTime]; linarith
  have hleft_mono : ∀ (i : Fin m) {v : ℝ}, d.changeTime i < v →
      (∀ (h : i.val + 1 < m), v ≤ d.changeTime ⟨i.val + 1, h⟩) →
      d.cumExposureCdf γ₀ γ₁ σ (d.changeTime i) < d.cumExposureCdf γ₀ γ₁ σ v := by
    intro i v hlo hv
    let mid : ℝ := (d.changeTime i + v) / 2
    have hmid1 : d.changeTime i < mid := by dsimp [mid]; linarith
    have hmid2 : mid < v := by dsimp [mid]; linarith
    have hG_mid : d.cumExposureCdf γ₀ γ₁ σ mid < d.cumExposureCdf γ₀ γ₁ σ v :=
      hstep_mono i hmid1 hmid2 hv
    have hG_le : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime i) ≤ d.cumExposureCdf γ₀ γ₁ σ mid := by
      have htend : Tendsto (fun n : ℕ ↦ d.changeTime i + (mid - d.changeTime i) / ((n : ℝ) + 2))
          atTop (𝓝 (d.changeTime i)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      refine le_of_tendsto
        ((d.continuous_cumExposureCdf γ₀ γ₁ hσ).continuousAt.tendsto.comp htend) ?_
      filter_upwards with n
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hpt1 : d.changeTime i < d.changeTime i + (mid - d.changeTime i) / ((n : ℝ) + 2) := by
        linarith [div_pos (sub_pos.mpr hmid1) hn2]
      have hpt2 : d.changeTime i + (mid - d.changeTime i) / ((n : ℝ) + 2) < mid := by
        have : (mid - d.changeTime i) / ((n : ℝ) + 2) < mid - d.changeTime i :=
          div_lt_self (sub_pos.mpr hmid1)
            (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
        linarith
      exact (hstep_mono i hpt1 hpt2 (fun h ↦ le_trans hmid2.le (hv h))).le
    exact lt_of_le_of_lt hG_le hG_mid
  have hchain : ∀ (d_idx k : ℕ) (hk : k + d_idx + 1 < m),
      d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨k + 1, Nat.lt_of_le_of_lt (by omega) hk⟩) ≤
        d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨k + d_idx + 1, hk⟩) := by
    intro d_idx
    induction d_idx with
    | zero => intro k hk; exact le_rfl
    | succ d_idx ih =>
      intro k hk
      have hk1 : k + d_idx + 1 < m := Nat.lt_of_succ_lt hk
      have hk2 : k + d_idx + 2 < m := hk
      have hid : (⟨k + (d_idx + 1) + 1, hk⟩ : Fin m) = ⟨k + d_idx + 2, hk2⟩ := rfl
      rw [hid]
      refine le_trans (ih k hk1) (le_of_lt ?_)
      let i1 : Fin m := ⟨k + d_idx + 1, hk1⟩
      let i2 : Fin m := ⟨k + d_idx + 2, hk2⟩
      refine hleft_mono i1 (d.strictMono_changeTime (Nat.lt_succ_self _)) fun h ↦ ?_
      have hi2 : (⟨i1.val + 1, h⟩ : Fin m) = i2 := rfl
      rw [hi2]
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [d.cumExposureCdf_of_nonpos γ₀ γ₁ σ le_rfl]
    exact d.cumExposureCdf_pos γ₀ γ₁ hσ hab
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    have hia_le_ib : (d.activeStep a).val ≤ (d.activeStep b).val := by
      by_contra hlt
      push Not at hlt
      have := d.le_changeTime_of_activeStep_lt hb_pos (j := d.activeStep a) hlt
      linarith [d.changeTime_activeStep_lt ha_pos]
    rcases eq_or_lt_of_le hia_le_ib with heq | hlt
    · have hia_eq : d.activeStep a = d.activeStep b := Fin.ext heq
      refine hstep_mono (d.activeStep a) (d.changeTime_activeStep_lt ha_pos) hab fun h ↦ ?_
      have h' : (d.activeStep b).val + 1 < m := by omega
      have hhi := d.le_changeTime_of_activeStep_lt hb_pos
        (j := ⟨(d.activeStep b).val + 1, h'⟩) (Nat.lt_succ_self _)
      have hid : (⟨(d.activeStep b).val + 1, h'⟩ : Fin m) =
          ⟨(d.activeStep a).val + 1, h⟩ := Fin.ext (by dsimp; omega)
      rwa [← hid]
    · have hia1 : (d.activeStep a).val + 1 < m :=
        Nat.lt_of_le_of_lt hlt (d.activeStep b).isLt
      have ha_le : a ≤ d.changeTime ⟨(d.activeStep a).val + 1, hia1⟩ :=
        d.le_changeTime_of_activeStep_lt ha_pos
          (j := ⟨(d.activeStep a).val + 1, hia1⟩) (Nat.lt_succ_self _)
      have h1 : d.cumExposureCdf γ₀ γ₁ σ a ≤
          d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨(d.activeStep a).val + 1, hia1⟩) := by
        rcases eq_or_lt_of_le ha_le with ha_eq | ha_lt
        · rw (occs := .pos [1]) [ha_eq]
        · exact (hstep_mono (d.activeStep a) (d.changeTime_activeStep_lt ha_pos)
            ha_lt (fun _ ↦ le_rfl)).le
      have h2 : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨(d.activeStep a).val + 1, hia1⟩) ≤
          d.cumExposureCdf γ₀ γ₁ σ (d.changeTime (d.activeStep b)) := by
        obtain ⟨d_idx, hd⟩ := Nat.exists_eq_add_of_le hlt
        have hk : (d.activeStep a).val + d_idx + 1 < m := by
          have := (d.activeStep b).isLt
          omega
        have hidx : (⟨(d.activeStep a).val + d_idx + 1, hk⟩ : Fin m) = d.activeStep b :=
          Fin.ext (by dsimp; omega)
        rw [← hidx]
        exact hchain d_idx (d.activeStep a).val hk
      have h3 : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime (d.activeStep b)) <
          d.cumExposureCdf γ₀ γ₁ σ b :=
        hleft_mono (d.activeStep b) (d.changeTime_activeStep_lt hb_pos) fun h ↦
          d.le_changeTime_of_activeStep_lt hb_pos (Nat.lt_succ_self _)
      exact lt_of_le_of_lt (le_trans h1 h2) h3

/-- Survival function $S_G(t) = 1 - G(t)$ of the cumulative exposure model. -/
theorem survivalFun_cumExposureMeasure_eq (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    survivalFun (d.cumExposureMeasure γ₀ γ₁ σ) t = 1 - d.cumExposureCdf γ₀ γ₁ σ t := by
  rw [survivalFun_def, d.cdf_cumExposureMeasure_eq γ₀ γ₁ hσ t]

end StepStressDesign

end CumulativeExposure

end Papers.arxiv_2005_06860
