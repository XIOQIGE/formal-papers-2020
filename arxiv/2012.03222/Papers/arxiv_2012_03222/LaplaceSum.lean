module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Mikhail Lifshits, "On the
   distribution of the last exit time over a slowly growing linear boundary for a Gaussian
   process", arXiv:2012.03222 (v1), https://arxiv.org/abs/2012.03222. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Scaling Constants and Laplace-Type Sum Asymptotics

This module defines the scaling constants $A_\varepsilon$, $B_\varepsilon$, the threshold
$\tau(\varepsilon, r) = A_\varepsilon + B_\varepsilon r$, and the upper cutoff
$\sigma(\varepsilon) = A_\varepsilon + B_\varepsilon R(\varepsilon)$ used in the last-exit limit
theorem for stationary Gaussian processes, and establishes:

- Positivity and growth asymptotics for $A_\varepsilon$, $B_\varepsilon$, $\tau$, and $\sigma$,
  including the scale-change reduction to unit variance and unit Pickands scale factor.
- Eventual monotonicity, integrability, and Laplace-type tail integral asymptotics for
  $x \mapsto x^p \exp(-x^2 / 2)$.
- Summability and sharp asymptotic evaluation of the discretized Laplace-type tail sum over
  an arithmetic progression.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03222

open Filter MeasureTheory Real Set Topology

public section

/-! ## Scaling Constants and Threshold Functions -/

/-- The additive scaling constant $A_\varepsilon$ for index $\alpha$, standard deviation $v$,
and linear boundary slope $\varepsilon$. -/
noncomputable def scaleA (α v ε : ℝ) : ℝ :=
  let εv := ε / v
  εv⁻¹ * (Real.sqrt (-2 * Real.log εv) +
    (1 / α - 1) * Real.log (-2 * Real.log εv) / Real.sqrt (-2 * Real.log εv))

/-- Unapplied definitional equation for `scaleA`. -/
theorem scaleA_def :
    scaleA = fun α v ε ↦
      let εv := ε / v
      εv⁻¹ * (Real.sqrt (-2 * Real.log εv) +
        (1 / α - 1) * Real.log (-2 * Real.log εv) / Real.sqrt (-2 * Real.log εv)) := by
  rfl

/-- Applied formula for `scaleA`. -/
theorem scaleA_apply (α v ε : ℝ) :
    scaleA α v ε =
      (ε / v)⁻¹ * (Real.sqrt (-2 * Real.log (ε / v)) +
        (1 / α - 1) * Real.log (-2 * Real.log (ε / v)) / Real.sqrt (-2 * Real.log (ε / v))) := by
  rfl

/-- The multiplicative scaling constant $B_\varepsilon$ for standard deviation $v$ and slope
$\varepsilon$. -/
noncomputable def scaleB (v ε : ℝ) : ℝ :=
  let εv := ε / v
  (εv * Real.sqrt (-2 * Real.log εv))⁻¹

/-- Unapplied definitional equation for `scaleB`. -/
theorem scaleB_def :
    scaleB = fun v ε ↦
      let εv := ε / v
      (εv * Real.sqrt (-2 * Real.log εv))⁻¹ := by
  rfl

/-- Applied formula for `scaleB`. -/
theorem scaleB_apply (v ε : ℝ) :
    scaleB v ε = (ε / v * Real.sqrt (-2 * Real.log (ε / v)))⁻¹ := by
  rfl

/-- The threshold $\tau(\varepsilon, r) = A_\varepsilon + B_\varepsilon r$. -/
noncomputable def thresholdTau (α v r ε : ℝ) : ℝ :=
  scaleA α v ε + scaleB v ε * r

/-- Unapplied definitional equation for `thresholdTau`. -/
theorem thresholdTau_def :
    thresholdTau = fun α v r ε ↦ scaleA α v ε + scaleB v ε * r := by
  rfl

/-- Applied formula for `thresholdTau`. -/
@[simp]
theorem thresholdTau_apply (α v r ε : ℝ) :
    thresholdTau α v r ε = scaleA α v ε + scaleB v ε * r := by
  rfl

/-- The upper cutoff $\sigma(\varepsilon) = A_\varepsilon + B_\varepsilon R(\varepsilon)$. -/
noncomputable def cutoffSigma (α v : ℝ) (R : ℝ → ℝ) (ε : ℝ) : ℝ :=
  scaleA α v ε + scaleB v ε * R ε

/-- Unapplied definitional equation for `cutoffSigma`. -/
theorem cutoffSigma_def :
    cutoffSigma = fun α v R ε ↦ scaleA α v ε + scaleB v ε * R ε := by
  rfl

/-- Applied formula for `cutoffSigma`. -/
@[simp]
theorem cutoffSigma_apply (α v : ℝ) (R : ℝ → ℝ) (ε : ℝ) :
    cutoffSigma α v R ε = scaleA α v ε + scaleB v ε * R ε := by
  rfl

/-- `cutoffSigma` coincides pointwise with `thresholdTau` evaluated at `R ε`. -/
theorem cutoffSigma_eq_thresholdTau (α v : ℝ) (R : ℝ → ℝ) (ε : ℝ) :
    cutoffSigma α v R ε = thresholdTau α v (R ε) ε := by
  rfl

/-- Equivalence between the normalized exit inequality and the threshold inequality. -/
theorem div_sub_scaleA_le_iff {α v r ε t : ℝ} (hB : 0 < scaleB v ε) :
    (t - scaleA α v ε) / scaleB v ε ≤ r ↔ t ≤ thresholdTau α v r ε := by
  rw [div_le_iff₀ hB, sub_le_iff_le_add', thresholdTau_apply, mul_comm]

/-! ## Helper Asymptotics for Logarithms and Square Roots -/

private lemma tendsto_div_nhdsGT_zero {v : ℝ} (hv : 0 < v) :
    Tendsto (fun ε : ℝ ↦ ε / v) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous fun ε : ℝ ↦ ε / v := continuous_id.div_const v
    simpa [zero_div] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hv

private lemma tendsto_neg_two_mul_log_div {v : ℝ} (hv : 0 < v) :
    Tendsto (fun ε : ℝ ↦ -2 * Real.log (ε / v)) (𝓝[>] 0) atTop := by
  have hneg : Tendsto (fun ε : ℝ ↦ -Real.log (ε / v)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_div_nhdsGT_zero hv))
  simpa [neg_mul] using Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hneg

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _ using by simp [Real.rpow_one]

private lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _ using by rw [Real.sqrt_eq_rpow]

private lemma tendsto_sqrt_div_add_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (x + a) / Real.sqrt x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
  have h2 : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + a / x)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxa : 0 < x + a := by linarith [lt_of_le_of_lt (le_max_right 0 (-a)) hx]
  rw [← Real.sqrt_div hxa.le, add_div, div_self hx0.ne']

/-! ## Laplace Tail Integrand, Monotonicity, Integrability, and Tail Integral -/

/-- The Laplace-type tail integrand $x \mapsto x^p \exp(-x^2 / 2)$. -/
noncomputable def laplaceTailFun (p x : ℝ) : ℝ :=
  x ^ p * Real.exp (-(x ^ 2) / 2)

/-- Unapplied definitional equation for `laplaceTailFun`. -/
theorem laplaceTailFun_def :
    laplaceTailFun = fun p x ↦ x ^ p * Real.exp (-(x ^ 2) / 2) := by
  rfl

/-- Applied formula for `laplaceTailFun` in `simp` normal form. -/
@[simp]
theorem laplaceTailFun_apply (p x : ℝ) :
    laplaceTailFun p x = x ^ p * Real.exp (-(x ^ 2 / 2)) := by
  simp [laplaceTailFun, neg_div]

/-- Positivity of `laplaceTailFun` on the positive half-line. -/
theorem laplaceTailFun_pos (p : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < laplaceTailFun p x := by
  rw [laplaceTailFun_apply]
  exact mul_pos (Real.rpow_pos_of_pos hx p) (Real.exp_pos _)

/-- Nonnegativity of `laplaceTailFun` on the nonnegative half-line. -/
theorem laplaceTailFun_nonneg (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ laplaceTailFun p x := by
  rw [laplaceTailFun_apply]
  exact mul_nonneg (Real.rpow_nonneg hx p) (Real.exp_pos _).le

/-- Derivative of `laplaceTailFun` on the positive half-line. -/
theorem hasDerivAt_laplaceTailFun (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laplaceTailFun p) ((p - x ^ 2) * x ^ (p - 1) * Real.exp (-(x ^ 2) / 2)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (h1.neg.div_const (2 : ℝ)).congr_deriv (by ring)
  have hprod : HasDerivAt (laplaceTailFun p)
      (p * x ^ (p - 1) * Real.exp (-(x ^ 2) / 2) +
        x ^ p * (Real.exp (-(x ^ 2) / 2) * (-x))) x :=
    hpow.mul hsq.exp
  refine hprod.congr_deriv ?_
  have hxpow : x ^ p * x = x ^ 2 * x ^ (p - 1) := by
    have h1 : x ^ (p - 1) * x = x ^ p := by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    calc x ^ p * x = (x ^ (p - 1) * x) * x := by rw [h1]
      _ = x ^ 2 * x ^ (p - 1) := by ring
  calc
    p * x ^ (p - 1) * Real.exp (-(x ^ 2) / 2) + x ^ p * (Real.exp (-(x ^ 2) / 2) * (-x))
      = p * x ^ (p - 1) * Real.exp (-(x ^ 2) / 2) - (x ^ p * x) * Real.exp (-(x ^ 2) / 2) := by
        ring
    _ = p * x ^ (p - 1) * Real.exp (-(x ^ 2) / 2) -
          (x ^ 2 * x ^ (p - 1)) * Real.exp (-(x ^ 2) / 2) := by rw [hxpow]
    _ = (p - x ^ 2) * x ^ (p - 1) * Real.exp (-(x ^ 2) / 2) := by ring

/-- Explicit threshold beyond which `laplaceTailFun p` is antitone. -/
theorem antitoneOn_laplaceTailFun_Ici (p : ℝ) :
    AntitoneOn (laplaceTailFun p) (Set.Ici (max 1 (Real.sqrt (max p 0)))) := by
  set x₀ := max 1 (Real.sqrt (max p 0))
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiff := fun x (hx : x ∈ Set.Ici x₀) ↦
    hasDerivAt_laplaceTailFun p (lt_of_lt_of_le hx₀_pos hx)
  refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx_mem : x ∈ Set.Ici x₀ := interior_subset hx
  rw [(hdiff x hx_mem).deriv]
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx_mem
  have hp_le : p ≤ x ^ 2 := by
    have hsq : Real.sqrt (max p 0) ≤ x := le_trans (le_max_right _ _) hx_mem
    have h1 : max p 0 ≤ x ^ 2 := by
      calc max p 0 = (Real.sqrt (max p 0)) ^ 2 := (Real.sq_sqrt (le_max_right p 0)).symm
        _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    exact le_trans (le_max_left p 0) h1
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp_le) (Real.rpow_pos_of_pos hx_pos _).le)
    (Real.exp_pos _).le

/-- Eventual antitonicity of `laplaceTailFun p` on a positive half-line. -/
theorem antitoneOn_laplaceTailFun (p : ℝ) :
    ∃ x₀ > 0, AntitoneOn (laplaceTailFun p) (Set.Ici x₀) :=
  ⟨max 1 (Real.sqrt (max p 0)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    antitoneOn_laplaceTailFun_Ici p⟩

/-- Integrability of `laplaceTailFun p` on `(u, ∞)` for every `u > 0` and `p : ℝ`. -/
theorem integrableOn_laplaceTailFun (p : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (laplaceTailFun p) (Set.Ioi u) volume := by
  have hbase : IntegrableOn (fun x : ℝ ↦ x ^ (max p 0) * Real.exp (-(1 / 2) * x ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith [le_max_right p 0])
  have hdom := (hbase.mono_set (Set.Ioi_subset_Ioi hu.le)).const_mul (max 1 (u ^ p))
  have hcont : ContinuousOn (laplaceTailFun p) (Set.Ioi u) := fun x hx ↦
    (hasDerivAt_laplaceTailFun p (lt_trans hu hx)).continuousAt.continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans hu hx
  rw [Real.norm_of_nonneg (laplaceTailFun_nonneg p hx0.le), laplaceTailFun_apply,
    show -(x ^ 2 / 2) = -(1 / 2) * x ^ 2 by ring]
  have hpow : x ^ p ≤ max 1 (u ^ p) * x ^ (max p 0) := by
    by_cases hp : 0 ≤ p
    · rw [max_eq_left hp]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hx0.le p) (le_max_left _ _)
    · push Not at hp
      rw [max_eq_right hp.le, Real.rpow_zero, mul_one]
      exact le_trans (Real.rpow_le_rpow_of_nonpos hu hx.le hp.le) (le_max_right _ _)
  calc
    x ^ p * Real.exp (-(1 / 2) * x ^ 2)
      ≤ (max 1 (u ^ p) * x ^ (max p 0)) * Real.exp (-(1 / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = max 1 (u ^ p) * (x ^ (max p 0) * Real.exp (-(1 / 2) * x ^ 2)) := by ring

/-- `laplaceTailFun p` vanishes at `+∞` for every real exponent `p`. -/
theorem tendsto_laplaceTailFun_atTop (p : ℝ) :
    Tendsto (laplaceTailFun p) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using laplaceTailFun_nonneg p hx
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [laplaceTailFun_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_nonneg (by linarith) p)

/-- Laplace-type tail integral asymptotic: as $u \to \infty$,
$\int_u^\infty x^p e^{-x^2/2}\,dx \sim u^{p-1} e^{-u^2/2}$. -/
theorem laplaceTailIntegral_asymp (p : ℝ) :
    Tendsto
      (fun u : ℝ ↦
        (∫ x in Set.Ioi u, x ^ p * Real.exp (-(x ^ 2) / 2)) /
          (u ^ (p - 1) * Real.exp (-(u ^ 2) / 2)))
      atTop (𝓝 1) := by
  have h_ibp : ∀ u : ℝ, 0 < u →
      (∫ x in Set.Ioi u, laplaceTailFun p x) -
        (p - 1) * (∫ x in Set.Ioi u, laplaceTailFun (p - 2) x) =
        laplaceTailFun (p - 1) u := by
    intro u hu
    have hderiv : ∀ x ∈ Set.Ici u,
        HasDerivAt (fun t ↦ -laplaceTailFun (p - 1) t)
          (laplaceTailFun p x - (p - 1) * laplaceTailFun (p - 2) x) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hu hx
      refine (hasDerivAt_laplaceTailFun (p - 1) hx0).neg.congr_deriv ?_
      have hxsq : x ^ 2 * x ^ (p - 2) = x ^ p := by
        rw [← Real.rpow_two, ← Real.rpow_add hx0]; congr 1; ring
      simp only [laplaceTailFun_apply, show p - 1 - 1 = p - 2 by ring, neg_div]
      calc
        -(((p - 1) - x ^ 2) * x ^ (p - 2) * Real.exp (-(x ^ 2 / 2)))
          = (x ^ 2 * x ^ (p - 2)) * Real.exp (-(x ^ 2 / 2)) -
              (p - 1) * (x ^ (p - 2) * Real.exp (-(x ^ 2 / 2))) := by ring
        _ = x ^ p * Real.exp (-(x ^ 2 / 2)) -
              (p - 1) * (x ^ (p - 2) * Real.exp (-(x ^ 2 / 2))) := by rw [hxsq]
    have hint1 := integrableOn_laplaceTailFun p hu
    have hint2 := (integrableOn_laplaceTailFun (p - 2) hu).const_mul (p - 1)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2)
      (by simpa using (tendsto_laplaceTailFun_atTop (p - 1)).neg)
    rw [integral_sub hint1 hint2, integral_const_mul] at hftc
    linarith
  have hJ_bound : ∀ u : ℝ, 0 < u →
      0 ≤ (∫ x in Set.Ioi u, laplaceTailFun (p - 2) x) ∧
      (∫ x in Set.Ioi u, laplaceTailFun (p - 2) x) ≤
        (u ^ 2)⁻¹ * ∫ x in Set.Ioi u, laplaceTailFun p x := by
    intro u hu
    refine ⟨setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        laplaceTailFun_nonneg (p - 2) (lt_trans hu hx).le, ?_⟩
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_laplaceTailFun (p - 2) hu)
      ((integrableOn_laplaceTailFun p hu).const_mul _) measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans hu hx
    have hpow : x ^ (p - 2) = (x ^ 2)⁻¹ * x ^ p := by
      rw [← Real.rpow_two, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 1; ring
    have hinv : (x ^ 2)⁻¹ ≤ (u ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hu 2) (pow_le_pow_left₀ hu.le hx.le 2)
    simp only [laplaceTailFun_apply, hpow]
    calc
      (x ^ 2)⁻¹ * x ^ p * Real.exp (-(x ^ 2 / 2))
        = (x ^ 2)⁻¹ * (x ^ p * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ (u ^ 2)⁻¹ * (x ^ p * Real.exp (-(x ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_right hinv
          (mul_nonneg (Real.rpow_nonneg hx0.le p) (Real.exp_pos _).le)
  have hdiv : Tendsto (fun u : ℝ ↦ |p - 1| / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlo : Tendsto (fun u : ℝ ↦ (1 + |p - 1| / u ^ 2)⁻¹) atTop (𝓝 1) := by
    have hadd : Tendsto (fun u : ℝ ↦ 1 + |p - 1| / u ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    simpa using hadd.inv₀ one_ne_zero
  have hhi : Tendsto (fun u : ℝ ↦ (1 - |p - 1| / u ^ 2)⁻¹) atTop (𝓝 1) := by
    have hsub : Tendsto (fun u : ℝ ↦ 1 - |p - 1| / u ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    simpa using hsub.inv₀ one_ne_zero
  have hmain : Tendsto
      (fun u : ℝ ↦ (∫ x in Set.Ioi u, laplaceTailFun p x) / laplaceTailFun (p - 1) u)
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      obtain ⟨hJ_nn, hJ_le⟩ := hJ_bound u hu
      have hB : 0 < laplaceTailFun (p - 1) u := laplaceTailFun_pos (p - 1) hu
      have hpos : 0 < 1 + |p - 1| / u ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (p - 1)) hJ_nn
      have h3 := mul_le_mul_of_nonneg_left hJ_le (abs_nonneg (p - 1))
      have h4 : laplaceTailFun (p - 1) u ≤
          (1 + |p - 1| / u ^ 2) * ∫ x in Set.Ioi u, laplaceTailFun p x := by
        have h1 := h_ibp u hu
        have hdiv_eq : |p - 1| * ((u ^ 2)⁻¹ * ∫ x in Set.Ioi u, laplaceTailFun p x) =
            (|p - 1| / u ^ 2) * ∫ x in Set.Ioi u, laplaceTailFun p x := by ring
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ hpos hB]
      linarith
    · filter_upwards [eventually_gt_atTop (Real.sqrt (|p - 1| + 1))] with u hu
      have hu0 : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg _) hu
      have hu2 : |p - 1| + 1 < u ^ 2 := by
        calc |p - 1| + 1 = (Real.sqrt (|p - 1| + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < u ^ 2 := pow_lt_pow_left₀ hu (Real.sqrt_nonneg _) (by norm_num)
      have hpos : 0 < 1 - |p - 1| / u ^ 2 := by
        rw [sub_pos, div_lt_one (pow_pos hu0 2)]; linarith
      obtain ⟨hJ_nn, hJ_le⟩ := hJ_bound u hu0
      have hB : 0 < laplaceTailFun (p - 1) u := laplaceTailFun_pos (p - 1) hu0
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self (p - 1)) hJ_nn
      have h3 := mul_le_mul_of_nonneg_left hJ_le (abs_nonneg (p - 1))
      have h4 : (1 - |p - 1| / u ^ 2) * (∫ x in Set.Ioi u, laplaceTailFun p x) ≤
          laplaceTailFun (p - 1) u := by
        have h1 := h_ibp u hu0
        have hdiv_eq : |p - 1| * ((u ^ 2)⁻¹ * ∫ x in Set.Ioi u, laplaceTailFun p x) =
            (|p - 1| / u ^ 2) * ∫ x in Set.Ioi u, laplaceTailFun p x := by ring
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ hB hpos]
      linarith
  exact hmain.congr fun u ↦ by simp [laplaceTailFun_def]

/-- Shift stability of `laplaceTailFun`: replacing $\theta\varepsilon$ by
$(\theta + s a)\varepsilon$ leaves the tail weight asymptotically unchanged when
$a = o(\theta)$ and $\theta a \varepsilon^2 \to 0$. -/
theorem laplaceTailFun_shift_asymp (p s : ℝ) {θ a : ℝ → ℝ}
    (hθε : Tendsto (fun ε ↦ θ ε * ε) (𝓝[>] 0) atTop)
    (ha_o : Tendsto (fun ε ↦ a ε / θ ε) (𝓝[>] 0) (𝓝 0))
    (hθa : Tendsto (fun ε ↦ θ ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun ε ↦ laplaceTailFun p ((θ ε + s * a ε) * ε) / laplaceTailFun p (θ ε * ε))
      (𝓝[>] 0) (𝓝 1) := by
  have hrat : Tendsto (fun ε ↦ 1 + s * (a ε / θ ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (ha_o.const_mul s)
  have hpow : Tendsto (fun ε ↦ (1 + s * (a ε / θ ε)) ^ p) (𝓝[>] 0) (𝓝 1) := by
    have hcont := Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hcont.tendsto.comp hrat
  have hexp_arg : Tendsto
      (fun ε ↦ -(s * (θ ε * a ε * ε ^ 2)) - s ^ 2 / 2 * ((a ε / θ ε) * (θ ε * a ε * ε ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hθa.const_mul s).neg).sub ((ha_o.mul hθa).const_mul (s ^ 2 / 2))
  have hexp : Tendsto
      (fun ε ↦ Real.exp
        (-(s * (θ ε * a ε * ε ^ 2)) - s ^ 2 / 2 * ((a ε / θ ε) * (θ ε * a ε * ε ^ 2))))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hexp_arg
  have hprod : Tendsto
      (fun ε ↦ (1 + s * (a ε / θ ε)) ^ p *
        Real.exp (-(s * (θ ε * a ε * ε ^ 2)) -
          s ^ 2 / 2 * ((a ε / θ ε) * (θ ε * a ε * ε ^ 2))))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using hpow.mul hexp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hθε.eventually (eventually_gt_atTop 0),
    hrat.eventually (Ioi_mem_nhds zero_lt_one)] with ε _ hθε_pos h1_pos
  have hθ_ne : θ ε ≠ 0 := fun h0 ↦ by simp [h0] at hθε_pos
  have hrewrite : (θ ε + s * a ε) * ε = (θ ε * ε) * (1 + s * (a ε / θ ε)) := by
    field_simp [hθ_ne]
  have hpow_eq : ((θ ε + s * a ε) * ε) ^ p / (θ ε * ε) ^ p = (1 + s * (a ε / θ ε)) ^ p := by
    rw [hrewrite, Real.mul_rpow hθε_pos.le h1_pos.le,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hθε_pos p).ne']
  have hexp_eq :
      Real.exp (-(((θ ε + s * a ε) * ε) ^ 2 / 2)) / Real.exp (-((θ ε * ε) ^ 2 / 2)) =
        Real.exp (-(s * (θ ε * a ε * ε ^ 2)) -
          s ^ 2 / 2 * ((a ε / θ ε) * (θ ε * a ε * ε ^ 2))) := by
    rw [← Real.exp_sub]; congr 1; field_simp [hθ_ne]; ring
  simp only [laplaceTailFun_apply, mul_div_mul_comm, hpow_eq, hexp_eq]

/-! ## Asymptotic Identities for `scaleA`, `scaleB`, `thresholdTau`, and `cutoffSigma` -/

/-- For any positive $v$, $B_\varepsilon > 0$ for sufficiently small $\varepsilon > 0$. -/
theorem eventually_scaleB_pos {v : ℝ} (hv : 0 < v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < scaleB v ε := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_neg_two_mul_log_div hv).eventually (eventually_gt_atTop 0)] with ε hε hLε
  rw [scaleB_apply]
  exact inv_pos.mpr (mul_pos (div_pos hε hv) (Real.sqrt_pos.mpr hLε))

/-- General asymptotic equivalence
$\tau(\varepsilon, r) \sim (\varepsilon / v)^{-1} \sqrt{-2 \ln(\varepsilon / v)}$
as $\varepsilon \to 0^+$. -/
theorem tau_asymp (α : ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    Tendsto
      (fun ε ↦ thresholdTau α v r ε / ((ε / v)⁻¹ * Real.sqrt (-2 * Real.log (ε / v))))
      (𝓝[>] 0) (𝓝 1) := by
  have hL := tendsto_neg_two_mul_log_div hv
  have h1 := tendsto_log_div_self_atTop.comp hL
  have h2 := tendsto_const_nhds (x := r).div_atTop hL
  have hlim : Tendsto
      (fun ε : ℝ ↦ 1 + (1 / α - 1) *
        (Real.log (-2 * Real.log (ε / v)) / (-2 * Real.log (ε / v))) +
        r / (-2 * Real.log (ε / v)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (h1.const_mul (1 / α - 1))).add h2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL.eventually (eventually_gt_atTop 0)] with ε hε hLε
  set εv := ε / v
  set L := -2 * Real.log εv
  have hεv : 0 < εv := div_pos hε hv
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLε
  rw [thresholdTau_apply, scaleA_apply, scaleB_apply]
  change 1 + (1 / α - 1) * (Real.log L / L) + r / L =
    (εv⁻¹ * (Real.sqrt L + (1 / α - 1) * Real.log L / Real.sqrt L) + (εv * Real.sqrt L)⁻¹ * r) /
      (εv⁻¹ * Real.sqrt L)
  field_simp [hεv.ne', hsq.ne', hLε.ne']
  rw [Real.sq_sqrt hLε.le]
  ring

/-- Asymptotic equivalence $\tau(\varepsilon, r) \sim \varepsilon^{-1}\sqrt{-2\ln\varepsilon}$
at $v = 1$. -/
theorem tau_asymp_one (α r : ℝ) :
    Tendsto
      (fun ε ↦ thresholdTau α 1 r ε / (ε⁻¹ * Real.sqrt (-2 * Real.log ε)))
      (𝓝[>] 0) (𝓝 1) := by
  simpa [div_one] using tau_asymp α zero_lt_one r

/-- For any positive $v$, $\tau(\varepsilon, r) > 0$ for sufficiently small $\varepsilon > 0$. -/
theorem eventually_thresholdTau_pos (α : ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < thresholdTau α v r ε := by
  filter_upwards [self_mem_nhdsWithin,
    (tau_asymp α hv r).eventually (Ioi_mem_nhds zero_lt_one),
    (tendsto_neg_two_mul_log_div hv).eventually (eventually_gt_atTop 0)] with ε hε hr hLε
  exact (div_pos_iff_of_pos_right
    (mul_pos (inv_pos.mpr (div_pos hε hv)) (Real.sqrt_pos.mpr hLε))).mp hr

/-- For any positive $v$, $A_\varepsilon > 0$ for sufficiently small $\varepsilon > 0$. -/
theorem eventually_scaleA_pos (α : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < scaleA α v ε := by
  filter_upwards [eventually_thresholdTau_pos α hv 0] with ε hε
  simpa [thresholdTau_apply] using hε

/-- Divergence $\tau(\varepsilon, r) (\varepsilon / v) \to \infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_thresholdTau_mul_div (α : ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    Tendsto (fun ε ↦ thresholdTau α v r ε * (ε / v)) (𝓝[>] 0) atTop := by
  have hsqrt := Real.tendsto_sqrt_atTop.comp (tendsto_neg_two_mul_log_div hv)
  refine ((tau_asymp α hv r).pos_mul_atTop zero_lt_one hsqrt).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_neg_two_mul_log_div hv).eventually (eventually_gt_atTop 0)] with ε _ hLε
  have hsq : Real.sqrt (-2 * Real.log (ε / v)) ≠ 0 := (Real.sqrt_pos.mpr hLε).ne'
  dsimp only [Function.comp_def]
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hsq, mul_one]

/-- Divergence $\tau(\varepsilon, r) \varepsilon \to \infty$ as $\varepsilon \to 0^+$
at $v = 1$. -/
theorem tendsto_thresholdTau_mul (α r : ℝ) :
    Tendsto (fun ε ↦ thresholdTau α 1 r ε * ε) (𝓝[>] 0) atTop := by
  simpa [div_one] using tendsto_thresholdTau_mul_div α zero_lt_one r

/-- Divergence $\tau(\varepsilon, r) \to \infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_thresholdTau_atTop (α : ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    Tendsto (thresholdTau α v r) (𝓝[>] 0) atTop := by
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_div_nhdsGT_zero hv)
  refine ((tendsto_thresholdTau_mul_div α hv r).atTop_mul_atTop₀ hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact mul_inv_cancel_right₀ (div_pos hε hv).ne' _

/-- Key Laplace scaling identity for $\tau(\varepsilon, r)$ at $v = 1$:
$\varepsilon^{-1}(\tau \varepsilon)^{2/\alpha - 2}\exp(-(\tau\varepsilon)^2 / 2) \to e^{-r}$
as $\varepsilon \to 0^+$. -/
theorem tau_laplace_asymp (α r : ℝ) :
    Tendsto
      (fun ε ↦
        ε⁻¹ * (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) *
          Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (Real.exp (-r))) := by
  set c := 1 / α - 1
  have hL : Tendsto (fun ε : ℝ ↦ -2 * Real.log ε) (𝓝[>] 0) atTop := by
    simpa [div_one] using tendsto_neg_two_mul_log_div zero_lt_one
  have hδ : Tendsto
      (fun ε : ℝ ↦ (c * Real.log (-2 * Real.log ε) + r) / Real.sqrt (-2 * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto
        (fun ε : ℝ ↦ c * (Real.log (-2 * Real.log ε) / Real.sqrt (-2 * Real.log ε)) +
          r / Real.sqrt (-2 * Real.log ε))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_log_div_sqrt_atTop.comp hL).const_mul c).add
          ((tendsto_const_nhds (x := r)).div_atTop (Real.tendsto_sqrt_atTop.comp hL))
    exact hsum.congr fun ε ↦ by ring
  have hδ_div : Tendsto
      (fun ε : ℝ ↦ (c * Real.log (-2 * Real.log ε) + r) / (-2 * Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto
        (fun ε : ℝ ↦ c * (Real.log (-2 * Real.log ε) / (-2 * Real.log ε)) +
          r / (-2 * Real.log ε))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_log_div_self_atTop.comp hL).const_mul c).add
          ((tendsto_const_nhds (x := r)).div_atTop hL)
    exact hsum.congr fun ε ↦ by ring
  have h1_add : Tendsto
      (fun ε : ℝ ↦ 1 + (c * Real.log (-2 * Real.log ε) + r) / (-2 * Real.log ε))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hδ_div
  have h1 : Tendsto
      (fun ε : ℝ ↦ (1 + (c * Real.log (-2 * Real.log ε) + r) / (-2 * Real.log ε)) ^ (2 * c))
      (𝓝[>] 0) (𝓝 1) := by
    have hcont := Real.continuousAt_rpow_const 1 (2 * c) (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hcont.tendsto.comp h1_add
  have h2 : Tendsto
      (fun ε : ℝ ↦ Real.exp
        (-(((c * Real.log (-2 * Real.log ε) + r) / Real.sqrt (-2 * Real.log ε)) ^ 2) / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have harg : Tendsto
        (fun ε : ℝ ↦
          -(((c * Real.log (-2 * Real.log ε) + r) / Real.sqrt (-2 * Real.log ε)) ^ 2) / 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hδ.pow 2).neg).div_const 2
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp harg
  have hprod : Tendsto
      (fun ε : ℝ ↦
        (1 + (c * Real.log (-2 * Real.log ε) + r) / (-2 * Real.log ε)) ^ (2 * c) *
          Real.exp (-(((c * Real.log (-2 * Real.log ε) + r) /
            Real.sqrt (-2 * Real.log ε)) ^ 2) / 2) * Real.exp (-r))
      (𝓝[>] 0) (𝓝 (Real.exp (-r))) := by
    simpa using (h1.mul h2).mul_const (Real.exp (-r))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL.eventually (eventually_gt_atTop 1),
    h1_add.eventually (Ioi_mem_nhds zero_lt_one)] with ε hε hL1 h1p
  set L := -2 * Real.log ε
  set δ := (c * Real.log L + r) / Real.sqrt L
  have hL0 : 0 < L := by linarith
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hu_eq : thresholdTau α 1 r ε * ε = Real.sqrt L + δ := by
    rw [thresholdTau_apply, scaleA_apply, scaleB_apply, div_one]
    change (ε⁻¹ * (Real.sqrt L + c * Real.log L / Real.sqrt L) + (ε * Real.sqrt L)⁻¹ * r) * ε =
      Real.sqrt L + (c * Real.log L + r) / Real.sqrt L
    field_simp [hε.ne', hsq.ne']
    ring
  have hu_fac : thresholdTau α 1 r ε * ε = Real.sqrt L * (1 + (c * Real.log L + r) / L) := by
    rw [hu_eq]
    have hδ_eq : δ = Real.sqrt L * ((c * Real.log L + r) / L) := by
      dsimp only [δ]; field_simp [hsq.ne', hL0.ne']; rw [Real.sq_sqrt hL0.le]
    rw [hδ_eq]; ring
  have hrpow : (thresholdTau α 1 r ε * ε) ^ (2 / α - 2) =
      L ^ c * (1 + (c * Real.log L + r) / L) ^ (2 * c) := by
    rw [hu_fac, show 2 / α - 2 = 2 * c by dsimp only [c]; ring,
      Real.mul_rpow hsq.le h1p.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; congr 1; ring
  have hexp_eq :
      Real.exp (-(thresholdTau α 1 r ε * ε) ^ 2 / 2) =
        ε * L ^ (-c) * Real.exp (-(δ ^ 2) / 2) * Real.exp (-r) := by
    have hsq_u : -(thresholdTau α 1 r ε * ε) ^ 2 / 2 =
        Real.log ε + (-c) * Real.log L + (-(δ ^ 2) / 2) + (-r) := by
      rw [hu_eq]
      have hmul : Real.sqrt L * δ = c * Real.log L + r := by
        dsimp only [δ]; field_simp [hsq.ne']
      calc
        -(Real.sqrt L + δ) ^ 2 / 2
          = -(Real.sqrt L ^ 2 + 2 * (Real.sqrt L * δ) + δ ^ 2) / 2 := by ring
        _ = -(L + 2 * (c * Real.log L + r) + δ ^ 2) / 2 := by
          rw [Real.sq_sqrt hL0.le, hmul]
        _ = -(-2 * Real.log ε + 2 * (c * Real.log L + r) + δ ^ 2) / 2 := rfl
        _ = Real.log ε + (-c) * Real.log L + (-(δ ^ 2) / 2) + (-r) := by ring
    rw [hsq_u, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hε,
      Real.rpow_def_of_pos hL0 (-c), mul_comm (Real.log L) (-c)]
  rw [hrpow, hexp_eq]
  have hLc : L ^ c * L ^ (-c) = 1 := by
    rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
  calc
    (1 + (c * Real.log L + r) / L) ^ (2 * c) * Real.exp (-(δ ^ 2) / 2) * Real.exp (-r)
      = (ε⁻¹ * ε) * (L ^ c * L ^ (-c)) * (1 + (c * Real.log L + r) / L) ^ (2 * c) *
          Real.exp (-(δ ^ 2) / 2) * Real.exp (-r) := by
        rw [inv_mul_cancel₀ hε.ne', hLc]; ring
    _ = ε⁻¹ * (L ^ c * (1 + (c * Real.log L + r) / L) ^ (2 * c)) *
          (ε * L ^ (-c) * Real.exp (-(δ ^ 2) / 2) * Real.exp (-r)) := by ring

/-- Asymptotic equivalence $\sigma(\varepsilon) \sim \tau(\varepsilon, r)$ when
$R(\varepsilon) = o(-\ln(\varepsilon / v))$. -/
theorem sigma_asymp_tau (α : ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) {R : ℝ → ℝ}
    (hR_o : Tendsto (fun ε ↦ R ε / (-Real.log (ε / v))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ cutoffSigma α v R ε / thresholdTau α v r ε) (𝓝[>] 0) (𝓝 1) := by
  have hL := tendsto_neg_two_mul_log_div hv
  have hR_half : Tendsto (fun ε ↦ (1 / 2 : ℝ) * (R ε / (-Real.log (ε / v)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hR_o.const_mul (1 / 2 : ℝ)
  have hR_L : Tendsto (fun ε ↦ R ε / (-2 * Real.log (ε / v))) (𝓝[>] 0) (𝓝 0) :=
    hR_half.congr fun ε ↦ by ring
  have hnum : Tendsto
      (fun ε ↦ cutoffSigma α v R ε / ((ε / v)⁻¹ * Real.sqrt (-2 * Real.log (ε / v))))
      (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto
        (fun ε : ℝ ↦ 1 + (1 / α - 1) *
          (Real.log (-2 * Real.log (ε / v)) / (-2 * Real.log (ε / v))) +
          R ε / (-2 * Real.log (ε / v)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_log_div_self_atTop.comp hL).const_mul (1 / α - 1))).add hR_L
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hL.eventually (eventually_gt_atTop 0)] with ε hε hLε
    set εv := ε / v
    set L := -2 * Real.log εv
    have hεv : 0 < εv := div_pos hε hv
    have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLε
    rw [cutoffSigma_apply, scaleA_apply, scaleB_apply]
    change 1 + (1 / α - 1) * (Real.log L / L) + R ε / L =
      (εv⁻¹ * (Real.sqrt L + (1 / α - 1) * Real.log L / Real.sqrt L) +
        (εv * Real.sqrt L)⁻¹ * R ε) / (εv⁻¹ * Real.sqrt L)
    field_simp [hεv.ne', hsq.ne', hLε.ne']
    rw [Real.sq_sqrt hLε.le]
    ring
  have hdiv := hnum.div (tau_asymp α hv r) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL.eventually (eventually_gt_atTop 0)] with ε hε hLε
  have hden : (ε / v)⁻¹ * Real.sqrt (-2 * Real.log (ε / v)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (div_pos hε hv).ne') (Real.sqrt_pos.mpr hLε).ne'
  exact div_div_div_cancel_right₀ hden _ _

/-- Specialization of `sigma_asymp_tau` to $v = 1$. -/
theorem sigma_asymp_tau_one (α r : ℝ) {R : ℝ → ℝ}
    (hR_o : Tendsto (fun ε ↦ R ε / (-Real.log ε)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ cutoffSigma α 1 R ε / thresholdTau α 1 r ε) (𝓝[>] 0) (𝓝 1) :=
  sigma_asymp_tau α zero_lt_one r (by simpa [div_one] using hR_o)

/-- Positivity of $\sigma(\varepsilon)$ for small $\varepsilon > 0$ when
$R(\varepsilon) \to \infty$. -/
theorem eventually_cutoffSigma_pos (α : ℝ) {v : ℝ} (hv : 0 < v) {R : ℝ → ℝ}
    (hR : Tendsto R (𝓝[>] 0) atTop) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < cutoffSigma α v R ε := by
  filter_upwards [eventually_scaleA_pos α hv, eventually_scaleB_pos hv,
    hR.eventually (eventually_ge_atTop (0 : ℝ))] with ε hA hB hR0
  rw [cutoffSigma_apply]
  linarith [mul_nonneg hB.le hR0]

/-- Divergence $\sigma(\varepsilon) \varepsilon \to \infty$ as $\varepsilon \to 0^+$ at $v = 1$
when $R(\varepsilon) \to \infty$. -/
theorem tendsto_cutoffSigma_mul (α : ℝ) {R : ℝ → ℝ} (hR : Tendsto R (𝓝[>] 0) atTop) :
    Tendsto (fun ε ↦ cutoffSigma α 1 R ε * ε) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_thresholdTau_mul α 0)
  filter_upwards [self_mem_nhdsWithin, eventually_scaleB_pos zero_lt_one,
    hR.eventually (eventually_ge_atTop (0 : ℝ))] with ε hε hB hR0
  rw [thresholdTau_apply, cutoffSigma_apply]
  exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hB.le hR0]) hε.le

/-- Vanishing of the Laplace tail weight at the upper cutoff $\sigma(\varepsilon)$ whenever
$R(\varepsilon) \to \infty$. -/
theorem sigma_laplace_tendsto_zero (α : ℝ) {R : ℝ → ℝ}
    (hR : Tendsto R (𝓝[>] 0) atTop) :
    Tendsto
      (fun ε ↦
        ε⁻¹ * (cutoffSigma α 1 R ε * ε) ^ (2 / α - 2) *
          Real.exp (-(cutoffSigma α 1 R ε * ε) ^ 2 / 2))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨x₀, hx₀_pos, hanti⟩ := antitoneOn_laplaceTailFun (2 / α - 2)
  rw [Metric.tendsto_nhds]
  intro η hη
  set M := -Real.log (η / 2) + 1
  have hexpM : Real.exp (-M) < η := by
    have h1 : Real.exp (-M) = (η / 2) * Real.exp (-1) := by
      simp only [M, neg_add, neg_neg, Real.exp_add, Real.exp_log (half_pos hη)]
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [half_pos hη]
  filter_upwards [self_mem_nhdsWithin, eventually_scaleB_pos zero_lt_one,
    hR.eventually (eventually_ge_atTop M),
    (tendsto_thresholdTau_mul α M).eventually (eventually_ge_atTop x₀),
    (tau_laplace_asymp α M).eventually (Iio_mem_nhds hexpM)] with ε hε hB hRM hge hlt
  have hle_mul : thresholdTau α 1 M ε * ε ≤ cutoffSigma α 1 R ε * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    rw [thresholdTau_apply, cutoffSigma_apply]
    linarith [mul_le_mul_of_nonneg_left hRM hB.le]
  have hσ_ge : x₀ ≤ cutoffSigma α 1 R ε * ε := le_trans hge hle_mul
  have hval_le := hanti hge hσ_ge hle_mul
  have hval_nn : 0 ≤ ε⁻¹ * laplaceTailFun (2 / α - 2) (cutoffSigma α 1 R ε * ε) :=
    mul_nonneg (inv_pos.mpr hε).le
      (laplaceTailFun_nonneg (2 / α - 2) (lt_of_lt_of_le hx₀_pos hσ_ge).le)
  have hEq :
      ε⁻¹ * (cutoffSigma α 1 R ε * ε) ^ (2 / α - 2) *
        Real.exp (-(cutoffSigma α 1 R ε * ε) ^ 2 / 2) =
      ε⁻¹ * laplaceTailFun (2 / α - 2) (cutoffSigma α 1 R ε * ε) := by
    simp [laplaceTailFun_apply, mul_assoc, neg_div]
  have hEqTau :
      ε⁻¹ * (thresholdTau α 1 M ε * ε) ^ (2 / α - 2) *
        Real.exp (-(thresholdTau α 1 M ε * ε) ^ 2 / 2) =
      ε⁻¹ * laplaceTailFun (2 / α - 2) (thresholdTau α 1 M ε * ε) := by
    simp [laplaceTailFun_apply, mul_assoc, neg_div]
  rw [Real.dist_eq, sub_zero, hEq, abs_of_nonneg hval_nn]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hval_le (inv_pos.mpr hε).le) (by rwa [← hEqTau])

/-- Scale-change asymptotic for reducing general variance $v^2$ and local covariance constant $Q$
to the normalized case $v = Q = 1$ via $\tilde\varepsilon = (\varepsilon / v) Q^{-1/\alpha}$. -/
theorem scale_change_asymp {α v Q : ℝ} (hα : 0 < α) (hv : 0 < v) (hQ : 0 < Q) (r : ℝ) :
    Tendsto
      (fun ε ↦
        (Q ^ (1 / α) * thresholdTau α v r ε -
            scaleA α 1 ((ε / v) * Q ^ (-(1 / α)))) /
          scaleB 1 ((ε / v) * Q ^ (-(1 / α))))
      (𝓝[>] 0) (𝓝 (r - Real.log Q / α)) := by
  set a := (2 / α) * Real.log Q
  set c := 1 / α - 1
  have hL := tendsto_neg_two_mul_log_div hv
  have hratio := tendsto_sqrt_div_add_atTop a
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.sqrt (x + a) / Real.sqrt x) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hratio
    norm_num at h
    exact h
  have hterm1 : Tendsto
      (fun x : ℝ ↦ -a * Real.sqrt (x + a) / (Real.sqrt x + Real.sqrt (x + a)))
      atTop (𝓝 (-a / 2)) := by
    have hnum : Tendsto (fun x : ℝ ↦ -a * (Real.sqrt (x + a) / Real.sqrt x)) atTop (𝓝 (-a)) := by
      simpa using hratio.const_mul (-a)
    have haux : Tendsto
        (fun x : ℝ ↦ -a * (Real.sqrt (x + a) / Real.sqrt x) /
          (1 + Real.sqrt (x + a) / Real.sqrt x))
        atTop (𝓝 (-a / 2)) :=
      hnum.div hden two_ne_zero
    refine haux.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-a))] with x hx
    have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hx)).ne'
    field_simp [hsq]
  have hterm2 : Tendsto
      (fun x : ℝ ↦
        a * (Real.log x / x) * (1 / (1 + Real.sqrt (x + a) / Real.sqrt x)) -
          (Real.log (x + a) - Real.log x))
      atTop (𝓝 0) := by
    have hpart1 : Tendsto
        (fun x : ℝ ↦ a * (Real.log x / x) * (1 / (1 + Real.sqrt (x + a) / Real.sqrt x)))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_div_self_atTop.const_mul a).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div hden two_ne_zero)
    simpa using hpart1.sub (Real.tendsto_log_comp_add_sub_log a)
  have hterm3 : Tendsto (fun x : ℝ ↦ r * (Real.sqrt (x + a) / Real.sqrt x)) atTop (𝓝 r) := by
    simpa using hratio.const_mul r
  have htotal : Tendsto
      (fun x : ℝ ↦
        -a * Real.sqrt (x + a) / (Real.sqrt x + Real.sqrt (x + a)) +
        c * (a * (Real.log x / x) * (1 / (1 + Real.sqrt (x + a) / Real.sqrt x)) -
          (Real.log (x + a) - Real.log x)) +
        r * (Real.sqrt (x + a) / Real.sqrt x))
      atTop (𝓝 (r - Real.log Q / α)) := by
    have hlim_eq : -a / 2 + c * 0 + r = r - Real.log Q / α := by
      dsimp only [a]; field_simp [hα.ne']; ring
    rw [← hlim_eq]
    exact (hterm1.add (hterm2.const_mul c)).add hterm3
  refine (htotal.comp hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hL.eventually (eventually_gt_atTop (max 0 (-a)))] with ε hε hL_gt
  set εv := ε / v
  set q := Q ^ (1 / α)
  set L := -2 * Real.log εv
  have hεv : 0 < εv := div_pos hε hv
  have hq : 0 < q := Real.rpow_pos_of_pos hQ (1 / α)
  have hq_inv : Q ^ (-(1 / α)) = q⁻¹ := Real.rpow_neg hQ.le (1 / α)
  have hL_pos : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL_gt
  have hLa_pos : 0 < L + a := by linarith [lt_of_le_of_lt (le_max_right 0 (-a)) hL_gt]
  have hLtilde : -2 * Real.log (εv * Q ^ (-(1 / α))) = L + a := by
    rw [Real.log_mul hεv.ne' (Real.rpow_pos_of_pos hQ _).ne', Real.log_rpow hQ]
    dsimp only [L, a]; ring
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqLa : 0 < Real.sqrt (L + a) := Real.sqrt_pos.mpr hLa_pos
  have hsum_pos : 0 < Real.sqrt L + Real.sqrt (L + a) := add_pos hsqL hsqLa
  have hdiff_sq : (Real.sqrt L - Real.sqrt (L + a)) * (Real.sqrt L + Real.sqrt (L + a)) = -a := by
    have h1 := Real.sq_sqrt hL_pos.le
    have h2 := Real.sq_sqrt hLa_pos.le
    nlinarith
  have hdiff : Real.sqrt L - Real.sqrt (L + a) = -a / (Real.sqrt L + Real.sqrt (L + a)) :=
    eq_div_of_mul_eq hsum_pos.ne' hdiff_sq
  have hdiff' : Real.sqrt (L + a) - Real.sqrt L = a / (Real.sqrt L + Real.sqrt (L + a)) := by
    have h := hdiff
    rw [neg_div] at h
    linarith
  simp only [Function.comp_apply, thresholdTau_apply, scaleA_apply, scaleB_apply, div_one]
  change -a * Real.sqrt (L + a) / (Real.sqrt L + Real.sqrt (L + a)) +
      c * (a * (Real.log L / L) * (1 / (1 + Real.sqrt (L + a) / Real.sqrt L)) -
        (Real.log (L + a) - Real.log L)) +
      r * (Real.sqrt (L + a) / Real.sqrt L) =
    (q * (εv⁻¹ * (Real.sqrt L + c * Real.log L / Real.sqrt L) + (εv * Real.sqrt L)⁻¹ * r) -
      (εv * Q ^ (-(1 / α)))⁻¹ * (Real.sqrt (-2 * Real.log (εv * Q ^ (-(1 / α)))) +
        c * Real.log (-2 * Real.log (εv * Q ^ (-(1 / α)))) /
          Real.sqrt (-2 * Real.log (εv * Q ^ (-(1 / α)))))) /
      (εv * Q ^ (-(1 / α)) * Real.sqrt (-2 * Real.log (εv * Q ^ (-(1 / α)))))⁻¹
  rw [hLtilde, hq_inv]
  have hmain_alg :
      (q * (εv⁻¹ * (Real.sqrt L + c * Real.log L / Real.sqrt L) + (εv * Real.sqrt L)⁻¹ * r) -
        (εv * q⁻¹)⁻¹ * (Real.sqrt (L + a) + c * Real.log (L + a) / Real.sqrt (L + a))) /
        (εv * q⁻¹ * Real.sqrt (L + a))⁻¹ =
      Real.sqrt (L + a) * (Real.sqrt L - Real.sqrt (L + a)) +
        c * ((Real.sqrt (L + a) / Real.sqrt L - 1) * Real.log L -
          (Real.log (L + a) - Real.log L)) +
        r * (Real.sqrt (L + a) / Real.sqrt L) := by
    field_simp [hq.ne', hεv.ne', hsqL.ne', hsqLa.ne']
    ring
  rw [hmain_alg, hdiff]
  have hterm2_alg :
      (Real.sqrt (L + a) / Real.sqrt L - 1) * Real.log L =
        a * (Real.log L / L) * (1 / (1 + Real.sqrt (L + a) / Real.sqrt L)) := by
    have h1 : Real.sqrt (L + a) / Real.sqrt L - 1 =
        (Real.sqrt (L + a) - Real.sqrt L) / Real.sqrt L := by field_simp [hsqL.ne']
    rw [h1, hdiff']
    have hden_ne : 1 + Real.sqrt (L + a) / Real.sqrt L ≠ 0 := by positivity
    field_simp [hsqL.ne', hsum_pos.ne', hL_pos.ne', hden_ne]
    rw [Real.sq_sqrt hL_pos.le]
  rw [hterm2_alg]
  ring

/-! ## Summability and Discretized Laplace Sum Asymptotic -/

private lemma integrableOn_comp_add_mul_Ioi_zero (f : ℝ → ℝ) (u : ℝ) {h : ℝ} (hh : 0 < h)
    (hf : IntegrableOn f (Set.Ioi u) volume) :
    IntegrableOn (fun t : ℝ ↦ f (u + h * t)) (Set.Ioi 0) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have h1 : Integrable ((Set.Ioi u).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hadd : Integrable (fun y : ℝ ↦ ((Set.Ioi u).indicator f) (u + y)) volume := by
    simpa [add_comm] using h1.comp_add_right u
  refine (hadd.comp_mul_left' hh.ne').congr (.of_forall fun t ↦ ?_)
  by_cases ht : (0 : ℝ) < t
  · have hm1 : t ∈ Set.Ioi (0 : ℝ) := ht
    have hm2 : u + h * t ∈ Set.Ioi u := Set.mem_Ioi.mpr (by nlinarith)
    simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
  · have hm1 : t ∉ Set.Ioi (0 : ℝ) := ht
    have hm2 : u + h * t ∉ Set.Ioi u := by rw [Set.mem_Ioi]; push Not at ht ⊢; nlinarith
    simp [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]

private lemma integral_comp_add_mul_Ioi_zero (f : ℝ → ℝ) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ t in Set.Ioi (0 : ℝ), f (u + h * t) = h⁻¹ * ∫ x in Set.Ioi u, f x := by
  have h1 := integral_comp_mul_left_Ioi (fun y : ℝ ↦ f (u + y)) 0 hh
  simp only [mul_zero, smul_eq_mul] at h1
  rw [h1]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun x : ℝ ↦ (Set.Ioi u).indicator f x) u]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : (0 : ℝ) < y
  · have hm1 : y ∈ Set.Ioi (0 : ℝ) := hy
    have hm2 : u + y ∈ Set.Ioi u := Set.mem_Ioi.mpr (by linarith)
    simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
  · have hm1 : y ∉ Set.Ioi (0 : ℝ) := hy
    have hm2 : u + y ∉ Set.Ioi u := by rw [Set.mem_Ioi]; push Not at hy ⊢; linarith
    simp [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]

private lemma tsum_int_ite_ge_eq_nat (F : ℤ → ℝ) (i₀ : ℤ) :
    (∑' i : ℤ, if i₀ ≤ i then F i else 0) = ∑' n : ℕ, F (i₀ + n) := by
  let g : ℕ → ℤ := fun n ↦ i₀ + (n : ℤ)
  have hg : Function.Injective g := fun m n hmn ↦ by dsimp [g] at hmn; omega
  have hsupp : Function.support (fun i : ℤ ↦ if i₀ ≤ i then F i else 0) ⊆ Set.range g := by
    intro i hi
    rw [Function.mem_support] at hi
    by_cases hle : i₀ ≤ i
    · exact ⟨(i - i₀).toNat, by dsimp [g]; omega⟩
    · simp [hle] at hi
  rw [← hg.tsum_eq hsupp]
  exact tsum_congr fun n ↦ by simp [g, show i₀ ≤ g n by dsimp [g]; omega]

private lemma summable_int_ite_ge_iff_nat (F : ℤ → ℝ) (i₀ : ℤ) :
    Summable (fun i : ℤ ↦ if i₀ ≤ i then F i else 0) ↔ Summable (fun n : ℕ ↦ F (i₀ + n)) := by
  let g : ℕ → ℤ := fun n ↦ i₀ + (n : ℤ)
  have hg : Function.Injective g := fun m n hmn ↦ by dsimp [g] at hmn; omega
  have hout : ∀ i ∉ Set.range g, (if i₀ ≤ i then F i else 0) = 0 := by
    intro i hi
    split_ifs with hle
    · exact (hi ⟨(i - i₀).toNat, by dsimp [g]; omega⟩).elim
    · rfl
  rw [← hg.summable_iff hout]
  exact summable_congr fun n ↦ by simp [g, show i₀ ≤ g n by dsimp [g]; omega]

/-- Summability of the $\mathbb{Z}$-indexed discretized Laplace tail sum for every
$p, \theta, b \in \mathbb{R}$, $\varepsilon > 0$, and $a > 0$. -/
theorem summable_laplace_sum (p : ℝ) {θ a b ε : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    Summable fun i : ℤ ↦
      if θ ≤ a * (i : ℝ) + b then
        ((a * (i : ℝ) + b) * ε) ^ p * Real.exp (-((a * (i : ℝ) + b) * ε) ^ 2 / 2)
      else 0 := by
  set i₀ : ℤ := ⌈(θ - b) / a⌉
  have hiff : ∀ i : ℤ, θ ≤ a * (i : ℝ) + b ↔ i₀ ≤ i := fun i ↦ by
    rw [Int.ceil_le, div_le_iff₀ ha]; constructor <;> intro h <;> linarith
  have hcongr :
      (fun i : ℤ ↦
        if θ ≤ a * (i : ℝ) + b then
          ((a * (i : ℝ) + b) * ε) ^ p * Real.exp (-((a * (i : ℝ) + b) * ε) ^ 2 / 2)
        else 0) =
      (fun i : ℤ ↦ if i₀ ≤ i then laplaceTailFun p ((a * (i : ℝ) + b) * ε) else 0) := by
    ext i; simp only [hiff i, laplaceTailFun_apply, neg_div]
  rw [hcongr, summable_int_ite_ge_iff_nat]
  set u₀ := (a * (i₀ : ℝ) + b) * ε
  set h := a * ε
  have hh : 0 < h := mul_pos ha hε
  obtain ⟨x₀, hx₀_pos, hanti⟩ := antitoneOn_laplaceTailFun p
  set N : ℕ := ⌈max 0 ((x₀ - u₀) / h)⌉₊
  have hN : x₀ ≤ u₀ + h * (N : ℝ) := by
    have h1 : (x₀ - u₀) / h ≤ (N : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    linarith [(div_le_iff₀ hh).mp h1]
  let g : ℝ → ℝ := fun t ↦ laplaceTailFun p (u₀ + h * t)
  have hg_anti : AntitoneOn g (Set.Ici (N : ℝ)) := fun s hs t ht hst ↦
    hanti (le_trans hN (by nlinarith [Set.mem_Ici.mp hs]))
      (le_trans hN (by nlinarith [Set.mem_Ici.mp ht])) (by nlinarith)
  have hg_int : IntegrableOn g (Set.Ioi (N : ℝ)) volume := by
    have h1 := integrableOn_comp_add_mul_Ioi_zero (laplaceTailFun p) (u₀ + h * (N : ℝ)) hh
      (integrableOn_laplaceTailFun p (lt_of_lt_of_le hx₀_pos hN))
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1 ⊢
    refine (h1.comp_sub_right (N : ℝ)).congr (.of_forall fun t ↦ ?_)
    by_cases ht : (N : ℝ) < t
    · have hm1 : t ∈ Set.Ioi (N : ℝ) := ht
      have hm2 : t - (N : ℝ) ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr ht
      simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, g]
      congr 1; ring
    · have hm1 : t ∉ Set.Ioi (N : ℝ) := ht
      have hm2 : t - (N : ℝ) ∉ Set.Ioi (0 : ℝ) := by
        rw [Set.mem_Ioi]; push Not at ht ⊢; linarith
      simp [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  have hg_nn : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ g t := fun t ht ↦
    laplaceTailFun_nonneg p
      (lt_of_lt_of_le hx₀_pos (le_trans hN (by nlinarith [Set.mem_Ioi.mp ht]))).le
  refine (hg_anti.summable_of_integrableOn_Ioi hg_int hg_nn).congr fun n ↦ ?_
  simp only [g, u₀, h, Int.cast_add, Int.cast_natCast]; congr 1; ring

private lemma laplace_sum_integral_sandwich {p θ a b ε x₀ : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hx₀_pos : 0 < x₀) (hanti : AntitoneOn (laplaceTailFun p) (Set.Ici x₀))
    (hθa_ge : x₀ ≤ (θ - a) * ε) :
    (a * ε)⁻¹ * (∫ x in Set.Ioi ((θ + a) * ε), laplaceTailFun p x) ≤
      (∑' i : ℤ, if θ ≤ a * (i : ℝ) + b then
        laplaceTailFun p ((a * (i : ℝ) + b) * ε) else 0) ∧
    (∑' i : ℤ, if θ ≤ a * (i : ℝ) + b then
        laplaceTailFun p ((a * (i : ℝ) + b) * ε) else 0) ≤
      (a * ε)⁻¹ * (∫ x in Set.Ioi ((θ - a) * ε), laplaceTailFun p x) := by
  set i₀ : ℤ := ⌈(θ - b) / a⌉
  have hiff : ∀ i : ℤ, θ ≤ a * (i : ℝ) + b ↔ i₀ ≤ i := fun i ↦ by
    rw [Int.ceil_le, div_le_iff₀ ha]; constructor <;> intro h <;> linarith
  have hcongr :
      (∑' i : ℤ, if θ ≤ a * (i : ℝ) + b then laplaceTailFun p ((a * (i : ℝ) + b) * ε) else 0) =
      ∑' n : ℕ, laplaceTailFun p (((a * (i₀ : ℝ) + b) * ε) + (a * ε) * (n : ℝ)) := by
    have h1 :
        (∑' i : ℤ, if θ ≤ a * (i : ℝ) + b then
            laplaceTailFun p ((a * (i : ℝ) + b) * ε) else 0) =
        ∑' i : ℤ, if i₀ ≤ i then laplaceTailFun p ((a * (i : ℝ) + b) * ε) else 0 :=
      tsum_congr fun i ↦ by simp only [hiff i]
    rw [h1, tsum_int_ite_ge_eq_nat]
    refine tsum_congr fun n ↦ ?_
    simp only [Int.cast_add, Int.cast_natCast]; congr 1; ring
  rw [hcongr]
  set u₀ := (a * (i₀ : ℝ) + b) * ε
  set h := a * ε
  have hh : 0 < h := mul_pos ha hε
  have hi₀_ge : θ ≤ a * (i₀ : ℝ) + b := (hiff i₀).mpr le_rfl
  have hi₀_lt : a * (i₀ : ℝ) + b < θ + a := by
    have hmul := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((θ - b) / a)) ha
    have hsimp : a * ((θ - b) / a + 1) = θ - b + a := by field_simp [ha.ne']
    linarith
  have hu₀_sub_ge : (θ - a) * ε ≤ u₀ - h := by dsimp only [u₀, h]; nlinarith
  have hu₀_sub_x₀ : x₀ ≤ u₀ - h := le_trans hθa_ge hu₀_sub_ge
  have hu₀_x₀ : x₀ ≤ u₀ := by linarith
  have hu₀_le : u₀ ≤ (θ + a) * ε := by dsimp only [u₀]; nlinarith
  have hu₀_sub_pos : 0 < u₀ - h := lt_of_lt_of_le hx₀_pos hu₀_sub_x₀
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hx₀_pos hu₀_x₀
  have hθa_pos : 0 < (θ - a) * ε := lt_of_lt_of_le hx₀_pos hθa_ge
  let g₁ : ℝ → ℝ := fun t ↦ laplaceTailFun p ((u₀ - h) + h * t)
  have hg₁_anti : AntitoneOn g₁ (Set.Ici 0) := fun s hs t ht hst ↦
    hanti (le_trans hu₀_sub_x₀ (by nlinarith [Set.mem_Ici.mp hs]))
      (le_trans hu₀_sub_x₀ (by nlinarith [Set.mem_Ici.mp ht])) (by nlinarith)
  have hg₁_int := integrableOn_comp_add_mul_Ioi_zero (laplaceTailFun p) (u₀ - h) hh
    (integrableOn_laplaceTailFun p hu₀_sub_pos)
  have hg₁_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g₁ t := fun t ht ↦
    laplaceTailFun_nonneg p (by nlinarith [Set.mem_Ioi.mp ht])
  have hupper_eq : (∑' n : ℕ, g₁ (n + 1 : ℕ)) = ∑' n : ℕ, laplaceTailFun p (u₀ + h * (n : ℝ)) :=
    tsum_congr fun n ↦ by simp only [g₁, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hupper :
      (∑' n : ℕ, laplaceTailFun p (u₀ + h * (n : ℝ))) ≤
        h⁻¹ * ∫ x in Set.Ioi ((θ - a) * ε), laplaceTailFun p x := by
    rw [← hupper_eq]
    calc
      ∑' n : ℕ, g₁ (n + 1 : ℕ)
        ≤ ∫ t in Set.Ioi (0 : ℝ), g₁ t := hg₁_anti.tsum_add_one_le_integral hg₁_int hg₁_nn
      _ = h⁻¹ * ∫ x in Set.Ioi (u₀ - h), laplaceTailFun p x :=
          integral_comp_add_mul_Ioi_zero (laplaceTailFun p) (u₀ - h) hh
      _ ≤ h⁻¹ * ∫ x in Set.Ioi ((θ - a) * ε), laplaceTailFun p x := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hh).le
          refine integral_mono_measure
            (Measure.restrict_mono (Set.Ioi_subset_Ioi hu₀_sub_ge) le_rfl) ?_
            (integrableOn_laplaceTailFun p hθa_pos)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact laplaceTailFun_nonneg p (lt_trans hθa_pos hx).le
  let g₂ : ℝ → ℝ := fun t ↦ laplaceTailFun p (u₀ + h * t)
  have hg₂_anti : AntitoneOn g₂ (Set.Ici 0) := fun s hs t ht hst ↦
    hanti (le_trans hu₀_x₀ (by nlinarith [Set.mem_Ici.mp hs]))
      (le_trans hu₀_x₀ (by nlinarith [Set.mem_Ici.mp ht])) (by nlinarith)
  have hg₂_int := integrableOn_comp_add_mul_Ioi_zero (laplaceTailFun p) u₀ hh
    (integrableOn_laplaceTailFun p hu₀_pos)
  have hg₂_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g₂ t := fun t ht ↦
    laplaceTailFun_nonneg p (by nlinarith [Set.mem_Ioi.mp ht])
  have hlower :
      h⁻¹ * ∫ x in Set.Ioi ((θ + a) * ε), laplaceTailFun p x ≤
        ∑' n : ℕ, laplaceTailFun p (u₀ + h * (n : ℝ)) := by
    calc
      h⁻¹ * ∫ x in Set.Ioi ((θ + a) * ε), laplaceTailFun p x
        ≤ h⁻¹ * ∫ x in Set.Ioi u₀, laplaceTailFun p x := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hh).le
          refine integral_mono_measure
            (Measure.restrict_mono (Set.Ioi_subset_Ioi hu₀_le) le_rfl) ?_
            (integrableOn_laplaceTailFun p hu₀_pos)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact laplaceTailFun_nonneg p (lt_trans hu₀_pos hx).le
      _ = ∫ t in Set.Ioi (0 : ℝ), g₂ t :=
          (integral_comp_add_mul_Ioi_zero (laplaceTailFun p) u₀ hh).symm
      _ ≤ ∑' n : ℕ, g₂ n :=
          hg₂_anti.integral_le_tsum (hg₂_anti.summable_of_integrableOn_Ioi_zero hg₂_int hg₂_nn)
            hg₂_nn
  exact ⟨hlower, hupper⟩

/-- General-exponent version of the discretized Laplace tail sum asymptotic. -/
theorem laplace_sum_asymp_rpow (p : ℝ) {θ a b : ℝ → ℝ}
    (ha_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε)
    (hθε : Tendsto (fun ε ↦ θ ε * ε) (𝓝[>] 0) atTop)
    (ha_o : Tendsto (fun ε ↦ a ε / θ ε) (𝓝[>] 0) (𝓝 0))
    (hθa : Tendsto (fun ε ↦ θ ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun ε ↦
        (∑' i : ℤ, if θ ε ≤ a ε * (i : ℝ) + b ε then
            ((a ε * (i : ℝ) + b ε) * ε) ^ p *
              Real.exp (-((a ε * (i : ℝ) + b ε) * ε) ^ 2 / 2)
          else 0) /
        ((a ε * ε)⁻¹ * (θ ε * ε) ^ (p - 1) * Real.exp (-(θ ε * ε) ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨x₀, hx₀_pos, hanti⟩ := antitoneOn_laplaceTailFun p
  have hshift_top : ∀ s : ℝ, Tendsto (fun ε ↦ (θ ε + s * a ε) * ε) (𝓝[>] 0) atTop := by
    intro s
    have h1 : Tendsto (fun ε ↦ 1 + s * (a ε / θ ε)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (ha_o.const_mul s)
    refine (h1.pos_mul_atTop zero_lt_one hθε).congr' ?_
    filter_upwards [hθε.eventually (eventually_gt_atTop 0)] with ε hθε_pos
    have hθ_ne : θ ε ≠ 0 := fun h0 ↦ by simp [h0] at hθε_pos
    field_simp [hθ_ne]
  have hbound_lim : ∀ s : ℝ,
      Tendsto
        (fun ε ↦
          ((a ε * ε)⁻¹ * ∫ x in Set.Ioi ((θ ε + s * a ε) * ε), laplaceTailFun p x) /
            ((a ε * ε)⁻¹ * laplaceTailFun (p - 1) (θ ε * ε)))
        (𝓝[>] 0) (𝓝 1) := by
    intro s
    have hint_lim : Tendsto
        (fun ε ↦
          (∫ x in Set.Ioi ((θ ε + s * a ε) * ε), laplaceTailFun p x) /
            laplaceTailFun (p - 1) ((θ ε + s * a ε) * ε))
        (𝓝[>] 0) (𝓝 1) :=
      ((laplaceTailIntegral_asymp p).comp (hshift_top s)).congr fun ε ↦ by
        simp [laplaceTailFun_def]
    have hsh_lim := laplaceTailFun_shift_asymp (p - 1) s hθε ha_o hθa
    have hprod : Tendsto
        (fun ε ↦
          ((∫ x in Set.Ioi ((θ ε + s * a ε) * ε), laplaceTailFun p x) /
              laplaceTailFun (p - 1) ((θ ε + s * a ε) * ε)) *
            (laplaceTailFun (p - 1) ((θ ε + s * a ε) * ε) /
              laplaceTailFun (p - 1) (θ ε * ε)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hint_lim.mul hsh_lim
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ha_pos,
      (hshift_top s).eventually (eventually_gt_atTop 0)] with ε hε haε hs_pos
    rw [mul_div_mul_left _ _ (inv_ne_zero (mul_pos haε hε).ne'),
      div_mul_div_cancel₀ (laplaceTailFun_pos (p - 1) hs_pos).ne']
  have hθa_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x₀ ≤ (θ ε - a ε) * ε :=
    ((hshift_top (-1)).eventually (eventually_ge_atTop x₀)).mono fun _ hε ↦ by
      simpa [neg_one_mul, ← sub_eq_add_neg] using hε
  have hmain : Tendsto
      (fun ε ↦
        (∑' i : ℤ, if θ ε ≤ a ε * (i : ℝ) + b ε then
            laplaceTailFun p ((a ε * (i : ℝ) + b ε) * ε) else 0) /
          ((a ε * ε)⁻¹ * laplaceTailFun (p - 1) (θ ε * ε)))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hbound_lim 1) (hbound_lim (-1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, ha_pos,
        hθε.eventually (eventually_gt_atTop 0), hθa_ge] with ε hε haε hθε_pos hge
      have hden_pos := mul_pos (inv_pos.mpr (mul_pos haε hε)) (laplaceTailFun_pos (p - 1) hθε_pos)
      simpa [one_mul] using
        div_le_div_of_nonneg_right
          (laplace_sum_integral_sandwich hε haε hx₀_pos hanti hge).1 hden_pos.le
    · filter_upwards [self_mem_nhdsWithin, ha_pos,
        hθε.eventually (eventually_gt_atTop 0), hθa_ge] with ε hε haε hθε_pos hge
      have hden_pos := mul_pos (inv_pos.mpr (mul_pos haε hε)) (laplaceTailFun_pos (p - 1) hθε_pos)
      simpa [neg_one_mul, ← sub_eq_add_neg] using
        div_le_div_of_nonneg_right
          (laplace_sum_integral_sandwich hε haε hx₀_pos hanti hge).2 hden_pos.le
  exact hmain.congr fun ε ↦ by simp only [laplaceTailFun_apply, neg_div, mul_assoc]

/-- Asymptotic evaluation of the discretized Laplace tail sum over an arithmetic progression
for exponent $2 / \alpha - 1$. -/
theorem laplace_sum_asymp (α : ℝ) {θ a b : ℝ → ℝ}
    (ha_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a ε)
    (hθε : Tendsto (fun ε ↦ θ ε * ε) (𝓝[>] 0) atTop)
    (ha_o : Tendsto (fun ε ↦ a ε / θ ε) (𝓝[>] 0) (𝓝 0))
    (hθa : Tendsto (fun ε ↦ θ ε * a ε * ε ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun ε ↦
        (∑' i : ℤ, if θ ε ≤ a ε * (i : ℝ) + b ε then
            ((a ε * (i : ℝ) + b ε) * ε) ^ (2 / α - 1) *
              Real.exp (-((a ε * (i : ℝ) + b ε) * ε) ^ 2 / 2)
          else 0) /
        ((a ε * ε)⁻¹ * (θ ε * ε) ^ (2 / α - 2) * Real.exp (-(θ ε * ε) ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 1) := by
  refine (laplace_sum_asymp_rpow (2 / α - 1) (b := b) ha_pos hθε ha_o hθa).congr fun ε ↦ ?_
  rw [show 2 / α - 1 - 1 = 2 / α - 2 by ring]

end

end Papers.arxiv_2012_03222
