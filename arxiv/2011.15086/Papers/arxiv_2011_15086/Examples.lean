module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086, https://arxiv.org/abs/2011.15086. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15086.Defs
public import Papers.arxiv_2011_15086.ClassicalTrapezoidal
public import Mathlib.Probability.Distributions.Bernoulli
public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Numerical Experiment Examples and Brownian Regularity

This module formalizes the analytical identities, fractional Sobolev regularity verifications,
quadrature expansions, Brownian motion / bridge decompositions, and coarse-grid uniform resampling
construction in Section 3.3 (Examples 1 and 2) of Yue Wu, *A randomised trapezoidal quadrature*
(`arXiv:2011.15086v3`), together with weak-derivative compatibility under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15086.powerExample`, `powerExampleDeriv`: the 1-dimensional power test
  function $g_\gamma(t) = t^\gamma$ and its weak derivative $g_\gamma'(t) = \gamma t^{\gamma - 1}$
  on $[0, 1]$.
* `Papers.arxiv_2011_15086.example1_exactIntegral`: proof that $I[g_\gamma] = (\gamma + 1)^{-1}$
  for every $\gamma > -1$.
* `Papers.arxiv_2011_15086.example1_hasFracSobolevReg`: proof that
  $g_\gamma \in W^{\sigma, 2}(0, 1; \mathbb{R})$ for all $\gamma > 1$ and
  $\sigma \in [1, \min(2, \gamma + 1/2))$, together with concrete non-vacuity witnesses at
  $\gamma \in \{5/4, 3/2, 7/4\}$ and $\sigma = 3/2$.
* `Papers.arxiv_2011_15086.integratedPath`, `eulerIntegratedPath`: the integrated path
  $g_B(t) = \int_0^t B(s)\,ds$ and its Euler grid approximation $h \sum_{i=0}^{n-1} B(t_i)$.
* `Papers.arxiv_2011_15086.holderOnWith_hasFracSobolevReg`,
  `isBrownianReal_ae_integratedBrownian_hasFracSobolevReg`: proof that any $\alpha$-Hölder path
  integrates into $W^{\sigma, p}(0, T; \mathbb{R}^d)$ for $\sigma \in [1, \min(2, 1 + \alpha))$,
  and consequently almost every sample path of integrated standard Brownian motion belongs to
  $W^{\sigma, p}(0, T; \mathbb{R})$ for every $\sigma \in [1, 3/2)$ and $p \ge 2$.
* `Papers.arxiv_2011_15086.isPreBrownianReal_brownianBridge_decomp`: Brownian bridge interpolation
  and Gaussian conditional law $\mathcal{N}(0, u(1 - u) h_{\mathrm{ref}})$ on fine grid intervals.
* `Papers.arxiv_2011_15086.hasFracSobolevReg_hasWeakLineDerivOn`: compatibility of
  `HasFracSobolevReg` with `TauCeti.HasWeakLineDerivOn`.
* `Papers.arxiv_2011_15086.example2_ctq_telescoping`, `example2_ctq_euler_formula`,
  `example2_rtq_decomposition`, `example2_rtq_trapezoidal_approx`,
  `example2_coarse_uniform_resampling`: quadrature expansions and coarse-grid $\mathcal{U}(0, 1)$
  resampling law invariance for Example 2.

## Source correspondence

* Example 1, power test function `\label{eqn:1d_eg}` (`main_v3.tex`, Section 3.3):
  `powerExample`, `powerExampleDeriv`, `example1_exactIntegral`, `example1_hasFracSobolevReg`.
* Example 2, integrated Brownian path `\label{eqn:gB}` (`main_v3.tex`, Section 3.3):
  `integratedPath`, `eulerIntegratedPath`, `holderOnWith_hasFracSobolevReg`,
  `isBrownianReal_ae_integratedBrownian_hasFracSobolevReg`, `example2_ctq_telescoping`,
  `example2_ctq_euler_formula`.
* Example 2, randomised trapezoidal expansion and Brownian bridge sampling `\label{eqn:RTQ_bm}`
  (`main_v3.tex`, Section 3.3): `example2_rtq_decomposition`, `example2_rtq_trapezoidal_approx`,
  `isPreBrownianReal_brownianBridge_decomp`.
* Example 2, coarse-grid uniform resampling (`main_v3.tex`, Section 3.3, displayed equation after
  `\label{eqn:RTQ_bm}`): `coarseUniformResample`, `example2_coarse_uniform_resampling`.

## Formalization Notes

* See `README.md#formalization-notes` and `Papers/arxiv_2011_15086/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2011_15086

/-! ### Example 1: Power functions in `W^{σ, 2}(0, 1)` -/

/-- The 1-dimensional power test function $g_\gamma(t) = t^\gamma$ valued in
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def powerExample (γ t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ t ^ γ)

/-- The weak derivative $g_\gamma'(t) = \gamma t^{\gamma - 1}$ of `powerExample γ` valued in
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def powerExampleDeriv (γ t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ γ * t ^ (γ - 1))

section Example1API

theorem powerExample_def :
    powerExample = fun (γ t : ℝ) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t ^ γ) := rfl

@[simp] theorem powerExample_apply (γ t : ℝ) :
    powerExample γ t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t ^ γ) := rfl

theorem powerExampleDeriv_def :
    powerExampleDeriv = fun (γ t : ℝ) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ γ * t ^ (γ - 1)) := rfl

@[simp] theorem powerExampleDeriv_apply (γ t : ℝ) :
    powerExampleDeriv γ t = WithLp.toLp 2 (fun _ : Fin 1 ↦ γ * t ^ (γ - 1)) := rfl

private theorem norm_toLp_fin1 (x : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ x) : EuclideanSpace ℝ (Fin 1))‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem norm_powerExampleDeriv_sub (γ s t : ℝ) :
    ‖powerExampleDeriv γ s - powerExampleDeriv γ t‖ =
      |γ| * |s ^ (γ - 1) - t ^ (γ - 1)| := by
  have hsub : powerExampleDeriv γ s - powerExampleDeriv γ t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ γ * (s ^ (γ - 1) - t ^ (γ - 1))) := by
    ext i; fin_cases i; simp [mul_sub]
  rw [hsub, norm_toLp_fin1, abs_mul]

/-- The exact integral of $g_\gamma(t) = t^\gamma$ over $[0, 1]$ equals $(\gamma + 1)^{-1}$ for
every $\gamma > -1$. -/
theorem example1_exactIntegral {γ : ℝ} (hγ : -1 < γ) :
    exactIntegral (powerExample γ) 1 = WithLp.toLp 2 (fun _ ↦ (γ + 1)⁻¹) := by
  have hγ1 : 0 < γ + 1 := by linarith
  ext i
  fin_cases i
  rw [exactIntegral_apply]
  let equiv1 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp equiv1.toContinuousLinearMap
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    equiv1.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have hint : IntervalIntegrable (powerExample γ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas : Measurable (powerExample γ) :=
      equiv1.symm.continuous.measurable.comp
        (Measurable.of_eval fun _ ↦ measurable_id.pow_const γ)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    have hfin : HasFiniteIntegral (fun t : ℝ ↦ ‖t ^ γ‖) (volume.restrict (Set.Ioc 0 1)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hγ)).2.norm
    refine hfin.congr' (.of_forall fun t ↦ ?_)
    rw [powerExample_apply, norm_toLp_fin1]
    simp only [Real.norm_eq_abs]
  have hcomm : ∫ t in (0 : ℝ)..1, proj0 (powerExample γ t) =
      proj0 (∫ t in (0 : ℝ)..1, powerExample γ t) :=
    proj0.intervalIntegral_comp_comm hint
  change proj0 (∫ t in (0 : ℝ)..1, powerExample γ t) = (γ + 1)⁻¹
  rw [← hcomm]
  simp only [proj0, equiv1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply, powerExample_apply]
  rw [integral_rpow (Or.inl hγ), Real.one_rpow, Real.zero_rpow hγ1.ne', sub_zero, one_div]

private theorem one_sub_rpow_le_const_mul_one_sub {α θ : ℝ} (hα : 0 < α)
    (hθ0 : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    1 - θ ^ α ≤ α * max 1 ((1 / 2 : ℝ) ^ (α - 1)) * (1 - θ) := by
  have hθ_pos : 0 < θ := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Icc θ 1) :=
    (Real.continuous_rpow_const hα.le).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo θ 1, HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (hθ_pos.trans hx.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ α) hθ1 hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
  rw [(hderiv ξ hξ).deriv, Real.one_rpow, eq_div_iff (sub_ne_zero.mpr hθ1.ne')] at hslope
  have hξ_pos : 0 < ξ := hθ_pos.trans hξ.1
  have hξ_pow : ξ ^ (α - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (α - 1)) := by
    rcases le_or_gt 1 α with hα1 | hα1
    · exact le_trans (Real.rpow_le_one hξ_pos.le hξ.2.le (sub_nonneg.mpr hα1)) (le_max_left _ _)
    · have hexp : α - 1 ≤ 0 := by linarith
      have hle : ξ ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (hθ0.trans hξ.1.le) hexp
      exact hle.trans (le_max_right _ _)
  have hmul : α * ξ ^ (α - 1) * (1 - θ) ≤ α * max 1 ((1 / 2 : ℝ) ^ (α - 1)) * (1 - θ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hξ_pow hα.le) (sub_nonneg.mpr hθ1.le)
  linarith

private theorem slobodeckij_ratio_le_of_lt {γ σ s t : ℝ} (hγ : 1 < γ) (hσ1 : 1 < σ)
    (ht0 : 0 < t) (hts : t < s) :
    ‖powerExampleDeriv γ s - powerExampleDeriv γ t‖ ^ (2 : ℝ) /
      |s - t| ^ (1 + (σ - 1) * 2) ≤
    γ ^ 2 * (2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ - 1) +
      ((γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))) ^ 2 *
        s ^ (2 * γ - 4) * (s - t) ^ (3 - 2 * σ)) := by
  have hs0 : 0 < s := ht0.trans hts
  have hst0 : 0 < s - t := sub_pos.mpr hts
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hα_pos : 0 < γ - 1 := sub_pos.mpr hγ
  set θ : ℝ := t / s
  have hθ0 : 0 < θ := div_pos ht0 hs0
  have hθ1 : θ < 1 := (div_lt_one hs0).mpr hts
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have ht_eq : t = θ * s := (div_mul_cancel₀ t hs0.ne').symm
  have hdiff_pow : |s ^ (γ - 1) - t ^ (γ - 1)| = s ^ (γ - 1) * (1 - θ ^ (γ - 1)) := by
    rw [ht_eq, Real.mul_rpow hθ0.le hs0.le, ← one_sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one hθ0.le hθ1.le hα_pos.le)),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    ring
  have hdiff_st : |s - t| = s * (1 - θ) := by
    rw [abs_of_pos hst0, ht_eq]; ring
  have hexp_eq : 1 + (σ - 1) * 2 = 2 * σ - 1 := by ring
  have h1θ_pow_nonneg : 0 ≤ 1 - θ ^ (γ - 1) :=
    sub_nonneg.mpr (Real.rpow_le_one hθ0.le hθ1.le hα_pos.le)
  have hnum_eq :
      (γ * (s ^ (γ - 1) * (1 - θ ^ (γ - 1)))) ^ (2 : ℝ) =
        γ ^ 2 * (s ^ ((γ - 1) * 2) * (1 - θ ^ (γ - 1)) ^ (2 : ℝ)) := by
    rw [Real.mul_rpow hγ_pos.le (mul_nonneg (Real.rpow_nonneg hs0.le _) h1θ_pow_nonneg),
      Real.mul_rpow (Real.rpow_nonneg hs0.le _) h1θ_pow_nonneg,
      Real.rpow_two γ, ← Real.rpow_mul hs0.le]
  have hden_eq : (s * (1 - θ)) ^ (2 * σ - 1) = s ^ (2 * σ - 1) * (1 - θ) ^ (2 * σ - 1) :=
    Real.mul_rpow hs0.le h1θ.le
  rw [norm_powerExampleDeriv_sub, abs_of_pos hγ_pos, hdiff_pow, hdiff_st, hexp_eq,
    hnum_eq, hden_eq]
  have hscale : s ^ ((γ - 1) * 2) / s ^ (2 * σ - 1) = s ^ (2 * γ - 2 * σ - 1) := by
    rw [← Real.rpow_sub hs0]; congr 1; ring
  have hquot :
      (γ ^ 2 * (s ^ ((γ - 1) * 2) * (1 - θ ^ (γ - 1)) ^ (2 : ℝ))) /
        (s ^ (2 * σ - 1) * (1 - θ) ^ (2 * σ - 1)) =
      γ ^ 2 * (s ^ (2 * γ - 2 * σ - 1) *
        ((1 - θ ^ (γ - 1)) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1))) := by
    rw [← hscale]; ring
  rw [hquot]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
  have hθ_bound :
      (1 - θ ^ (γ - 1)) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1) ≤
      2 ^ (2 * σ - 1) +
        ((γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))) ^ 2 * (1 - θ) ^ (3 - 2 * σ) := by
    set C : ℝ := (γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))
    have hC0 : 0 ≤ C := mul_nonneg hα_pos.le (le_trans zero_le_one (le_max_left _ _))
    rcases lt_or_ge θ (1 / 2) with hθ_half | hθ_half
    · have hnum : (1 - θ ^ (γ - 1)) ^ (2 : ℝ) ≤ 1 :=
        Real.rpow_le_one h1θ_pow_nonneg (by linarith [Real.rpow_pos_of_pos hθ0 (γ - 1)]) zero_le_two
      have hden : (1 / 2 : ℝ) ^ (2 * σ - 1) ≤ (1 - θ) ^ (2 * σ - 1) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
      have hinv : ((1 - θ) ^ (2 * σ - 1))⁻¹ ≤ 2 ^ (2 * σ - 1) := by
        have hhalf_eq : ((1 / 2 : ℝ) ^ (2 * σ - 1))⁻¹ = 2 ^ (2 * σ - 1) := by
          rw [one_div, Real.inv_rpow zero_le_two, inv_inv]
        rw [← hhalf_eq]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hden
      have hfirst : (1 - θ ^ (γ - 1)) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1) ≤ 2 ^ (2 * σ - 1) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr
          (Real.rpow_nonneg h1θ.le _))).trans (by simpa using hinv)
      have hsecond_nonneg : 0 ≤ C ^ 2 * (1 - θ) ^ (3 - 2 * σ) :=
        mul_nonneg (sq_nonneg C) (Real.rpow_nonneg h1θ.le _)
      linarith
    · have hsub_θ : 1 - θ ^ (γ - 1) ≤ C * (1 - θ) := by
        have h := one_sub_rpow_le_const_mul_one_sub hα_pos hθ_half hθ1
        have hexp2 : γ - 1 - 1 = γ - 2 := by ring
        rwa [hexp2] at h
      have hsq : (1 - θ ^ (γ - 1)) ^ (2 : ℝ) ≤ C ^ 2 * (1 - θ) ^ (2 : ℝ) := by
        have h := Real.rpow_le_rpow h1θ_pow_nonneg hsub_θ zero_le_two
        rwa [Real.mul_rpow hC0 h1θ.le, Real.rpow_two C] at h
      have hsecond :
          (1 - θ ^ (γ - 1)) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1) ≤
            C ^ 2 * (1 - θ) ^ (3 - 2 * σ) := by
        calc (1 - θ ^ (γ - 1)) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1)
            ≤ (C ^ 2 * (1 - θ) ^ (2 : ℝ)) / (1 - θ) ^ (2 * σ - 1) :=
              div_le_div_of_nonneg_right hsq (Real.rpow_nonneg h1θ.le _)
          _ = C ^ 2 * ((1 - θ) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1)) := by ring
          _ = C ^ 2 * (1 - θ) ^ (3 - 2 * σ) := by
              rw [← Real.rpow_sub h1θ]; congr 2; ring
      have hfirst_nonneg : 0 ≤ (2 : ℝ) ^ (2 * σ - 1) := Real.rpow_nonneg zero_le_two _
      linarith
  have hmul_s := mul_le_mul_of_nonneg_left hθ_bound (Real.rpow_nonneg hs0.le (2 * γ - 2 * σ - 1))
  have hcombine :
      s ^ (2 * γ - 2 * σ - 1) * (1 - θ) ^ (3 - 2 * σ) =
        s ^ (2 * γ - 4) * (s - t) ^ (3 - 2 * σ) := by
    have h1θ_eq : 1 - θ = (s - t) / s := by rw [ht_eq]; field_simp [hs0.ne']
    rw [h1θ_eq, Real.div_rpow hst0.le hs0.le]
    have hpow_split : s ^ (2 * γ - 2 * σ - 1) / s ^ (3 - 2 * σ) = s ^ (2 * γ - 4) := by
      rw [← Real.rpow_sub hs0]; congr 1; ring
    calc s ^ (2 * γ - 2 * σ - 1) * ((s - t) ^ (3 - 2 * σ) / s ^ (3 - 2 * σ))
        = (s ^ (2 * γ - 2 * σ - 1) / s ^ (3 - 2 * σ)) * (s - t) ^ (3 - 2 * σ) := by ring
      _ = s ^ (2 * γ - 4) * (s - t) ^ (3 - 2 * σ) := by rw [hpow_split]
  calc s ^ (2 * γ - 2 * σ - 1) * ((1 - θ ^ (γ - 1)) ^ (2 : ℝ) / (1 - θ) ^ (2 * σ - 1))
      ≤ s ^ (2 * γ - 2 * σ - 1) *
          (2 ^ (2 * σ - 1) +
            ((γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))) ^ 2 * (1 - θ) ^ (3 - 2 * σ)) := hmul_s
    _ = 2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ - 1) +
          ((γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))) ^ 2 *
            (s ^ (2 * γ - 2 * σ - 1) * (1 - θ) ^ (3 - 2 * σ)) := by ring
    _ = 2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ - 1) +
          ((γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))) ^ 2 *
            s ^ (2 * γ - 4) * (s - t) ^ (3 - 2 * σ) := by rw [hcombine]; ring

private theorem lintegral_Ioo_of_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) (hf_int : IntervalIntegrable f volume a b) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have h_int_Ioo : IntegrableOn f (Set.Ioo a b) volume :=
    hf_int.1.mono_set Set.Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_Ioo
      (ae_restrict_of_forall_mem measurableSet_Ioo hf_nonneg),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

private theorem integrableOn_symmetric_kernel_of_lt_bound {F : ℝ × ℝ → ℝ} {T B : ℝ}
    (hF_nonneg : ∀ q, 0 ≤ F q) (hF_meas : Measurable F)
    (hF_symm : ∀ q : ℝ × ℝ, F q.swap = F q)
    (hF_diag : ∀ s ∈ Set.Ioo 0 T, F (s, s) = 0)
    (h_lint_lt :
      ∫⁻ s in Set.Ioo 0 T, ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F (s, t)) ≤ ENNReal.ofReal B) :
    IntegrableOn F (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume) := by
  set U_lt : Set (ℝ × ℝ) := {q ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) T | q.2 < q.1}
  set U_gt : Set (ℝ × ℝ) := {q ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) T | q.1 < q.2}
  set U_eq : Set (ℝ × ℝ) := {q ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) T | q.1 = q.2}
  have hU_lt_meas : MeasurableSet U_lt :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hU_gt_meas : MeasurableSet U_gt :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hU_eq_meas : MeasurableSet U_eq :=
    (measurableSet_Ioo.prod measurableSet_Ioo).inter
      (measurableSet_eq_fun measurable_fst measurable_snd)
  have h_lint_U_lt : ∫⁻ q in U_lt, ENNReal.ofReal (F q) ≤ ENNReal.ofReal B := by
    have hind_eq : ∀ q : ℝ × ℝ,
        U_lt.indicator (fun p ↦ ENNReal.ofReal (F p)) q =
          (Set.Ioo (0 : ℝ) T).indicator (fun s ↦
            (Set.Ioo 0 s).indicator (fun t ↦ ENNReal.ofReal (F (s, t))) q.2) q.1 := by
      intro ⟨s, t⟩
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) T
      · by_cases ht : t ∈ Set.Ioo 0 s
        · have hmem : (s, t) ∈ U_lt := ⟨⟨hs, ⟨ht.1, ht.2.trans hs.2⟩⟩, ht.2⟩
          simp [hmem, hs, ht]
        · have hnot : (s, t) ∉ U_lt := fun h ↦ ht ⟨h.1.2.1, h.2⟩
          simp [hnot, hs, ht]
      · have hnot : (s, t) ∉ U_lt := fun h ↦ hs h.1.1
        simp [hnot, hs]
    rw [← lintegral_indicator hU_lt_meas]
    simp_rw [hind_eq]
    rw [Measure.volume_eq_prod, lintegral_prod _ (by
      have hmeas_ind : Measurable fun q : ℝ × ℝ ↦
          (Set.Ioo (0 : ℝ) T).indicator (fun s ↦
            (Set.Ioo 0 s).indicator (fun t ↦ ENNReal.ofReal (F (s, t))) q.2) q.1 := by
        simp_rw [← hind_eq]
        exact hF_meas.ennreal_ofReal.indicator hU_lt_meas
      exact hmeas_ind.aemeasurable)]
    have hcomm_ind : ∀ x : ℝ,
        (∫⁻ y, (Set.Ioo (0 : ℝ) T).indicator
          (fun s ↦ (Set.Ioo 0 s).indicator (fun t ↦ ENNReal.ofReal (F (s, t))) y) x) =
        (Set.Ioo (0 : ℝ) T).indicator
          (fun s ↦ ∫⁻ y, (Set.Ioo 0 s).indicator (fun t ↦ ENNReal.ofReal (F (s, t))) y) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) T <;> simp [hx]
    simp_rw [hcomm_ind, lintegral_indicator (α := ℝ) measurableSet_Ioo]
    exact h_lint_lt
  have h_lint_U_gt : ∫⁻ q in U_gt, ENNReal.ofReal (F q) = ∫⁻ q in U_lt, ENNReal.ofReal (F q) := by
    have hswap :=
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hpre : Prod.swap ⁻¹' U_lt = U_gt := by
      ext ⟨s, t⟩
      simp only [U_lt, U_gt, Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_Ioo]
      tauto
    have hcongr :
        ∫⁻ q in U_gt, ENNReal.ofReal (F q) = ∫⁻ q in U_gt, ENNReal.ofReal (F q.swap) :=
      setLIntegral_congr_fun hU_gt_meas fun q _ ↦ by rw [hF_symm]
    rw [hcongr, ← hpre, Measure.volume_eq_prod,
      ← setLIntegral_map hU_lt_meas hF_meas.ennreal_ofReal hswap.measurable, hswap.map_eq]
  have h_lint_U_eq : ∫⁻ q in U_eq, ENNReal.ofReal (F q) = 0 := by
    have hzero : Set.EqOn (fun q ↦ ENNReal.ofReal (F q)) 0 U_eq := by
      rintro ⟨s, t⟩ ⟨⟨hs, _⟩, hst⟩
      dsimp at hst
      subst hst
      simp [hF_diag s hs]
    rw [setLIntegral_congr_fun hU_eq_meas hzero]
    simp
  have hunion : Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) T = U_lt ∪ U_eq ∪ U_gt := by
    ext ⟨s, t⟩
    simp only [U_lt, U_eq, U_gt, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact Or.inr ⟨h, hst⟩
      · exact Or.inl (Or.inr ⟨h, rfl⟩)
      · exact Or.inl (Or.inl ⟨h, hts⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint (U_lt ∪ U_eq) U_gt := by
    rw [Set.disjoint_left]
    rintro ⟨s, t⟩ (⟨_, h1⟩ | ⟨_, h1⟩) ⟨_, h2⟩ <;> dsimp at h1 h2 <;> linarith
  have hdisj2 : Disjoint U_lt U_eq := by
    rw [Set.disjoint_left]
    rintro ⟨s, t⟩ ⟨_, h1⟩ ⟨_, h2⟩; dsimp at h1 h2; linarith
  have h_total_lt_top :
      ∫⁻ q in Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) T, ENNReal.ofReal (F q) < ⊤ := by
    rw [hunion, lintegral_union hU_gt_meas hdisj1, lintegral_union hU_eq_meas hdisj2,
      h_lint_U_eq, add_zero, h_lint_U_gt]
    exact ENNReal.add_lt_top.mpr
      ⟨lt_of_le_of_lt h_lint_U_lt ENNReal.ofReal_lt_top,
        lt_of_le_of_lt h_lint_U_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hF_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF_nonneg)).mpr h_total_lt_top⟩

private theorem integrableOn_slobodeckij_powerExample {γ σ : ℝ} (hγ : 1 < γ)
    (hσ1 : 1 < σ) (hσ2 : σ < 2) (hσγ : σ < γ + 1 / 2) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        ‖powerExampleDeriv γ q.1 - powerExampleDeriv γ q.2‖ ^ (2 : ℝ) /
          |q.1 - q.2| ^ (1 + (σ - 1) * 2))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) (volume.prod volume) := by
  set F : ℝ × ℝ → ℝ := fun q ↦
    ‖powerExampleDeriv γ q.1 - powerExampleDeriv γ q.2‖ ^ (2 : ℝ) /
      |q.1 - q.2| ^ (1 + (σ - 1) * 2)
  have hF_meas : Measurable F := by
    have hderiv_cont : Continuous (powerExampleDeriv γ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul (Real.continuous_rpow_const (by linarith)))
    exact ((hderiv_cont.comp continuous_fst).sub
      (hderiv_cont.comp continuous_snd)).norm.measurable.pow_const _ |>.div
      ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
  set C : ℝ := (γ - 1) * max 1 ((1 / 2 : ℝ) ^ (γ - 2))
  set A : ℝ := γ ^ 2 * (2 ^ (2 * σ - 1) + C ^ 2 / (4 - 2 * σ))
  have hA_nonneg : 0 ≤ A := by
    have : 0 < 4 - 2 * σ := by linarith
    positivity
  refine integrableOn_symmetric_kernel_of_lt_bound (B := A / (2 * γ - 2 * σ + 1))
    (fun q ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    hF_meas
    (fun q ↦ by simp only [F, Prod.fst_swap, Prod.snd_swap, norm_sub_rev, abs_sub_comm])
    (fun s _ ↦ by simp [F])
    ?_
  have h_inner : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F (s, t)) ≤
        ENNReal.ofReal (A * s ^ (2 * γ - 2 * σ)) := by
    intro s hs
    set G : ℝ → ℝ := fun t ↦
      γ ^ 2 * (2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ - 1) +
        C ^ 2 * s ^ (2 * γ - 4) * (s - t) ^ (3 - 2 * σ))
    have hG_nonneg : ∀ t ∈ Set.Ioo 0 s, 0 ≤ G t := by
      intro t ht
      have := sub_pos.mpr ht.2
      have := hs.1
      positivity
    have hG_int : IntervalIntegrable G volume 0 s := by
      have h2 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
        (by linarith : -1 < 3 - 2 * σ)).comp_sub_left s).const_mul (C ^ 2 * s ^ (2 * γ - 4))
      have h2' : IntervalIntegrable (fun x ↦ C ^ 2 * s ^ (2 * γ - 4) * (s - x) ^ (3 - 2 * σ))
          volume 0 s := by
        simpa only [sub_zero, sub_self] using h2.symm
      exact (intervalIntegrable_const.add h2').const_mul _
    have hG_val : ∫ t in (0 : ℝ)..s, G t = A * s ^ (2 * γ - 2 * σ) := by
      have h2 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
        (by linarith : -1 < 3 - 2 * σ)).comp_sub_left s).const_mul (C ^ 2 * s ^ (2 * γ - 4))
      have h2' : IntervalIntegrable (fun x ↦ C ^ 2 * s ^ (2 * γ - 4) * (s - x) ^ (3 - 2 * σ))
          volume 0 s := by
        simpa only [sub_zero, sub_self] using h2.symm
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const h2']
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (3 - 2 * σ)) s,
        sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < 3 - 2 * σ)),
        Real.zero_rpow (by linarith : 3 - 2 * σ + 1 ≠ 0), sub_zero]
      have h3σ : 3 - 2 * σ + 1 = 4 - 2 * σ := by ring
      rw [h3σ]
      have hp1 : s * (2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ - 1)) =
          2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ) := by
        calc s * (2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ - 1))
            = 2 ^ (2 * σ - 1) * (s * s ^ (2 * γ - 2 * σ - 1)) := by ring
          _ = 2 ^ (2 * σ - 1) * s ^ (2 * γ - 2 * σ) := by
              congr 1
              conv_lhs => arg 1; rw [← Real.rpow_one s]
              rw [← Real.rpow_add hs.1]; congr 1; ring
      have hp2 : s ^ (2 * γ - 4) * (s ^ (4 - 2 * σ) / (4 - 2 * σ)) =
          s ^ (2 * γ - 2 * σ) / (4 - 2 * σ) := by
        rw [← mul_div_assoc, ← Real.rpow_add hs.1]; congr 2; ring
      rw [hp1, mul_assoc (C ^ 2), hp2]
      simp only [A]
      ring
    calc ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F (s, t))
        ≤ ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (G t) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦
            ENNReal.ofReal_le_ofReal (slobodeckij_ratio_le_of_lt hγ hσ1 ht.1 ht.2)
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..s, G t) :=
          lintegral_Ioo_of_intervalIntegral hs.1.le hG_nonneg hG_int
      _ = ENNReal.ofReal (A * s ^ (2 * γ - 2 * σ)) := by rw [hG_val]
  have h_outer_int : IntervalIntegrable (fun s : ℝ ↦ A * s ^ (2 * γ - 2 * σ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * γ - 2 * σ)).const_mul A
  have h_outer_val : ∫ s in (0 : ℝ)..1, A * s ^ (2 * γ - 2 * σ) = A / (2 * γ - 2 * σ + 1) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < 2 * γ - 2 * σ)),
      Real.one_rpow, Real.zero_rpow (by linarith : 2 * γ - 2 * σ + 1 ≠ 0), sub_zero]
    ring
  calc ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F (s, t))
      ≤ ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (A * s ^ (2 * γ - 2 * σ)) :=
        setLIntegral_mono' measurableSet_Ioo h_inner
    _ = ENNReal.ofReal (∫ s in (0 : ℝ)..1, A * s ^ (2 * γ - 2 * σ)) :=
        lintegral_Ioo_of_intervalIntegral zero_le_one
          (fun s hs ↦ mul_nonneg hA_nonneg (Real.rpow_nonneg hs.1.le _)) h_outer_int
    _ = ENNReal.ofReal (A / (2 * γ - 2 * σ + 1)) := by rw [h_outer_val]

/-- For every $\gamma > 1$ and every $\sigma \in [1, \min(2, \gamma + 1/2))$, the power test
function $g_\gamma(t) = t^\gamma$ belongs to $W^{\sigma, 2}(0, 1; \mathbb{R})$ with weak
derivative $g_\gamma'(t) = \gamma t^{\gamma - 1}$. -/
theorem example1_hasFracSobolevReg {γ σ : ℝ} (hγ : 1 < γ) (hσ1 : 1 ≤ σ)
    (hσ_max : σ < min 2 (γ + 1 / 2)) :
    HasFracSobolevReg (powerExample γ) (powerExampleDeriv γ) 1 σ 2 := by
  have hσ2 : σ < 2 := lt_of_lt_of_le hσ_max (min_le_left _ _)
  have hσγ : σ < γ + 1 / 2 := lt_of_lt_of_le hσ_max (min_le_right _ _)
  let equiv1 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hcont_g : Continuous (powerExample γ) :=
    equiv1.symm.continuous.comp (continuous_pi fun _ ↦ Real.continuous_rpow_const (by linarith))
  have hcont_g' : Continuous (powerExampleDeriv γ) :=
    equiv1.symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (Real.continuous_rpow_const (by linarith)))
  refine ⟨zero_lt_one, hσ1, hσ2, le_rfl, hcont_g.continuousOn,
    hcont_g'.intervalIntegrable 0 1, ?_, ?_, ?_, ?_⟩
  · intro a b _ _
    let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      equiv1.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (powerExample γ) (powerExampleDeriv γ t) t := by
      intro t _
      have hr : HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * t ^ (γ - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inr hγ.le)
      have hcomp := emb.hasDerivAt.scomp t hr
      have hfn_eq : (⇑emb ∘ fun x : ℝ ↦ x ^ γ) = powerExample γ := by
        ext x i; fin_cases i
        simp [emb, equiv1, powerExample_def, PiLp.continuousLinearEquiv_symm_apply]
      rw [hfn_eq] at hcomp
      refine hcomp.congr_deriv ?_
      ext i; fin_cases i
      simp [emb, equiv1, powerExampleDeriv_def, PiLp.continuousLinearEquiv_symm_apply]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_g'.intervalIntegrable a b)).symm
  · have hint1 : IntegrableOn (fun t ↦ ‖powerExample γ t‖ ^ 2) (Set.Ioo 0 1) volume :=
      (hcont_g.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    simpa only [Real.rpow_two] using hint1
  · have hint2 : IntegrableOn (fun t ↦ ‖powerExampleDeriv γ t‖ ^ 2) (Set.Ioo 0 1) volume :=
      (hcont_g'.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    simpa only [Real.rpow_two] using hint2
  · intro hσ_strict
    exact integrableOn_slobodeckij_powerExample hγ hσ_strict hσ2 hσγ

/-- Non-vacuity witness for Example 1: $g_{5/4} \in W^{3/2, 2}(0, 1; \mathbb{R})$. -/
theorem example1_hasFracSobolevReg_five_fourths :
    HasFracSobolevReg (powerExample (5 / 4)) (powerExampleDeriv (5 / 4)) 1 (3 / 2) 2 :=
  example1_hasFracSobolevReg (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for Example 1: $g_{3/2} \in W^{3/2, 2}(0, 1; \mathbb{R})$. -/
theorem example1_hasFracSobolevReg_three_halves :
    HasFracSobolevReg (powerExample (3 / 2)) (powerExampleDeriv (3 / 2)) 1 (3 / 2) 2 :=
  example1_hasFracSobolevReg (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for Example 1: $g_{7/4} \in W^{3/2, 2}(0, 1; \mathbb{R})$. -/
theorem example1_hasFracSobolevReg_seven_fourths :
    HasFracSobolevReg (powerExample (7 / 4)) (powerExampleDeriv (7 / 4)) 1 (3 / 2) 2 :=
  example1_hasFracSobolevReg (by norm_num) (by norm_num) (by norm_num)

end Example1API

/-! ### Example 2: Integrated paths, Brownian regularity, bridge, and resampling -/

/-- The integrated path $g_B(t) = \int_0^t B(s)\,ds$ in $\mathbb{R}^d$. -/
@[expose] def integratedPath {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..t, B s

/-- The left-endpoint Euler quadrature approximation
$h \sum_{i=0}^{n-1} B(t_i)$ to $g_B(t_n)$. -/
@[expose] def eulerIntegratedPath {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  gridStep T N • ∑ i ∈ Finset.range n, B (gridNode T N i)

/-- Coarse-grid uniform resampling variable
$\tau_0^h(\omega) = \mathbf{1}_{\{U_0(\omega) = 1\}} \frac{1 + \tau_1(\omega)}{2}
  + \mathbf{1}_{\{U_0(\omega) = 0\}} \frac{\tau_0(\omega)}{2}$
constructed from two fine-grid uniform variables $\tau_0, \tau_1$ and a $\mathrm{Bernoulli}(1/2)$
selector $U_0 : \Omega \to \mathrm{Bool}$. -/
@[expose] def coarseUniformResample {Ω : Type*} (U₀ : Ω → Bool) (τ₀ τ₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  if U₀ ω then (1 + τ₁ ω) / 2 else τ₀ ω / 2

section Example2API

theorem integratedPath_def {d : ℕ} :
    integratedPath (d := d) = fun (B : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) ↦
      ∫ s in (0 : ℝ)..t, B s := rfl

@[simp] theorem integratedPath_apply {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    integratedPath B t = ∫ s in (0 : ℝ)..t, B s := rfl

theorem integratedPath_zero {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d)) :
    integratedPath B 0 = 0 := by
  simp [integratedPath_apply]

theorem integratedPath_gridNode {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N n : ℕ) :
    integratedPath B (gridNode T N n) = partialIntegral B T N n := rfl

theorem eulerIntegratedPath_def {d : ℕ} :
    eulerIntegratedPath (d := d) =
      fun (B : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N n : ℕ) ↦
        gridStep T N • ∑ i ∈ Finset.range n, B (gridNode T N i) := rfl

@[simp] theorem eulerIntegratedPath_apply {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N n : ℕ) :
    eulerIntegratedPath B T N n = gridStep T N • ∑ i ∈ Finset.range n, B (gridNode T N i) := rfl

theorem eulerIntegratedPath_zero {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) :
    eulerIntegratedPath B T N 0 = 0 := by
  simp [eulerIntegratedPath_apply]

theorem coarseUniformResample_def {Ω : Type*} :
    coarseUniformResample (Ω := Ω) =
      fun (U₀ : Ω → Bool) (τ₀ τ₁ : Ω → ℝ) (ω : Ω) ↦
        if U₀ ω then (1 + τ₁ ω) / 2 else τ₀ ω / 2 := rfl

@[simp] theorem coarseUniformResample_apply {Ω : Type*} (U₀ : Ω → Bool)
    (τ₀ τ₁ : Ω → ℝ) (ω : Ω) :
    coarseUniformResample U₀ τ₀ τ₁ ω = if U₀ ω then (1 + τ₁ ω) / 2 else τ₀ ω / 2 := rfl

/-- If $B : \mathbb{R} \to \mathbb{R}^d$ is $\alpha$-Hölder continuous on $[0, T]$ with
$\alpha > 0$, then its integrated path $g_B(t) = \int_0^t B(s)\,ds$ belongs to
$W^{\sigma, p}(0, T; \mathbb{R}^d)$ with weak derivative $B$ for every $p \in [2, \infty)$ and
every $\sigma \in [1, \min(2, 1 + \alpha))$ (`main_v3.tex`, Section 3.3, Example 2). -/
theorem holderOnWith_hasFracSobolevReg {d : ℕ} {B : ℝ → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0} {α : ℝ≥0} {T σ p : ℝ} (hT : 0 < T) (hα : 0 < (α : ℝ))
    (hB : HolderOnWith C α B (Set.Icc 0 T)) (hσ1 : 1 ≤ σ) (hσ2 : σ < 2)
    (hσα : σ < 1 + (α : ℝ)) (hp : 2 ≤ p) :
    HasFracSobolevReg (integratedPath B) B T σ p := by
  have hB_cont : ContinuousOn B (Set.Icc 0 T) := hB.continuousOn (NNReal.coe_pos.mp hα)
  let B_ext : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ B (max 0 (min t T))
  have hB_ext_cont : Continuous B_ext :=
    hB_cont.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left 0 _, max_le hT.le (min_le_right t T)⟩
  have hB_ext_eq : ∀ t ∈ Set.Icc 0 T, B_ext t = B t := fun t ht ↦ by
    simp [B_ext, min_eq_left ht.2, max_eq_right ht.1]
  let G_ext : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∫ s in (0 : ℝ)..t, B_ext s
  have hG_ext_deriv : ∀ t : ℝ, HasDerivAt G_ext (B_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hB_ext_cont.intervalIntegrable 0 t)
      (hB_ext_cont.stronglyMeasurableAtFilter _ _)
      hB_ext_cont.continuousAt
  have hG_eq : ∀ t ∈ Set.Icc 0 T, integratedPath B t = G_ext t := by
    intro t ht
    rw [integratedPath_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact (hB_ext_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm
  refine ⟨hT, hσ1, hσ2, hp,
    (continuous_iff_continuousAt.mpr fun t ↦
      (hG_ext_deriv t).continuousAt).continuousOn.congr fun t ht ↦ hG_eq t ht,
    hB_cont.intervalIntegrable_of_Icc hT.le, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have hab_sub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt G_ext (B t) t := by
      intro t ht
      rw [← hB_ext_eq t (hab_sub ht)]
      exact hG_ext_deriv t
    rw [hG_eq a ha, hG_eq b hb]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hB_cont.intervalIntegrable_of_Icc hT.le).mono_set
        (by rw [Set.uIcc_of_le hT.le]; exact hab_sub))).symm
  · have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_two hp
    have hcont_norm : ContinuousOn (fun t ↦ ‖integratedPath B t‖ ^ p) (Set.Icc 0 T) :=
      ((continuous_iff_continuousAt.mpr fun t ↦
        (hG_ext_deriv t).continuousAt).continuousOn.congr
        fun t ht ↦ hG_eq t ht).norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    exact hcont_norm.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_two hp
    have hcont_norm : ContinuousOn (fun t ↦ ‖B t‖ ^ p) (Set.Icc 0 T) :=
      hB_cont.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    exact hcont_norm.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · intro hσ_strict
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_two hp
    set δ : ℝ := ((α : ℝ) - (σ - 1)) * p
    have hδ_pos : 0 < δ := mul_pos (by linarith) hp_pos
    set F : ℝ × ℝ → ℝ := fun q ↦
      ‖B q.1 - B q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p)
    set F_ext : ℝ × ℝ → ℝ := fun q ↦
      ‖B_ext q.1 - B_ext q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p)
    have hB_meas : Measurable B_ext := hB_ext_cont.measurable
    have hF_ext_meas : Measurable F_ext :=
      ((hB_meas.comp continuous_fst.measurable).sub
        (hB_meas.comp continuous_snd.measurable)).norm.pow_const p |>.div
        ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
    set K : ℝ := (C : ℝ) ^ p
    have hK_nonneg : 0 ≤ K := Real.rpow_nonneg C.coe_nonneg p
    set B_bound : ℝ := K / (δ * (δ + 1)) * T ^ (δ + 1)
    have h_int_ext :
        IntegrableOn F_ext (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume) := by
      refine integrableOn_symmetric_kernel_of_lt_bound (B := B_bound)
        (fun q ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (abs_nonneg _) _))
        hF_ext_meas
        (fun q ↦ by simp only [F_ext, Prod.fst_swap, Prod.snd_swap, norm_sub_rev, abs_sub_comm])
        (fun s _ ↦ by simp [F_ext, Real.zero_rpow hp_pos.ne'])
        ?_
      have h_inner : ∀ s ∈ Set.Ioo (0 : ℝ) T,
          ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F_ext (s, t)) ≤
            ENNReal.ofReal ((K / δ) * s ^ δ) := by
        intro s hs
        set G : ℝ → ℝ := fun t ↦ K * (s - t) ^ (δ - 1)
        have hG_nonneg : ∀ t ∈ Set.Ioo 0 s, 0 ≤ G t := by
          intro t ht
          exact mul_nonneg hK_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
        have hG_int : IntervalIntegrable G volume 0 s := by
          have h := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
            (by linarith : -1 < δ - 1)).comp_sub_left s).const_mul K
          simpa only [sub_zero, sub_self] using h.symm
        have hG_val : ∫ t in (0 : ℝ)..s, G t = (K / δ) * s ^ δ := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (δ - 1)) s,
            sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < δ - 1)),
            Real.zero_rpow (by linarith : δ - 1 + 1 ≠ 0), sub_zero]
          have hδ1 : δ - 1 + 1 = δ := by ring
          rw [hδ1]
          ring
        have h_ptwise : ∀ t ∈ Set.Ioo 0 s, F_ext (s, t) ≤ G t := by
          intro t ht
          have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le⟩
          have ht_mem : t ∈ Set.Icc 0 T := ⟨ht.1.le, (ht.2.trans hs.2).le⟩
          have hst_pos : 0 < s - t := sub_pos.mpr ht.2
          have hhold : ‖B s - B t‖ ≤ (C : ℝ) * (s - t) ^ (α : ℝ) := by
            have h := hB.dist_le hs_mem ht_mem
            rw [dist_eq_norm, Real.dist_eq, abs_of_pos hst_pos] at h
            exact h
          have hnum : ‖B_ext s - B_ext t‖ ^ p ≤ K * (s - t) ^ ((α : ℝ) * p) := by
            rw [hB_ext_eq s hs_mem, hB_ext_eq t ht_mem]
            calc ‖B s - B t‖ ^ p ≤ ((C : ℝ) * (s - t) ^ (α : ℝ)) ^ p :=
                  Real.rpow_le_rpow (norm_nonneg _) hhold hp_pos.le
              _ = K * (s - t) ^ ((α : ℝ) * p) := by
                  rw [Real.mul_rpow C.coe_nonneg (Real.rpow_nonneg hst_pos.le _),
                    ← Real.rpow_mul hst_pos.le]
          have hden : |s - t| ^ (1 + (σ - 1) * p) = (s - t) ^ (1 + (σ - 1) * p) := by
            rw [abs_of_pos hst_pos]
          dsimp only [F_ext, G]
          rw [hden]
          calc ‖B_ext s - B_ext t‖ ^ p / (s - t) ^ (1 + (σ - 1) * p) ≤
                (K * (s - t) ^ ((α : ℝ) * p)) / (s - t) ^ (1 + (σ - 1) * p) :=
                div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hst_pos.le _)
            _ = K * ((s - t) ^ ((α : ℝ) * p) / (s - t) ^ (1 + (σ - 1) * p)) := by ring
            _ = K * (s - t) ^ (δ - 1) := by
                rw [← Real.rpow_sub hst_pos]; congr 2; dsimp only [δ]; ring
        calc ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F_ext (s, t))
            ≤ ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (G t) :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦
                ENNReal.ofReal_le_ofReal (h_ptwise t ht)
          _ = ENNReal.ofReal (∫ t in (0 : ℝ)..s, G t) :=
              lintegral_Ioo_of_intervalIntegral hs.1.le hG_nonneg hG_int
          _ = ENNReal.ofReal ((K / δ) * s ^ δ) := by rw [hG_val]
      have h_outer_int : IntervalIntegrable (fun s : ℝ ↦ (K / δ) * s ^ δ) volume 0 T :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ)).const_mul (K / δ)
      have h_outer_val : ∫ s in (0 : ℝ)..T, (K / δ) * s ^ δ = B_bound := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < δ)),
          Real.zero_rpow (by linarith : δ + 1 ≠ 0), sub_zero]
        dsimp only [B_bound]
        field_simp [hδ_pos.ne', (by linarith : δ + 1 ≠ 0)]
      calc ∫⁻ s in Set.Ioo 0 T, ∫⁻ t in Set.Ioo 0 s, ENNReal.ofReal (F_ext (s, t))
          ≤ ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal ((K / δ) * s ^ δ) :=
            setLIntegral_mono' measurableSet_Ioo h_inner
        _ = ENNReal.ofReal (∫ s in (0 : ℝ)..T, (K / δ) * s ^ δ) :=
            lintegral_Ioo_of_intervalIntegral hT.le
              (fun s hs ↦ mul_nonneg (div_nonneg hK_nonneg hδ_pos.le)
                (Real.rpow_nonneg hs.1.le _)) h_outer_int
        _ = ENNReal.ofReal B_bound := by rw [h_outer_val]
    refine h_int_ext.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    dsimp only [F_ext, F]
    rw [hB_ext_eq s ⟨hs.1.le, hs.2.le⟩, hB_ext_eq t ⟨ht.1.le, ht.2.le⟩]

/-- For any real standard Brownian motion $B$ (`IsBrownianReal B P`), almost every sample path
$t \mapsto B_t(\omega)$ belongs to $C^{\alpha}([0, T])$ for all $\alpha < 1/2$, and therefore its
integrated path $g_B(t) = \int_0^t B(s)\,ds$ belongs to $W^{\sigma, p}(0, T; \mathbb{R})$ with
weak derivative $B$ for every $T > 0$, $\sigma \in [1, 3/2)$, and $p \ge 2$
(`main_v3.tex`, Section 3.3, Example 2). -/
theorem isBrownianReal_ae_integratedBrownian_hasFracSobolevReg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {T σ p : ℝ} (hT : 0 < T) (hσ1 : 1 ≤ σ) (hσ32 : σ < 3 / 2) (hp : 2 ≤ p) :
    ∀ᵐ ω ∂P, HasFracSobolevReg
      (integratedPath (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)))
      (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)) T σ p := by
  have hγ_pos : 0 < ((σ - 1) + 1 / 2) / 2 := by linarith
  have hγ_lt : ((σ - 1) + 1 / 2) / 2 < 1 / 2 := by linarith
  set γ : ℝ≥0 := ⟨((σ - 1) + 1 / 2) / 2, hγ_pos.le⟩
  obtain ⟨W, hW_mod, _, hW_cont, hW_hold, _⟩ :=
    hB.toIsPreBrownianReal.exists_isBrownianReal_modification
  have hind : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω :=
    hW_mod.indistinguishable_of_continuous hB.cont (.of_forall hW_cont)
  filter_upwards [hind] with ω hω
  set fB : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ B t.toNNReal ω)
  set fW : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ W t.toNNReal ω)
  have hf_eq : fB = fW := by
    ext t i; fin_cases i; simp [fB, fW, hω]
  rw [hf_eq]
  obtain ⟨C, hC⟩ := hW_hold ω γ hγ_pos hγ_lt ⟨T, hT.le⟩
  have hfW_hold : HolderOnWith C γ fW (Set.Icc 0 T) := by
    intro s hs t ht
    have hs' : s.toNNReal ∈ Set.Icc (0 : ℝ≥0) ⟨T, hT.le⟩ :=
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have ht' : t.toNNReal ∈ Set.Icc (0 : ℝ≥0) ⟨T, hT.le⟩ :=
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
    have hed_f : edist (fW s) (fW t) = edist (W s.toNNReal ω) (W t.toNNReal ω) := by
      rw [edist_dist, edist_dist]
      congr 1
      have hsub : fW s - fW t =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ W s.toNNReal ω - W t.toNNReal ω) := by
        ext i; fin_cases i; simp [fW]
      rw [dist_eq_norm, hsub, norm_toLp_fin1, Real.dist_eq]
    have hed_t : edist s.toNNReal t.toNNReal ≤ edist s t := by
      rw [edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [NNReal.dist_eq, Real.dist_eq, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1]
    calc edist (fW s) (fW t)
        = edist (W s.toNNReal ω) (W t.toNNReal ω) := hed_f
      _ ≤ (C : ℝ≥0∞) * edist s.toNNReal t.toNNReal ^ (γ : ℝ) := hC s.toNNReal hs' t.toNNReal ht'
      _ ≤ (C : ℝ≥0∞) * edist s t ^ (γ : ℝ) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hed_t γ.coe_nonneg) zero_le
  have hγ_coe_pos : 0 < (γ : ℝ) := hγ_pos
  have hσα : σ < 1 + (γ : ℝ) := by
    change σ < 1 + ((σ - 1) + 1 / 2) / 2
    linarith
  exact holderOnWith_hasFracSobolevReg hT hγ_coe_pos hfW_hold hσ1 (by linarith) hσα hp

/-- Fine-grid Brownian bridge interpolation decomposition (`main_v3.tex`, Section 3.3): for a
pre-Brownian motion $B$ (`IsPreBrownianReal B P`), fine grid step $h_{\mathrm{ref}} > 0$, index
$j \in \mathbb{N}$, and $u \in [0, 1]$, the intermediate value $B((j + u) h_{\mathrm{ref}})$
decomposes as the linear interpolant
$(1 - u) B(j h_{\mathrm{ref}}) + u B((j + 1) h_{\mathrm{ref}})$ plus a centered Gaussian bridge
residual $\xi$ with law $\mathcal{N}(0, u (1 - u) h_{\mathrm{ref}})$ that is independent of the
grid endpoints $(B(j h_{\mathrm{ref}}), B((j + 1) h_{\mathrm{ref}}))$. -/
theorem isPreBrownianReal_brownianBridge_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {h_ref : ℝ≥0} (hh : 0 < h_ref) (j : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ ξ : Ω → ℝ,
      (∀ ω, B (NNReal.mk ((j : ℝ) + u) (by positivity) * h_ref) ω =
        (1 - u) * B ((j : ℝ≥0) * h_ref) ω + u * B (((j + 1 : ℕ) : ℝ≥0) * h_ref) ω + ξ ω) ∧
      HasLaw ξ (gaussianReal 0 ⟨u * (1 - u) * (h_ref : ℝ), by positivity⟩) P ∧
      IndepFun ξ (fun ω ↦ (B ((j : ℝ≥0) * h_ref) ω, B (((j + 1 : ℕ) : ℝ≥0) * h_ref) ω)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let t₀ : ℝ≥0 := (j : ℝ≥0) * h_ref
  let tu : ℝ≥0 := NNReal.mk ((j : ℝ) + u) (by positivity) * h_ref
  let t₁ : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * h_ref
  have ht₀_le_tu : t₀ ≤ tu := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact NNReal.coe_le_coe.mp (by change (j : ℝ) ≤ (j : ℝ) + u; linarith)
  have htu_le_t₁ : tu ≤ t₁ := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact NNReal.coe_le_coe.mp (by change (j : ℝ) + u ≤ ((j + 1 : ℕ) : ℝ); push_cast; linarith)
  have ht₀_le_t₁ : t₀ ≤ t₁ := ht₀_le_tu.trans htu_le_t₁
  let ξ : Ω → ℝ := fun ω ↦ B tu ω - ((1 - u) * B t₀ ω + u * B t₁ ω)
  have hL2 (s : ℝ≥0) : MemLp (B s) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hL2_01 : MemLp ((1 - u) • B t₀ + u • B t₁) 2 P :=
    ((hL2 t₀).const_mul (1 - u)).add ((hL2 t₁).const_mul u)
  have hcov_add (Z : Ω → ℝ) (hZ : MemLp Z 2 P) :
      cov[(1 - u) • B t₀ + u • B t₁, Z; P] =
        (1 - u) * cov[B t₀, Z; P] + u * cov[B t₁, Z; P] := by
    have hsub_eq : ((1 - u) • B t₀ + u • B t₁ : Ω → ℝ) =
        (1 - u) • B t₀ - (-u) • B t₁ := by
      ext ω; simp
    rw [hsub_eq, Pi.sub_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [covariance_fun_sub_left ((hL2 t₀).const_mul (1 - u))
        ((hL2 t₁).const_mul (-u)) hZ,
      covariance_const_mul_left, covariance_const_mul_left]
    ring
  have hcov_t₀ : cov[ξ, B t₀; P] = 0 := by
    change cov[B tu - ((1 - u) • B t₀ + u • B t₁), B t₀; P] = 0
    rw [Pi.sub_def, covariance_fun_sub_left (hL2 tu) hL2_01 (hL2 t₀), hcov_add (B t₀) (hL2 t₀),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      NNReal.coe_min, NNReal.coe_min, NNReal.coe_min,
      min_eq_right (NNReal.coe_le_coe.mpr ht₀_le_tu),
      min_self, min_eq_right (NNReal.coe_le_coe.mpr ht₀_le_t₁)]
    ring
  have hcov_t₁ : cov[ξ, B t₁; P] = 0 := by
    change cov[B tu - ((1 - u) • B t₀ + u • B t₁), B t₁; P] = 0
    rw [Pi.sub_def, covariance_fun_sub_left (hL2 tu) hL2_01 (hL2 t₁), hcov_add (B t₁) (hL2 t₁),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      NNReal.coe_min, NNReal.coe_min, NNReal.coe_min,
      min_eq_left (NNReal.coe_le_coe.mpr htu_le_t₁),
      min_eq_left (NNReal.coe_le_coe.mpr ht₀_le_t₁), min_self]
    change ((j : ℝ) + u) * (h_ref : ℝ) -
      ((1 - u) * ((j : ℝ) * (h_ref : ℝ)) + u * (((j + 1 : ℕ) : ℝ) * (h_ref : ℝ))) = 0
    push_cast
    ring
  have hgauss_comb : IsGaussianProcess
      (Sum.elim (fun _ : Unit ↦ ξ) (fun b : Bool ↦ if b then B t₀ else B t₁)) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (_ | b)
    · classical
      exact ⟨{tu, t₀, t₁},
        { toFun x := x ⟨tu, by simp⟩ - ((1 - u) * x ⟨t₀, by simp⟩ + u * x ⟨t₁, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp [ξ]⟩
    · cases b
      · exact ⟨{t₁},
          { toFun x := x ⟨t₁, by simp⟩, map_add' _ _ := by simp, map_smul' _ _ := by simp },
          by simp⟩
      · exact ⟨{t₀},
          { toFun x := x ⟨t₀, by simp⟩, map_add' _ _ := by simp, map_smul' _ _ := by simp },
          by simp⟩
  have hξ_gauss : HasGaussianLaw ξ P :=
    (hgauss_comb.comp_right (fun _ : Unit ↦ Sum.inl ())).hasGaussianLaw_eval ()
  have hξ_mean : P[ξ] = 0 := by
    change P[B tu - ((1 - u) • B t₀ + u • B t₁)] = 0
    rw [Pi.sub_def, integral_sub (hB.integrable_eval tu) (hL2_01.integrable one_le_two)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((hB.integrable_eval t₀).const_mul (1 - u))
        ((hB.integrable_eval t₁).const_mul u),
      integral_const_mul, integral_const_mul,
      hB.integral_eval, hB.integral_eval, hB.integral_eval]
    ring
  have hξ_var : Var[ξ; P] = u * (1 - u) * (h_ref : ℝ) := by
    rw [← covariance_self hξ_gauss.aemeasurable]
    change cov[B tu - ((1 - u) • B t₀ + u • B t₁), ξ; P] = u * (1 - u) * (h_ref : ℝ)
    rw [Pi.sub_def, covariance_fun_sub_left (hL2 tu) hL2_01 hξ_gauss.memLp_two]
    have hcov_r : cov[(1 - u) • B t₀ + u • B t₁, ξ; P] = 0 := by
      rw [hcov_add ξ hξ_gauss.memLp_two, covariance_comm (B t₀),
        covariance_comm (B t₁), hcov_t₀, hcov_t₁]
      ring
    rw [hcov_r, sub_zero, covariance_comm,
      show cov[ξ, B tu; P] = cov[B tu - ((1 - u) • B t₀ + u • B t₁), B tu; P] from rfl,
      Pi.sub_def, covariance_fun_sub_left (hL2 tu) hL2_01 (hL2 tu),
      hcov_add (B tu) (hL2 tu), hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
      NNReal.coe_min, NNReal.coe_min, NNReal.coe_min,
      min_self, min_eq_left (NNReal.coe_le_coe.mpr ht₀_le_tu),
      min_eq_right (NNReal.coe_le_coe.mpr htu_le_t₁)]
    change ((j : ℝ) + u) * (h_ref : ℝ) -
      ((1 - u) * ((j : ℝ) * (h_ref : ℝ)) + u * (((j : ℝ) + u) * (h_ref : ℝ))) =
      u * (1 - u) * (h_ref : ℝ)
    ring
  have hlaw : HasLaw ξ (gaussianReal 0 ⟨u * (1 - u) * (h_ref : ℝ), by positivity⟩) P := by
    refine ⟨hξ_gauss.aemeasurable, ?_⟩
    rw [hξ_gauss.map_eq_gaussianReal, hξ_mean]
    congr 1
    apply Subtype.ext
    rw [hξ_var]
    exact Real.coe_toNNReal _ (by positivity)
  have hind_pair : IndepFun ξ (fun ω ↦ (B t₀ ω, B t₁ ω)) P := by
    have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero hgauss_comb
      (fun _ : Unit ↦ hξ_gauss.aemeasurable)
      (fun b : Bool ↦ by cases b <;> exact hB.aemeasurable _)
      (fun _ b ↦ by cases b <;> simp [hcov_t₀, hcov_t₁])
    exact hind.comp (measurable_pi_apply ())
      ((measurable_pi_apply true).prodMk (measurable_pi_apply false))
  refine ⟨ξ, ?_, hlaw, hind_pair⟩
  intro ω
  dsimp [ξ, tu, t₀, t₁]
  ring

/-- Compatibility with `TauCeti.HasWeakLineDerivOn`: any $g \in W^{\sigma, p}(0, T; \mathbb{R}^d)$
admits $g'$ as its weak derivative on $(0, T)$ in the sense of `TauCeti.HasWeakLineDerivOn`. -/
theorem hasFracSobolevReg_hasWeakLineDerivOn {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ g g' 1 := by
  have hloc : LocallyIntegrableOn g' (Set.Ioo 0 T) volume :=
    (hreg.intervalIntegrable_deriv.1.mono_set Set.Ioo_subset_Ioc_self).locallyIntegrableOn
  have ht₀ : T / 2 ∈ Set.Ioo (0 : ℝ) T :=
    ⟨by linarith [hreg.T_pos], by linarith [hreg.T_pos]⟩
  rw [TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hloc ht₀]
  refine ⟨g (T / 2), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← hreg.fundamental_thm ⟨ht₀.1.le, ht₀.2.le⟩ ⟨ht.1.le, ht.2.le⟩]
  abel

/-- Telescoping representation of the classical trapezoidal quadrature applied to $g_B$:
$$Q_h[g_B] = h \sum_{n=0}^{N-1} g_B(t_n) + \frac{h}{2} g_B(T).$$ -/
theorem example2_ctq_telescoping {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 ≤ T) (hB : IntervalIntegrable B volume 0 T) {N : ℕ} (hN : 0 < N) :
    classicalTrapezoidal (integratedPath B) T N =
      gridStep T N • ∑ n ∈ Finset.range N, integratedPath B (gridNode T N n) +
        (gridStep T N / 2) • integratedPath B T := by
  have hsub : ∀ n < N,
      integratedPath B (gridNode T N (n + 1)) - integratedPath B (gridNode T N n) =
        ∫ s in gridNode T N n..gridNode T N (n + 1), B s := by
    intro n hn
    have h0n : IntervalIntegrable B volume 0 (gridNode T N n) := by
      refine hB.mono_set ?_
      rw [Set.uIcc_of_le (gridNode_mem_Icc hT hN.ne' hn.le).1, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_right (gridNode_mem_Icc hT hN.ne' hn.le).2
    have hnn1 : IntervalIntegrable B volume (gridNode T N n) (gridNode T N (n + 1)) := by
      refine hB.mono_set ?_
      rw [Set.uIcc_of_le (gridNode_le_succ hT N n), Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc (gridNode_mem_Icc hT hN.ne' hn.le).1
        (gridNode_mem_Icc hT hN.ne' (Nat.succ_le_of_lt hn)).2
    rw [integratedPath_apply, integratedPath_apply,
      ← intervalIntegral.integral_add_adjacent_intervals h0n hnn1, add_sub_cancel_left]
  have h01 := hsub 0 hN
  have hsum_eq :
      ∑ n ∈ Finset.range N,
          (integratedPath B (gridNode T N n) + integratedPath B (gridNode T N (n + 1))) =
        (2 : ℝ) • ∑ n ∈ Finset.range N, integratedPath B (gridNode T N n) +
          integratedPath B T := by
    have hterm : ∀ n ∈ Finset.range N,
        integratedPath B (gridNode T N n) + integratedPath B (gridNode T N (n + 1)) =
          (2 : ℝ) • integratedPath B (gridNode T N n) +
            (integratedPath B (gridNode T N (n + 1)) - integratedPath B (gridNode T N n)) := by
      intro n _; rw [two_smul]; abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_range_sub (fun n ↦ integratedPath B (gridNode T N n)) N,
      gridNode_zero, integratedPath_zero, sub_zero, gridNode_self T hN.ne']
  rw [classicalTrapezoidal_apply, hsum_eq, smul_add, smul_smul]
  ring_nf

/-- Substituting the left-endpoint Euler approximation `eulerIntegratedPath B T N n` into the
telescoping CTQ formula yields
$$h^2 \sum_{n=0}^{N-1} \sum_{i=0}^{n} B(t_i) - \frac{h^2}{2} \sum_{i=0}^{N-1} B(t_i).$$ -/
theorem example2_ctq_euler_formula {d : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) :
    gridStep T N • ∑ n ∈ Finset.range N, eulerIntegratedPath B T N n +
      (gridStep T N / 2) • eulerIntegratedPath B T N N =
    gridStep T N ^ 2 • ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), B (gridNode T N i) -
      (gridStep T N ^ 2 / 2) • ∑ i ∈ Finset.range N, B (gridNode T N i) := by
  have hinner : ∀ n ∈ Finset.range N,
      eulerIntegratedPath B T N n =
        gridStep T N • (∑ i ∈ Finset.range (n + 1), B (gridNode T N i) - B (gridNode T N n)) := by
    intro n _
    rw [eulerIntegratedPath_apply, Finset.sum_range_succ, add_sub_cancel_right]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
    smul_sub, smul_smul, smul_smul, eulerIntegratedPath_apply, smul_smul]
  have hsq : gridStep T N * gridStep T N = gridStep T N ^ 2 := (sq (gridStep T N)).symm
  have hhalf : gridStep T N / 2 * gridStep T N = gridStep T N ^ 2 / 2 := by ring
  rw [hsq, hhalf, sub_eq_add_neg, ← neg_smul]
  have hcomb :
      (-(gridStep T N ^ 2) • ∑ i ∈ Finset.range N, B (gridNode T N i) +
        (gridStep T N ^ 2 / 2) • ∑ i ∈ Finset.range N, B (gridNode T N i)) =
      -(gridStep T N ^ 2 / 2) • ∑ i ∈ Finset.range N, B (gridNode T N i) := by
    rw [← add_smul]
    congr 1
    ring
  rw [add_assoc, hcomb, neg_smul, ← sub_eq_add_neg]

/-- Exact subinterval integral decomposition of the randomised trapezoidal quadrature applied to
$g_B$:
$$RQ_h^{\tau, N}[g_B](\omega) = h \sum_{n=0}^{N-1} g_B(t_n)
  + \frac{h}{2} \sum_{n=0}^{N-1} \Bigl(\int_{t_n}^{t_n + \tau_n(\omega) h} B(s)\,ds
  + \int_{t_n}^{t_n + (1 - \tau_n(\omega)) h} B(s)\,ds\Bigr).$$ -/
theorem example2_rtq_decomposition {d : ℕ} {Ω : Type*} (B : ℝ → EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 ≤ T) (hB : IntervalIntegrable B volume 0 T) {N : ℕ} (hN : 0 < N)
    (τ : ℕ → Ω → ℝ) (ω : Ω) (hτ : ∀ n < N, τ n ω ∈ Set.Icc 0 1) :
    randomisedTrapezoidal (integratedPath B) T N τ N ω =
      gridStep T N • ∑ n ∈ Finset.range N, integratedPath B (gridNode T N n) +
        (gridStep T N / 2) • ∑ n ∈ Finset.range N,
          ((∫ s in gridNode T N n..(gridNode T N n + τ n ω * gridStep T N), B s) +
            ∫ s in gridNode T N n..(gridNode T N n + (1 - τ n ω) * gridStep T N), B s) := by
  have hsplit_u : ∀ n < N, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      integratedPath B (gridNode T N n + u * gridStep T N) =
        integratedPath B (gridNode T N n) +
          ∫ s in gridNode T N n..(gridNode T N n + u * gridStep T N), B s := by
    intro n hn u hu
    have hsub := gridNode_add_step_mul_mem_Icc hT N n hu
    have hint_all := gridNode_add_step_mul_mem_Icc_interval hT hN.ne' hn hu
    have h0n : IntervalIntegrable B volume 0 (gridNode T N n) := by
      refine hB.mono_set ?_
      rw [Set.uIcc_of_le (gridNode_mem_Icc hT hN.ne' hn.le).1, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_right (gridNode_mem_Icc hT hN.ne' hn.le).2
    have hnu : IntervalIntegrable B volume (gridNode T N n)
        (gridNode T N n + u * gridStep T N) := by
      refine hB.mono_set ?_
      rw [Set.uIcc_of_le hsub.1, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc (gridNode_mem_Icc hT hN.ne' hn.le).1 hint_all.2
    rw [integratedPath_apply, integratedPath_apply,
      ← intervalIntegral.integral_add_adjacent_intervals h0n hnu]
  have hterm : ∀ n ∈ Finset.range N,
      integratedPath B (gridNode T N n + τ n ω * gridStep T N) +
        integratedPath B (gridNode T N n + (1 - τ n ω) * gridStep T N) =
      (2 : ℝ) • integratedPath B (gridNode T N n) +
        ((∫ s in gridNode T N n..(gridNode T N n + τ n ω * gridStep T N), B s) +
          ∫ s in gridNode T N n..(gridNode T N n + (1 - τ n ω) * gridStep T N), B s) := by
    intro n hn
    have hn' : n < N := Finset.mem_range.mp hn
    have h1 : 1 - τ n ω ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hτ n hn').2], by linarith [(hτ n hn').1]⟩
    rw [hsplit_u n hn' (τ n ω) (hτ n hn'), hsplit_u n hn' (1 - τ n ω) h1, two_smul]
    abel
  rw [randomisedTrapezoidal_apply, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_smul]
  ring_nf

/-- Replacing the two inner subinterval integrals in `example2_rtq_decomposition` by single-panel
trapezoidal rules yields the quadratic-in-$h$ approximation from Section 3.3:
$$h \sum_{n=0}^{N-1} g_B(t_n) + \frac{h^2}{4} \sum_{n=0}^{N-1} B(t_n)
  + \frac{h^2}{4} \sum_{n=0}^{N-1} \bigl(\tau_n(\omega) B(t_n + \tau_n(\omega) h)
  + (1 - \tau_n(\omega)) B(t_n + (1 - \tau_n(\omega)) h)\bigr).$$ -/
theorem example2_rtq_trapezoidal_approx {d : ℕ} {Ω : Type*}
    (B : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (ω : Ω) :
    gridStep T N • ∑ n ∈ Finset.range N, integratedPath B (gridNode T N n) +
      (gridStep T N / 2) • ∑ n ∈ Finset.range N,
        (((τ n ω * gridStep T N) / 2) •
            (B (gridNode T N n) + B (gridNode T N n + τ n ω * gridStep T N)) +
          (((1 - τ n ω) * gridStep T N) / 2) •
            (B (gridNode T N n) + B (gridNode T N n + (1 - τ n ω) * gridStep T N))) =
    gridStep T N • ∑ n ∈ Finset.range N, integratedPath B (gridNode T N n) +
      (gridStep T N ^ 2 / 4) • ∑ n ∈ Finset.range N, B (gridNode T N n) +
      (gridStep T N ^ 2 / 4) • ∑ n ∈ Finset.range N,
        (τ n ω • B (gridNode T N n + τ n ω * gridStep T N) +
          (1 - τ n ω) • B (gridNode T N n + (1 - τ n ω) * gridStep T N)) := by
  set h : ℝ := gridStep T N
  have hterm : ∀ n ∈ Finset.range N,
      (h / 2) •
        (((τ n ω * h) / 2) • (B (gridNode T N n) + B (gridNode T N n + τ n ω * h)) +
          (((1 - τ n ω) * h) / 2) •
            (B (gridNode T N n) + B (gridNode T N n + (1 - τ n ω) * h))) =
      (h ^ 2 / 4) • B (gridNode T N n) +
        (h ^ 2 / 4) •
          (τ n ω • B (gridNode T N n + τ n ω * h) +
            (1 - τ n ω) • B (gridNode T N n + (1 - τ n ω) * h)) := by
    intro n _
    have hc1 : (h / 2) * ((τ n ω * h) / 2) = (h ^ 2 / 4) * τ n ω := by ring
    have hc2 : (h / 2) * (((1 - τ n ω) * h) / 2) = (h ^ 2 / 4) * (1 - τ n ω) := by ring
    have hsum1 : (h ^ 2 / 4) * τ n ω + (h ^ 2 / 4) * (1 - τ n ω) = h ^ 2 / 4 := by ring
    rw [smul_add, smul_smul, smul_smul, hc1, hc2, smul_add]
    conv_lhs =>
      arg 2
      rw [smul_add]
      arg 2
      rw [mul_smul]
    conv_rhs =>
      arg 2
      rw [smul_add]
    rw [← add_assoc,
      add_right_comm ((h ^ 2 / 4 * τ n ω) • B (gridNode T N n)),
      ← add_smul, hsum1, mul_smul, add_assoc]
  conv_lhs =>
    arg 2
    rw [Finset.smul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum]
  rw [add_assoc]

private theorem map_half_uniform :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ x / 2) =
      TauCeti.Probability.uniformMeasure 0 (1 / 2) := by
  have hfn : (fun x : ℝ ↦ x / 2) = (fun x : ℝ ↦ 0 + (1 / 2 - 0) * x) := by
    ext x; ring
  rw [hfn]
  exact TauCeti.Probability.map_uniformMeasure_affine (by norm_num)

private theorem map_one_add_half_uniform :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ (1 + x) / 2) =
      TauCeti.Probability.uniformMeasure (1 / 2) 1 := by
  have hfn : (fun x : ℝ ↦ (1 + x) / 2) = (fun x : ℝ ↦ 1 / 2 + (1 - 1 / 2) * x) := by
    ext x; ring
  rw [hfn]
  exact TauCeti.Probability.map_uniformMeasure_affine (by norm_num)

/-- Coarse-grid uniform resampling (`main_v3.tex`, Section 3.3): when $h = 2 h_{\mathrm{ref}}$,
$U_0 \sim \mathrm{Bernoulli}(1/2)$, and $\tau_0, \tau_1 \sim \mathcal{U}(0, 1)$ are mutually
independent, the resampled variable
$\tau_0^h(\omega) = \text{if } U_0(\omega) \text{ then } (1 + \tau_1(\omega)) / 2$
$\text{ else } \tau_0(\omega) / 2$ satisfies the exact grid-node coupling identity
$$t_0 + \tau_0^h(\omega) h = \begin{cases}
  t_0 + h_{\mathrm{ref}} + \tau_1(\omega) h_{\mathrm{ref}}, & U_0(\omega) = \mathrm{true}, \\
  t_0 + \tau_0(\omega) h_{\mathrm{ref}}, & U_0(\omega) = \mathrm{false},
\end{cases}$$
and preserves the standard uniform distribution $\mathcal{U}(0, 1)$. -/
theorem example2_coarse_uniform_resampling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t₀ h h_ref : ℝ) (hh : h = 2 * h_ref) (U₀ : Ω → Bool) (τ₀ τ₁ : Ω → ℝ)
    (hU₀_meas : Measurable U₀) (hτ₀_meas : Measurable τ₀) (hτ₁_meas : Measurable τ₁)
    (hU₀_law : Measure.map U₀ P = bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    (hτ₀_law : Measure.map τ₀ P = TauCeti.Probability.uniformMeasure 0 1)
    (hτ₁_law : Measure.map τ₁ P = TauCeti.Probability.uniformMeasure 0 1)
    (hindep : iIndepFun ![fun ω ↦ if U₀ ω then (1 : ℝ) else 0, τ₀, τ₁] P) :
    (∀ ω, t₀ + coarseUniformResample U₀ τ₀ τ₁ ω * h =
        if U₀ ω then t₀ + h_ref + τ₁ ω * h_ref else t₀ + τ₀ ω * h_ref) ∧
      Measure.map (coarseUniformResample U₀ τ₀ τ₁) P = TauCeti.Probability.uniformMeasure 0 1 := by
  refine ⟨?_, ?_⟩
  · intro ω
    rw [coarseUniformResample_apply, hh]
    by_cases hU : U₀ ω <;> simp [hU] <;> ring
  · have hP_prob : IsProbabilityMeasure P := ⟨by
      have huniv : P Set.univ = (Measure.map U₀ P) Set.univ := by
        rw [Measure.map_apply hU₀_meas MeasurableSet.univ, Set.preimage_univ]
      rw [huniv, hU₀_law, measure_univ]⟩
    set U₀_real : Ω → ℝ := fun ω ↦ if U₀ ω then 1 else 0
    have hind_0 : IndepFun U₀_real τ₀ P := hindep.indepFun (by decide : (0 : Fin 3) ≠ 1)
    have hind_1 : IndepFun U₀_real τ₁ P := hindep.indepFun (by decide : (0 : Fin 3) ≠ 2)
    have hpre_true : U₀ ⁻¹' {true} = U₀_real ⁻¹' {1} := by
      ext ω; simp only [U₀_real, Set.mem_preimage, Set.mem_singleton_iff]
      cases U₀ ω <;> simp
    have hpre_false : U₀ ⁻¹' {false} = U₀_real ⁻¹' {0} := by
      ext ω; simp only [U₀_real, Set.mem_preimage, Set.mem_singleton_iff]
      cases U₀ ω <;> simp
    have hP_true : P (U₀_real ⁻¹' {1}) = (1 / 2 : ℝ≥0∞) := by
      rw [← hpre_true, ← Measure.map_apply hU₀_meas (measurableSet_singleton true), hU₀_law,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have hP_false : P (U₀_real ⁻¹' {0}) = (1 / 2 : ℝ≥0∞) := by
      rw [← hpre_false, ← Measure.map_apply hU₀_meas (measurableSet_singleton false), hU₀_law,
        bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      norm_num
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have hres_meas : Measurable (coarseUniformResample U₀ τ₀ τ₁) :=
      Measurable.ite (hU₀_meas (measurableSet_singleton true))
        ((measurable_const.add hτ₁_meas).div_const 2)
        (hτ₀_meas.div_const 2)
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hres_meas hs]
    set A₁ : Set Ω := U₀_real ⁻¹' {1} ∩ τ₁ ⁻¹' ((fun x : ℝ ↦ (1 + x) / 2) ⁻¹' s)
    set A₀ : Set Ω := U₀_real ⁻¹' {0} ∩ τ₀ ⁻¹' ((fun x : ℝ ↦ x / 2) ⁻¹' s)
    have hpre : coarseUniformResample U₀ τ₀ τ₁ ⁻¹' s = A₁ ∪ A₀ := by
      ext ω
      simp only [A₁, A₀, ← hpre_true, ← hpre_false, Set.mem_preimage, Set.mem_union,
        Set.mem_inter_iff, Set.mem_singleton_iff, coarseUniformResample_apply]
      cases hU : U₀ ω <;> simp
    have hU₀_false_meas : MeasurableSet (U₀_real ⁻¹' {0}) := by
      rw [← hpre_false]; exact hU₀_meas (measurableSet_singleton false)
    have hA₀_meas : MeasurableSet A₀ :=
      hU₀_false_meas.inter (((measurable_id.div_const 2).comp hτ₀_meas) hs)
    have hdisj : Disjoint A₁ A₀ := by
      rw [Set.disjoint_left]
      rintro ω ⟨h1, _⟩ ⟨h2, _⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      linarith
    have hPA₁ : P A₁ = (1 / 2 : ℝ≥0∞) * TauCeti.Probability.uniformMeasure (1 / 2) 1 s := by
      have hmeas1 : Measurable (fun x : ℝ ↦ (1 + x) / 2) :=
        (measurable_const.add measurable_id).div_const 2
      have hs1 : MeasurableSet ((fun x : ℝ ↦ (1 + x) / 2) ⁻¹' s) := hmeas1 hs
      have hmap1 :
          (TauCeti.Probability.uniformMeasure 0 1) ((fun x : ℝ ↦ (1 + x) / 2) ⁻¹' s) =
            TauCeti.Probability.uniformMeasure (1 / 2) 1 s := by
        rw [← Measure.map_apply hmeas1 hs, map_one_add_half_uniform]
      rw [hind_1.measure_inter_preimage_eq_mul {1} _ (measurableSet_singleton 1) hs1, hP_true,
        ← Measure.map_apply hτ₁_meas hs1, hτ₁_law, hmap1]
    have hPA₀ : P A₀ = (1 / 2 : ℝ≥0∞) * TauCeti.Probability.uniformMeasure 0 (1 / 2) s := by
      have hmeas0 : Measurable (fun x : ℝ ↦ x / 2) := measurable_id.div_const 2
      have hs0 : MeasurableSet ((fun x : ℝ ↦ x / 2) ⁻¹' s) := hmeas0 hs
      have hmap0 :
          (TauCeti.Probability.uniformMeasure 0 1) ((fun x : ℝ ↦ x / 2) ⁻¹' s) =
            TauCeti.Probability.uniformMeasure 0 (1 / 2) s := by
        rw [← Measure.map_apply hmeas0 hs, map_half_uniform]
      rw [hind_0.measure_inter_preimage_eq_mul {0} _ (measurableSet_singleton 0) hs0, hP_false,
        ← Measure.map_apply hτ₀_meas hs0, hτ₀_law, hmap0]
    rw [hpre, measure_union hdisj hA₀_meas, hPA₁, hPA₀,
      TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
      TauCeti.Probability.uniformMeasure_apply]
    have hc1 : (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 - 1 / 2))⁻¹ = 1 := by
      have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [this, ENNReal.ofReal_div_of_pos zero_lt_two]
      simp [ENNReal.inv_mul_cancel]
    have hc0 : (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / 2 - 0))⁻¹ = 1 := by
      have : (1 / 2 : ℝ) - 0 = 1 / 2 := by norm_num
      rw [this, ENNReal.ofReal_div_of_pos zero_lt_two]
      simp [ENNReal.inv_mul_cancel]
    have hc_full : (ENNReal.ofReal (1 - 0))⁻¹ = (1 : ℝ≥0∞) := by norm_num
    rw [← mul_assoc, hc1, one_mul, ← mul_assoc, hc0, one_mul, hc_full, one_mul]
    have hIoc_split : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (1 / 2) ∪ Set.Ioc (1 / 2) 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hIoc_disj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    rw [hIoc_split, Set.inter_union_distrib_left,
      measure_union (hIoc_disj.mono Set.inter_subset_right Set.inter_subset_right)
        (hs.inter measurableSet_Ioc), add_comm]

end Example2API

end Papers.arxiv_2011_15086
