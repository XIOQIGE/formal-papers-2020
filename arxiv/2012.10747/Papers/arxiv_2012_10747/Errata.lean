module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Alexey A. Naumov, and
Vladimir V. Ulyanov, "Two-sided inequalities for the density function's maximum of weighted sum
of chi-square variables", arXiv:2012.10747 (v1, 2020-12-19), https://arxiv.org/abs/2012.10747.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2012_10747.CharFunBounds
public import Papers.arxiv_2012_10747.DensityFormulas

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Compiled-Source Proof Discrepancies and Sharp Repairs

Formal verification of the three compiled-source proof discrepancies identified in
`BNU_Arxiv_2020.tex` (`arXiv:2012.10747v1`), pairing each
literal compiled formula or intermediate estimate with a counterexample on genuine canonical
objects and a sharp repaired theorem:

1. **Line 431 (`n = 1` density missing $x^{-1/2}$)**: `ProbabilityTheory.literalOneWeightPDFReal`
   integrates to $\sqrt{2/\pi} < 1$ at $\lambda_1 = 1$ and is uniformly bounded above by
   $(2\pi)^{-1/2}$, whereas `ProbabilityTheory.centralOneWeightPDFReal` integrates to $1$, matches
   the derivative of $2\Phi(\sqrt{x/\lambda_1}) - 1$, and diverges to $+\infty$ as $x \to 0^+$
   (`ProbabilityTheory.erratum_line431_counterexample_integral`,
   `ProbabilityTheory.erratum_line431_repaired`).
2. **Line 634 (characteristic-function exponent denominator $1 - it$ instead of $1 - 2it$)**:
   `ProbabilityTheory.literalSubSqCharFun` disagrees with the characteristic function of
   $(Z - a)^2$ in modulus at $a = 1, t = 1$, while replacing the exponent denominator by
   $1 - 2it$ recovers the exact characteristic function and modulus on line 639
   (`ProbabilityTheory.erratum_line634_counterexample`,
   `ProbabilityTheory.erratum_line634_repaired`).
3. **Line 737 (intermediate tail bound `< 1.68` and `< 1.85 / \sqrt{1 + B_1}`)**: via the
   degree-7 binomial lower bound `ProbabilityTheory.one_add_rpow_neg_three_fourths_ge_deg7`, the
   relaxed integral $\int_{\sqrt{3}/2}^\infty (1 + t^2)^{-3/4}\,dt$ strictly exceeds $1.85$,
   refuting both intermediate estimates at $B_1 = 0$ (`a = 0`), while retaining the
   $(1 + 4t^2/3)^{-3/4}$ factor from line 663 yields $\le 1553/1000 < 1.68$ and recovers the
   $2/\sqrt{A_1 + B_1}$ upper bound (`ProbabilityTheory.erratum_line737_counterexample`,
   `ProbabilityTheory.erratum_line737_repaired`,
   `ProbabilityTheory.erratum_line737_repaired_theorem2_upper`).

## Main declarations

* `ProbabilityTheory.literalOneWeightPDFReal`, `ProbabilityTheory.literalOneWeightPDFReal_def`,
  `ProbabilityTheory.literalOneWeightPDFReal_of_pos`,
  `ProbabilityTheory.literalOneWeightPDFReal_of_nonpos`: literal compiled `n = 1` density from
  line 431.
* `ProbabilityTheory.erratum_line431_counterexample_integral`: proof that
  `ProbabilityTheory.literalOneWeightPDFReal 1` integrates to $\sqrt{2/\pi} < 1$ and is uniformly
  bounded by $(2\pi)^{-1/2}$.
* `ProbabilityTheory.integral_centralOneWeightPDFReal_eq_one`,
  `ProbabilityTheory.hasDerivAt_centralOneWeightCDF`,
  `ProbabilityTheory.erratum_line431_repaired`: repaired CDF identity, probability density, CDF
  derivative, unit integral, and divergence at $0^+$ for $\lambda_1 Z^2$.
* `ProbabilityTheory.literalSubSqCharFun`, `ProbabilityTheory.literalSubSqCharFun_def`: literal
  compiled formula from line 634 with exponent denominator $1 - it$.
* `ProbabilityTheory.erratum_line634_counterexample`,
  `ProbabilityTheory.erratum_line634_repaired`: norm-discrepancy witness at $a = 1, t = 1$ and the
  repaired characteristic function and modulus identities.
* `ProbabilityTheory.binomialNegThreeFourthsDeg7`,
  `ProbabilityTheory.binomialNegThreeFourthsDeg7_def`,
  `ProbabilityTheory.one_add_rpow_neg_three_fourths_ge_deg7`: degree-7 alternating binomial lower
  bound for $(1 + y)^{-3/4}$ on $[0, \infty)$.
* `ProbabilityTheory.erratum_line737_counterexample`,
  `ProbabilityTheory.erratum_line737_repaired`,
  `ProbabilityTheory.erratum_line737_repaired_theorem2_upper`: certified lower bound $> 1.85$ on
  $\int_{\sqrt{3}/2}^\infty (1 + t^2)^{-3/4}\,dt$ with a zero-shift parameter witness, and the
  repaired tail bound $\le 1553/1000 < 1.68$ recovering $2/\sqrt{A_1 + B_1}$.

## Source correspondence

* `BNU_Arxiv_2020.tex` (`arXiv:2012.10747v1`, Section 4):
  - Lines 427–436 (`\label{1}`, `n = 1` case):
    `ProbabilityTheory.literalOneWeightPDFReal`,
    `ProbabilityTheory.erratum_line431_counterexample_integral`,
    `ProbabilityTheory.erratum_line431_repaired`.
  - Lines 631–640 (`\label{2}`, single-coordinate characteristic function):
    `ProbabilityTheory.literalSubSqCharFun`,
    `ProbabilityTheory.erratum_line634_counterexample`,
    `ProbabilityTheory.erratum_line634_repaired`.
  - Lines 661–672 and 730–744 (`\label{char2}`, `\label{char3}`, tail integral estimate):
    `ProbabilityTheory.one_add_rpow_neg_three_fourths_ge_deg7`,
    `ProbabilityTheory.erratum_line737_counterexample`,
    `ProbabilityTheory.erratum_line737_repaired`,
    `ProbabilityTheory.erratum_line737_repaired_theorem2_upper`.

## Formalization notes

All three items above formalize verified proof discrepancies in `arXiv:2012.10747v1`
(`BNU_Arxiv_2020.tex`) together with their sharp repairs.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.«arxiv_2012_10747»

/-! ### Discrepancy 1 (`BNU_Arxiv_2020.tex` L431): `n = 1` density missing `x ^ (-1 / 2)` -/

/-- Literal compiled `n = 1` density formula from line 431 of `BNU_Arxiv_2020.tex`, omitting the
`x ^ (-1 / 2)` factor: `(√(2π λ₁))⁻¹ * exp (-x / (2 λ₁))` on `(0, ∞)` and `0` elsewhere. -/
noncomputable def literalOneWeightPDFReal (lam₁ x : ℝ) : ℝ :=
  if 0 < x then (Real.sqrt (2 * Real.pi * lam₁))⁻¹ * Real.exp (-x / (2 * lam₁)) else 0

/-- Unfolding formula for `ProbabilityTheory.literalOneWeightPDFReal`. -/
theorem literalOneWeightPDFReal_def (lam₁ x : ℝ) :
    literalOneWeightPDFReal lam₁ x =
      if 0 < x then (Real.sqrt (2 * Real.pi * lam₁))⁻¹ * Real.exp (-x / (2 * lam₁)) else 0 :=
  rfl

/-- Positive-argument evaluation of `ProbabilityTheory.literalOneWeightPDFReal`. -/
theorem literalOneWeightPDFReal_of_pos (lam₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    literalOneWeightPDFReal lam₁ x =
      (Real.sqrt (2 * Real.pi * lam₁))⁻¹ * Real.exp (-x / (2 * lam₁)) := by
  rw [literalOneWeightPDFReal_def, ite_eq_left hx]

/-- Nonpositive-argument vanishing of `ProbabilityTheory.literalOneWeightPDFReal`. -/
@[simp, grind =]
theorem literalOneWeightPDFReal_of_nonpos {lam₁ x : ℝ} (hx : x ≤ 0) :
    literalOneWeightPDFReal lam₁ x = 0 := by
  rw [literalOneWeightPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- At `lam₁ = 1`, the literal line-431 formula `ProbabilityTheory.literalOneWeightPDFReal`
integrates over `ℝ` to `√(2 / π) < 1` and is uniformly bounded by `(√(2π))⁻¹`. -/
theorem erratum_line431_counterexample_integral :
    ∫ x : ℝ, literalOneWeightPDFReal 1 x = Real.sqrt (2 / Real.pi) ∧
      Real.sqrt (2 / Real.pi) < 1 ∧
      ∀ x : ℝ, literalOneWeightPDFReal 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hIoi_int : IntegrableOn (literalOneWeightPDFReal 1) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hexp_int.const_mul c) (fun x hx ↦ ?_) measurableSet_Ioi
    rw [literalOneWeightPDFReal_of_pos 1 hx]
    dsimp [c]
    ring_nf
  have hIic_int : IntegrableOn (literalOneWeightPDFReal 1) (Set.Iic 0) := by
    refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ)))
      (fun x hx ↦ ?_) measurableSet_Iic
    exact (literalOneWeightPDFReal_of_nonpos hx).symm
  have hint : Integrable (literalOneWeightPDFReal 1) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic_int.union hIoi_int
  have hIic_val : ∫ x in Set.Iic (0 : ℝ), literalOneWeightPDFReal 1 x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic fun x hx ↦ literalOneWeightPDFReal_of_nonpos hx]
    simp
  have hIoi_val :
      ∫ x in Set.Ioi (0 : ℝ), literalOneWeightPDFReal 1 x = Real.sqrt (2 / Real.pi) := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), literalOneWeightPDFReal 1 x =
        ∫ x in Set.Ioi (0 : ℝ), c * Real.exp (-(1 / 2 : ℝ) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [literalOneWeightPDFReal_of_pos 1 hx]
      dsimp [c]
      ring_nf
    rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]
    have hsqrt_eq :
        c * (-Real.exp (-(1 / 2 : ℝ) * 0) / -(1 / 2 : ℝ)) = Real.sqrt (2 / Real.pi) := by
      dsimp [c]
      rw [mul_zero, Real.exp_zero]
      have h2pi : (2 : ℝ) / Real.pi = 2 ^ 2 / (2 * Real.pi) := by ring
      rw [h2pi, Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
      ring
    exact hsqrt_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi, hIoi_val, hIic_val, add_zero]
  · rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  · intro x
    by_cases hx : 0 < x
    · rw [literalOneWeightPDFReal_of_pos 1 hx, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith))
    · rw [literalOneWeightPDFReal_of_nonpos (not_lt.mp hx)]
      positivity

/-- For `0 < lam₁`, `ProbabilityTheory.centralOneWeightPDFReal lam₁` integrates to `1` over
`ℝ`. -/
theorem integral_centralOneWeightPDFReal_eq_one {lam₁ : ℝ} (hlam₁ : 0 < lam₁) :
    ∫ y : ℝ, centralOneWeightPDFReal lam₁ y = 1 := by
  have huniv : ((gaussianReal 0 1).map (fun z : ℝ ↦ lam₁ * z ^ 2)) Set.univ = 1 := measure_univ
  have hlaw := hasLaw_central_one_withDensity hlam₁ (HasLaw.id (μ := gaussianReal 0 1))
  dsimp only [id_eq] at hlaw
  rw [hlaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (centralOneWeightPDFReal_nonneg lam₁))
      (measurable_centralOneWeightPDFReal lam₁).aestronglyMeasurable,
    huniv, ENNReal.toReal_one]

/-- For `0 < lam₁` and `0 < x`, the repaired distribution function
`y ↦ 2 * cdf (gaussianReal 0 1) (√(y / lam₁)) - 1` has derivative
`ProbabilityTheory.centralOneWeightPDFReal lam₁ x` at `x`. -/
theorem hasDerivAt_centralOneWeightCDF {lam₁ x : ℝ} (hlam₁ : 0 < lam₁) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ 2 * cdf (gaussianReal 0 1) (Real.sqrt (y / lam₁)) - 1)
      (centralOneWeightPDFReal lam₁ x) x := by
  have harg : 0 < x / lam₁ := div_pos hx hlam₁
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / lam₁) lam₁⁻¹ x := by
    simpa [one_div] using (hasDerivAt_id x).div_const lam₁
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y / lam₁))
      (lam₁⁻¹ / (2 * Real.sqrt (x / lam₁))) x :=
    hdiv.sqrt harg.ne'
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1 (Real.sqrt (x / lam₁))) (Real.sqrt (x / lam₁)) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _
  have hcomp : HasDerivAt (fun y : ℝ ↦ 2 * cdf (gaussianReal 0 1) (Real.sqrt (y / lam₁)) - 1)
      (2 * (gaussianPDFReal 0 1 (Real.sqrt (x / lam₁)) *
        (lam₁⁻¹ / (2 * Real.sqrt (x / lam₁))))) x :=
    ((hcdf.comp x hsqrt).const_mul 2).sub_const 1
  refine hcomp.congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, centralOneWeightPDFReal_of_pos lam₁ hx,
    Real.sq_sqrt harg.le]
  have hexp : -(x / lam₁ / 2) = -x / (2 * lam₁) := by
    have := hlam₁.ne'
    field_simp
  have hrad : Real.sqrt (2 * Real.pi) * Real.sqrt (x / lam₁) * lam₁ =
      Real.sqrt (2 * Real.pi * lam₁ * x) := by
    calc Real.sqrt (2 * Real.pi) * Real.sqrt (x / lam₁) * lam₁
        = Real.sqrt (2 * Real.pi) * (Real.sqrt (x / lam₁) * Real.sqrt (lam₁ ^ 2)) := by
          rw [Real.sqrt_sq hlam₁.le]; ring
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (x / lam₁ * lam₁ ^ 2) := by
          rw [← Real.sqrt_mul harg.le]
      _ = Real.sqrt (2 * Real.pi * (x / lam₁ * lam₁ ^ 2)) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (2 * Real.pi * lam₁ * x) := by
          congr 1; have := hlam₁.ne'; field_simp
  rw [hexp, ← hrad]
  have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt (x / lam₁) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  have h3 : lam₁ ≠ 0 := hlam₁.ne'
  field_simp

/-- Repaired `n = 1` characterization for `lam₁ * Z ^ 2` (`0 < lam₁`, `Z ~ N(0, 1)`):
exact CDF on `[0, ∞)`, Lebesgue density `ProbabilityTheory.centralOneWeightPDFReal`, CDF
derivative on `(0, ∞)`, unit integral, and divergence to `+∞` at `0⁺`. -/
theorem erratum_line431_repaired {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    (∀ {x : ℝ}, 0 ≤ x →
      (P.map (fun ω ↦ lam₁ * Z ω ^ 2)).real (Set.Iic x) =
        2 * cdf (gaussianReal 0 1) (Real.sqrt (x / lam₁)) - 1) ∧
      P.map (fun ω ↦ lam₁ * Z ω ^ 2) =
        (volume.withDensity fun y ↦ ENNReal.ofReal (centralOneWeightPDFReal lam₁ y)) ∧
      (∀ {x : ℝ}, 0 < x →
        HasDerivAt (fun y : ℝ ↦ 2 * cdf (gaussianReal 0 1) (Real.sqrt (y / lam₁)) - 1)
          (centralOneWeightPDFReal lam₁ x) x) ∧
      ∫ y : ℝ, centralOneWeightPDFReal lam₁ y = 1 ∧
      Filter.Tendsto (centralOneWeightPDFReal lam₁) (𝓝[>] 0) Filter.atTop := by
  refine ⟨?_, hasLaw_central_one_withDensity hlam₁ hZ,
    fun hx ↦ hasDerivAt_centralOneWeightCDF hlam₁ hx,
    integral_centralOneWeightPDFReal_eq_one hlam₁, ?_⟩
  · intro x hx
    have hmap : P.map (fun ω ↦ lam₁ * Z ω ^ 2) =
        (gaussianReal 0 1).map (fun z : ℝ ↦ lam₁ * z ^ 2) := by
      have hfn : (fun ω ↦ lam₁ * Z ω ^ 2) = (fun z : ℝ ↦ lam₁ * z ^ 2) ∘ Z := rfl
      rw [hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ.map_eq]
    rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    let r : ℝ := Real.sqrt (x / lam₁)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hpre : (fun z : ℝ ↦ lam₁ * z ^ 2) ⁻¹' Set.Iic x = Set.Icc (-r) r := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      rw [mul_comm, ← le_div_iff₀ hlam₁, ← Real.sq_sqrt (div_nonneg hx hlam₁.le)]
      change z ^ 2 ≤ r ^ 2 ↔ -r ≤ z ∧ z ≤ r
      rw [sq_le_sq, abs_of_nonneg hr_nn, abs_le]
    rw [hpre, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (neg_le_self hr_nn) Set.Ioo_subset_Icc_self Subset.rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  · have hc_pos : 0 < 2 * Real.pi * lam₁ := by positivity
    have hrad_tend : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (2 * Real.pi * lam₁ * x))
        (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous fun x : ℝ ↦ Real.sqrt (2 * Real.pi * lam₁ * x) := by fun_prop
        simpa [mul_zero, Real.sqrt_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.sqrt_pos.mpr (mul_pos hc_pos hx)
    have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * lam₁ * x))⁻¹)
        (𝓝[>] 0) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hrad_tend
    have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x / (2 * lam₁))) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun x : ℝ ↦ Real.exp (-x / (2 * lam₁)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (hinv.atTop_mul_pos zero_lt_one hexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (centralOneWeightPDFReal_of_pos lam₁ hx).symm

/-! ### Discrepancy 2 (`BNU_Arxiv_2020.tex` L634): denominator `1 - i t` vs `1 - 2 i t` -/

/-- Literal compiled characteristic-function formula from line 634 of `BNU_Arxiv_2020.tex`,
using denominator `1 - i t` in the exponential argument instead of `1 - 2 i t`. -/
noncomputable def literalSubSqCharFun (a t : ℝ) : ℂ :=
  (1 - 2 * Complex.I * t) ^ (-(1 : ℂ) / 2) *
    Complex.exp ((a : ℂ) ^ 2 * Complex.I * t / (1 - Complex.I * t))

/-- Unfolding formula for `ProbabilityTheory.literalSubSqCharFun`. -/
theorem literalSubSqCharFun_def (a t : ℝ) :
    literalSubSqCharFun a t =
      (1 - 2 * Complex.I * t) ^ (-(1 : ℂ) / 2) *
        Complex.exp ((a : ℂ) ^ 2 * Complex.I * t / (1 - Complex.I * t)) :=
  rfl

/-- At `a = 1` and `t = 1`, `ProbabilityTheory.literalSubSqCharFun 1 1` differs in modulus from the
characteristic function of `(Z - 1) ^ 2` for `Z ~ N(0, 1)`, hence is unequal to it. -/
theorem erratum_line634_counterexample :
    ‖literalSubSqCharFun 1 1‖ = (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) ∧
      ‖charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - 1) ^ 2)) 1‖ =
        (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 5 : ℝ)) ∧
      literalSubSqCharFun 1 1 ≠ charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - 1) ^ 2)) 1 := by
  have hlit : ‖literalSubSqCharFun 1 1‖ = (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [literalSubSqCharFun_def, norm_mul, Complex.norm_exp]
    have hpow : ‖((1 : ℂ) - 2 * Complex.I * (1 : ℝ)) ^ (-(1 : ℂ) / 2)‖ =
        (5 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hexp_pow : (-(1 : ℂ) / 2) = (((-(1 : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
      have hnorm_base : ‖(1 : ℂ) - 2 * Complex.I * (1 : ℝ)‖ = (5 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Complex.norm_def, Real.sqrt_eq_rpow]
        congr 1
        simp only [Complex.ofReal_one, mul_one, Complex.normSq_apply, Complex.sub_re,
          Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re, Complex.im_ofNat,
          Complex.I_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
        norm_num
      rw [hexp_pow, Complex.norm_cpow_real, hnorm_base, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hre : (((1 : ℝ) : ℂ) ^ 2 * Complex.I * (1 : ℝ) / (1 - Complex.I * (1 : ℝ))).re =
        -(1 / 2 : ℝ) := by
      have hnum : ((1 : ℝ) : ℂ) ^ 2 * Complex.I * (1 : ℝ) = Complex.I := by simp
      have hden : (1 : ℂ) - Complex.I * (1 : ℝ) = 1 - Complex.I := by simp
      rw [hnum, hden, Complex.div_re]
      simp [Complex.normSq_apply]
      norm_num
    simpa [Complex.ofReal_one] using congrArg₂ (· * Real.exp ·) hpow hre
  have htrue : ‖charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - 1) ^ 2)) 1‖ =
      (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 5 : ℝ)) := by
    rw [norm_charFun_map_sub_sq_gaussianReal 1 1]
    norm_num
  refine ⟨hlit, htrue, ?_⟩
  intro heq
  have hnorm_eq : ‖literalSubSqCharFun 1 1‖ =
      ‖charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - 1) ^ 2)) 1‖ :=
    congrArg norm heq
  rw [hlit, htrue] at hnorm_eq
  have h5_ne : (5 : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hexp_eq : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(2 / 5 : ℝ)) :=
    mul_left_cancel₀ h5_ne hnorm_eq
  have hval := Real.exp_injective hexp_eq
  norm_num at hval

/-- Repaired characteristic-function and modulus identities for `(Z - a) ^ 2` (`Z ~ N(0, 1)`),
replacing the denominator `1 - i t` in the exponential argument on line 634 by `1 - 2 i t` to
agree with the modulus formula on lines 638–639. -/
theorem erratum_line634_repaired (a t : ℝ) :
    charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - a) ^ 2)) t =
      (1 - 2 * Complex.I * t) ^ (-(1 : ℂ) / 2) *
        Complex.exp ((a : ℂ) ^ 2 * Complex.I * t / (1 - 2 * Complex.I * t)) ∧
      ‖charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - a) ^ 2)) t‖ =
        (1 + 4 * t ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-2 * a ^ 2 * t ^ 2 / (1 + 4 * t ^ 2)) :=
  ⟨charFun_map_sub_sq_gaussianReal a t, norm_charFun_map_sub_sq_gaussianReal a t⟩

/-! ### Discrepancy 3 (`BNU_Arxiv_2020.tex` L737–738): tail integral bound `< 1.68` -/

private lemma one_add_rpow_neg_three_fourths_ge_of_deriv {P P' : ℝ → ℝ} (hP0 : P 0 = 1)
    (hd : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hnp : ∀ x : ℝ, 0 ≤ x → (1 + x) * P' x + (3 / 4 : ℝ) * P x ≤ 0) {y : ℝ} (hy : 0 ≤ y) :
    P y ≤ (1 + y) ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun x ↦ P x * (1 + x) ^ (3 / 4 : ℝ)
  let F' : ℝ → ℝ := fun x ↦
    ((1 + x) * P' x + (3 / 4 : ℝ) * P x) * (1 + x) ^ (-(1 / 4 : ℝ))
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    hP_cont.continuousOn.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun x hx ↦ Or.inl (by change 1 + x ≠ 0; have hx0 : 0 ≤ x := Set.mem_Ici.mp hx; linarith))
  have hF_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt F (F' x) (interior (Set.Ici (0 : ℝ))) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hrpow : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ (3 / 4 : ℝ))
        ((3 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ))) x := by
      have h1 := ((hasDerivAt_id x).const_add 1).rpow_const (p := (3 / 4 : ℝ)) (Or.inl hx1.ne')
      simpa [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num] using h1
    have hmul := (hd x).mul hrpow
    have hval : P' x * (1 + x) ^ (3 / 4 : ℝ) + P x * ((3 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ))) =
        F' x := by
      have hsplit : (1 + x) ^ (3 / 4 : ℝ) = (1 + x) * (1 + x) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_one_add' hx1.le (by norm_num)]
        norm_num
      dsimp [F']
      rw [hsplit]
      ring
    rw [hval] at hmul
    exact hmul.hasDerivWithinAt
  have hF'_np : ∀ x ∈ interior (Set.Ici (0 : ℝ)), F' x ≤ 0 := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have h1x : 0 ≤ 1 + x := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (hnp x hx0) (Real.rpow_nonneg h1x _)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hF_cont hF_deriv hF'_np
  have hy0 : F y ≤ F 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have hF0 : F 0 = 1 := by simp [F, hP0]
  rw [hF0] at hy0
  have hy1 : 0 < 1 + y := by linarith
  calc P y = P y * ((1 + y) ^ (3 / 4 : ℝ) * (1 + y) ^ (-(3 / 4 : ℝ))) := by
        rw [← Real.rpow_add hy1, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = F y * (1 + y) ^ (-(3 / 4 : ℝ)) := by dsimp [F]; ring
    _ ≤ 1 * (1 + y) ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hy0 (Real.rpow_nonneg hy1.le _)
    _ = (1 + y) ^ (-(3 / 4 : ℝ)) := one_mul _

/-- Degree-7 alternating binomial Taylor polynomial for `(1 + y) ^ (-3 / 4)` at `y = 0`. -/
noncomputable def binomialNegThreeFourthsDeg7 (y : ℝ) : ℝ :=
  1 - (3 / 4 : ℝ) * y + (21 / 32 : ℝ) * y ^ 2 - (77 / 128 : ℝ) * y ^ 3 +
    (1155 / 2048 : ℝ) * y ^ 4 - (4389 / 8192 : ℝ) * y ^ 5 +
    (33649 / 65536 : ℝ) * y ^ 6 - (129789 / 262144 : ℝ) * y ^ 7

/-- Unfolding formula for `ProbabilityTheory.binomialNegThreeFourthsDeg7`. -/
theorem binomialNegThreeFourthsDeg7_def (y : ℝ) :
    binomialNegThreeFourthsDeg7 y =
      1 - (3 / 4 : ℝ) * y + (21 / 32 : ℝ) * y ^ 2 - (77 / 128 : ℝ) * y ^ 3 +
        (1155 / 2048 : ℝ) * y ^ 4 - (4389 / 8192 : ℝ) * y ^ 5 +
        (33649 / 65536 : ℝ) * y ^ 6 - (129789 / 262144 : ℝ) * y ^ 7 :=
  rfl

/-- Certified degree-7 binomial lower bound for `(1 + y) ^ (-3 / 4)` valid for all `y ≥ 0`. -/
theorem one_add_rpow_neg_three_fourths_ge_deg7 {y : ℝ} (hy : 0 ≤ y) :
    binomialNegThreeFourthsDeg7 y ≤ (1 + y) ^ (-(3 / 4 : ℝ)) := by
  simp_rw [binomialNegThreeFourthsDeg7_def]
  refine one_add_rpow_neg_three_fourths_ge_of_deriv
    (P := fun x ↦ 1 - (3 / 4 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2 - (77 / 128 : ℝ) * x ^ 3 +
      (1155 / 2048 : ℝ) * x ^ 4 - (4389 / 8192 : ℝ) * x ^ 5 +
      (33649 / 65536 : ℝ) * x ^ 6 - (129789 / 262144 : ℝ) * x ^ 7)
    (P' := fun x ↦ -(3 / 4 : ℝ) + (21 / 16 : ℝ) * x - (231 / 128 : ℝ) * x ^ 2 +
      (1155 / 512 : ℝ) * x ^ 3 - (21945 / 8192 : ℝ) * x ^ 4 +
      (100947 / 32768 : ℝ) * x ^ 5 - (908523 / 262144 : ℝ) * x ^ 6)
    (by norm_num) (fun x ↦ ?_) (fun x hx ↦ ?_) hy
  · have h := (((((((hasDerivAt_const x (1 : ℝ)).fun_sub
        ((hasDerivAt_id' x).const_mul (3 / 4 : ℝ))).fun_add
        ((hasDerivAt_pow 2 x).const_mul (21 / 32 : ℝ))).fun_sub
        ((hasDerivAt_pow 3 x).const_mul (77 / 128 : ℝ))).fun_add
        ((hasDerivAt_pow 4 x).const_mul (1155 / 2048 : ℝ))).fun_sub
        ((hasDerivAt_pow 5 x).const_mul (4389 / 8192 : ℝ))).fun_add
        ((hasDerivAt_pow 6 x).const_mul (33649 / 65536 : ℝ))).fun_sub
        ((hasDerivAt_pow 7 x).const_mul (129789 / 262144 : ℝ))
    convert h using 1
    ring
  · have hid : (1 + x) * (-(3 / 4 : ℝ) + (21 / 16 : ℝ) * x - (231 / 128 : ℝ) * x ^ 2 +
          (1155 / 512 : ℝ) * x ^ 3 - (21945 / 8192 : ℝ) * x ^ 4 +
          (100947 / 32768 : ℝ) * x ^ 5 - (908523 / 262144 : ℝ) * x ^ 6) +
        (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2 - (77 / 128 : ℝ) * x ^ 3 +
          (1155 / 2048 : ℝ) * x ^ 4 - (4389 / 8192 : ℝ) * x ^ 5 +
          (33649 / 65536 : ℝ) * x ^ 6 - (129789 / 262144 : ℝ) * x ^ 7) =
        -(4023459 / 1048576 : ℝ) * x ^ 7 := by ring
    rw [hid]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hx 7)

/-- Certified lower bound `1.85 < ∫_{√3 / 2}^{∞} (1 + t ^ 2) ^ (-3 / 4) dt`, refuting both the
intermediate `< 1.68` inequality on line 737 and `< 1.85 / √(1 + B₁)` on line 738 at `B₁ = 0`
for valid unit-normalized parameters (`n = 3`, `lam_k = 1 / √3`, `a = 0`). -/
theorem erratum_line737_counterexample :
    (1.85 : ℝ) < ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) ∧
      ¬ (∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) < 1.68) ∧
      ∃ lam a : Fin 3 → ℝ,
        Antitone lam ∧ (∀ k, 0 < lam k) ∧ weightedChiSqA1 lam = 1 ∧
        lam ⟨0, by norm_num⟩ ^ 2 ≤ 1 / 3 ∧
        ¬ (Real.exp (-3 * weightedChiSqB1 lam a / 4) *
            ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) <
          1.85 / Real.sqrt (1 + weightedChiSqB1 lam a)) := by
  have hint_all : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
    have h := integrable_rpow_one_add_mul_sq (m := 3) (by norm_num) (c := 1) zero_lt_one
    simpa [show -((3 : ℕ) : ℝ) / 4 = -(3 / 4 : ℝ) by norm_num] using h
  have hsqrt3_le1 : Real.sqrt 3 / 2 ≤ 1 := by
    have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hsplit : Set.Ioi (Real.sqrt 3 / 2) = Set.Ioc (Real.sqrt 3 / 2) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hsqrt3_le1).symm
  have hleft_ge : (2679 / 20000 : ℝ) * (100 / 119 : ℝ) ^ 3 ≤
      ∫ t in Set.Ioc (Real.sqrt 3 / 2) 1, (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    have hpow4 : (2 : ℝ) ≤ (119 / 100 : ℝ) ^ 4 := by norm_num
    have htwo_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 119 / 100 := by
      have h4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (119 / 100 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        simpa using hpow4
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
    have h100_le : (100 / 119 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hinv : (100 / 119 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, show (100 / 119 : ℝ) = (119 / 100 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _) htwo_le
      have hpow3 := pow_le_pow_left₀ (by norm_num) hinv 3
      refine hpow3.trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have hpt : ∀ t ∈ Set.Ioc (Real.sqrt 3 / 2) 1,
        (100 / 119 : ℝ) ^ 3 ≤ (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
      intro t ht
      have ht_nn : 0 ≤ t := (div_nonneg (Real.sqrt_nonneg 3) zero_le_two).trans ht.1.le
      have h1t_le : 1 + t ^ 2 ≤ 2 := by nlinarith [ht.2]
      have htwo_neg : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1t_le (by norm_num)
      exact h100_le.trans htwo_neg
    have hconst_int : (volume.real (Set.Ioc (Real.sqrt 3 / 2) 1)) * (100 / 119 : ℝ) ^ 3 ≤
        ∫ t in Set.Ioc (Real.sqrt 3 / 2) 1, (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hint_all.integrableOn measurableSet_Ioc hpt
      simpa [setIntegral_const, smul_eq_mul] using hmono
    have hsqrt3_num : Real.sqrt 3 ≤ 17321 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hlen : (2679 / 20000 : ℝ) ≤ volume.real (Set.Ioc (Real.sqrt 3 / 2) 1) := by
      rw [Real.volume_real_Ioc_of_le hsqrt3_le1]
      linarith
    exact (mul_le_mul_of_nonneg_right hlen (by positivity)).trans hconst_int
  have hright_ge : (111864336137 / 63003033600 : ℝ) ≤
      ∫ t in Set.Ioi (1 : ℝ), (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    rw [integral_Ioi_one_one_add_sq_rpow_neg_three_fourths]
    let Q : ℝ → ℝ := fun v ↦ binomialNegThreeFourthsDeg7 (v ^ 4)
    let G : ℝ → ℝ := fun v ↦
      v - (3 / 4 : ℝ) * v ^ 5 / 5 + (21 / 32 : ℝ) * v ^ 9 / 9 - (77 / 128 : ℝ) * v ^ 13 / 13 +
        (1155 / 2048 : ℝ) * v ^ 17 / 17 - (4389 / 8192 : ℝ) * v ^ 21 / 21 +
        (33649 / 65536 : ℝ) * v ^ 25 / 25 - (129789 / 262144 : ℝ) * v ^ 29 / 29
    have hf : IntervalIntegrable (fun v : ℝ ↦ (1 + v ^ 4) ^ (-(3 / 4 : ℝ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact ((continuous_const.add (continuous_pow 4)).continuousOn).rpow_const fun v _ ↦
        Or.inl (ne_of_gt (by positivity : 0 < 1 + v ^ 4))
    have hQ_cont : Continuous Q := by
      dsimp [Q]; simp_rw [binomialNegThreeFourthsDeg7_def]; fun_prop
    have hmono : ∫ v in (0 : ℝ)..1, Q v ≤ ∫ v in (0 : ℝ)..1, (1 + v ^ 4) ^ (-(3 / 4 : ℝ)) :=
      intervalIntegral.integral_mono_on zero_le_one (hQ_cont.intervalIntegrable 0 1) hf
        fun v hv ↦ one_add_rpow_neg_three_fourths_ge_deg7 (pow_nonneg hv.1 4)
    have hG_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (Q v) v := by
      intro v _
      have hd_term : ∀ (k : ℕ),
          HasDerivAt (fun z : ℝ ↦ z ^ (4 * k + 1) / (4 * k + 1 : ℝ)) ((v ^ 4) ^ k) v := by
        intro k
        have hkp : (4 * k + 1 : ℝ) ≠ 0 := by positivity
        have h := (hasDerivAt_pow (4 * k + 1) v).div_const (4 * k + 1 : ℝ)
        convert h using 1
        rw [Nat.add_sub_cancel, ← pow_mul]
        push_cast
        rw [mul_div_cancel_left₀ _ hkp]
      have h := (((((((hasDerivAt_id' v).fun_sub
          ((hd_term 1).const_mul (3 / 4 : ℝ))).fun_add
          ((hd_term 2).const_mul (21 / 32 : ℝ))).fun_sub
          ((hd_term 3).const_mul (77 / 128 : ℝ))).fun_add
          ((hd_term 4).const_mul (1155 / 2048 : ℝ))).fun_sub
          ((hd_term 5).const_mul (4389 / 8192 : ℝ))).fun_add
          ((hd_term 6).const_mul (33649 / 65536 : ℝ))).fun_sub
          ((hd_term 7).const_mul (129789 / 262144 : ℝ))
      convert h using 1
      · ext z; dsimp [G]; norm_num; ring
      · dsimp [Q]; rw [binomialNegThreeFourthsDeg7_def]; ring
    have hintG := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hQ_cont.intervalIntegrable 0 1)
    rw [hintG] at hmono
    have hG_val : 2 * (G 1 - G 0) = (111864336137 / 63003033600 : ℝ) := by
      dsimp [G]; norm_num
    linarith
  have hgt : (1.85 : ℝ) < ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn]
    have hnum : (1.85 : ℝ) < (2679 / 20000 : ℝ) * (100 / 119 : ℝ) ^ 3 +
        (111864336137 / 63003033600 : ℝ) := by norm_num
    linarith
  refine ⟨hgt, by linarith, ?_⟩
  let lam : Fin 3 → ℝ := fun _ ↦ (Real.sqrt 3)⁻¹
  let a : Fin 3 → ℝ := 0
  refine ⟨lam, a, antitone_const, fun _ ↦ by positivity, ?_, ?_, ?_⟩
  · rw [weightedChiSqA1_def]
    simp [lam, inv_pow]
  · simp [lam, inv_pow]
  · rw [weightedChiSqB1_zero_shift]
    norm_num
    linarith

/-- Retaining the sharper `(1 + 4 * t ^ 2 / 3) ^ (-3 / 4)` bound from line 663 reduces the tail
integral on `[√3 / 2, ∞)` to at most `1553 / 1000 < 1.68`, establishing the `B₁`-dependent
estimate `< 1.85 / √(1 + B₁)` for every `B₁ ≥ 0`. -/
theorem erratum_line737_repaired :
    ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) ≤
        (1553 : ℝ) / 1000 ∧
      ((1553 : ℝ) / 1000 < (1.68 : ℝ)) ∧
      (∀ {B₁ : ℝ}, 0 ≤ B₁ →
        Real.exp (-3 * B₁ / 4) *
            ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) <
          (1.85 : ℝ) / Real.sqrt (1 + B₁)) := by
  have hg_tail : ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) =
      (Real.sqrt 3 / 2) * ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
    have hb : 0 < 2 / Real.sqrt 3 := by positivity
    have hcomp : ∀ t : ℝ, (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) =
        (1 + (2 / Real.sqrt 3 * t) ^ 2) ^ (-(3 / 4 : ℝ)) := by
      intro t
      congr 2
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    simp_rw [hcomp]
    have hsc := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) (Real.sqrt 3 / 2) hb
    have hba : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [hba, smul_eq_mul, inv_div] at hsc
    exact hsc
  have hsqrt3 : Real.sqrt 3 ≤ 1733 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hI1 := integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le
  have hI1_nn : 0 ≤ ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
  have hle : ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) ≤
      (1553 : ℝ) / 1000 := by
    rw [hg_tail]
    nlinarith
  refine ⟨hle, by norm_num, ?_⟩
  intro B₁ hB₁
  have h1B : 0 < 1 + B₁ := by linarith
  have hexp_le : Real.exp (-3 * B₁ / 4) ≤ 1 / Real.sqrt (1 + B₁) := by
    have hsq : Real.sqrt (1 + B₁) ≤ 1 + 3 * B₁ / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg B₁]
    have hexp : 1 + 3 * B₁ / 4 ≤ Real.exp (3 * B₁ / 4) := by
      linarith [Real.add_one_le_exp (3 * B₁ / 4)]
    rw [show -3 * B₁ / 4 = -(3 * B₁ / 4) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr h1B) (hsq.trans hexp)
  have hprod_le : Real.exp (-3 * B₁ / 4) *
      ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) ≤
      (1553 / 1000 : ℝ) / Real.sqrt (1 + B₁) := by
    calc Real.exp (-3 * B₁ / 4) *
          ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ))
        ≤ (1 / Real.sqrt (1 + B₁)) * (1553 / 1000 : ℝ) :=
          mul_le_mul hexp_le hle
            (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity) (by positivity)
      _ = (1553 / 1000 : ℝ) / Real.sqrt (1 + B₁) := by ring
  have hlt : (1553 / 1000 : ℝ) / Real.sqrt (1 + B₁) < (1.85 : ℝ) / Real.sqrt (1 + B₁) :=
    div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr h1B)
  exact hprod_le.trans_lt hlt

/-- Full homogeneous non-centered density upper bound recovered from
`ProbabilityTheory.theorem2_unit_upper` after replacing the line 737 tail estimate: for any
`1 ≤ n`, antitone positive weights `lam` with `lam 0 ^ 2 ≤ A₁ / 3`, and arbitrary shifts `a`,
`densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤` and
`densityMax (P.map (weightedChiSq Z lam a)) ≤ 2 / √(A₁ + B₁)`. -/
theorem erratum_line737_repaired_theorem2_upper {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k)
    (hdom : lam ⟨0, hn⟩ ^ 2 ≤ weightedChiSqA1 lam / 3) (a : Fin n → ℝ) :
    densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤ ∧
      densityMax (P.map (weightedChiSq Z lam a)) ≤
        2 / Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set A1 : ℝ := weightedChiSqA1 lam
  set B1 : ℝ := weightedChiSqB1 lam a
  have hA1_pos : 0 < A1 := weightedChiSqA1_pos hn fun k ↦ (hpos k).ne'
  have hB1_nn : 0 ≤ B1 := weightedChiSqB1_nonneg lam a
  set c : ℝ := Real.sqrt A1
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hA1_pos
  let lam' : Fin n → ℝ := fun k ↦ c⁻¹ * lam k
  have hmono' : Antitone lam' := fun i j hij ↦
    mul_le_mul_of_nonneg_left (hmono hij) (inv_nonneg.mpr hc_pos.le)
  have hpos' : ∀ k, 0 < lam' k := fun k ↦ mul_pos (inv_pos.mpr hc_pos) (hpos k)
  have hA1' : weightedChiSqA1 lam' = 1 := by
    dsimp [lam']
    rw [weightedChiSqA1_scale, inv_pow, Real.sq_sqrt hA1_pos.le, inv_mul_cancel₀ hA1_pos.ne']
  have hdom' : lam' ⟨0, hn⟩ ^ 2 ≤ 1 / 3 := by
    dsimp [lam']
    rw [mul_pow, inv_pow, Real.sq_sqrt hA1_pos.le, inv_mul_eq_div,
      div_le_div_iff₀ hA1_pos (by norm_num)]
    linarith
  obtain ⟨hfin', hmax'⟩ := theorem2_unit_upper hn hindep hlaw hmono' hpos' hA1' hdom' a
  have hlam_eq : lam = fun k ↦ c * lam' k := by
    ext k
    dsimp [lam']
    rw [mul_inv_cancel_left₀ hc_pos.ne']
  have hw_eq : weightedChiSq Z lam a = (fun y : ℝ ↦ c * y) ∘ weightedChiSq Z lam' a := by
    conv_lhs => rw [hlam_eq]
    rw [weightedChiSq_scale]
    rfl
  have hmap_eq : P.map (weightedChiSq Z lam a) =
      (P.map (weightedChiSq Z lam' a)).map (c * ·) := by
    rw [hw_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (aemeasurable_weightedChiSq hlaw lam' a)]
  have hB1' : weightedChiSqB1 lam' a = A1⁻¹ * B1 := by
    dsimp [lam']
    rw [weightedChiSqB1_scale, inv_pow, Real.sq_sqrt hA1_pos.le]
  refine ⟨?_, ?_⟩
  · rw [hmap_eq, densityEssSup_map_const_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin'
  · rw [hmap_eq, densityMax_map_const_mul, abs_of_pos hc_pos]
    have hmul := mul_le_mul_of_nonneg_left hmax' (inv_nonneg.mpr hc_pos.le)
    refine hmul.trans_eq ?_
    rw [hB1']
    have hrad : c * Real.sqrt (1 + A1⁻¹ * B1) = Real.sqrt (A1 + B1) := by
      calc c * Real.sqrt (1 + A1⁻¹ * B1)
          = Real.sqrt A1 * Real.sqrt (1 + A1⁻¹ * B1) := rfl
        _ = Real.sqrt (A1 * (1 + A1⁻¹ * B1)) := (Real.sqrt_mul hA1_pos.le _).symm
        _ = Real.sqrt (A1 + B1) := by congr 1; field_simp
    have hden1 : Real.sqrt (1 + A1⁻¹ * B1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    rw [← hrad]
    field_simp

end Papers.«arxiv_2012_10747»
