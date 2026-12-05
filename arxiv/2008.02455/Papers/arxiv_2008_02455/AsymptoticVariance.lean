module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2008_02455.GeneralIMH

/-!
# Asymptotic Variance Comparison Between IMH and Rejection Sampling

Formalization of Section 5.1 (`\label{sec: connections}`, Eq. 5.2
`\label{eqn: asymptotic variance imh}`) of Guanyang Wang, *Exact Convergence Analysis of the
Independent Metropolis-Hastings Algorithms* (`arXiv:2008.02455` v6), under standard Lean axioms.

## Main declarations

- **Rejection sampler acceptance probability and asymptotic variance**:
  `Papers.arxiv_2008_02455.rejAcceptProb_eq_inv`,
  `Papers.arxiv_2008_02455.rejAcceptProb_eq_inv_imhWeightSup`,
  `Papers.arxiv_2008_02455.rejAsympVar`.
- **IMH asymptotic variance via Tan (2006, p. 751) and two-sided comparison (Eq. 5.2)**:
  `Papers.arxiv_2008_02455.imhAsympVar`,
  `Papers.arxiv_2008_02455.measurable_imhRejProb`,
  `Papers.arxiv_2008_02455.imhAsympVar_bounds`,
  `Papers.arxiv_2008_02455.imhAsympVar_le_two_mul_rejAsympVar`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455` v6):
- Section 5.1, rejection sampler per-trial acceptance probability (`1 / w⋆`):
  `rejAcceptProb_eq_inv`, `rejAcceptProb_eq_inv_imhWeightSup`.
- Section 5.1, asymptotic variance of the rejection sampler (`w⋆ * Var_π(h)`): `rejAsympVar`.
- Section 5.1, Tan (2006, p. 751) formula for the IMH asymptotic variance: `imhAsympVar`.
- Section 5.1, Eq. 5.2 (`\label{eqn: asymptotic variance imh}`):
  `imhAsympVar_bounds`, `imhAsympVar_le_two_mul_rejAsympVar`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

section AsymptoticVariance

variable {E : Type*} [MeasurableSpace E]

/-- Per-trial acceptance probability of a rejection sampler with enveloping constant `M > 0`:
$\int_E \frac{\pi(x)}{M p(x)} p(x) \, d\nu(x) = 1 / M$. -/
theorem rejAcceptProb_eq_inv (ν : Measure E) {πDens pDens : E → ℝ} {M : ℝ}
    (hπ : Measurable πDens) (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_pos : ∀ y, 0 < pDens y) (hM : 0 < M) :
    ∫ y, (πDens y / (M * pDens y)) * pDens y ∂ν = 1 / M := by
  have hrew : (fun y ↦ (πDens y / (M * pDens y)) * pDens y) = fun y ↦ (1 / M) * πDens y := by
    ext y
    field_simp [(hp_pos y).ne', hM.ne']
  rw [hrew, integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hπ_nn) hπ.aestronglyMeasurable,
    hπ_int, ENNReal.toReal_one, mul_one]

/-- Per-trial acceptance probability of the optimal rejection sampler with enveloping constant
`w⋆ = imhWeightSup πDens pDens` (Section 5.1):
$\int_E \frac{\pi(x)}{w^\star p(x)} p(x) \, d\nu(x) = 1 / w^\star$. -/
theorem rejAcceptProb_eq_inv_imhWeightSup (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_pos : ∀ y, 0 < pDens y)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) :
    ∫ y, (πDens y / (imhWeightSup πDens pDens * pDens y)) * pDens y ∂ν =
      1 / imhWeightSup πDens pDens := by
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn (fun y ↦ (hp_pos y).le)
      (fun y hy ↦ (ne_of_gt (hp_pos y) hy).elim) hbdd
  exact rejAcceptProb_eq_inv ν hπ hπ_int hπ_nn hp_pos (zero_lt_one.trans_le hw_ge)

/-- Asymptotic variance $\sigma^2(\hat{\mu}_{\mathrm{rej}}) = w^\star \operatorname{Var}_\pi(h)$
of the rejection sampler estimator (Section 5.1). -/
noncomputable def rejAsympVar (π : Measure E) (wStar : ℝ) (h : E → ℝ) : ℝ :=
  wStar * ProbabilityTheory.variance h π

/-- Definitional unfolding of `Papers.arxiv_2008_02455.rejAsympVar`. -/
theorem rejAsympVar_def (π : Measure E) (wStar : ℝ) (h : E → ℝ) :
    rejAsympVar π wStar h = wStar * ProbabilityTheory.variance h π := rfl

/-- Asymptotic variance of the IMH estimator via the Tan (2006, p. 751) formula (Section 5.1):
$\sigma^2(\hat{\mu}_{\mathrm{IMH}}) =
\int_E (h(x) - \mathbb{E}_\pi[h])^2 \frac{1 + R(x)}{1 - R(x)} \, d\pi(x)$. -/
noncomputable def imhAsympVar (ν : Measure E) [SFinite ν] (πDens pDens h : E → ℝ) : ℝ :=
  ∫ x, (h x - ∫ y, h y ∂(imhTarget ν πDens)) ^ 2 *
    ((1 + imhRejProb ν πDens pDens x) / (1 - imhRejProb ν πDens pDens x))
    ∂(imhTarget ν πDens)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhAsympVar`. -/
theorem imhAsympVar_def (ν : Measure E) [SFinite ν] (πDens pDens h : E → ℝ) :
    imhAsympVar ν πDens pDens h =
      ∫ x, (h x - ∫ y, h y ∂(imhTarget ν πDens)) ^ 2 *
        ((1 + imhRejProb ν πDens pDens x) / (1 - imhRejProb ν πDens pDens x))
        ∂(imhTarget ν πDens) := rfl

/-- Measurability of the IMH rejection probability `imhRejProb ν πDens pDens`. -/
theorem measurable_imhRejProb (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    Measurable (imhRejProb ν πDens pDens) := by
  have hq : Measurable (Function.uncurry fun (_ : E) (y : E) ↦ ENNReal.ofReal (pDens y)) :=
    (ENNReal.measurable_ofReal.comp hp).comp measurable_snd
  have : IsMarkovKernel (proposalDensityKernel ν fun _ y ↦ ENNReal.ofReal (pDens y)) :=
    isMarkovKernel_proposalDensityKernel ν hq (fun _ ↦ hp_int)
  have hα : Measurable (Function.uncurry
      (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)))) :=
    measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ) hq
  exact ENNReal.measurable_toReal.comp (measurable_acceptRejectRejectionProb _ hα)

/-- Two-sided asymptotic variance bounds for the IMH estimator (Section 5.1, Eq. 5.2,
`\label{eqn: asymptotic variance imh}`):
$\operatorname{Var}_\pi(h) \le \sigma^2(\hat{\mu}_{\mathrm{IMH}}) \le
(2 w^\star - 1) \operatorname{Var}_\pi(h)$. -/
theorem imhAsympVar_bounds (ν : Measure E) [SigmaFinite ν] {πDens pDens h : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (hh : MemLp h 2 (imhTarget ν πDens)) :
    ProbabilityTheory.variance h (imhTarget ν πDens) ≤ imhAsympVar ν πDens pDens h ∧
      imhAsympVar ν πDens pDens h ≤
        (2 * imhWeightSup πDens pDens - 1) *
          ProbabilityTheory.variance h (imhTarget ν πDens) := by
  set π := imhTarget ν πDens
  set wStar := imhWeightSup πDens pDens
  have : IsProbabilityMeasure π := isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hw_ge : 1 ≤ wStar := one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hw_pos : 0 < wStar := zero_lt_one.trans_le hw_ge
  have hR_meas : Measurable (imhRejProb ν πDens pDens) := measurable_imhRejProb ν hπ hp hp_int
  let f : E → ℝ := fun x ↦ (h x - ∫ y, h y ∂π) ^ 2
  let g : E → ℝ := fun x ↦
    (1 + imhRejProb ν πDens pDens x) / (1 - imhRejProb ν πDens pDens x)
  have hf_int : Integrable f π := (hh.sub (memLp_const (∫ y, h y ∂π))).integrable_sq
  have hg_meas : Measurable g :=
    (measurable_const.add hR_meas).div (measurable_const.sub hR_meas)
  have hg_ge_one : ∀ x : E, 1 ≤ g x := fun x ↦ by
    have hR_nn : 0 ≤ imhRejProb ν πDens pDens x := imhRejProb_nonneg ν πDens pDens x
    have hR_lt : imhRejProb ν πDens pDens x < 1 :=
      imhRejProb_lt_one ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd x
    dsimp only [g]
    rw [one_le_div (sub_pos.mpr hR_lt)]
    linarith
  have hg_le : ∀ x : E, g x ≤ 2 * wStar - 1 := fun x ↦ by
    have hR_le : imhRejProb ν πDens pDens x ≤ 1 - 1 / wStar :=
      imhRejProb_le_one_sub_inv_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd x
    have h1sub_ge : 1 / wStar ≤ 1 - imhRejProb ν πDens pDens x := by linarith
    have h1sub_pos : 0 < 1 - imhRejProb ν πDens pDens x :=
      (div_pos zero_lt_one hw_pos).trans_le h1sub_ge
    have hw_mul : 1 ≤ wStar * (1 - imhRejProb ν πDens pDens x) := by
      have h := mul_le_mul_of_nonneg_left h1sub_ge hw_pos.le
      rwa [mul_one_div_cancel hw_pos.ne'] at h
    dsimp only [g]
    rw [div_le_iff₀ h1sub_pos]
    nlinarith
  have hfg_int : Integrable (fun x ↦ f x * g x) π := by
    refine Integrable.mono' (hf_int.const_mul (2 * wStar - 1))
      (hf_int.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hg_nn : 0 ≤ g x := zero_le_one.trans (hg_ge_one x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hg_nn)]
    calc f x * g x
      _ ≤ f x * (2 * wStar - 1) := mul_le_mul_of_nonneg_left (hg_le x) (sq_nonneg _)
      _ = (2 * wStar - 1) * f x := mul_comm _ _
  have hvar : ProbabilityTheory.variance h π = ∫ x, f x ∂π :=
    ProbabilityTheory.variance_eq_integral hh.aemeasurable
  rw [hvar, imhAsympVar_def]
  refine ⟨?_, ?_⟩
  · exact integral_mono hf_int hfg_int fun x ↦ le_mul_of_one_le_right (sq_nonneg _) (hg_ge_one x)
  · rw [← integral_const_mul]
    exact integral_mono hfg_int (hf_int.const_mul (2 * wStar - 1)) fun x ↦ by
      calc f x * g x
        _ ≤ f x * (2 * wStar - 1) := mul_le_mul_of_nonneg_left (hg_le x) (sq_nonneg _)
        _ = (2 * wStar - 1) * f x := mul_comm _ _

/-- Efficiency comparison with the optimal rejection sampler (Section 5.1):
$\sigma^2(\hat{\mu}_{\mathrm{IMH}}) \le 2 \sigma^2(\hat{\mu}_{\mathrm{rej}})$. -/
theorem imhAsympVar_le_two_mul_rejAsympVar (ν : Measure E) [SigmaFinite ν]
    {πDens pDens h : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (hh : MemLp h 2 (imhTarget ν πDens)) :
    imhAsympVar ν πDens pDens h ≤
      2 * rejAsympVar (imhTarget ν πDens) (imhWeightSup πDens pDens) h := by
  have hub := (imhAsympVar_bounds ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd hh).2
  have hv_nn : 0 ≤ ProbabilityTheory.variance h (imhTarget ν πDens) :=
    ProbabilityTheory.variance_nonneg h (imhTarget ν πDens)
  rw [rejAsympVar_def]
  nlinarith

end AsymptoticVariance

end Papers.arxiv_2008_02455
