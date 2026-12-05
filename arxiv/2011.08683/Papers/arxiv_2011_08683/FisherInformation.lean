module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Precious Ugo Abara, Sandra Hirche, "Fisher
   Information of a Family of Generalized Normal Distributions", arXiv:2011.08683 (v1),
   https://arxiv.org/abs/2011.08683. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08683.Preliminaries

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log-Likelihood Derivatives, Moment Reduction, and Second-Derivative Fisher Information

Formalizes the direct log-likelihood calculus, integral-differentiation regularity justification,
and moment-reduction proof of Section III of Precious Ugo Abara and Sandra Hirche, *Fisher
Information of a Family of Generalized Normal Distributions* (`arXiv:2011.08683v1`), stated on
canonical `TauCeti` generalized normal carriers `TauCeti.Probability.generalizedNormalPDFReal` and
`TauCeti.Probability.generalizedNormalMeasure`:

- **Log-likelihood and score derivatives (Eq. (5))**: explicit expansion of
  $\log f(x, \theta)$ and its first and second partial derivatives with respect to $\theta > 0$ for
  `TauCeti.Probability.generalizedNormalPDFReal 0 \theta \beta x`.
- **Dominated-convergence regularity justification**: proves first- and second-order parametric
  differentiation under the integral sign for $t \mapsto \int f(x, t)\,\mathrm{d}x$ and derives
  $\mathbb{E}[\partial_\theta \log f(X, \theta)] = 0$ and
  $\mathrm{Var}(\partial_\theta \log f(X, \theta)) =
  \mathbb{E}[(\partial_\theta \log f(X, \theta))^2] =
  -\mathbb{E}[\partial_\theta^2 \log f(X, \theta)]$ directly from the Section I integral identities
  Eqs. (1) and (2).
- **Expected negative second derivative and $\beta$-th moment (Eqs. (6)–(7))**: expectation of
  $-\partial_\theta^2 \log f(X, \theta)$ in terms of $\mathbb{E}[|X|^\beta]$, together with the
  even-shape reduction $\mathbb{E}[|X|^{2n}] = \mathbb{E}[X^{2n}] =
  \theta^{2n} \frac{\Gamma((2n + 1)/(2n))}{\Gamma(1/(2n))} = \frac{\theta^{2n}}{2n}$ via
  `integral_pow_generalizedNormalMeasure_zero` and `Gamma_add_one_div_eq_multiFactorial`
  (`Nat.multiFactorial_one`) as well as the general identity
  $\mathbb{E}[|X|^\beta] = \frac{\theta^\beta}{\beta}$ for all $\beta > 0$.
- **Theorem 1 in second-derivative and score-variance forms**:
  1. Negative expected second derivative
     $-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)] = \frac{\beta}{\theta^2}$ (for even integer
     shape $\beta = 2n$ with $n > 0$ and for general real $\beta > 0$, in both measure and
     `ProbabilityTheory.HasLaw` random-variable forms);
  2. Score second moment and variance
     $\mathbb{E}[(\partial_\theta \log f(X, \theta))^2] =
     \mathrm{Var}(\partial_\theta \log f(X, \theta)) = \frac{\beta}{\theta^2}$ (in both measure
     and `ProbabilityTheory.HasLaw` random-variable forms).

## Main declarations

- `Papers.arxiv_2011_08683.log_generalizedNormalPDFReal_zero_eq`,
  `Papers.arxiv_2011_08683.hasDerivAt_log_generalizedNormalPDFReal_zero`,
  `Papers.arxiv_2011_08683.score_intermediate_form_eq`,
  `Papers.arxiv_2011_08683.logDensityScore_generalizedNormalPDFReal_zero`,
  `Papers.arxiv_2011_08683.hasDerivAt_logDensityScore_generalizedNormalPDFReal_zero`,
  `Papers.arxiv_2011_08683.secondDeriv_intermediate_form_eq`,
  `Papers.arxiv_2011_08683.logDensitySecondDeriv_generalizedNormalPDFReal_zero`.
- `Papers.arxiv_2011_08683.hasDerivAt_integral_generalizedNormalPDFReal_zero`,
  `Papers.arxiv_2011_08683.hasDerivAt_integral_deriv_generalizedNormalPDFReal_zero`,
  `Papers.arxiv_2011_08683.integral_logDensityScore_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integral_sq_logDensityScore_eq_neg_integral_logDensitySecondDeriv`,
  `Papers.arxiv_2011_08683.variance_logDensityScore_generalizedNormalMeasure_zero`.
- `Papers.arxiv_2011_08683.integral_abs_rpow_self_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.integral_abs_pow_two_mul_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.neg_integral_logDensitySecondDeriv_eq_expectation`,
  `Papers.arxiv_2011_08683.neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero_even`,
  `Papers.arxiv_2011_08683.neg_integral_logDensitySecondDeriv_of_hasLaw_even`,
  `Papers.arxiv_2011_08683.neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.neg_integral_logDensitySecondDeriv_of_hasLaw`,
  `Papers.arxiv_2011_08683.integral_sq_logDensityScore_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.variance_logDensityScore_of_hasLaw_even`,
  `Papers.arxiv_2011_08683.variance_logDensityScore_of_hasLaw`.

## Source correspondence

- `fisher.tex` (`arXiv:2011.08683v1`):
  - Log-likelihood equation (lines 193–195): `log_generalizedNormalPDFReal_zero_eq`.
  - First derivative equation (lines 196–199): `hasDerivAt_log_generalizedNormalPDFReal_zero`,
    `score_intermediate_form_eq`, `logDensityScore_generalizedNormalPDFReal_zero`.
  - Eq. (5) (lines 200–204):
    `hasDerivAt_logDensityScore_generalizedNormalPDFReal_zero`,
    `secondDeriv_intermediate_form_eq`, `logDensitySecondDeriv_generalizedNormalPDFReal_zero`.
  - Section I $\to$ Section III integral differentiation (Eqs. (1)–(2), line 192):
    `hasDerivAt_integral_generalizedNormalPDFReal_zero`,
    `hasDerivAt_integral_deriv_generalizedNormalPDFReal_zero`,
    `integral_logDensityScore_generalizedNormalMeasure_zero`,
    `integral_sq_logDensityScore_eq_neg_integral_logDensitySecondDeriv`,
    `variance_logDensityScore_generalizedNormalMeasure_zero`.
  - Eq. (6) (lines 205–209):
    `neg_integral_logDensitySecondDeriv_eq_expectation`.
  - Eq. (7) (lines 210–215):
    `integral_abs_pow_two_mul_generalizedNormalMeasure_zero`,
    `integral_abs_rpow_self_generalizedNormalMeasure_zero`.
  - Theorem 1 (lines 185–190, 216–219):
    `neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero_even`,
    `neg_integral_logDensitySecondDeriv_of_hasLaw_even`,
    `neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero`,
    `neg_integral_logDensitySecondDeriv_of_hasLaw`,
    `integral_sq_logDensityScore_generalizedNormalMeasure_zero`,
    `variance_logDensityScore_of_hasLaw_even`,
    `variance_logDensityScore_of_hasLaw`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2011_08683

/-! ### Log-Likelihood and Parameter Derivatives -/

section LogLikelihoodDerivatives

/-- Log-likelihood expansion for the zero-mean generalized normal density: for $\theta > 0$ and
$\beta > 0$,
$\log f(x, \theta) =
\log(\beta / 2) - \log \theta - \log \Gamma(1/\beta) - |x|^\beta / \theta^\beta$. -/
theorem log_generalizedNormalPDFReal_zero_eq {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (x : ℝ) :
    Real.log (generalizedNormalPDFReal 0 θ β x) =
      Real.log (β / 2) - Real.log θ - Real.log (Real.Gamma (1 / β)) - |x| ^ β / θ ^ β := by
  have hΓ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have hconst : 0 < β / (2 * θ * Real.Gamma (1 / β)) := by positivity
  have hrewrite : β / (2 * θ * Real.Gamma (1 / β)) = (β / 2) / θ / Real.Gamma (1 / β) := by ring
  rw [generalizedNormalPDFReal_zero_eq hθ hβ, Real.log_mul hconst.ne' (Real.exp_pos _).ne',
    Real.log_exp, hrewrite, Real.log_div (by positivity) hΓ.ne',
    Real.log_div (by positivity) hθ.ne']
  ring

/-- Derivative of the inverse power function $t \mapsto c / t^\beta$ at $\theta > 0$. -/
theorem hasDerivAt_inv_rpow_const {θ β : ℝ} (hθ : 0 < θ) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c / t ^ β) (-(β * c / θ ^ (β + 1))) θ := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ c * t ^ (-β)) (c * (-β * θ ^ (-β - 1))) θ :=
    (Real.hasDerivAt_rpow_const (p := -β) (Or.inl hθ.ne')).const_mul c
  have heq : (fun t : ℝ ↦ c * t ^ (-β)) =ᶠ[𝓝 θ] fun t : ℝ ↦ c / t ^ β := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  refine (hrpow.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [show -β - 1 = -(β + 1) by ring, Real.rpow_neg hθ.le]
  ring

/-- First partial derivative of the log-likelihood $\theta \mapsto \log f(x, \theta)$ at
$\theta > 0$ and $\beta > 0$:
$\frac{\partial}{\partial \theta} \log f(x, \theta) =
-\frac{1}{\theta} + \frac{\beta |x|^\beta}{\theta^{\beta + 1}}$. -/
theorem hasDerivAt_log_generalizedNormalPDFReal_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (generalizedNormalPDFReal 0 t β x))
      (-1 / θ + β * |x| ^ β / θ ^ (β + 1)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (β / 2) - Real.log t - Real.log (Real.Gamma (1 / β)))
      (-1 / θ) θ := by
    have hlog := Real.hasDerivAt_log hθ.ne'
    convert ((hasDerivAt_const θ (Real.log (β / 2))).sub hlog).sub_const
      (Real.log (Real.Gamma (1 / β))) using 1
    ring
  have h2 := hasDerivAt_inv_rpow_const (β := β) hθ (|x| ^ β)
  have hsub : HasDerivAt
      (fun t : ℝ ↦ Real.log (β / 2) - Real.log t - Real.log (Real.Gamma (1 / β)) - |x| ^ β / t ^ β)
      (-1 / θ + β * |x| ^ β / θ ^ (β + 1)) θ := by
    convert h1.sub h2 using 1
    ring
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hθ] with t ht
  exact log_generalizedNormalPDFReal_zero_eq ht hβ x

/-- Algebraic equivalence between the quotient-rule and simplified forms of the score:
$-\frac{1}{\theta} + \frac{\beta \theta^{\beta - 1}}{\theta^{2\beta}} |x|^\beta =
-\frac{1}{\theta} + \frac{\beta |x|^\beta}{\theta^{\beta + 1}}$. -/
theorem score_intermediate_form_eq {θ β : ℝ} (hθ : 0 < θ) (x : ℝ) :
    -1 / θ + β * θ ^ (β - 1) / θ ^ (2 * β) * |x| ^ β =
      -1 / θ + β * |x| ^ β / θ ^ (β + 1) := by
  have hpow : θ ^ (2 * β) = θ ^ (β - 1) * θ ^ (β + 1) := by
    rw [← Real.rpow_add hθ]
    congr 1; ring
  have hne1 : θ ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hθ (β - 1)).ne'
  have hne2 : θ ^ (β + 1) ≠ 0 := (Real.rpow_pos_of_pos hθ (β + 1)).ne'
  rw [hpow]
  field_simp [hθ.ne', hne1, hne2]

/-- Pointwise score `logDensityScore` of the zero-mean generalized normal density at $\theta > 0$
and $\beta > 0$. -/
theorem logDensityScore_generalizedNormalPDFReal_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : ℝ) :
    logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ =
      -1 / θ + β * |x| ^ β / θ ^ (β + 1) := by
  rw [logDensityScore_def]
  exact (hasDerivAt_log_generalizedNormalPDFReal_zero hθ hβ x).deriv

/-- Second partial derivative of the log-likelihood $\theta \mapsto \log f(x, \theta)$ at
$\theta > 0$ and $\beta > 0$:
$\frac{\partial^2}{\partial \theta^2} \log f(x, \theta) =
\frac{1}{\theta^2} - \frac{\beta(\beta + 1)|x|^\beta}{\theta^{\beta + 2}}$. -/
theorem hasDerivAt_logDensityScore_generalizedNormalPDFReal_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x)
      (1 / θ ^ 2 - β * (β + 1) * |x| ^ β / θ ^ (β + 2)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / θ ^ 2) θ := by
    have hinv := hasDerivAt_inv hθ.ne'
    convert hinv.const_mul (-1 : ℝ) using 1
    · ext t; ring
    · ring
  have h2 := hasDerivAt_inv_rpow_const (β := β + 1) hθ (β * |x| ^ β)
  have hadd : HasDerivAt (fun t : ℝ ↦ -1 / t + β * |x| ^ β / t ^ (β + 1))
      (1 / θ ^ 2 - β * (β + 1) * |x| ^ β / θ ^ (β + 2)) θ := by
    convert h1.add h2 using 1
    rw [show β + 1 + 1 = β + 2 by ring]
    ring
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hθ] with t ht
  exact logDensityScore_generalizedNormalPDFReal_zero ht hβ x

/-- Algebraic equivalence between the quotient-rule and simplified forms of the second
$\theta$-derivative of the log-likelihood:
$\frac{1}{\theta^2} - \frac{\beta(\beta + 1)\theta^\beta}{\theta^{2\beta + 2}} |x|^\beta =
\frac{1}{\theta^2} - \frac{\beta(\beta + 1)|x|^\beta}{\theta^{\beta + 2}}$. -/
theorem secondDeriv_intermediate_form_eq {θ β : ℝ} (hθ : 0 < θ) (x : ℝ) :
    1 / θ ^ 2 - β * (β + 1) * θ ^ β / θ ^ (2 * β + 2) * |x| ^ β =
      1 / θ ^ 2 - β * (β + 1) * |x| ^ β / θ ^ (β + 2) := by
  have hpow : θ ^ (2 * β + 2) = θ ^ β * θ ^ (β + 2) := by
    rw [← Real.rpow_add hθ]
    congr 1; ring
  have hne1 : θ ^ β ≠ 0 := (Real.rpow_pos_of_pos hθ β).ne'
  have hne2 : θ ^ (β + 2) ≠ 0 := (Real.rpow_pos_of_pos hθ (β + 2)).ne'
  rw [hpow]
  field_simp [hθ.ne', hne1, hne2]

/-- Pointwise second derivative `logDensitySecondDeriv` of the zero-mean generalized normal
log-density at $\theta > 0$ and $\beta > 0$. -/
theorem logDensitySecondDeriv_generalizedNormalPDFReal_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (x : ℝ) :
    logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ =
      1 / θ ^ 2 - β * (β + 1) * |x| ^ β / θ ^ (β + 2) := by
  rw [logDensitySecondDeriv_def]
  have hfun : (fun t ↦ deriv (fun s ↦ Real.log (generalizedNormalPDFReal 0 s β x)) t) =
      logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x :=
    funext fun t ↦
      (logDensityScore_def (fun y t ↦ generalizedNormalPDFReal 0 t β y) x t).symm
  rw [hfun]
  exact (hasDerivAt_logDensityScore_generalizedNormalPDFReal_zero hθ hβ x).deriv

end LogLikelihoodDerivatives

/-! ### Differentiation Under the Integral Sign and Section I Regularity Verification -/

section IntegralRegularity

private lemma hasDerivAt_generalizedNormalPDFReal_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : ℝ) :
    HasDerivAt (fun t ↦ generalizedNormalPDFReal 0 t β x)
      (logDensityScore (fun y s ↦ generalizedNormalPDFReal 0 s β y) x θ *
        generalizedNormalPDFReal 0 θ β x) θ := by
  have hexp := (hasDerivAt_log_generalizedNormalPDFReal_zero hθ hβ x).exp
  rw [Real.exp_log (generalizedNormalPDFReal_pos hθ hβ 0 x), mul_comm,
    ← logDensityScore_generalizedNormalPDFReal_zero hθ hβ x] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hθ] with t ht
  exact (Real.exp_log (generalizedNormalPDFReal_pos ht hβ 0 x)).symm

private lemma hasDerivAt_deriv_generalizedNormalPDFReal_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : ℝ) :
    HasDerivAt (deriv (fun s ↦ generalizedNormalPDFReal 0 s β x))
      ((logDensitySecondDeriv (fun y s ↦ generalizedNormalPDFReal 0 s β y) x θ +
        logDensityScore (fun y s ↦ generalizedNormalPDFReal 0 s β y) x θ ^ 2) *
          generalizedNormalPDFReal 0 θ β x) θ := by
  have hprod := (hasDerivAt_logDensityScore_generalizedNormalPDFReal_zero hθ hβ x).mul
    (hasDerivAt_generalizedNormalPDFReal_zero hθ hβ x)
  have heq : deriv (fun s ↦ generalizedNormalPDFReal 0 s β x) =ᶠ[𝓝 θ]
      fun t ↦ logDensityScore (fun y s ↦ generalizedNormalPDFReal 0 s β y) x t *
        generalizedNormalPDFReal 0 t β x := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact (hasDerivAt_generalizedNormalPDFReal_zero ht hβ x).deriv
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [logDensitySecondDeriv_generalizedNormalPDFReal_zero hθ hβ x]
  ring

private lemma generalizedNormalPDFReal_zero_le_four_mul {θ β t : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (ht : t ∈ Ioo (θ / 2) (2 * θ)) (x : ℝ) :
    generalizedNormalPDFReal 0 t β x ≤ 4 * generalizedNormalPDFReal 0 (2 * θ) β x := by
  have ht_pos : 0 < t := lt_trans (half_pos hθ) ht.1
  have h2θ_pos : 0 < 2 * θ := by linarith
  have hΓ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)
  have hpref : β / (2 * t * Real.Gamma (1 / β)) ≤
      4 * (β / (2 * (2 * θ) * Real.Gamma (1 / β))) := by
    have h1 : β / (2 * t * Real.Gamma (1 / β)) ≤
        β / (2 * (θ / 2) * Real.Gamma (1 / β)) :=
      div_le_div_of_nonneg_left hβ.le (by positivity) (by nlinarith [ht.1, hΓ])
    have h2 : β / (2 * (θ / 2) * Real.Gamma (1 / β)) =
        4 * (β / (2 * (2 * θ) * Real.Gamma (1 / β))) := by
      field_simp [hθ.ne', hΓ.ne']
      ring
    linarith
  have hexp : Real.exp (-|x| ^ β / t ^ β) ≤ Real.exp (-|x| ^ β / (2 * θ) ^ β) := by
    refine Real.exp_le_exp.mpr ?_
    have hrpow : t ^ β ≤ (2 * θ) ^ β := Real.rpow_le_rpow ht_pos.le ht.2.le hβ.le
    have hdiv : |x| ^ β / (2 * θ) ^ β ≤ |x| ^ β / t ^ β :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) β)
        (Real.rpow_pos_of_pos ht_pos β) hrpow
    simpa only [neg_div] using neg_le_neg hdiv
  rw [generalizedNormalPDFReal_zero_eq ht_pos hβ, generalizedNormalPDFReal_zero_eq h2θ_pos hβ]
  calc (β / (2 * t * Real.Gamma (1 / β))) * Real.exp (-|x| ^ β / t ^ β)
      ≤ (4 * (β / (2 * (2 * θ) * Real.Gamma (1 / β)))) * Real.exp (-|x| ^ β / (2 * θ) ^ β) :=
        mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
    _ = 4 * (β / (2 * (2 * θ) * Real.Gamma (1 / β)) * Real.exp (-|x| ^ β / (2 * θ) ^ β)) := by
        ring

private lemma integrable_generalizedNormalPDFReal_zero_mul_linear {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (c0 c1 c2 : ℝ) :
    Integrable (fun x : ℝ ↦ generalizedNormalPDFReal 0 (2 * θ) β x *
      (c0 + c1 * |x| ^ β + c2 * |x| ^ (2 * β))) volume := by
  have h2θ : 0 < 2 * θ := by linarith
  have := isProbabilityMeasure_generalizedNormalMeasure h2θ hβ 0
  have hint1 : Integrable (fun x : ℝ ↦ |x| ^ β) (generalizedNormalMeasure 0 (2 * θ) β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff h2θ hβ).mpr (by linarith)
  have hint2 : Integrable (fun x : ℝ ↦ |x| ^ (2 * β)) (generalizedNormalMeasure 0 (2 * θ) β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff h2θ hβ).mpr (by linarith)
  have hint_g : Integrable (fun x : ℝ ↦ c0 + c1 * |x| ^ β + c2 * |x| ^ (2 * β))
      (generalizedNormalMeasure 0 (2 * θ) β) :=
    ((integrable_const c0).add (hint1.const_mul c1)).add (hint2.const_mul c2)
  rw [integrable_generalizedNormalMeasure_iff] at hint_g
  simpa only [smul_eq_mul] using hint_g

private lemma norm_deriv_generalizedNormalPDFReal_zero_le {θ β t : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (ht : t ∈ Ioo (θ / 2) (2 * θ)) (x : ℝ) :
    ‖deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) t‖ ≤
      generalizedNormalPDFReal 0 (2 * θ) β x *
        (8 / θ + 4 * β / (θ / 2) ^ (β + 1) * |x| ^ β + 0 * |x| ^ (2 * β)) := by
  have ht_pos : 0 < t := lt_trans (half_pos hθ) ht.1
  have hderiv := (hasDerivAt_generalizedNormalPDFReal_zero ht_pos hβ x).deriv
  rw [hderiv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (generalizedNormalPDFReal_nonneg 0 t β x),
    logDensityScore_generalizedNormalPDFReal_zero ht_pos hβ x]
  have hscore_le : |-1 / t + β * |x| ^ β / t ^ (β + 1)| ≤
      2 / θ + β / (θ / 2) ^ (β + 1) * |x| ^ β := by
    have h1 : |-1 / t| = 1 / t := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos ht_pos]
    have h2 : |β * |x| ^ β / t ^ (β + 1)| = β * |x| ^ β / t ^ (β + 1) :=
      abs_of_nonneg (by positivity)
    have h1_le : 1 / t ≤ 2 / θ := by
      rw [div_le_div_iff₀ ht_pos hθ]
      linarith [ht.1]
    have hpow_le : (θ / 2) ^ (β + 1) ≤ t ^ (β + 1) :=
      Real.rpow_le_rpow (half_pos hθ).le ht.1.le (by linarith)
    have h2_le : β * |x| ^ β / t ^ (β + 1) ≤ β / (θ / 2) ^ (β + 1) * |x| ^ β := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hβ.le (Real.rpow_pos_of_pos (half_pos hθ) (β + 1)) hpow_le)
        (Real.rpow_nonneg (abs_nonneg x) β)
    exact (abs_add_le _ _).trans (by rw [h1, h2]; exact add_le_add h1_le h2_le)
  have hf_le := generalizedNormalPDFReal_zero_le_four_mul hθ hβ ht x
  calc |-1 / t + β * |x| ^ β / t ^ (β + 1)| * generalizedNormalPDFReal 0 t β x
      ≤ (2 / θ + β / (θ / 2) ^ (β + 1) * |x| ^ β) *
          (4 * generalizedNormalPDFReal 0 (2 * θ) β x) :=
        mul_le_mul hscore_le hf_le (generalizedNormalPDFReal_nonneg 0 t β x) (by positivity)
    _ = generalizedNormalPDFReal 0 (2 * θ) β x *
          (8 / θ + 4 * β / (θ / 2) ^ (β + 1) * |x| ^ β + 0 * |x| ^ (2 * β)) := by
        ring

private lemma norm_secondDeriv_generalizedNormalPDFReal_zero_le {θ β t : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (ht : t ∈ Ioo (θ / 2) (2 * θ)) (x : ℝ) :
    ‖deriv (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x)) t‖ ≤
      generalizedNormalPDFReal 0 (2 * θ) β x *
        (48 / θ ^ 2 + 4 * β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
          8 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β)) := by
  have ht_pos : 0 < t := lt_trans (half_pos hθ) ht.1
  have hd2 := (hasDerivAt_deriv_generalizedNormalPDFReal_zero ht_pos hβ x).deriv
  rw [hd2, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (generalizedNormalPDFReal_nonneg 0 t β x),
    logDensitySecondDeriv_generalizedNormalPDFReal_zero ht_pos hβ x,
    logDensityScore_generalizedNormalPDFReal_zero ht_pos hβ x]
  have hinv_le : 1 / t ≤ 2 / θ := by
    rw [div_le_div_iff₀ ht_pos hθ]
    linarith [ht.1]
  have hinv2_le : 1 / t ^ 2 ≤ 4 / θ ^ 2 := by
    have hsq : (1 / t) ^ 2 ≤ (2 / θ) ^ 2 :=
      sq_le_sq'
        (by linarith [show (0 : ℝ) < 1 / t by positivity, show (0 : ℝ) < 2 / θ by positivity])
        hinv_le
    rw [div_pow, one_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    exact hsq
  have hpow1_le : (θ / 2) ^ (β + 2) ≤ t ^ (β + 2) :=
    Real.rpow_le_rpow (half_pos hθ).le ht.1.le (by linarith)
  have hpow2_le : (θ / 2) ^ (2 * β + 2) ≤ t ^ (2 * β + 2) :=
    Real.rpow_le_rpow (half_pos hθ).le ht.1.le (by linarith)
  have hrpow_sq : (|x| ^ β) ^ 2 = |x| ^ (2 * β) := by
    rw [← Real.rpow_natCast (|x| ^ β) 2, ← Real.rpow_mul (abs_nonneg x), Nat.cast_ofNat,
      mul_comm]
  have htpow_sq : (t ^ (β + 1)) ^ 2 = t ^ (2 * β + 2) := by
    rw [← Real.rpow_natCast (t ^ (β + 1)) 2, ← Real.rpow_mul ht_pos.le, Nat.cast_ofNat]
    congr 1; ring
  have hsq_le : (-1 / t + β * |x| ^ β / t ^ (β + 1)) ^ 2 ≤
      8 / θ ^ 2 + 2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β) := by
    have h2ab : (-1 / t + β * |x| ^ β / t ^ (β + 1)) ^ 2 ≤
        2 * ((-1 / t) ^ 2 + (β * |x| ^ β / t ^ (β + 1)) ^ 2) := by
      nlinarith [sq_nonneg (-1 / t - β * |x| ^ β / t ^ (β + 1))]
    have hterm1 : 2 * (-1 / t) ^ 2 ≤ 8 / θ ^ 2 := by
      calc 2 * (-1 / t) ^ 2 = 2 * (1 / t ^ 2) := by ring
        _ ≤ 2 * (4 / θ ^ 2) := by gcongr
        _ = 8 / θ ^ 2 := by ring
    have hterm2 : 2 * (β * |x| ^ β / t ^ (β + 1)) ^ 2 ≤
        2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β) := by
      calc 2 * (β * |x| ^ β / t ^ (β + 1)) ^ 2
          = 2 * β ^ 2 / t ^ (2 * β + 2) * |x| ^ (2 * β) := by
            rw [div_pow, mul_pow, hrpow_sq, htpow_sq]; ring
        _ ≤ 2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β) := by
            gcongr
    exact h2ab.trans (by rw [mul_add]; exact add_le_add hterm1 hterm2)
  have hd2_abs : |1 / t ^ 2 - β * (β + 1) * |x| ^ β / t ^ (β + 2)| ≤
      4 / θ ^ 2 + β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β := by
    have htri : |1 / t ^ 2 - β * (β + 1) * |x| ^ β / t ^ (β + 2)| ≤
        1 / t ^ 2 + β * (β + 1) * |x| ^ β / t ^ (β + 2) := by
      have h0 := abs_add_le (1 / t ^ 2) (-(β * (β + 1) * |x| ^ β / t ^ (β + 2)))
      rw [abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos ht_pos)),
        abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hβ.le (by linarith))
          (Real.rpow_nonneg (abs_nonneg x) β))
            (Real.rpow_pos_of_pos ht_pos (β + 2)).le)] at h0
      simpa only [sub_eq_add_neg] using h0
    have hmid : β * (β + 1) * |x| ^ β / t ^ (β + 2) ≤
        β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg hβ.le (by linarith))
          (Real.rpow_pos_of_pos (half_pos hθ) (β + 2)) hpow1_le)
        (Real.rpow_nonneg (abs_nonneg x) β)
    exact htri.trans (add_le_add hinv2_le hmid)
  have hcomb : |1 / t ^ 2 - β * (β + 1) * |x| ^ β / t ^ (β + 2) +
      (-1 / t + β * |x| ^ β / t ^ (β + 1)) ^ 2| ≤
      12 / θ ^ 2 + β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
        2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β) := by
    have htri := abs_add_le (1 / t ^ 2 - β * (β + 1) * |x| ^ β / t ^ (β + 2))
      ((-1 / t + β * |x| ^ β / t ^ (β + 1)) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (-1 / t + β * |x| ^ β / t ^ (β + 1)))] at htri
    calc |1 / t ^ 2 - β * (β + 1) * |x| ^ β / t ^ (β + 2) +
            (-1 / t + β * |x| ^ β / t ^ (β + 1)) ^ 2|
        ≤ (4 / θ ^ 2 + β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β) +
            (8 / θ ^ 2 + 2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β)) :=
          htri.trans (add_le_add hd2_abs hsq_le)
      _ = 12 / θ ^ 2 + β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
            2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β) := by
          ring
  have hf_le := generalizedNormalPDFReal_zero_le_four_mul hθ hβ ht x
  calc |1 / t ^ 2 - β * (β + 1) * |x| ^ β / t ^ (β + 2) +
          (-1 / t + β * |x| ^ β / t ^ (β + 1)) ^ 2| * generalizedNormalPDFReal 0 t β x
      ≤ (12 / θ ^ 2 + β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
          2 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β)) *
            (4 * generalizedNormalPDFReal 0 (2 * θ) β x) :=
        mul_le_mul hcomb hf_le (generalizedNormalPDFReal_nonneg 0 t β x) (by positivity)
    _ = generalizedNormalPDFReal 0 (2 * θ) β x *
          (48 / θ ^ 2 + 4 * β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
            8 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β)) := by
        ring

private lemma integrable_deriv_generalizedNormalPDFReal_zero {θ β : ℝ} (hθ : 0 < θ)
    (hβ : 0 < β) :
    Integrable (fun x ↦ deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) θ) volume := by
  have := isProbabilityMeasure_generalizedNormalMeasure hθ hβ 0
  have hint_rpow : Integrable (fun x : ℝ ↦ |x| ^ β) (generalizedNormalMeasure 0 θ β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ).mpr (by linarith)
  have hint_score : Integrable (fun x : ℝ ↦ -1 / θ + β * |x| ^ β / θ ^ (β + 1))
      (generalizedNormalMeasure 0 θ β) :=
    (integrable_const _).add ((hint_rpow.const_mul β).div_const _)
  rw [integrable_generalizedNormalMeasure_iff] at hint_score
  refine hint_score.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [mul_comm, ← logDensityScore_generalizedNormalPDFReal_zero hθ hβ x]
  exact (hasDerivAt_generalizedNormalPDFReal_zero hθ hβ x).deriv.symm

/-- **First-order differentiation under the integral sign for the generalized normal family**:
for $\theta > 0$ and $\beta > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\Big|_{t = \theta} \int f(x, t)\,\mathrm{d}x =
\int \partial_\theta f(x, \theta)\,\mathrm{d}x$. -/
theorem hasDerivAt_integral_generalizedNormalPDFReal_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    HasDerivAt (fun t ↦ ∫ x, generalizedNormalPDFReal 0 t β x)
      (∫ x, deriv (fun s ↦ generalizedNormalPDFReal 0 s β x) θ) θ := by
  have hs : Ioo (θ / 2) (2 * θ) ∈ 𝓝 θ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (fun x ↦ generalizedNormalPDFReal 0 t β x)
      volume :=
    Eventually.of_forall fun t ↦ (measurable_generalizedNormalPDFReal 0 t β).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ generalizedNormalPDFReal 0 θ β x) volume :=
    integrable_generalizedNormalPDFReal 0 θ β
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ deriv (fun t ↦ generalizedNormalPDFReal 0 t β x) θ) volume :=
    (integrable_deriv_generalizedNormalPDFReal_zero hθ hβ).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (θ / 2) (2 * θ),
      ‖deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) t‖ ≤
        generalizedNormalPDFReal 0 (2 * θ) β x *
          (8 / θ + 4 * β / (θ / 2) ^ (β + 1) * |x| ^ β + 0 * |x| ^ (2 * β)) :=
    ae_of_all _ fun x t ht ↦ norm_deriv_generalizedNormalPDFReal_zero_le hθ hβ ht x
  have hbound_int : Integrable (fun x : ℝ ↦ generalizedNormalPDFReal 0 (2 * θ) β x *
      (8 / θ + 4 * β / (θ / 2) ^ (β + 1) * |x| ^ β + 0 * |x| ^ (2 * β))) volume :=
    integrable_generalizedNormalPDFReal_zero_mul_linear hθ hβ _ _ 0
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (θ / 2) (2 * θ),
      HasDerivAt (fun r ↦ generalizedNormalPDFReal 0 r β x)
        (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) t) t := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans (half_pos hθ) ht.1
    have hd := hasDerivAt_generalizedNormalPDFReal_zero ht_pos hβ x
    rwa [← hd.deriv] at hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ generalizedNormalPDFReal 0 t β x)
    (F' := fun t x ↦ deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) t)
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

private lemma aemeasurable_secondDeriv_generalizedNormalPDFReal_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    AEStronglyMeasurable
      (fun x ↦ deriv (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x)) θ) volume := by
  refine AEStronglyMeasurable.congr (f := fun x ↦
      ((1 / θ ^ 2 - β * (β + 1) * |x| ^ β / θ ^ (β + 2)) +
        (-1 / θ + β * |x| ^ β / θ ^ (β + 1)) ^ 2) * generalizedNormalPDFReal 0 θ β x)
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← logDensitySecondDeriv_generalizedNormalPDFReal_zero hθ hβ x,
    ← logDensityScore_generalizedNormalPDFReal_zero hθ hβ x]
  exact (hasDerivAt_deriv_generalizedNormalPDFReal_zero hθ hβ x).deriv.symm

/-- **Second-order differentiation under the integral sign for the generalized normal family**:
for $\theta > 0$ and $\beta > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\Big|_{t = \theta}
\int \partial_t f(x, t)\,\mathrm{d}x =
\int \partial_\theta^2 f(x, \theta)\,\mathrm{d}x$. -/
theorem hasDerivAt_integral_deriv_generalizedNormalPDFReal_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    HasDerivAt (fun t ↦ ∫ x, deriv (fun s ↦ generalizedNormalPDFReal 0 s β x) t)
      (∫ x, deriv (deriv (fun s ↦ generalizedNormalPDFReal 0 s β x)) θ) θ := by
  have hs : Ioo (θ / 2) (2 * θ) ∈ 𝓝 θ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  have hF'_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable
      (fun x ↦ deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) t) volume := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact (integrable_deriv_generalizedNormalPDFReal_zero ht hβ).aestronglyMeasurable
  have hF'_int : Integrable (fun x ↦ deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) θ)
      volume :=
    integrable_deriv_generalizedNormalPDFReal_zero hθ hβ
  have hF''_meas : AEStronglyMeasurable
      (fun x ↦ deriv (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x)) θ) volume :=
    aemeasurable_secondDeriv_generalizedNormalPDFReal_zero hθ hβ
  have h_bound2 : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (θ / 2) (2 * θ),
      ‖deriv (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x)) t‖ ≤
        generalizedNormalPDFReal 0 (2 * θ) β x *
          (48 / θ ^ 2 + 4 * β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
            8 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β)) :=
    ae_of_all _ fun x t ht ↦ norm_secondDeriv_generalizedNormalPDFReal_zero_le hθ hβ ht x
  have hbound2_int : Integrable (fun x : ℝ ↦ generalizedNormalPDFReal 0 (2 * θ) β x *
      (48 / θ ^ 2 + 4 * β * (β + 1) / (θ / 2) ^ (β + 2) * |x| ^ β +
        8 * β ^ 2 / (θ / 2) ^ (2 * β + 2) * |x| ^ (2 * β))) volume :=
    integrable_generalizedNormalPDFReal_zero_mul_linear hθ hβ _ _ _
  have h_diff2 : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (θ / 2) (2 * θ),
      HasDerivAt (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x))
        (deriv (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x)) t) t := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans (half_pos hθ) ht.1
    have hd := hasDerivAt_deriv_generalizedNormalPDFReal_zero ht_pos hβ x
    rwa [← hd.deriv] at hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ deriv (fun r ↦ generalizedNormalPDFReal 0 r β x) t)
    (F' := fun t x ↦ deriv (deriv (fun r ↦ generalizedNormalPDFReal 0 r β x)) t)
    hs hF'_meas hF'_int hF''_meas h_bound2 hbound2_int h_diff2).2

private lemma generalizedNormalMeasure_zero_eq_withDensity_ofReal (θ β : ℝ) :
    generalizedNormalMeasure 0 θ β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (generalizedNormalPDFReal 0 θ β x)) := by
  rw [generalizedNormalMeasure_eq_withDensity 0 θ β]
  congr 1
  ext x
  exact generalizedNormalPDF_eq_ofReal 0 θ β x

/-- The score of the zero-mean generalized normal law has zero expectation at every $\theta > 0$
and $\beta > 0$, derived from differentiating Eq. `(1)` ($\int f(x, t)\,\mathrm{d}x = 1$) under
the integral sign. -/
theorem integral_logDensityScore_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    ∫ x, logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ
      ∂generalizedNormalMeasure 0 θ β = 0 := by
  rw [generalizedNormalMeasure_zero_eq_withDensity_ofReal]
  refine integral_logDensityScore_withDensity_eq_zero
    (f := fun y t ↦ generalizedNormalPDFReal 0 t β y)
    (measurable_generalizedNormalPDFReal 0 θ β).aemeasurable
    (ae_of_all _ fun x ↦ generalizedNormalPDFReal_nonneg 0 θ β x)
    (ae_of_all _ fun x ↦ ⟨(hasDerivAt_generalizedNormalPDFReal_zero hθ hβ x).differentiableAt,
      (generalizedNormalPDFReal_pos hθ hβ 0 x).ne'⟩)
    ?_ (hasDerivAt_integral_generalizedNormalPDFReal_zero hθ hβ)
  filter_upwards [lt_mem_nhds hθ] with t ht
  exact integral_generalizedNormalPDFReal_zero_eq_one ht hβ

end IntegralRegularity

/-! ### Moment Reduction and Main Theorem -/

section MainTheoremDirect

/-- The $\beta$-th absolute moment of the zero-mean generalized normal distribution with scale
$\theta > 0$ and shape $\beta > 0$ is $\mathbb{E}[|X|^\beta] = \frac{\theta^\beta}{\beta}$. -/
theorem integral_abs_rpow_self_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    ∫ x, |x| ^ β ∂generalizedNormalMeasure 0 θ β = θ ^ β / β := by
  have h1 : -1 < β := by linarith
  rw [integral_abs_rpow_generalizedNormalMeasure_zero hθ hβ h1]
  have harg : (β + 1) / β = 1 / β + 1 := by field_simp [hβ.ne']; ring
  have hinv_ne : (1 / β : ℝ) ≠ 0 := one_div_ne_zero hβ.ne'
  have hΓ_ne : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)).ne'
  rw [harg, Real.Gamma_add_one hinv_ne]
  field_simp [hβ.ne', hΓ_ne]

/-- **Even-shape $\beta$-th moment reduction** (Eq. `(7)`): for $\theta > 0$
and even integer shape $\beta = 2n$ with $n > 0$, the chain of equalities
$\mathbb{E}[|X|^{2n}] = \mathbb{E}[X^{2n}] =
\theta^{2n} \frac{\Gamma((2n + 1)/(2n))}{\Gamma(1/(2n))} =
\frac{\theta^{2n}}{2n} \frac{\Gamma(1/(2n)) (1!^{(2n)})}{\Gamma(1/(2n))} =
\frac{\theta^{2n}}{2n}$ holds via `integral_pow_generalizedNormalMeasure_zero` and
`Gamma_add_one_div_eq_multiFactorial` at $p = 2n$. -/
theorem integral_abs_pow_two_mul_generalizedNormalMeasure_zero {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) :
    (∫ x, |x| ^ ((2 * n : ℕ) : ℝ) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) =
      (∫ x, x ^ (2 * n) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) ∧
    (∫ x, x ^ (2 * n) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) =
      θ ^ (2 * n) * Real.Gamma ((((2 * n : ℕ) : ℝ) + 1) / ((2 * n : ℕ) : ℝ)) /
        Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) ∧
    θ ^ (2 * n) * Real.Gamma ((((2 * n : ℕ) : ℝ) + 1) / ((2 * n : ℕ) : ℝ)) /
        Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) =
      (θ ^ (2 * n) / ((2 * n : ℕ) : ℝ)) * (multiFactorial (2 * n) 1 : ℝ) *
        (Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) / Real.Gamma (1 / ((2 * n : ℕ) : ℝ))) ∧
    (∫ x, |x| ^ ((2 * n : ℕ) : ℝ) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) =
      θ ^ (2 * n) / ((2 * n : ℕ) : ℝ) := by
  have h2n_pos : 0 < 2 * n := Nat.mul_pos zero_lt_two hn
  have hβ_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr h2n_pos
  have heven : Even (2 * n) := even_two_mul n
  have hstep1 : (∫ x, |x| ^ ((2 * n : ℕ) : ℝ) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) =
      ∫ x, x ^ (2 * n) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_natCast, heven.pow_abs]
  have hstep2 : (∫ x, x ^ (2 * n) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) =
      θ ^ (2 * n) * Real.Gamma ((((2 * n : ℕ) : ℝ) + 1) / ((2 * n : ℕ) : ℝ)) /
        Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) := by
    rw [integral_pow_generalizedNormalMeasure_zero hθ hβ_pos (2 * n), ite_eq_left heven]
  have hlem2 := Gamma_add_one_div_eq_multiFactorial (n := 1) (p := 2 * n) h2n_pos
  have hsub : 2 * n * 1 - (2 * n - 1) = 1 := by omega
  rw [hsub, Nat.cast_one, pow_one] at hlem2
  have harg : (((2 * n : ℕ) : ℝ) + 1) / ((2 * n : ℕ) : ℝ) = 1 + 1 / ((2 * n : ℕ) : ℝ) := by
    field_simp [hβ_pos.ne']
  have hstep3 : θ ^ (2 * n) * Real.Gamma ((((2 * n : ℕ) : ℝ) + 1) / ((2 * n : ℕ) : ℝ)) /
        Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) =
      (θ ^ (2 * n) / ((2 * n : ℕ) : ℝ)) * (multiFactorial (2 * n) 1 : ℝ) *
        (Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) / Real.Gamma (1 / ((2 * n : ℕ) : ℝ))) := by
    rw [harg, hlem2]
    ring
  have hΓ_ne : Real.Gamma (1 / ((2 * n : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ_pos)).ne'
  have hstep4 : (∫ x, |x| ^ ((2 * n : ℕ) : ℝ) ∂generalizedNormalMeasure 0 θ ((2 * n : ℕ) : ℝ)) =
      θ ^ (2 * n) / ((2 * n : ℕ) : ℝ) := by
    rw [hstep1, hstep2, hstep3]
    dsimp only [multiFactorial]
    rw [Nat.multiFactorial_one, Nat.cast_one, mul_one, div_self hΓ_ne, mul_one]
  exact ⟨hstep1, hstep2, hstep3, hstep4⟩

/-- The score of the zero-mean generalized normal law is integrable at every $\theta > 0$ and
$\beta > 0$. -/
theorem integrable_logDensityScore_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    Integrable (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (generalizedNormalMeasure 0 θ β) := by
  have hint_rpow : Integrable (fun x : ℝ ↦ |x| ^ β) (generalizedNormalMeasure 0 θ β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ).mpr (by linarith)
  simp_rw [logDensityScore_generalizedNormalPDFReal_zero hθ hβ]
  exact (integrable_const (-1 / θ)).add ((hint_rpow.const_mul β).div_const (θ ^ (β + 1)))

/-- The second $\theta$-derivative of the zero-mean generalized normal log-density is integrable
at every $\theta > 0$ and $\beta > 0$. -/
theorem integrable_logDensitySecondDeriv_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    Integrable (fun x ↦ logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (generalizedNormalMeasure 0 θ β) := by
  have hint_rpow : Integrable (fun x : ℝ ↦ |x| ^ β) (generalizedNormalMeasure 0 θ β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ).mpr (by linarith)
  simp_rw [logDensitySecondDeriv_generalizedNormalPDFReal_zero hθ hβ]
  exact (integrable_const (1 / θ ^ 2)).sub
    ((hint_rpow.const_mul (β * (β + 1))).div_const (θ ^ (β + 2)))

/-- **Expected negative second derivative expansion** (Eq. `(6)`): for
$\theta > 0$ and $\beta > 0$,
$-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)] =
-\frac{1}{\theta^2} + \frac{\beta(\beta + 1)\mathbb{E}[|X|^\beta]}{\theta^{\beta + 2}}$. -/
theorem neg_integral_logDensitySecondDeriv_eq_expectation {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    -∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ
      ∂generalizedNormalMeasure 0 θ β =
      -1 / θ ^ 2 +
        β * (β + 1) * (∫ x, |x| ^ β ∂generalizedNormalMeasure 0 θ β) / θ ^ (β + 2) := by
  have := isProbabilityMeasure_generalizedNormalMeasure hθ hβ 0
  have hint_rpow : Integrable (fun x : ℝ ↦ |x| ^ β) (generalizedNormalMeasure 0 θ β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ).mpr (by linarith)
  simp_rw [logDensitySecondDeriv_generalizedNormalPDFReal_zero hθ hβ]
  rw [integral_sub (integrable_const (1 / θ ^ 2))
      ((hint_rpow.const_mul (β * (β + 1))).div_const (θ ^ (β + 2))),
    integral_const, probReal_univ, one_smul, integral_div, integral_const_mul]
  ring

/-- **Theorem 1, Second-Derivative Form for Even Shape $\beta = 2n$** (measure form, proved via
Eqs. `(6)` and `(7)` using Lemmas 1 and 2): for $\theta > 0$ and any positive integer $n > 0$ with
$\beta = 2n$,
$-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)] = \frac{2n}{\theta^2}$. -/
theorem neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero_even
    {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 0 < n) :
    -∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) x θ
      ∂generalizedNormalMeasure 0 θ (2 * n) = (2 * n : ℝ) / θ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmom := (integral_abs_pow_two_mul_generalizedNormalMeasure_zero hθ hn).2.2.2
  rw [neg_integral_logDensitySecondDeriv_eq_expectation hθ (by positivity)]
  have hmom' : ∫ x, |x| ^ (2 * (n : ℝ)) ∂generalizedNormalMeasure 0 θ (2 * (n : ℝ)) =
      θ ^ (2 * n) / (2 * (n : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmom
  rw [hmom', Real.rpow_add hθ, Real.rpow_two]
  have hpow_nat : θ ^ (2 * (n : ℝ)) = θ ^ (2 * n) := by
    rw [← Real.rpow_natCast θ (2 * n)]
    push_cast
    rfl
  have hpow_ne : θ ^ (2 * n) ≠ 0 := (pow_pos hθ (2 * n)).ne'
  rw [hpow_nat]
  field_simp [hθ.ne', hn_pos.ne', hpow_ne]
  ring

/-- **Theorem 1, Second-Derivative Form for a Generalized Normal Random Variable with Even
Shape $\beta = 2n$** (`HasLaw` random-variable form): if $X$ has a zero-mean generalized normal
distribution with scale $\theta > 0$ and even shape $\beta = 2n$ ($n > 0$), then
$-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)] = \frac{2n}{\theta^2}$. -/
theorem neg_integral_logDensitySecondDeriv_of_hasLaw_even
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ : ℝ} {n : ℕ}
    (hθ : 0 < θ) (hn : 0 < n)
    (hX : HasLaw X (generalizedNormalMeasure 0 θ (2 * n)) P) :
    -∫ ω, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) (X ω) θ ∂P =
      (2 * n : ℝ) / θ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hmeas : AEStronglyMeasurable
      (fun x ↦ logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) x θ)
      (generalizedNormalMeasure 0 θ (2 * n)) :=
    (integrable_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ).aestronglyMeasurable
  have hcomp : (∫ ω, logDensitySecondDeriv
      (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) (X ω) θ ∂P) =
      ∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) x θ
        ∂generalizedNormalMeasure 0 θ (2 * n) :=
    hX.integral_comp hmeas
  rw [hcomp, neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero_even hθ hn]

/-- **Theorem 1, Second-Derivative Form for General Shape $\beta > 0$**: for any $\theta > 0$
and any real shape $\beta > 0$,
$-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)] = \frac{\beta}{\theta^2}$. -/
theorem neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero
    {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    -∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ
      ∂generalizedNormalMeasure 0 θ β = β / θ ^ 2 := by
  rw [neg_integral_logDensitySecondDeriv_eq_expectation hθ hβ,
    integral_abs_rpow_self_generalizedNormalMeasure_zero hθ hβ]
  have hpow : θ ^ (β + 2) = θ ^ β * θ ^ 2 := by
    rw [Real.rpow_add hθ, Real.rpow_two]
  have hne : θ ^ β ≠ 0 := (Real.rpow_pos_of_pos hθ β).ne'
  rw [hpow]
  field_simp [hθ.ne', hβ.ne', hne]
  ring

/-- **Theorem 1, Second-Derivative Form for General Shape $\beta > 0$** (`HasLaw` random-variable
form): if $X$ has a zero-mean generalized normal distribution with scale $\theta > 0$ and shape
$\beta > 0$, then $-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)] = \frac{\beta}{\theta^2}$. -/
theorem neg_integral_logDensitySecondDeriv_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) :
    -∫ ω, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) (X ω) θ ∂P =
      β / θ ^ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (generalizedNormalMeasure 0 θ β) :=
    (integrable_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ).aestronglyMeasurable
  have hcomp : (∫ ω, logDensitySecondDeriv
      (fun y t ↦ generalizedNormalPDFReal 0 t β y) (X ω) θ ∂P) =
      ∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ
        ∂generalizedNormalMeasure 0 θ β :=
    hX.integral_comp hmeas
  rw [hcomp, neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ]

/-! ### Score Second Moment and Variance via Section I Integral Differentiation -/

private lemma sq_logDensityScore_generalizedNormalPDFReal_zero_eq {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (x : ℝ) :
    logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2 =
      1 / θ ^ 2 - (2 * β / θ ^ (β + 2)) * |x| ^ β +
        (β ^ 2 / θ ^ (2 * β + 2)) * |x| ^ (2 * β) := by
  rw [logDensityScore_generalizedNormalPDFReal_zero hθ hβ]
  have hpow2 : (|x| ^ β) ^ 2 = |x| ^ (2 * β) := by
    rw [← Real.rpow_natCast (|x| ^ β) 2, ← Real.rpow_mul (abs_nonneg x), Nat.cast_ofNat,
      mul_comm]
  have hθpow : (θ ^ (β + 1)) ^ 2 = θ ^ (2 * β + 2) := by
    rw [← Real.rpow_natCast (θ ^ (β + 1)) 2, ← Real.rpow_mul hθ.le, Nat.cast_ofNat]
    congr 1; ring
  have hθpow1 : θ * θ ^ (β + 1) = θ ^ (β + 2) := by
    nth_rw 1 [← Real.rpow_one θ]
    rw [← Real.rpow_add hθ]
    congr 1; ring
  calc (-1 / θ + β * |x| ^ β / θ ^ (β + 1)) ^ 2
      = 1 / θ ^ 2 - 2 * β * |x| ^ β / (θ * θ ^ (β + 1)) +
          β ^ 2 * (|x| ^ β) ^ 2 / (θ ^ (β + 1)) ^ 2 := by ring
    _ = 1 / θ ^ 2 - (2 * β / θ ^ (β + 2)) * |x| ^ β +
          (β ^ 2 / θ ^ (2 * β + 2)) * |x| ^ (2 * β) := by
        rw [hpow2, hθpow, hθpow1]; ring

/-- The squared score $(\partial_\theta \log f(x, \theta))^2$ is integrable under
`generalizedNormalMeasure 0 θ β` for all $\theta > 0$ and $\beta > 0$. -/
theorem integrable_sq_logDensityScore_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    Integrable (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2)
      (generalizedNormalMeasure 0 θ β) := by
  have hint1 : Integrable (fun x : ℝ ↦ |x| ^ β) (generalizedNormalMeasure 0 θ β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ).mpr (by linarith)
  have hint2 : Integrable (fun x : ℝ ↦ |x| ^ (2 * β)) (generalizedNormalMeasure 0 θ β) :=
    (integrable_abs_rpow_generalizedNormalMeasure_zero_iff hθ hβ).mpr (by linarith)
  simp_rw [sq_logDensityScore_generalizedNormalPDFReal_zero_eq hθ hβ]
  exact ((integrable_const (1 / θ ^ 2)).sub (hint1.const_mul _)).add (hint2.const_mul _)

private lemma integrable_secondDeriv_generalizedNormalPDFReal_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    Integrable (fun x ↦ deriv (deriv (fun s ↦ generalizedNormalPDFReal 0 s β x)) θ) volume := by
  have hint_sum : Integrable (fun x : ℝ ↦
      logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ +
      logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2)
      (generalizedNormalMeasure 0 θ β) :=
    (integrable_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ).add
      (integrable_sq_logDensityScore_generalizedNormalMeasure_zero hθ hβ)
  rw [integrable_generalizedNormalMeasure_iff] at hint_sum
  refine hint_sum.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [mul_comm, ← (hasDerivAt_deriv_generalizedNormalPDFReal_zero hθ hβ x).deriv]

/-- **Equivalence between score second moment and negative expected second derivative** derived
directly from differentiating $\int f(x, t)\,\mathrm{d}x = 1$ twice under the integral sign
(Eq. `(2)`, line 192). -/
theorem integral_sq_logDensityScore_eq_neg_integral_logDensitySecondDeriv
    {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∫ x, logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2
      ∂generalizedNormalMeasure 0 θ β =
      -∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ
        ∂generalizedNormalMeasure 0 θ β := by
  have hint_sq : Integrable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2 *
        generalizedNormalPDFReal 0 θ β x) volume := by
    have h1 := integrable_sq_logDensityScore_generalizedNormalMeasure_zero hθ hβ
    rw [integrable_generalizedNormalMeasure_iff] at h1
    simpa only [smul_eq_mul, mul_comm (generalizedNormalPDFReal 0 θ β _)] using h1
  have hmass : ∀ᶠ t in 𝓝 θ, ∫ x, generalizedNormalPDFReal 0 t β x = 1 := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact integral_generalizedNormalPDFReal_zero_eq_one ht hβ
  have hderiv1 : ∀ᶠ t in 𝓝 θ,
      HasDerivAt (fun s ↦ ∫ x, generalizedNormalPDFReal 0 s β x)
        (∫ x, deriv (fun s ↦ generalizedNormalPDFReal 0 s β x) t) t := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact hasDerivAt_integral_generalizedNormalPDFReal_zero ht hβ
  have hreg : ∀ᵐ x ∂volume,
      (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun s ↦ generalizedNormalPDFReal 0 s β x) t) ∧
      DifferentiableAt ℝ (deriv (fun s ↦ generalizedNormalPDFReal 0 s β x)) θ ∧
      generalizedNormalPDFReal 0 θ β x ≠ 0 := by
    refine ae_of_all _ fun x ↦ ⟨?_,
      (hasDerivAt_deriv_generalizedNormalPDFReal_zero hθ hβ x).differentiableAt,
      (generalizedNormalPDFReal_pos hθ hβ 0 x).ne'⟩
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact (hasDerivAt_generalizedNormalPDFReal_zero ht hβ x).differentiableAt
  rw [generalizedNormalMeasure_zero_eq_withDensity_ofReal]
  exact integral_sq_logDensityScore_withDensity_eq_neg_integral_secondDeriv
    (f := fun y t ↦ generalizedNormalPDFReal 0 t β y)
    (measurable_generalizedNormalPDFReal 0 θ β).aemeasurable
    (ae_of_all _ fun x ↦ generalizedNormalPDFReal_nonneg 0 θ β x)
    hreg (integrable_secondDeriv_generalizedNormalPDFReal_zero hθ hβ) hint_sq hmass hderiv1
    (hasDerivAt_integral_deriv_generalizedNormalPDFReal_zero hθ hβ)

/-- **Theorem 1, Score Second-Moment Form**: for $\theta > 0$ and $\beta > 0$,
$\mathbb{E}[(\partial_\theta \log f(X, \theta))^2] = \frac{\beta}{\theta^2}$. -/
theorem integral_sq_logDensityScore_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    ∫ x, logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2
      ∂generalizedNormalMeasure 0 θ β = β / θ ^ 2 := by
  rw [integral_sq_logDensityScore_eq_neg_integral_logDensitySecondDeriv hθ hβ,
    neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ]

/-- **Theorem 1, Score Variance Form**: for $\theta > 0$ and $\beta > 0$,
$\mathrm{Var}(\partial_\theta \log f(X, \theta)) = \frac{\beta}{\theta^2}$. -/
theorem variance_logDensityScore_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    variance (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (generalizedNormalMeasure 0 θ β) = β / θ ^ 2 := by
  have hint_sq : Integrable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ ^ 2 *
        generalizedNormalPDFReal 0 θ β x) volume := by
    have h1 := integrable_sq_logDensityScore_generalizedNormalMeasure_zero hθ hβ
    rw [integrable_generalizedNormalMeasure_iff] at h1
    simpa only [smul_eq_mul, mul_comm (generalizedNormalPDFReal 0 θ β _)] using h1
  have hmass : ∀ᶠ t in 𝓝 θ, ∫ x, generalizedNormalPDFReal 0 t β x = 1 := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact integral_generalizedNormalPDFReal_zero_eq_one ht hβ
  have hderiv1 : ∀ᶠ t in 𝓝 θ,
      HasDerivAt (fun s ↦ ∫ x, generalizedNormalPDFReal 0 s β x)
        (∫ x, deriv (fun s ↦ generalizedNormalPDFReal 0 s β x) t) t := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact hasDerivAt_integral_generalizedNormalPDFReal_zero ht hβ
  have hreg : ∀ᵐ x ∂volume,
      (∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun s ↦ generalizedNormalPDFReal 0 s β x) t) ∧
      DifferentiableAt ℝ (deriv (fun s ↦ generalizedNormalPDFReal 0 s β x)) θ ∧
      generalizedNormalPDFReal 0 θ β x ≠ 0 := by
    refine ae_of_all _ fun x ↦ ⟨?_,
      (hasDerivAt_deriv_generalizedNormalPDFReal_zero hθ hβ x).differentiableAt,
      (generalizedNormalPDFReal_pos hθ hβ 0 x).ne'⟩
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact (hasDerivAt_generalizedNormalPDFReal_zero ht hβ x).differentiableAt
  have hmeas : AEMeasurable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (volume.withDensity fun x ↦ ENNReal.ofReal (generalizedNormalPDFReal 0 θ β x)) := by
    rw [← generalizedNormalMeasure_zero_eq_withDensity_ofReal]
    exact (integrable_logDensityScore_generalizedNormalMeasure_zero hθ hβ).aemeasurable
  have hvar := variance_logDensityScore_withDensity_eq_neg_integral_secondDeriv
    (f := fun y t ↦ generalizedNormalPDFReal 0 t β y)
    (measurable_generalizedNormalPDFReal 0 θ β).aemeasurable
    (ae_of_all _ fun x ↦ generalizedNormalPDFReal_nonneg 0 θ β x)
    hmeas hreg (integrable_secondDeriv_generalizedNormalPDFReal_zero hθ hβ) hint_sq hmass hderiv1
    (hasDerivAt_integral_deriv_generalizedNormalPDFReal_zero hθ hβ)
  rw [← generalizedNormalMeasure_zero_eq_withDensity_ofReal] at hvar
  rw [hvar, neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ]

/-- **Theorem 1, Score Variance Form for Even Shape $\beta = 2n$** (`HasLaw` random-variable
form): if $X$ has a zero-mean generalized normal distribution with scale $\theta > 0$ and even
shape $\beta = 2n$ ($n > 0$), then
$\mathrm{Var}(\partial_\theta \log f(X, \theta)) = \frac{2n}{\theta^2}$. -/
theorem variance_logDensityScore_of_hasLaw_even
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ : ℝ} {n : ℕ}
    (hθ : 0 < θ) (hn : 0 < n)
    (hX : HasLaw X (generalizedNormalMeasure 0 θ (2 * n)) P) :
    variance (fun ω ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) (X ω) θ)
      P = (2 * n : ℝ) / θ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ : (0 : ℝ) < (2 * n : ℝ) := by positivity
  have hmeas : AEStronglyMeasurable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) x θ)
      (generalizedNormalMeasure 0 θ (2 * n)) :=
    (integrable_logDensityScore_generalizedNormalMeasure_zero hθ hβ).aestronglyMeasurable
  have hmeas_map : AEMeasurable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t (2 * n) y) x θ)
      (P.map X) :=
    hX.map_eq.symm ▸ hmeas.aemeasurable
  have hvar := (variance_map hmeas_map hX.aemeasurable).symm
  dsimp only [Function.comp_def] at hvar
  rw [hvar, hX.map_eq]
  exact variance_logDensityScore_generalizedNormalMeasure_zero hθ hβ

/-- **Theorem 1, Score Variance Form for General Shape $\beta > 0$** (`HasLaw` random-variable
form). -/
theorem variance_logDensityScore_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) :
    variance (fun ω ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) (X ω) θ) P =
      β / θ ^ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (generalizedNormalMeasure 0 θ β) :=
    (integrable_logDensityScore_generalizedNormalMeasure_zero hθ hβ).aestronglyMeasurable
  have hmeas_map : AEMeasurable
      (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
      (P.map X) :=
    hX.map_eq.symm ▸ hmeas.aemeasurable
  have hvar := (variance_map hmeas_map hX.aemeasurable).symm
  dsimp only [Function.comp_def] at hvar
  rw [hvar, hX.map_eq]
  exact variance_logDensityScore_generalizedNormalMeasure_zero hθ hβ

end MainTheoremDirect

end Papers.arxiv_2011_08683
