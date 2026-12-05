module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan Wild, "Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
   Optimization", arXiv:2006.08037 (v1), https://arxiv.org/abs/2006.08037. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2006_08037.EnvelopeGradient
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.GradientUnbiasedness
public import Papers.arxiv_2006_08037.LookaheadAcquisition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Score-Function Derivative of the Un-Reparameterized Lookahead Integral

This module formalizes the score-function comparison for the un-reparameterized Gaussian density
representation of `twoStepLookaheadPayoff` from Renganathan, Larson, and Wild (*Recursive
Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*,
`arXiv:2006.08037v1`, Sections 2–3 and Supplementary Material):

1. **Derivative of adaptive Gaussian density (`gaussianPDFDerivMuVar`,
   `hasDerivAt_gaussianPDFReal_comp`)**:
   Exact derivative of $x \mapsto \phi_{\mu(x), v(x)}(y)$ with respect to $x$ when $v(x_0) > 0$.
2. **Score-function decomposition of $\alpha_{\mathrm{2LEY}}'(x_0)$
   (`optimalHorizonPayoffDeriv`, `hasDerivAt_twoStepLookaheadPayoff_scoreFunction`,
   `scoreFunctionTerm_eq_sub`)**:
   Differentiating the un-reparameterized integral $\alpha_{\mathrm{2LEY}}(x) = \int_{\mathbb{R}}
   g^*(x, T, y)\, p(y \mid \mu_n(x, t_{\mathrm{next}}), \sigma_{n,\mathrm{obs}}^2(x,
   t_{\mathrm{next}}))\,\mathrm{d}y$ yields both the integrand-derivative term $\int (\partial_x
   g^*)\, p\,\mathrm{d}y$ and the score-function term $\int g^*\, (\partial_x p)\,\mathrm{d}y$,
   whereas standard normal reparameterization isolates the fixed-measure pathwise integral
   $\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[\partial_x \tilde{g}^*(x_0, T, Z)]$.

## Main declarations

* `Papers.arxiv_2006_08037.gaussianPDFDerivMuVar`,
  `Papers.arxiv_2006_08037.hasDerivAt_gaussianPDFReal_comp`.
* `Papers.arxiv_2006_08037.optimalHorizonPayoffDeriv`,
  `Papers.arxiv_2006_08037.hasDerivAt_twoStepLookaheadPayoff_scoreFunction`,
  `Papers.arxiv_2006_08037.scoreFunctionTerm_eq_sub`.

## Source correspondence

* Section 2 (`neurips_2020.tex`): Eq. (8) un-reparameterized two-step lookahead integral and
  Eq. (11) gradient-expectation interchange (`\label{e:2LEY_gr_ex_interchange}`).
* Section 3 and Supplementary Material (`neurips_2020.tex`): Theorem 3.1 (`\label{thm:grad_exp}`).

## Formalization notes

* In `neurips_2020.tex` (Section 3 and Supplementary Material, `\label{thm:grad_exp}`),
  Theorem 3.1 states Leibniz differentiation under $\int g^*(x, y) p(y)\,\mathrm{d}y$ for a fixed
  density $p$, while Section 2 writes $y_{j+1} \sim \mathcal{N}(\mu_j(x, t_{j+1}),
  \sigma_{j,\mathrm{obs}}^2(x, t_{j+1}))$ depending on $x$; without standard normal
  reparameterization, differentiating with respect to $x$ requires the score-function term
  $\int g^* (\partial_x p)\,\mathrm{d}y$ isolated in
  `hasDerivAt_twoStepLookaheadPayoff_scoreFunction`.
-/

public section

namespace Papers.arxiv_2006_08037

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped ENNReal Matrix NNReal Topology

section AdaptiveGaussianDensity

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}x} \phi_{\mu(x), v(x)}(y)$ evaluated at
$(\mu, \mu', v, v')$ for $v > 0$:
$$\left(\frac{(y - \mu)\,\mu'}{v} + \frac{v'}{2 v}\left(\frac{(y - \mu)^2}{v} - 1\right)\right)
\phi_{\mu, v}(y).$$ -/
@[expose] noncomputable def gaussianPDFDerivMuVar (μ μ' v v' y : ℝ) : ℝ :=
  ((y - μ) * μ' / v + v' / (2 * v) * ((y - μ) ^ 2 / v - 1)) *
    ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y

/-- Unfolding equation for `Papers.arxiv_2006_08037.gaussianPDFDerivMuVar`. -/
lemma gaussianPDFDerivMuVar_def (μ μ' v v' y : ℝ) :
    gaussianPDFDerivMuVar μ μ' v v' y =
      ((y - μ) * μ' / v + v' / (2 * v) * ((y - μ) ^ 2 / v - 1)) *
        ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.gaussianPDFDerivMuVar`. -/
@[simp, grind =]
lemma gaussianPDFDerivMuVar_apply (μ μ' v v' y : ℝ) :
    gaussianPDFDerivMuVar μ μ' v v' y =
      ((y - μ) * μ' / v + v' / (2 * v) * ((y - μ) ^ 2 / v - 1)) *
        ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y := rfl

/-- Derivative of the adaptive Gaussian density $x \mapsto \phi_{\mu(x), v(x)}(y)$ with respect
to $x$ at a point $x_0$ where $v(x_0) > 0$. -/
theorem hasDerivAt_gaussianPDFReal_comp {μ v : ℝ → ℝ} {μ' v' x₀ : ℝ}
    (hμ : HasDerivAt μ μ' x₀) (hv : HasDerivAt v v' x₀) (hv₀ : 0 < v x₀) (y : ℝ) :
    HasDerivAt
      (fun x ↦ ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (v x)) y)
      (gaussianPDFDerivMuVar (μ x₀) μ' (v x₀) v' y)
      x₀ := by
  have hev : (fun x ↦ ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (v x)) y) =ᶠ[𝓝 x₀]
      fun x ↦ (Real.sqrt (2 * Real.pi * v x))⁻¹ * Real.exp (-(y - μ x) ^ 2 / (2 * v x)) := by
    filter_upwards [hv.continuousAt.eventually (Ioi_mem_nhds hv₀)] with x hx
    rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal _ hx.le]
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2v : 0 < 2 * Real.pi * v x₀ := mul_pos hpi hv₀
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v x₀) := Real.sqrt_pos.mpr h2v
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (2 * Real.pi * v x))
      ((2 * Real.pi * v') / (2 * Real.sqrt (2 * Real.pi * v x₀))) x₀ := by
    have hmul := hv.const_mul (2 * Real.pi)
    simpa [mul_comm, mul_div_assoc] using (hmul.sqrt h2v.ne')
  have hnorm : HasDerivAt (fun x ↦ (Real.sqrt (2 * Real.pi * v x))⁻¹)
      (-((2 * Real.pi * v') / (2 * Real.sqrt (2 * Real.pi * v x₀))) /
        Real.sqrt (2 * Real.pi * v x₀) ^ 2) x₀ :=
    hsqrt.inv hsqrt_pos.ne'
  have hdiff_sq : HasDerivAt (fun x ↦ -(y - μ x) ^ 2) (2 * (y - μ x₀) * μ') x₀ := by
    have hsub : HasDerivAt (fun x ↦ y - μ x) (-μ') x₀ := by
      have h := (hasDerivAt_const x₀ y).fun_sub hμ
      rwa [zero_sub] at h
    have hpow := hsub.pow 2
    have hneg := hpow.neg
    refine hneg.congr_deriv ?_
    ring
  have h2vx : HasDerivAt (fun x ↦ 2 * v x) (2 * v') x₀ := hv.const_mul 2
  have hexp_arg : HasDerivAt (fun x ↦ -(y - μ x) ^ 2 / (2 * v x))
      ((2 * (y - μ x₀) * μ' * (2 * v x₀) - (-(y - μ x₀) ^ 2) * (2 * v')) /
        (2 * v x₀) ^ 2) x₀ :=
    hdiff_sq.div h2vx (mul_ne_zero two_ne_zero hv₀.ne')
  have hexp := hexp_arg.exp
  have hprod := hnorm.mul hexp
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [gaussianPDFDerivMuVar_apply, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal _ hv₀.le]
  have hsq : Real.sqrt (2 * Real.pi * v x₀) ^ 2 = 2 * Real.pi * v x₀ :=
    Real.sq_sqrt h2v.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv₀_ne : v x₀ ≠ 0 := hv₀.ne'
  have hsqrt_ne : Real.sqrt (2 * Real.pi * v x₀) ≠ 0 := hsqrt_pos.ne'
  dsimp only
  generalize Real.exp (-(y - μ x₀) ^ 2 / (2 * v x₀)) = E
  generalize Real.sqrt (2 * Real.pi * v x₀) = R at hsq hsqrt_ne ⊢
  rw [hsq]
  field_simp
  ring

end AdaptiveGaussianDensity

section ScoreFunctionDecomposition

/-- Pointwise $x$-derivative of $x \mapsto g^*(x, T, y)$ at fixed observation $y$ and unique
horizon maximizer $x_q^* \in \mathcal{X}$:
$$\frac{\partial g^*}{\partial x}(x_0, T, y) =
\frac{c'(x_0, x_q^*)\, \sigma_0^2 - \mathrm{cov}_0(x_q^*)\, s_2'(x_0)}{\sigma_0^4}
(y - \mu_0) - \frac{\mathrm{cov}_0(x_q^*)}{\sigma_0^2}\, \mu'(x_0).$$ -/
@[expose] noncomputable def optimalHorizonPayoffDeriv {T : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' μ' : ℝ → ℝ)
    (x₀ xqStar y : ℝ) : ℝ :=
  ((c' x₀ xqStar * gpObsVar k noiseVar pts x₀ tNext -
      gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) * s2' x₀) /
      gpObsVar k noiseVar pts x₀ tNext ^ 2) *
      (y - gpPosteriorMean k noiseVar pts obs x₀ tNext) -
    (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
      gpObsVar k noiseVar pts x₀ tNext) * μ' x₀

/-- Unfolding equation for `Papers.arxiv_2006_08037.optimalHorizonPayoffDeriv`. -/
lemma optimalHorizonPayoffDeriv_def {T : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' μ' : ℝ → ℝ)
    (x₀ xqStar y : ℝ) :
    optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ xqStar y =
      ((c' x₀ xqStar * gpObsVar k noiseVar pts x₀ tNext -
          gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) * s2' x₀) /
          gpObsVar k noiseVar pts x₀ tNext ^ 2) *
          (y - gpPosteriorMean k noiseVar pts obs x₀ tNext) -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) * μ' x₀ := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.optimalHorizonPayoffDeriv`. -/
@[simp, grind =]
lemma optimalHorizonPayoffDeriv_apply {T : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' μ' : ℝ → ℝ)
    (x₀ xqStar y : ℝ) :
    optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ xqStar y =
      ((c' x₀ xqStar * gpObsVar k noiseVar pts x₀ tNext -
          gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) * s2' x₀) /
          gpObsVar k noiseVar pts x₀ tNext ^ 2) *
          (y - gpPosteriorMean k noiseVar pts obs x₀ tNext) -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) * μ' x₀ := rfl

private lemma continuous_gpPosteriorCov_prod_real {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : ℝ × ℝ ↦ k (p.2, T_hor) (p.1, tNext))) :
    Continuous
      (fun p : ℝ × ℝ ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) := by
  have heq : (fun p : ℝ × ℝ ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) =
      fun p : ℝ × ℝ ↦ k (p.2, T_hor) (p.1, tNext) -
        ∑ i : Fin n, k (p.2, T_hor) (pts i) *
          ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p.1 tNext) i := by
    ext p
    simp [gpPosteriorCov_apply, dotProduct, crossCovVec_apply]
  rw [heq]
  refine hk_joint.sub (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  refine ((hk_left (pts i)).comp continuous_snd).mul ?_
  have hvec : Continuous (fun x ↦
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x tNext) i) := by
    simp_rw [Matrix.mulVec, dotProduct, crossCovVec_apply]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (hk_right (pts j))
  exact hvec.comp continuous_fst

private lemma abs_sSup_sub_sSup_le_of_forall {X : Type*} [TopologicalSpace X]
    {Xset : Set X} (hX_comp : IsCompact Xset)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M)
    (hfg : ∀ xq ∈ Xset, |f xq - g xq| ≤ M) :
    |sSup (f '' Xset) - sSup (g '' Xset)| ≤ M := by
  rcases Set.eq_empty_or_nonempty Xset with rfl | hX_ne
  · simp [hM]
  · obtain ⟨xq₀, hxq₀⟩ := hX_ne
    have hstep : ∀ u v : X → ℝ, Continuous u → Continuous v →
        (∀ xq ∈ Xset, u xq - v xq ≤ M) → sSup (u '' Xset) - sSup (v '' Xset) ≤ M := by
      intro u v _ hv huv
      have hsup_le : sSup (u '' Xset) ≤ sSup (v '' Xset) + M := by
        refine csSup_le ⟨_, Set.mem_image_of_mem _ hxq₀⟩ ?_
        rintro _ ⟨xq, hxq, rfl⟩
        have hv_le : v xq ≤ sSup (v '' Xset) :=
          le_csSup (hX_comp.image hv).bddAbove ⟨xq, hxq, rfl⟩
        linarith [huv xq hxq]
      linarith
    exact abs_sub_le_iff.mpr
      ⟨hstep f g hf hg (fun xq hxq ↦ (abs_le.mp (hfg xq hxq)).2),
       hstep g f hg hf (fun xq hxq ↦ by
         have := (abs_le.mp (hfg xq hxq)).1
         linarith)⟩

private lemma poly_abs_bounds (y : ℝ) :
    |y| ≤ 1 + y ^ 2 ∧ |y| ^ 3 ≤ 1 + y ^ 4 := by
  have h1 : |y| ≤ 1 + y ^ 2 := by
    rcases le_total |y| 1 with hy | hy
    · linarith [sq_nonneg y]
    · have hsq : |y| ≤ y ^ 2 := by
        rw [← sq_abs]
        nlinarith
      linarith
  have h3 : |y| ^ 3 ≤ 1 + y ^ 4 := by
    have hy4 : 0 ≤ y ^ 4 := by positivity
    rcases le_total |y| 1 with hy | hy
    · have hle : |y| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
      linarith
    · have h0 : 0 ≤ |y| ^ 3 := pow_nonneg (abs_nonneg y) 3
      have h4 : |y| ^ 4 = y ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hle : |y| ^ 3 ≤ |y| ^ 4 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right h0 hy
      linarith
  exact ⟨h1, h3⟩

private lemma quadratic_shift_lower_bound {y μ Cμ s2 sMin sMax : ℝ}
    (hμ : |μ| ≤ Cμ) (hsMin : 0 < sMin) (hs_lo : sMin ≤ s2) (hs_hi : s2 ≤ sMax) :
    Real.exp (-(y - μ) ^ 2 / (2 * s2)) ≤
      Real.exp (Cμ ^ 2 / (2 * sMin)) * Real.exp (-y ^ 2 / (4 * sMax)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsMax : 0 < sMax := hsMin.trans_le (hs_lo.trans hs_hi)
  have hs2 : 0 < s2 := hsMin.trans_le hs_lo
  have hsq : y ^ 2 / 2 - μ ^ 2 ≤ (y - μ) ^ 2 := by
    have hid : 2 * (y - μ) ^ 2 + 2 * μ ^ 2 - y ^ 2 = (y - 2 * μ) ^ 2 := by ring
    nlinarith [sq_nonneg (y - 2 * μ)]
  have hμ2 : μ ^ 2 ≤ Cμ ^ 2 := by
    rw [← sq_abs μ]
    exact sq_le_sq' (by linarith [abs_nonneg μ, hμ]) hμ
  have h1 : (y ^ 2 / 2 - Cμ ^ 2) / (2 * s2) ≤ (y - μ) ^ 2 / (2 * s2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : y ^ 2 / (4 * sMax) - Cμ ^ 2 / (2 * sMin) ≤ (y ^ 2 / 2 - Cμ ^ 2) / (2 * s2) := by
    have hsplit : (y ^ 2 / 2 - Cμ ^ 2) / (2 * s2) = y ^ 2 / (4 * s2) - Cμ ^ 2 / (2 * s2) := by
      ring
    rw [hsplit]
    have ha : y ^ 2 / (4 * sMax) ≤ y ^ 2 / (4 * s2) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
    have hb : Cμ ^ 2 / (2 * s2) ≤ Cμ ^ 2 / (2 * sMin) :=
      div_le_div_of_nonneg_left (sq_nonneg Cμ) (by positivity) (by linarith)
    linarith
  have hkey : y ^ 2 / (4 * sMax) - Cμ ^ 2 / (2 * sMin) ≤ (y - μ) ^ 2 / (2 * s2) := h2.trans h1
  rw [neg_div, neg_div]
  linarith

private lemma integrable_eval_mul_exp_quarter_div (Q : ℝ[X]) {sMax : ℝ} (hsMax : 0 < sMax) :
    Integrable (fun y : ℝ ↦ Q.eval y * Real.exp (-y ^ 2 / (4 * sMax))) volume := by
  have hw_ne : Real.toNNReal (2 * sMax) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 Q hw_ne
  refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  have hcoe : (Real.toNNReal (2 * sMax) : ℝ) = 2 * sMax :=
    Real.coe_toNNReal _ (by positivity)
  simp only [sub_zero, hcoe]
  ring_nf

private lemma adaptiveGaussian_bounds_and_lip
    {μ μ' s2 s2' : ℝ → ℝ} {x₀ r' sMin sMax Cμ Bs Bμ : ℝ}
    (hsMin_pos : 0 < sMin)
    (hCμ_nn : 0 ≤ Cμ) (hBs_nn : 0 ≤ Bs) (hBμ_nn : 0 ≤ Bμ)
    (hs_lo : ∀ x ∈ Metric.closedBall x₀ r', sMin ≤ s2 x)
    (hs_hi : ∀ x ∈ Metric.closedBall x₀ r', s2 x ≤ sMax)
    (hCμ : ∀ x ∈ Metric.closedBall x₀ r', |μ x| ≤ Cμ)
    (hBs : ∀ x ∈ Metric.closedBall x₀ r', |s2' x| ≤ Bs)
    (hBμ : ∀ x ∈ Metric.closedBall x₀ r', |μ' x| ≤ Bμ)
    (hμ' : ∀ x ∈ Metric.closedBall x₀ r', HasDerivAt μ (μ' x) x)
    (hs2' : ∀ x ∈ Metric.closedBall x₀ r', HasDerivAt s2 (s2' x) x) :
    let P0 := (Real.sqrt (2 * Real.pi * sMin))⁻¹ * Real.exp (Cμ ^ 2 / (2 * sMin))
    let D0 := Cμ * Bμ / sMin + (Bs / (2 * sMin)) * (2 * Cμ ^ 2 / sMin + 1)
    let D1 := Bμ / sMin
    let D2 := Bs / sMin ^ 2
    (∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (s2 x)) y ≤
        P0 * Real.exp (-y ^ 2 / (4 * sMax))) ∧
    (∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      |gaussianPDFDerivMuVar (μ x) (μ' x) (s2 x) (s2' x) y| ≤
        (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax))) ∧
    (∀ x₁ ∈ Metric.ball x₀ r', ∀ x₂ ∈ Metric.ball x₀ r', ∀ y : ℝ,
      |ProbabilityTheory.gaussianPDFReal (μ x₁) (Real.toNNReal (s2 x₁)) y -
          ProbabilityTheory.gaussianPDFReal (μ x₂) (Real.toNNReal (s2 x₂)) y| ≤
        (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) * |x₁ - x₂|) := by
  intro P0 D0 D1 D2
  have hp_bd : ∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (s2 x)) y ≤
        P0 * Real.exp (-y ^ 2 / (4 * sMax)) := by
    intro x hx y
    have hsx_pos : 0 < s2 x := hsMin_pos.trans_le (hs_lo x hx)
    have hnorm_le : (Real.sqrt (2 * Real.pi * s2 x))⁻¹ ≤ (Real.sqrt (2 * Real.pi * sMin))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hs_lo x hx) (by positivity)))
    have hexp_le := quadratic_shift_lower_bound (y := y) (hCμ x hx) hsMin_pos (hs_lo x hx)
      (hs_hi x hx)
    rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal _ hsx_pos.le]
    calc
      (Real.sqrt (2 * Real.pi * s2 x))⁻¹ * Real.exp (-(y - μ x) ^ 2 / (2 * s2 x))
        ≤ (Real.sqrt (2 * Real.pi * sMin))⁻¹ *
            (Real.exp (Cμ ^ 2 / (2 * sMin)) * Real.exp (-y ^ 2 / (4 * sMax))) :=
          mul_le_mul hnorm_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = P0 * Real.exp (-y ^ 2 / (4 * sMax)) := by
          dsimp only [P0]
          ring
  have hp'_bd : ∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      |gaussianPDFDerivMuVar (μ x) (μ' x) (s2 x) (s2' x) y| ≤
        (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) := by
    intro x hx y
    have hsx_pos : 0 < s2 x := hsMin_pos.trans_le (hs_lo x hx)
    have hp_nonneg : 0 ≤ ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (s2 x)) y :=
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
    have hcoeff : |(y - μ x) * μ' x / s2 x + s2' x / (2 * s2 x) * ((y - μ x) ^ 2 / s2 x - 1)| ≤
        D0 + D1 * |y| + D2 * y ^ 2 := by
      have ht1 : |(y - μ x) * μ' x / s2 x| ≤ (|y| + Cμ) * Bμ / sMin := by
        rw [abs_div, abs_mul, abs_of_pos hsx_pos]
        have hnum : |y - μ x| * |μ' x| ≤ (|y| + Cμ) * Bμ :=
          mul_le_mul ((abs_sub y (μ x)).trans (add_le_add le_rfl (hCμ x hx)))
            (hBμ x hx) (abs_nonneg _) (by positivity)
        exact div_le_div₀ (by positivity) hnum hsMin_pos (hs_lo x hx)
      have hsq_le : (y - μ x) ^ 2 ≤ 2 * y ^ 2 + 2 * Cμ ^ 2 := by
        have hμ2 : μ x ^ 2 ≤ Cμ ^ 2 := by
          rw [← sq_abs (μ x)]
          exact sq_le_sq' (by linarith [abs_nonneg (μ x), hCμ x hx]) (hCμ x hx)
        nlinarith [sq_nonneg (y + μ x)]
      have ht2 : |s2' x / (2 * s2 x) * ((y - μ x) ^ 2 / s2 x - 1)| ≤
          (Bs / (2 * sMin)) * ((2 * y ^ 2 + 2 * Cμ ^ 2) / sMin + 1) := by
        rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos hsx_pos)]
        have ha : |s2' x| / (2 * s2 x) ≤ Bs / (2 * sMin) :=
          div_le_div₀ hBs_nn (hBs x hx) (by positivity) (by linarith [hs_lo x hx])
        have hb : |(y - μ x) ^ 2 / s2 x - 1| ≤ (2 * y ^ 2 + 2 * Cμ ^ 2) / sMin + 1 := by
          calc
            |(y - μ x) ^ 2 / s2 x - 1|
              ≤ |(y - μ x) ^ 2 / s2 x| + |1| := abs_sub _ _
            _ = (y - μ x) ^ 2 / s2 x + 1 := by
                rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hsx_pos, abs_one]
            _ ≤ (2 * y ^ 2 + 2 * Cμ ^ 2) / sMin + 1 :=
                add_le_add (div_le_div₀ (by positivity) hsq_le hsMin_pos (hs_lo x hx)) le_rfl
        exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
      calc
        |(y - μ x) * μ' x / s2 x + s2' x / (2 * s2 x) * ((y - μ x) ^ 2 / s2 x - 1)|
          ≤ |(y - μ x) * μ' x / s2 x| + |s2' x / (2 * s2 x) * ((y - μ x) ^ 2 / s2 x - 1)| :=
            abs_add_le _ _
        _ ≤ (|y| + Cμ) * Bμ / sMin +
              (Bs / (2 * sMin)) * ((2 * y ^ 2 + 2 * Cμ ^ 2) / sMin + 1) :=
            add_le_add ht1 ht2
        _ = D0 + D1 * |y| + D2 * y ^ 2 := by
            dsimp only [D0, D1, D2]
            ring
    rw [gaussianPDFDerivMuVar_apply, abs_mul, abs_of_nonneg hp_nonneg]
    calc
      |(y - μ x) * μ' x / s2 x + s2' x / (2 * s2 x) * ((y - μ x) ^ 2 / s2 x - 1)| *
          ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (s2 x)) y
        ≤ (D0 + D1 * |y| + D2 * y ^ 2) * (P0 * Real.exp (-y ^ 2 / (4 * sMax))) :=
          mul_le_mul hcoeff (hp_bd x hx y) hp_nonneg (by positivity)
      _ = (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) := by ring
  have hp_lip : ∀ x₁ ∈ Metric.ball x₀ r', ∀ x₂ ∈ Metric.ball x₀ r', ∀ y : ℝ,
      |ProbabilityTheory.gaussianPDFReal (μ x₁) (Real.toNNReal (s2 x₁)) y -
          ProbabilityTheory.gaussianPDFReal (μ x₂) (Real.toNNReal (s2 x₂)) y| ≤
        (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) * |x₁ - x₂| := by
    intro x₁ hx₁ x₂ hx₂ y
    have hderiv : ∀ x ∈ Metric.ball x₀ r',
        HasDerivWithinAt
          (fun u ↦ ProbabilityTheory.gaussianPDFReal (μ u) (Real.toNNReal (s2 u)) y)
          (gaussianPDFDerivMuVar (μ x) (μ' x) (s2 x) (s2' x) y)
          (Metric.ball x₀ r') x := fun x hx ↦ by
      have hxc := Metric.ball_subset_closedBall hx
      exact (hasDerivAt_gaussianPDFReal_comp (hμ' x hxc) (hs2' x hxc)
        (hsMin_pos.trans_le (hs_lo x hxc)) y).hasDerivWithinAt
    have hbd : ∀ x ∈ Metric.ball x₀ r',
        ‖gaussianPDFDerivMuVar (μ x) (μ' x) (s2 x) (s2' x) y‖ ≤
          (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hp'_bd x (Metric.ball_subset_closedBall hx) y
    have hmvt := (convex_ball x₀ r').norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd hx₂ hx₁
    simpa [Real.norm_eq_abs] using hmvt
  exact ⟨hp_bd, hp'_bd, hp_lip⟩

/-- Score-function decomposition of the derivative of `twoStepLookaheadPayoff` when integrating
directly against the $x$-dependent Gaussian density
$p(x, y) = \phi_{\mu_n(x, t_{\mathrm{next}}), \sigma_{n,\mathrm{obs}}^2(x, t_{\mathrm{next}})}(y)$:
$$\frac{\mathrm{d}}{\mathrm{d}x} \alpha_{\mathrm{2LEY}}(x)\big|_{x = x_0} =
\int_{\mathbb{R}} \frac{\partial g^*}{\partial x}(x_0, T, y)\, p(x_0, y)\,\mathrm{d}y +
\int_{\mathbb{R}} g^*(x_0, T, y)\, \frac{\partial p}{\partial x}(x_0, y)\,\mathrm{d}y.$$ -/
theorem hasDerivAt_twoStepLookaheadPayoff_scoreFunction {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set ℝ}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ r : ℝ} (hr : 0 < r)
    (hs_pos : ∀ x ∈ Metric.ball x₀ r, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : ℝ × ℝ ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : ℝ → ℝ → ℝ}
    (hc' : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      HasDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c' p.1 p.2) (Metric.ball x₀ r ×ˢ Set.univ))
    {s2' : ℝ → ℝ}
    (hs2' : ∀ x ∈ Metric.ball x₀ r, HasDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousOn s2' (Metric.ball x₀ r))
    {μ' : ℝ → ℝ}
    (hμ' : ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousOn μ' (Metric.ball x₀ r))
    (xqStar : ℝ → ℝ)
    (hxq_uniq : ∀ᵐ y ∂volume,
      xqStar y ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y xq)
          Xset (xqStar y) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y (xqStar y) →
          xq = xqStar y))
    (hxq_meas : AEMeasurable xqStar volume) :
    Integrable
      (fun y : ℝ ↦
        optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
          ProbabilityTheory.gaussianPDFReal
            (gpPosteriorMean k noiseVar pts obs x₀ tNext)
            (Real.toNNReal (gpObsVar k noiseVar pts x₀ tNext)) y)
      volume ∧
    Integrable
      (fun y : ℝ ↦
        optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y *
          gaussianPDFDerivMuVar
            (gpPosteriorMean k noiseVar pts obs x₀ tNext) (μ' x₀)
            (gpObsVar k noiseVar pts x₀ tNext) (s2' x₀) y)
      volume ∧
    HasDerivAt
      (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x)
      ((∫ y : ℝ,
          optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
            ProbabilityTheory.gaussianPDFReal
              (gpPosteriorMean k noiseVar pts obs x₀ tNext)
              (Real.toNNReal (gpObsVar k noiseVar pts x₀ tNext)) y) +
        (∫ y : ℝ,
          optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y *
            gaussianPDFDerivMuVar
              (gpPosteriorMean k noiseVar pts obs x₀ tNext) (μ' x₀)
              (gpObsVar k noiseVar pts x₀ tNext) (s2' x₀) y))
      x₀ := by
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hball_sub : Metric.ball x₀ r' ⊆ Metric.closedBall x₀ r' := Metric.ball_subset_closedBall
  have hclosed_sub : Metric.closedBall x₀ r' ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by dsimp [r']; linarith)
  have hx₀_closed : x₀ ∈ Metric.closedBall x₀ r' := Metric.mem_closedBall_self hr'.le
  have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hK_comp : IsCompact (Metric.closedBall x₀ r') := isCompact_closedBall x₀ r'
  have hK_ne : (Metric.closedBall x₀ r').Nonempty := ⟨x₀, hx₀_closed⟩
  let s2 : ℝ → ℝ := fun x ↦ gpObsVar k noiseVar pts x tNext
  let μ : ℝ → ℝ := fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext
  let cov : ℝ → ℝ → ℝ := fun x xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)
  have hs2_cont : ContinuousOn s2 (Metric.closedBall x₀ r') := fun x hx ↦
    (hs2' x (hclosed_sub hx)).continuousAt.continuousWithinAt
  have hμ_cont : ContinuousOn μ (Metric.closedBall x₀ r') := fun x hx ↦
    (hμ' x (hclosed_sub hx)).continuousAt.continuousWithinAt
  have hcov_cont : Continuous (fun p : ℝ × ℝ ↦ cov p.1 p.2) :=
    continuous_gpPosteriorCov_prod_real noiseVar pts tNext T_hor hk_left hk_right hk_joint
  obtain ⟨x_smin, hx_smin, hs_min_is⟩ := hK_comp.exists_isMinOn hK_ne hs2_cont
  obtain ⟨x_smax, hx_smax, hs_max_is⟩ := hK_comp.exists_isMaxOn hK_ne hs2_cont
  set sMin : ℝ := s2 x_smin
  set sMax : ℝ := s2 x_smax
  have hsMin_pos : 0 < sMin := hs_pos x_smin (hclosed_sub hx_smin)
  have hs_lo : ∀ x ∈ Metric.closedBall x₀ r', sMin ≤ s2 x := fun _ hx ↦ hs_min_is hx
  have hs_hi : ∀ x ∈ Metric.closedBall x₀ r', s2 x ≤ sMax := fun _ hx ↦ hs_max_is hx
  obtain ⟨x_μ, hx_μ, hμ_max_is⟩ := hK_comp.exists_isMaxOn hK_ne hμ_cont.abs
  set Cμ : ℝ := |μ x_μ|
  have hCμ : ∀ x ∈ Metric.closedBall x₀ r', |μ x| ≤ Cμ := fun _ hx ↦ hμ_max_is hx
  have hμT_cont : Continuous (fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) :=
    continuous_gpPosteriorMean T_hor hk_left noiseVar pts obs
  obtain ⟨xq_T, _, hμT_max_is⟩ := hX_comp.exists_isMaxOn hX_ne hμT_cont.continuousOn.abs
  set MT : ℝ := |gpPosteriorMean k noiseVar pts obs xq_T T_hor|
  have hMT : ∀ xq ∈ Xset, |gpPosteriorMean k noiseVar pts obs xq T_hor| ≤ MT :=
    fun _ hxq ↦ hμT_max_is hxq
  obtain ⟨p_cov, _, hcov_max_is⟩ := (hK_comp.prod hX_comp).exists_isMaxOn
    (hK_ne.prod hX_ne) hcov_cont.continuousOn.abs
  set Bcov : ℝ := |cov p_cov.1 p_cov.2|
  have hBcov : ∀ x ∈ Metric.closedBall x₀ r', ∀ xq ∈ Xset, |cov x xq| ≤ Bcov :=
    fun x hx xq hxq ↦ hcov_max_is (Set.mk_mem_prod hx hxq)
  have hc'_closed : ContinuousOn (fun p : ℝ × ℝ ↦ |c' p.1 p.2|) (Metric.closedBall x₀ r' ×ˢ Xset) :=
    (hc'_cont.mono (Set.prod_mono hclosed_sub (Set.subset_univ Xset))).abs
  obtain ⟨p_c, _, hc_max_is⟩ := (hK_comp.prod hX_comp).exists_isMaxOn (hK_ne.prod hX_ne) hc'_closed
  set Bc : ℝ := |c' p_c.1 p_c.2|
  have hBc : ∀ x ∈ Metric.closedBall x₀ r', ∀ xq ∈ Xset, |c' x xq| ≤ Bc :=
    fun x hx xq hxq ↦ hc_max_is (Set.mk_mem_prod hx hxq)
  obtain ⟨x_s2', _, hs2'_max_is⟩ :=
    hK_comp.exists_isMaxOn hK_ne (hs2'_cont.mono hclosed_sub).abs
  set Bs : ℝ := |s2' x_s2'|
  have hBs : ∀ x ∈ Metric.closedBall x₀ r', |s2' x| ≤ Bs := fun _ hx ↦ hs2'_max_is hx
  obtain ⟨x_μ', _, hμ'_max_is⟩ :=
    hK_comp.exists_isMaxOn hK_ne (hμ'_cont.mono hclosed_sub).abs
  set Bμ : ℝ := |μ' x_μ'|
  have hBμ : ∀ x ∈ Metric.closedBall x₀ r', |μ' x| ≤ Bμ := fun _ hx ↦ hμ'_max_is hx
  have hsMin_le_sMax : sMin ≤ sMax := hs_lo x_smax hx_smax
  have hsMax_pos : 0 < sMax := hsMin_pos.trans_le hsMin_le_sMax
  have hCμ_nn : 0 ≤ Cμ := abs_nonneg _
  have hMT_nn : 0 ≤ MT := abs_nonneg _
  have hBcov_nn : 0 ≤ Bcov := abs_nonneg _
  have hBc_nn : 0 ≤ Bc := abs_nonneg _
  have hBs_nn : 0 ≤ Bs := abs_nonneg _
  have hBμ_nn : 0 ≤ Bμ := abs_nonneg _
  set Cg0 : ℝ := MT + (Bcov / sMin) * Cμ
  set Cg1 : ℝ := Bcov / sMin
  have hCg0_nn : 0 ≤ Cg0 := by positivity
  have hCg1_nn : 0 ≤ Cg1 := by positivity
  have hg_bd : ∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      |optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x y| ≤ Cg0 + Cg1 * |y| := by
    intro x hx y
    have hsx_pos : 0 < s2 x := hsMin_pos.trans_le (hs_lo x hx)
    have hmean_bd : ∀ xq ∈ Xset, |augmentedHorizonMean k noiseVar pts obs tNext T_hor x y xq| ≤
        Cg0 + Cg1 * |y| := by
      intro xq hxq
      rw [augmentedHorizonMean_apply, gpPosteriorMean_snoc_eq hk hK obs hsx_pos xq T_hor y]
      have h1 : |gpPosteriorMean k noiseVar pts obs xq T_hor| ≤ MT := hMT xq hxq
      have h2 : |cov x xq / s2 x| ≤ Bcov / sMin := by
        rw [abs_div, abs_of_pos hsx_pos]
        exact div_le_div₀ hBcov_nn (hBcov x hx xq hxq) hsMin_pos (hs_lo x hx)
      have h3 : |y - μ x| ≤ |y| + Cμ := by
        calc
          |y - μ x| ≤ |y| + |μ x| := abs_sub y (μ x)
          _ ≤ |y| + Cμ := add_le_add le_rfl (hCμ x hx)
      calc
        |gpPosteriorMean k noiseVar pts obs xq T_hor + cov x xq / s2 x * (y - μ x)|
          ≤ |gpPosteriorMean k noiseVar pts obs xq T_hor| + |cov x xq / s2 x * (y - μ x)| :=
            abs_add_le _ _
        _ = |gpPosteriorMean k noiseVar pts obs xq T_hor| + |cov x xq / s2 x| * |y - μ x| := by
            rw [abs_mul]
        _ ≤ MT + (Bcov / sMin) * (|y| + Cμ) :=
            add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
        _ = Cg0 + Cg1 * |y| := by
            dsimp [Cg0, Cg1]
            ring
    rw [optimalHorizonPayoff_def]
    obtain ⟨xq₀, hxq₀⟩ := hX_ne
    have hcont := continuous_augmentedHorizonMean noiseVar pts obs tNext T_hor hk_left x y
    have himg_ne : ((fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x y xq) ''
        Xset).Nonempty := ⟨_, Set.mem_image_of_mem _ hxq₀⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hle : -(Cg0 + Cg1 * |y|) ≤ augmentedHorizonMean k noiseVar pts obs tNext T_hor x y xq₀ :=
        (abs_le.mp (hmean_bd xq₀ hxq₀)).1
      exact hle.trans (le_csSup (hX_comp.image hcont).bddAbove ⟨xq₀, hxq₀, rfl⟩)
    · refine csSup_le himg_ne ?_
      rintro _ ⟨xq, hxq, rfl⟩
      exact (abs_le.mp (hmean_bd xq hxq)).2
  set A0 : ℝ := ((Bc * sMax + Bcov * Bs) / sMin ^ 2) * Cμ + (Bcov / sMin) * Bμ
  set A1 : ℝ := (Bc * sMax + Bcov * Bs) / sMin ^ 2
  have hA0_nn : 0 ≤ A0 := by
    dsimp only [A0]
    positivity
  have hA1_nn : 0 ≤ A1 := by
    dsimp only [A1]
    positivity
  have hg_lip : ∀ x₁ ∈ Metric.ball x₀ r', ∀ x₂ ∈ Metric.ball x₀ r', ∀ y : ℝ,
      |optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₁ y -
        optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₂ y| ≤
      (A0 + A1 * |y|) * |x₁ - x₂| := by
    intro x₁ hx₁ x₂ hx₂ y
    have hmean_lip : ∀ xq ∈ Xset,
        |augmentedHorizonMean k noiseVar pts obs tNext T_hor x₁ y xq -
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₂ y xq| ≤
          (A0 + A1 * |y|) * |x₁ - x₂| := by
      intro xq hxq
      have hderiv : ∀ x ∈ Metric.ball x₀ r',
          HasDerivWithinAt
            (fun u ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor u y xq)
            (optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x xq y)
            (Metric.ball x₀ r') x := by
        intro x hx
        have hxc := hclosed_sub (hball_sub hx)
        have hd := hasDerivAt_augmentedHorizonMean_schur hk noiseVar pts hK obs tNext T_hor y xq
          (hs_pos x hxc) (hc' x hxc xq hxq) (hs2' x hxc) (hμ' x hxc)
        exact hd.hasDerivWithinAt
      have hbd : ∀ x ∈ Metric.ball x₀ r',
          ‖optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x xq y‖ ≤
          A0 + A1 * |y| := by
        intro x hx
        have hxc := hball_sub hx
        have hsx_pos : 0 < s2 x := hsMin_pos.trans_le (hs_lo x hxc)
        rw [Real.norm_eq_abs, optimalHorizonPayoffDeriv_apply]
        have hnum : |c' x xq * s2 x - cov x xq * s2' x| ≤ Bc * sMax + Bcov * Bs := by
          calc
            |c' x xq * s2 x - cov x xq * s2' x|
              ≤ |c' x xq * s2 x| + |cov x xq * s2' x| := abs_sub _ _
            _ = |c' x xq| * |s2 x| + |cov x xq| * |s2' x| := by rw [abs_mul, abs_mul]
            _ ≤ Bc * sMax + Bcov * Bs := by
                refine add_le_add
                  (mul_le_mul (hBc x hxc xq hxq)
                    (by rw [abs_of_pos hsx_pos]; exact hs_hi x hxc) (abs_nonneg _) hBc_nn)
                  (mul_le_mul (hBcov x hxc xq hxq) (hBs x hxc) (abs_nonneg _) hBcov_nn)
        have hratio1 : |(c' x xq * s2 x - cov x xq * s2' x) / s2 x ^ 2| ≤ A1 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hsx_pos)]
          exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hsMin_pos)
            (sq_le_sq' (by linarith [hs_lo x hxc]) (hs_lo x hxc))
        have hy_bd : |y - μ x| ≤ |y| + Cμ := by
          calc
            |y - μ x| ≤ |y| + |μ x| := abs_sub _ _
            _ ≤ |y| + Cμ := add_le_add le_rfl (hCμ x hxc)
        have hratio2 : |cov x xq / s2 x * μ' x| ≤ (Bcov / sMin) * Bμ := by
          rw [abs_mul, abs_div, abs_of_pos hsx_pos]
          exact mul_le_mul (div_le_div₀ hBcov_nn (hBcov x hxc xq hxq) hsMin_pos (hs_lo x hxc))
            (hBμ x hxc) (abs_nonneg _) (by positivity)
        calc
          |((c' x xq * s2 x - cov x xq * s2' x) / s2 x ^ 2) * (y - μ x) -
              (cov x xq / s2 x) * μ' x|
            ≤ |((c' x xq * s2 x - cov x xq * s2' x) / s2 x ^ 2) * (y - μ x)| +
                |cov x xq / s2 x * μ' x| := abs_sub _ _
          _ = |(c' x xq * s2 x - cov x xq * s2' x) / s2 x ^ 2| * |y - μ x| +
                |cov x xq / s2 x * μ' x| := by rw [abs_mul]
          _ ≤ A1 * (|y| + Cμ) + (Bcov / sMin) * Bμ :=
              add_le_add (mul_le_mul hratio1 hy_bd (abs_nonneg _) hA1_nn) hratio2
          _ = A0 + A1 * |y| := by
              dsimp [A0, A1]
              ring
      have hmvt := (convex_ball x₀ r').norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbd hx₂ hx₁
      simpa [Real.norm_eq_abs] using hmvt
    rw [optimalHorizonPayoff_def, optimalHorizonPayoff_def]
    exact abs_sSup_sub_sSup_le_of_forall hX_comp
      (continuous_augmentedHorizonMean noiseVar pts obs tNext T_hor hk_left x₁ y)
      (continuous_augmentedHorizonMean noiseVar pts obs tNext T_hor hk_left x₂ y)
      (by positivity) hmean_lip
  let p : ℝ → ℝ → ℝ := fun x y ↦
    ProbabilityTheory.gaussianPDFReal (μ x) (Real.toNNReal (s2 x)) y
  let p' : ℝ → ℝ → ℝ := fun x y ↦
    gaussianPDFDerivMuVar (μ x) (μ' x) (s2 x) (s2' x) y
  set E_shift : ℝ := Real.exp (Cμ ^ 2 / (2 * sMin))
  set P0 : ℝ := (Real.sqrt (2 * Real.pi * sMin))⁻¹ * E_shift
  have hP0_nn : 0 ≤ P0 := by positivity
  set D0 : ℝ := Cμ * Bμ / sMin + (Bs / (2 * sMin)) * (2 * Cμ ^ 2 / sMin + 1)
  set D1 : ℝ := Bμ / sMin
  set D2 : ℝ := Bs / sMin ^ 2
  have hgauss_bds := adaptiveGaussian_bounds_and_lip hsMin_pos hCμ_nn hBs_nn hBμ_nn
    hs_lo hs_hi hCμ hBs hBμ (fun x hx ↦ hμ' x (hclosed_sub hx)) (fun x hx ↦ hs2' x (hclosed_sub hx))
  have hp_bd : ∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      p x y ≤ P0 * Real.exp (-y ^ 2 / (4 * sMax)) := hgauss_bds.1
  have hp'_bd : ∀ x ∈ Metric.closedBall x₀ r', ∀ y : ℝ,
      |p' x y| ≤ (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) :=
    hgauss_bds.2.1
  have hp_lip : ∀ x₁ ∈ Metric.ball x₀ r', ∀ x₂ ∈ Metric.ball x₀ r', ∀ y : ℝ,
      |p x₁ y - p x₂ y| ≤
        (D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax)) * |x₁ - x₂| :=
    hgauss_bds.2.2
  set K0 : ℝ := P0 * (A0 + Cg0 * D0)
  set K1 : ℝ := P0 * (A1 + Cg0 * D1 + Cg1 * D0)
  set K2 : ℝ := P0 * (Cg0 * D2 + Cg1 * D1)
  set K3 : ℝ := P0 * (Cg1 * D2)
  set Ktot : ℝ := K0 + K1 + K2 + K3
  have hK_nn : 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ K3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [K0, K1, K2, K3, D0, D1, D2]
      positivity
  let qPoly : ℝ[X] := C Ktot * (1 + X ^ 2 + X ^ 4)
  have hq_env_int :
      Integrable (fun y : ℝ ↦ qPoly.eval y * Real.exp (-y ^ 2 / (4 * sMax))) volume :=
    integrable_eval_mul_exp_quarter_div qPoly hsMax_pos
  let F : ℝ → ℝ → ℝ := fun x y ↦
    optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x y * p x y
  let F' : ℝ → ℝ := fun y ↦
    optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
      p x₀ y +
      optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y * p' x₀ y
  let bound : ℝ → ℝ := fun y ↦ qPoly.eval y * Real.exp (-y ^ 2 / (4 * sMax))
  have hF_lip : ∀ᵐ y ∂volume, LipschitzOnWith (Real.nnabs (bound y)) (F · y)
      (Metric.ball x₀ r') := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    have h_abs : |F x₁ y - F x₂ y| ≤ bound y * |x₁ - x₂| := by
      have hp1 : 0 ≤ p x₁ y := ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
      have hid : F x₁ y - F x₂ y =
          (optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₁ y -
            optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₂ y) * p x₁ y +
          optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₂ y * (p x₁ y - p x₂ y) := by
        dsimp [F]
        ring
      have hpoly_le : K0 + K1 * |y| + K2 * y ^ 2 + K3 * |y| ^ 3 ≤ qPoly.eval y := by
        obtain ⟨hy1, hy3⟩ := poly_abs_bounds y
        have hq_eval : qPoly.eval y = Ktot * (1 + y ^ 2 + y ^ 4) := by
          simp [qPoly]
        rw [hq_eval]
        have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
        have hy4_nn : 0 ≤ y ^ 4 := by positivity
        have h1_le : 1 ≤ 1 + y ^ 2 + y ^ 4 := by linarith
        have hy1_le : |y| ≤ 1 + y ^ 2 + y ^ 4 := hy1.trans (by linarith)
        have hy2_le : y ^ 2 ≤ 1 + y ^ 2 + y ^ 4 := by linarith
        have hy3_le : |y| ^ 3 ≤ 1 + y ^ 2 + y ^ 4 := hy3.trans (by linarith)
        have h1 : K0 ≤ K0 * (1 + y ^ 2 + y ^ 4) := le_mul_of_one_le_right hK_nn.1 h1_le
        have h2 : K1 * |y| ≤ K1 * (1 + y ^ 2 + y ^ 4) :=
          mul_le_mul_of_nonneg_left hy1_le hK_nn.2.1
        have h3 : K2 * y ^ 2 ≤ K2 * (1 + y ^ 2 + y ^ 4) :=
          mul_le_mul_of_nonneg_left hy2_le hK_nn.2.2.1
        have h4 : K3 * |y| ^ 3 ≤ K3 * (1 + y ^ 2 + y ^ 4) :=
          mul_le_mul_of_nonneg_left hy3_le hK_nn.2.2.2
        have hsum_eq : Ktot * (1 + y ^ 2 + y ^ 4) =
            K0 * (1 + y ^ 2 + y ^ 4) + K1 * (1 + y ^ 2 + y ^ 4) +
              K2 * (1 + y ^ 2 + y ^ 4) + K3 * (1 + y ^ 2 + y ^ 4) := by
          dsimp only [Ktot]
          ring
        linarith
      calc
        |F x₁ y - F x₂ y|
          ≤ |optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₁ y -
                optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₂ y| * p x₁ y +
              |optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₂ y| *
                |p x₁ y - p x₂ y| := by
            rw [hid]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg hp1]
            · rw [abs_mul]
        _ ≤ ((A0 + A1 * |y|) * |x₁ - x₂|) * (P0 * Real.exp (-y ^ 2 / (4 * sMax))) +
              (Cg0 + Cg1 * |y|) * ((D0 + D1 * |y| + D2 * y ^ 2) * P0 *
                Real.exp (-y ^ 2 / (4 * sMax)) * |x₁ - x₂|) := by
            refine add_le_add
              (mul_le_mul (hg_lip x₁ hx₁ x₂ hx₂ y) (hp_bd x₁ (hball_sub hx₁) y) hp1 (by positivity))
              (mul_le_mul (hg_bd x₂ (hball_sub hx₂) y) (hp_lip x₁ hx₁ x₂ hx₂ y)
                (abs_nonneg _) (by positivity))
        _ = (K0 + K1 * |y| + K2 * y ^ 2 + K3 * |y| ^ 3) * Real.exp (-y ^ 2 / (4 * sMax)) *
              |x₁ - x₂| := by
            have hpoly_eq :
                ((A0 + A1 * |y|) * |x₁ - x₂|) * (P0 * Real.exp (-y ^ 2 / (4 * sMax))) +
                  (Cg0 + Cg1 * |y|) * ((D0 + D1 * |y| + D2 * y ^ 2) * P0 *
                    Real.exp (-y ^ 2 / (4 * sMax)) * |x₁ - x₂|) =
                  ((P0 * (A0 + Cg0 * D0) +
                    P0 * (A1 + Cg0 * D1 + Cg1 * D0) * |y| +
                    P0 * (Cg0 * D2) * y ^ 2 +
                    P0 * (Cg1 * D1) * (|y| * |y|) +
                    P0 * (Cg1 * D2) * (|y| * y ^ 2)) *
                    Real.exp (-y ^ 2 / (4 * sMax))) * |x₁ - x₂| := by
              ring
            have hy_sq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
            have hy_cu : |y| * y ^ 2 = |y| ^ 3 := by rw [← sq_abs y, ← pow_succ']
            have hK2 : P0 * (Cg0 * D2) * y ^ 2 + P0 * (Cg1 * D1) * y ^ 2 = K2 * y ^ 2 := by
              dsimp only [K2]
              ring
            rw [hpoly_eq, hy_sq, hy_cu,
              show P0 * (A0 + Cg0 * D0) = K0 from rfl,
              show P0 * (A1 + Cg0 * D1 + Cg1 * D0) = K1 from rfl,
              show P0 * (Cg1 * D2) = K3 from rfl,
              add_assoc (K0 + K1 * |y|), hK2]
        _ ≤ (qPoly.eval y * Real.exp (-y ^ 2 / (4 * sMax))) * |x₁ - x₂| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le) (abs_nonneg _)
    have hbound_nn : 0 ≤ bound y := by
      have hq_nn : 0 ≤ qPoly.eval y := by
        simp only [qPoly, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X]
        have hKtot_nn : 0 ≤ Ktot := by
          dsimp only [Ktot]
          linarith [hK_nn.1, hK_nn.2.1, hK_nn.2.2.1, hK_nn.2.2.2]
        have hy4_nn : 0 ≤ y ^ 4 := by positivity
        exact mul_nonneg hKtot_nn (by linarith [sq_nonneg y, hy4_nn])
      exact mul_nonneg hq_nn (Real.exp_pos _).le
    simpa [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hbound_nn] using h_abs
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr') fun x _ ↦ ?_
    have hg_c : Continuous (fun y ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x y) :=
      continuous_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_left x
    have hp_m : Measurable (fun y ↦ p x y) :=
      ProbabilityTheory.measurable_gaussianPDFReal (μ x) (Real.toNNReal (s2 x))
    exact (hg_c.measurable.mul hp_m).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have hg_int := integrable_optimalHorizonPayoff_gaussianReal
      noiseVar pts obs tNext T_hor hX_comp hk_left x₀ (μ x₀) (Real.toNNReal (s2 x₀))
    have hv_ne : Real.toNNReal (s2 x₀) ≠ 0 :=
      ne_of_gt (Real.toNNReal_pos.mpr (hs_pos x₀ hx₀_ball))
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero (μ x₀) hv_ne,
      integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hg_int
    refine hg_int.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [F, p, mul_comm]
  have hc'_x₀_cont : Continuous (fun xq ↦ c' x₀ xq) :=
    hc'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun xq ↦ ⟨hx₀_ball, Set.mem_univ xq⟩)
  have hterm1_meas : AEStronglyMeasurable
      (fun y : ℝ ↦
        optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
          p x₀ y)
      volume := by
    have hcov_x₀ : Continuous (fun xq ↦ cov x₀ xq) :=
      hcov_cont.comp (continuous_const.prodMk continuous_id)
    have hA_meas : AEMeasurable
        (fun y ↦ (c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀) / s2 x₀ ^ 2) volume :=
      (((hc'_x₀_cont.mul continuous_const).sub
        (hcov_x₀.mul continuous_const)).div_const _).measurable.comp_aemeasurable hxq_meas
    have hB_meas : AEMeasurable (fun y ↦ cov x₀ (xqStar y) / s2 x₀ * μ' x₀) volume :=
      ((hcov_x₀.div_const _).mul continuous_const).measurable.comp_aemeasurable hxq_meas
    have hp_m : Measurable (fun y ↦ p x₀ y) :=
      ProbabilityTheory.measurable_gaussianPDFReal (μ x₀) (Real.toNNReal (s2 x₀))
    have hfun :
        (fun y : ℝ ↦
          optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
            p x₀ y) =
          fun y : ℝ ↦
            (((c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀) / s2 x₀ ^ 2) *
              (y - μ x₀) - (cov x₀ (xqStar y) / s2 x₀ * μ' x₀)) * p x₀ y := by
      ext y
      simp [optimalHorizonPayoffDeriv_apply, s2, cov, μ]
    rw [hfun]
    exact (((hA_meas.mul (measurable_id.sub_const _).aemeasurable).sub hB_meas).mul
      hp_m.aemeasurable).aestronglyMeasurable
  have hterm2_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y * p' x₀ y)
      volume := by
    have hg_c :
        Continuous (fun y ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y) :=
      continuous_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_left x₀
    have hp_m : Measurable (fun y ↦ p x₀ y) :=
      ProbabilityTheory.measurable_gaussianPDFReal (μ x₀) (Real.toNNReal (s2 x₀))
    have hp'_m : Measurable (fun y ↦ p' x₀ y) := by
      dsimp only [p', gaussianPDFDerivMuVar]
      exact ((((measurable_id.sub_const _).mul_const _).div_const _).add
        (((((measurable_id.sub_const _).pow_const 2).div_const _).sub_const _).const_mul _)).mul
          hp_m
    exact (hg_c.measurable.mul hp'_m).aestronglyMeasurable
  have hterm1_int : Integrable
      (fun y : ℝ ↦
        optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
          p x₀ y)
      volume := by
    let Q1 : ℝ[X] := C (P0 * (A0 + A1)) * (1 + X ^ 2)
    have hQ1_env : Integrable (fun y : ℝ ↦ Q1.eval y * Real.exp (-y ^ 2 / (4 * sMax))) volume :=
      integrable_eval_mul_exp_quarter_div Q1 hsMax_pos
    refine hQ1_env.mono' hterm1_meas ?_
    filter_upwards [hxq_uniq] with y ⟨hxq_mem, _, _⟩
    have hs₀_pos : 0 < s2 x₀ := hsMin_pos.trans_le (hs_lo x₀ hx₀_closed)
    have hp₀_nn : 0 ≤ p x₀ y := ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
    have hderiv_bd : |optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ'
        x₀ (xqStar y) y| ≤ A0 + A1 * |y| := by
      rw [optimalHorizonPayoffDeriv_apply]
      have hnum : |c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀| ≤
          Bc * sMax + Bcov * Bs := by
        calc
          |c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀|
            ≤ |c' x₀ (xqStar y) * s2 x₀| + |cov x₀ (xqStar y) * s2' x₀| := abs_sub _ _
          _ = |c' x₀ (xqStar y)| * |s2 x₀| + |cov x₀ (xqStar y)| * |s2' x₀| := by
              rw [abs_mul, abs_mul]
          _ ≤ Bc * sMax + Bcov * Bs := add_le_add
              (mul_le_mul (hBc x₀ hx₀_closed _ hxq_mem)
                (by rw [abs_of_pos hs₀_pos]; exact hs_hi x₀ hx₀_closed) (abs_nonneg _) hBc_nn)
              (mul_le_mul (hBcov x₀ hx₀_closed _ hxq_mem) (hBs x₀ hx₀_closed)
                (abs_nonneg _) hBcov_nn)
      have hr1 : |(c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀) / s2 x₀ ^ 2| ≤ A1 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hs₀_pos)]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hsMin_pos)
          (sq_le_sq' (by linarith [hs_lo x₀ hx₀_closed]) (hs_lo x₀ hx₀_closed))
      have hy_bd : |y - μ x₀| ≤ |y| + Cμ :=
        (abs_sub y (μ x₀)).trans (add_le_add le_rfl (hCμ x₀ hx₀_closed))
      have hr2 : |cov x₀ (xqStar y) / s2 x₀ * μ' x₀| ≤ (Bcov / sMin) * Bμ := by
        rw [abs_mul, abs_div, abs_of_pos hs₀_pos]
        exact mul_le_mul (div_le_div₀ hBcov_nn (hBcov x₀ hx₀_closed _ hxq_mem) hsMin_pos
          (hs_lo x₀ hx₀_closed)) (hBμ x₀ hx₀_closed) (abs_nonneg _) (by positivity)
      calc
        |((c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀) / s2 x₀ ^ 2) * (y - μ x₀) -
            (cov x₀ (xqStar y) / s2 x₀) * μ' x₀|
          ≤ |((c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀) / s2 x₀ ^ 2) * (y - μ x₀)| +
              |cov x₀ (xqStar y) / s2 x₀ * μ' x₀| := abs_sub _ _
        _ = |(c' x₀ (xqStar y) * s2 x₀ - cov x₀ (xqStar y) * s2' x₀) / s2 x₀ ^ 2| * |y - μ x₀| +
              |cov x₀ (xqStar y) / s2 x₀ * μ' x₀| := by rw [abs_mul]
        _ ≤ A1 * (|y| + Cμ) + (Bcov / sMin) * Bμ :=
            add_le_add (mul_le_mul hr1 hy_bd (abs_nonneg _) hA1_nn) hr2
        _ = A0 + A1 * |y| := by dsimp [A0, A1]; ring
    have hpoly : P0 * (A0 + A1 * |y|) ≤ Q1.eval y := by
      have h1 : |y| ≤ 1 + y ^ 2 := (poly_abs_bounds y).1
      have hQ_eval : Q1.eval y = P0 * (A0 + A1) * (1 + y ^ 2) := by simp [Q1]
      rw [hQ_eval]
      have h1_le : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
      have ha : P0 * A0 ≤ P0 * A0 * (1 + y ^ 2) :=
        le_mul_of_one_le_right (mul_nonneg hP0_nn hA0_nn) h1_le
      have hb : P0 * A1 * |y| ≤ P0 * A1 * (1 + y ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hP0_nn hA1_nn)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp₀_nn]
    calc
      |optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y| *
          p x₀ y
        ≤ (A0 + A1 * |y|) * (P0 * Real.exp (-y ^ 2 / (4 * sMax))) :=
          mul_le_mul hderiv_bd (hp_bd x₀ hx₀_closed y) hp₀_nn (by positivity)
      _ = P0 * (A0 + A1 * |y|) * Real.exp (-y ^ 2 / (4 * sMax)) := by
          rw [mul_left_comm (A0 + A1 * |y|) P0 (Real.exp (-y ^ 2 / (4 * sMax))), ← mul_assoc]
      _ ≤ Q1.eval y * Real.exp (-y ^ 2 / (4 * sMax)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  have hterm2_int : Integrable
      (fun y : ℝ ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y * p' x₀ y)
      volume := by
    let L2 : ℝ := P0 * (Cg0 * D0 + (Cg0 * D1 + Cg1 * D0) + (Cg0 * D2 + Cg1 * D1) + Cg1 * D2)
    let Q2 : ℝ[X] := C L2 * (1 + X ^ 2 + X ^ 4)
    have hQ2_env : Integrable (fun y : ℝ ↦ Q2.eval y * Real.exp (-y ^ 2 / (4 * sMax))) volume :=
      integrable_eval_mul_exp_quarter_div Q2 hsMax_pos
    refine hQ2_env.mono' hterm2_meas (Filter.Eventually.of_forall fun y ↦ ?_)
    have hpoly : (Cg0 + Cg1 * |y|) * ((D0 + D1 * |y| + D2 * y ^ 2) * P0) ≤ Q2.eval y := by
      obtain ⟨hy1, hy3⟩ := poly_abs_bounds y
      have hy_sq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
      have hy_cu : |y| * y ^ 2 = |y| ^ 3 := by rw [← sq_abs y, ← pow_succ']
      have hQ_eval : Q2.eval y = L2 * (1 + y ^ 2 + y ^ 4) := by simp [Q2]
      rw [hQ_eval]
      have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
      have hD1 : 0 ≤ D1 := by dsimp only [D1]; positivity
      have hD2 : 0 ≤ D2 := by dsimp only [D2]; positivity
      have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
      have hy4_nn : 0 ≤ y ^ 4 := by positivity
      have h1_le : 1 ≤ 1 + y ^ 2 + y ^ 4 := by linarith
      have hy1_le : |y| ≤ 1 + y ^ 2 + y ^ 4 := hy1.trans (by linarith)
      have hy2_le : y ^ 2 ≤ 1 + y ^ 2 + y ^ 4 := by linarith
      have hy3_le : |y| ^ 3 ≤ 1 + y ^ 2 + y ^ 4 := hy3.trans (by linarith)
      have hprod_eq : (Cg0 + Cg1 * |y|) * ((D0 + D1 * |y| + D2 * y ^ 2) * P0) =
          P0 * (Cg0 * D0) + P0 * (Cg0 * D1 + Cg1 * D0) * |y| +
            P0 * (Cg0 * D2) * y ^ 2 + P0 * (Cg1 * D1) * (|y| * |y|) +
            P0 * (Cg1 * D2) * (|y| * y ^ 2) := by ring
      rw [hprod_eq, hy_sq, hy_cu]
      have h0 : P0 * (Cg0 * D0) ≤ P0 * (Cg0 * D0) * (1 + y ^ 2 + y ^ 4) :=
        le_mul_of_one_le_right (mul_nonneg hP0_nn (mul_nonneg hCg0_nn hD0)) h1_le
      have h1 : P0 * (Cg0 * D1 + Cg1 * D0) * |y| ≤
          P0 * (Cg0 * D1 + Cg1 * D0) * (1 + y ^ 2 + y ^ 4) :=
        mul_le_mul_of_nonneg_left hy1_le
          (mul_nonneg hP0_nn (add_nonneg (mul_nonneg hCg0_nn hD1) (mul_nonneg hCg1_nn hD0)))
      have h2a : P0 * (Cg0 * D2) * y ^ 2 ≤ P0 * (Cg0 * D2) * (1 + y ^ 2 + y ^ 4) :=
        mul_le_mul_of_nonneg_left hy2_le (mul_nonneg hP0_nn (mul_nonneg hCg0_nn hD2))
      have h2b : P0 * (Cg1 * D1) * y ^ 2 ≤ P0 * (Cg1 * D1) * (1 + y ^ 2 + y ^ 4) :=
        mul_le_mul_of_nonneg_left hy2_le (mul_nonneg hP0_nn (mul_nonneg hCg1_nn hD1))
      have h3 : P0 * (Cg1 * D2) * |y| ^ 3 ≤
          P0 * (Cg1 * D2) * (1 + y ^ 2 + y ^ 4) :=
        mul_le_mul_of_nonneg_left hy3_le (mul_nonneg hP0_nn (mul_nonneg hCg1_nn hD2))
      have hL2 : L2 * (1 + y ^ 2 + y ^ 4) =
          P0 * (Cg0 * D0) * (1 + y ^ 2 + y ^ 4) +
            P0 * (Cg0 * D1 + Cg1 * D0) * (1 + y ^ 2 + y ^ 4) +
            P0 * (Cg0 * D2) * (1 + y ^ 2 + y ^ 4) +
            P0 * (Cg1 * D1) * (1 + y ^ 2 + y ^ 4) +
            P0 * (Cg1 * D2) * (1 + y ^ 2 + y ^ 4) := by
        dsimp only [L2]
        ring
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y| * |p' x₀ y|
        ≤ (Cg0 + Cg1 * |y|) *
            ((D0 + D1 * |y| + D2 * y ^ 2) * P0 * Real.exp (-y ^ 2 / (4 * sMax))) :=
          mul_le_mul (hg_bd x₀ hx₀_closed y) (hp'_bd x₀ hx₀_closed y)
            (abs_nonneg _) (by positivity)
      _ = (Cg0 + Cg1 * |y|) * ((D0 + D1 * |y| + D2 * y ^ 2) * P0) *
            Real.exp (-y ^ 2 / (4 * sMax)) := by ring
      _ ≤ Q2.eval y * Real.exp (-y ^ 2 / (4 * sMax)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  have hF'_meas : AEStronglyMeasurable F' volume := hterm1_meas.add hterm2_meas
  have hF_diff : ∀ᵐ y ∂volume, HasDerivAt (F · y) (F' y) x₀ := by
    filter_upwards [hxq_uniq] with y ⟨hxq_mem, hxq_max, hxq_uniq_y⟩
    have hc'_ca : ContinuousAt (fun q : ℝ × ℝ ↦ c' q.1 q.2) (x₀, xqStar y) :=
      hc'_cont.continuousAt
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx₀_ball, Set.mem_univ _⟩)
    have hs2'_ca : ContinuousAt s2' x₀ :=
      hs2'_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    have hμ'_ca : ContinuousAt μ' x₀ :=
      hμ'_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    have hg_deriv := hasDerivAt_optimalHorizonPayoff hk noiseVar pts hK obs tNext T_hor
      hX_ne hX_comp y (hs_pos x₀ hx₀_ball) hxq_mem hxq_max hxq_uniq_y hk_left hk_right hk_joint
      ⟨Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr, hc'⟩ hc'_ca
      ⟨Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr, hs2'⟩ hs2'_ca
      ⟨Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr, hμ'⟩ hμ'_ca
    have hp_deriv := hasDerivAt_gaussianPDFReal_comp
      (hμ' x₀ hx₀_ball) (hs2' x₀ hx₀_ball) (hs_pos x₀ hx₀_ball) y
    exact hg_deriv.mul hp_deriv
  have key := hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds x₀ hr') hF_meas hF_int hF'_meas hF_lip hq_env_int hF_diff
  have heq : (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x) =ᶠ[𝓝 x₀]
      fun x ↦ ∫ y : ℝ, F x y := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr'] with x hx
    exact twoStepLookaheadPayoff_eq_integral_gaussianPDFReal
      k noiseVar pts obs tNext T_hor Xset x (hs_pos x (hclosed_sub (hball_sub hx)))
  have hsplit_int : ∫ y : ℝ, F' y =
      (∫ y : ℝ,
        optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀ (xqStar y) y *
          p x₀ y) +
      (∫ y : ℝ, optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y * p' x₀ y) :=
    MeasureTheory.integral_add hterm1_int hterm2_int
  refine ⟨hterm1_int, hterm2_int, (key.2.congr_of_eventuallyEq heq).congr_deriv hsplit_int⟩

/-- Exact comparison between the score-function decomposition and the standard normal
reparameterization derivative: the omitted score-function term
$\int_{\mathbb{R}} g^*(x_0, T, y)\, \partial_x p(x_0, y)\,\mathrm{d}y$ equals the difference
between the true derivative $\mathbb{E}_Z[\mathrm{reparamPathwiseDeriv}(x_0, x_q^*(Z), Z)]$
and the naive fixed-density derivative integral
$\int_{\mathbb{R}} \frac{\partial g^*}{\partial x}(x_0, T, y)\, p(x_0, y)\,\mathrm{d}y$. -/
theorem scoreFunctionTerm_eq_sub {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set ℝ}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ r : ℝ} (hr : 0 < r)
    (hs_pos : ∀ x ∈ Metric.ball x₀ r, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : ℝ × ℝ ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : ℝ → ℝ → ℝ}
    (hc' : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      HasDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c' p.1 p.2) (Metric.ball x₀ r ×ˢ Set.univ))
    {s2' : ℝ → ℝ}
    (hs2' : ∀ x ∈ Metric.ball x₀ r, HasDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousOn s2' (Metric.ball x₀ r))
    {μ' : ℝ → ℝ}
    (hμ' : ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousOn μ' (Metric.ball x₀ r))
    {L : ℝ}
    (h_lip : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      LipschitzOnWith (Real.nnabs (L * |z|))
        (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
        (Metric.ball x₀ r))
    (xqStarObs : ℝ → ℝ)
    (hxqObs_uniq : ∀ᵐ y ∂volume,
      xqStarObs y ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y xq)
          Xset (xqStarObs y) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y (xqStarObs y) →
          xq = xqStarObs y))
    (hxqObs_meas : AEMeasurable xqStarObs volume)
    (xqStarStd : ℝ → ℝ)
    (hxqStd_uniq : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      xqStarStd z ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq) Xset (xqStarStd z) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) (xqStarStd z) →
          xq = xqStarStd z))
    (hgrad_meas : AEStronglyMeasurable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStarStd z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    (∫ y : ℝ,
      optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x₀ y *
        gaussianPDFDerivMuVar
          (gpPosteriorMean k noiseVar pts obs x₀ tNext) (μ' x₀)
          (gpObsVar k noiseVar pts x₀ tNext) (s2' x₀) y) =
      (∫ z : ℝ,
        reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStarStd z) z
        ∂(ProbabilityTheory.gaussianReal 0 1)) -
      (∫ y : ℝ,
        optimalHorizonPayoffDeriv k noiseVar pts obs tNext T_hor c' s2' μ' x₀
            (xqStarObs y) y *
          ProbabilityTheory.gaussianPDFReal
            (gpPosteriorMean k noiseVar pts obs x₀ tNext)
            (Real.toNNReal (gpObsVar k noiseVar pts x₀ tNext)) y) := by
  have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hscore := hasDerivAt_twoStepLookaheadPayoff_scoreFunction hk noiseVar pts hK obs tNext T_hor
    hX_ne hX_comp hr hs_pos hk_left hk_right hk_joint hc' hc'_cont hs2' hs2'_cont hμ'
    hμ'_cont xqStarObs hxqObs_uniq hxqObs_meas
  have hreparam := hasDerivAt_reparamTwoStepLookahead hk noiseVar pts hK obs tNext T_hor
    hX_ne hX_comp hr hs_pos hk_left hk_right hk_joint hc'
    (fun xq _ ↦ hc'_cont.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx₀_ball, Set.mem_univ xq⟩))
    hs2' (hs2'_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_ball))
    hμ' (hμ'_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_ball))
    h_lip xqStarStd hxqStd_uniq hgrad_meas
  have heq := hscore.2.2.unique hreparam.2
  linarith

end ScoreFunctionDecomposition

end Papers.arxiv_2006_08037
