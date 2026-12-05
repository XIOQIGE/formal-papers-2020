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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2006_08037.EnvelopeGradient
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.LookaheadAcquisition

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gradient-Expectation Interchange and Reparameterization Gradients

This module formalizes the differentiation-expectation interchange theorem (Theorem 3.1) and the
pathwise standard normal reparameterization gradient of `twoStepLookaheadPayoff` from Renganathan,
Larson, and Wild (*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
Optimization*, `arXiv:2006.08037v1`, Sections 2–3 and Supplementary Material):

1. **Repaired Leibniz differentiation-expectation interchange (Theorem 3.1)**:
   * `Papers.arxiv_2006_08037.hasFDerivAt_expectation_of_dominated` and
     `Papers.arxiv_2006_08037.hasDerivAt_expectation_of_dominated`: dominated differentiation
     under the expectation integral with matching $q_0, q_1 \in L^1(\mathcal{Y})$ envelopes.
2. **Reparameterization gradient of `twoStepLookaheadPayoff` (Eq. 11 and Algorithm 2)**:
   * `Papers.arxiv_2006_08037.reparamPathwiseGrad` and
     `Papers.arxiv_2006_08037.reparamPathwiseDeriv`: pathwise gradient formula from the
     envelope theorem for `reparamOptimalHorizonPayoff`.
   * `Papers.arxiv_2006_08037.lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le`:
     automatic $|z| \cdot B$ Lipschitz bound on `reparamOptimalHorizonPayoff · z` near $x_0$.
   * `Papers.arxiv_2006_08037.hasFDerivAt_reparamTwoStepLookahead`,
     `Papers.arxiv_2006_08037.hasFDerivAt_reparamTwoStepLookahead_of_deriv_le`, and
     `Papers.arxiv_2006_08037.hasDerivAt_reparamTwoStepLookahead`: exact interchange of
     differentiation and standard Gaussian expectation $D_x \alpha_{\mathrm{2LEY}}(x_0) =
     \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[D_x \tilde{g}^*(x_0, T, Z)]$.

## Main declarations

* `Papers.arxiv_2006_08037.hasFDerivAt_expectation_of_dominated`,
  `Papers.arxiv_2006_08037.hasDerivAt_expectation_of_dominated`.
* `Papers.arxiv_2006_08037.reparamPathwiseGrad`,
  `Papers.arxiv_2006_08037.reparamPathwiseDeriv`,
  `Papers.arxiv_2006_08037.lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le`,
  `Papers.arxiv_2006_08037.hasFDerivAt_reparamTwoStepLookahead`,
  `Papers.arxiv_2006_08037.hasFDerivAt_reparamTwoStepLookahead_of_deriv_le`,
  `Papers.arxiv_2006_08037.hasDerivAt_reparamTwoStepLookahead`.

## Source correspondence

* Section 2 (`neurips_2020.tex`): gradient-expectation interchange
  (`\label{e:2LEY_gr_ex_interchange}`) and Algorithm 2 (`\label{a:2LEY1}`).
* Section 3 and Supplementary Material (`neurips_2020.tex`): Theorem 3.1 (`\label{thm:grad_exp}`)
  and its dominated convergence proof (`\label{e:LDC}`).

## Formalization notes

* In `neurips_2020.tex` (Section 3 and Supplementary Material, Theorem 3.1, `\label{thm:grad_exp}`),
  the integrable dominating-bound hypotheses list $\int_{\mathcal{Y}} q_1 < \infty$ and
  $\int_{\mathcal{Y}} q_2 < \infty$ instead of $\int_{\mathcal{Y}} q_0 < \infty$ and
  $\int_{\mathcal{Y}} q_1 < \infty$ matching the pointwise bounds by $q_0, q_1$; the repaired
  interchange theorems use $q_0, q_1 \in L^1$, and standard normal reparameterization supplies the
  unbiased pathwise gradient integrand (see `ScoreFunctionGradient` for the score-function term
  omitted when differentiating the un-reparameterized adaptive Gaussian density directly, and
  `MonteCarloGradient` for the unbiased $1/M$-variance Monte Carlo estimator).
-/

public section

namespace Papers.arxiv_2006_08037

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### Repaired Leibniz interchange theorem (Theorem 3.1) -/

section LeibnizInterchange

/-- Leibniz interchange of Fréchet derivative and expectation under a fixed density $p$ on
$\mathcal{Y}$: assuming $q_0, q_1 \in L^1(\mathcal{Y})$ dominate $|g^*(x, y) p(y)|$ and
$\|p(y) D_x g^*(x, y)\|$ uniformly on an open domain $\mathcal{X}$,
$$D_x \int_{\mathcal{Y}} g^*(x, y) p(y)\,\mathrm{d}y\Big|_{x = x_0} =
\int_{\mathcal{Y}} p(y)\, D_x g^*(x_0, y)\,\mathrm{d}y.$$ -/
theorem hasFDerivAt_expectation_of_dominated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Xset : Set E} (hX_open : IsOpen Xset) {x₀ : E} (hx₀ : x₀ ∈ Xset)
    {Yset : Set ℝ} (hY_meas : MeasurableSet Yset)
    {gStar : E → ℝ → ℝ} {gGrad : E → ℝ → E →L[ℝ] ℝ} {p : ℝ → ℝ}
    (hg_cont : ContinuousOn (fun q : E × ℝ ↦ gStar q.1 q.2 * p q.2) (Xset ×ˢ Yset))
    (hg'_cont : ContinuousOn (fun q : E × ℝ ↦ p q.2 • gGrad q.1 q.2) (Xset ×ˢ Yset))
    (hg_deriv : ∀ x ∈ Xset, ∀ y ∈ Yset, HasFDerivAt (fun x' ↦ gStar x' y) (gGrad x y) x)
    {q₀ q₁ : ℝ → ℝ}
    (hq₀_bound : ∀ x ∈ Xset, ∀ y ∈ Yset, |gStar x y * p y| ≤ q₀ y)
    (hq₁_bound : ∀ x ∈ Xset, ∀ y ∈ Yset, ‖p y • gGrad x y‖ ≤ q₁ y)
    (hq₀_int : IntegrableOn q₀ Yset)
    (hq₁_int : IntegrableOn q₁ Yset) :
    HasFDerivAt (fun x ↦ ∫ y in Yset, gStar x y * p y)
      (∫ y in Yset, p y • gGrad x₀ y) x₀ := by
  let μ : Measure ℝ := volume.restrict Yset
  let F : E → ℝ → ℝ := fun x y ↦ gStar x y * p y
  let F' : E → ℝ → E →L[ℝ] ℝ := fun x y ↦ p y • gGrad x y
  have hs : Xset ∈ 𝓝 x₀ := hX_open.mem_nhds hx₀
  have hF_meas : ∀ x ∈ Xset, AEStronglyMeasurable (F x) μ := fun x hx ↦
    (hg_cont.uncurry_left x hx).aestronglyMeasurable hY_meas
  have hF_ev_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Filter.eventually_of_mem hs hF_meas
  have hF_int : Integrable (F x₀) μ := by
    refine hq₀_int.mono' (hF_meas x₀ hx₀) ?_
    filter_upwards [ae_restrict_mem hY_meas] with y hy
    simpa [F, Real.norm_eq_abs] using hq₀_bound x₀ hx₀ y hy
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    (hg'_cont.uncurry_left x₀ hx₀).aestronglyMeasurable hY_meas
  have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ Xset, ‖F' x y‖ ≤ q₁ y := by
    filter_upwards [ae_restrict_mem hY_meas] with y hy x hx
    exact hq₁_bound x hx y hy
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ Xset, HasFDerivAt (F · y) (F' x y) x := by
    filter_upwards [ae_restrict_mem hY_meas] with y hy x hx
    exact ((hg_deriv x hx y hy).mul_const (p y)).congr_fderiv
      (by ext v; simp [F', smul_eq_mul])
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_ev_meas hF_int hF'_meas
    h_bound hq₁_int h_diff

/-- Scalar specialization of `hasFDerivAt_expectation_of_dominated`:
$$\frac{\mathrm{d}}{\mathrm{d}x} \int_{\mathcal{Y}} g^*(x, y) p(y)\,\mathrm{d}y\Big|_{x = x_0} =
\int_{\mathcal{Y}} \frac{\partial g^*}{\partial x}(x_0, y)\, p(y)\,\mathrm{d}y.$$ -/
theorem hasDerivAt_expectation_of_dominated
    {Xset : Set ℝ} (hX_open : IsOpen Xset) {x₀ : ℝ} (hx₀ : x₀ ∈ Xset)
    {Yset : Set ℝ} (hY_meas : MeasurableSet Yset)
    {gStar gDeriv : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    (hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ gStar q.1 q.2 * p q.2) (Xset ×ˢ Yset))
    (hg'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ gDeriv q.1 q.2 * p q.2) (Xset ×ˢ Yset))
    (hg_deriv : ∀ x ∈ Xset, ∀ y ∈ Yset, HasDerivAt (fun x' ↦ gStar x' y) (gDeriv x y) x)
    {q₀ q₁ : ℝ → ℝ}
    (hq₀_bound : ∀ x ∈ Xset, ∀ y ∈ Yset, |gStar x y * p y| ≤ q₀ y)
    (hq₁_bound : ∀ x ∈ Xset, ∀ y ∈ Yset, |gDeriv x y * p y| ≤ q₁ y)
    (hq₀_int : IntegrableOn q₀ Yset)
    (hq₁_int : IntegrableOn q₁ Yset) :
    HasDerivAt (fun x ↦ ∫ y in Yset, gStar x y * p y)
      (∫ y in Yset, gDeriv x₀ y * p y) x₀ := by
  let sm : ℝ → ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
  have hsm : Continuous sm := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  let gGrad : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y ↦ sm (gDeriv x y)
  have hg'_cont_clm : ContinuousOn (fun q : ℝ × ℝ ↦ p q.2 • gGrad q.1 q.2) (Xset ×ˢ Yset) := by
    have heq : (fun q : ℝ × ℝ ↦ p q.2 • gGrad q.1 q.2) =
        fun q : ℝ × ℝ ↦ sm (gDeriv q.1 q.2 * p q.2) := by
      funext q
      apply ContinuousLinearMap.ext
      intro v
      simp [gGrad, sm, smul_eq_mul]
      ring
    rw [heq]
    exact hsm.continuousOn.comp hg'_cont (fun _ _ ↦ Set.mem_univ _)
  have hq₁_clm : ∀ x ∈ Xset, ∀ y ∈ Yset, ‖p y • gGrad x y‖ ≤ q₁ y := by
    intro x hx y hy
    have heq : p y • gGrad x y = sm (gDeriv x y * p y) := by
      apply ContinuousLinearMap.ext
      intro v
      simp [gGrad, sm, smul_eq_mul]
      ring
    rw [heq]
    have hnorm : ‖sm (gDeriv x y * p y)‖ = |gDeriv x y * p y| := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, Real.norm_eq_abs]
    rw [hnorm]
    exact hq₁_bound x hx y hy
  have hfderiv := hasFDerivAt_expectation_of_dominated hX_open hx₀ hY_meas
    (gGrad := gGrad) hg_cont hg'_cont_clm (fun x hx y hy ↦ (hg_deriv x hx y hy).hasFDerivAt)
    hq₀_bound hq₁_clm hq₀_int hq₁_int
  have hderiv := hfderiv.hasDerivAt
  refine hderiv.congr_deriv ?_
  have hint_clm : IntegrableOn (fun y ↦ p y • gGrad x₀ y) Yset := by
    refine hq₁_int.mono'
      ((hg'_cont_clm.uncurry_left (f := fun x y ↦ p y • gGrad x y) x₀ hx₀).aestronglyMeasurable
        hY_meas) ?_
    filter_upwards [ae_restrict_mem hY_meas] with y hy
    exact hq₁_clm x₀ hx₀ y hy
  have heval : (∫ y in Yset, p y • gGrad x₀ y) (1 : ℝ) =
      ∫ y in Yset, (p y • gGrad x₀ y) (1 : ℝ) := by
    simpa using ContinuousLinearMap.integral_apply hint_clm (1 : ℝ)
  rw [heval]
  refine setIntegral_congr_fun hY_meas fun y _ ↦ ?_
  simp [gGrad, sm, smul_eq_mul, mul_comm]

end LeibnizInterchange

/-! ### Pathwise reparameterization gradient of `twoStepLookaheadPayoff` -/

section ReparamGradient

/-- Pathwise Fréchet gradient integrand of $\tilde{g}^*(x, T, z)$ at $x_0$ and maximizer
$\mathbf{x}_q^*$:
$$z \cdot \left(\frac{1}{\sigma_0}\, c'(x_0, \mathbf{x}_q^*) -
\frac{\mathrm{cov}_n((\mathbf{x}_q^*, T), (x_0, t_{\mathrm{next}}))}{2 \sigma_0^3}\,
s_2'(x_0)\right).$$ -/
@[expose] noncomputable def reparamPathwiseGrad {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ xqStar : E) (z : ℝ) : E →L[ℝ] ℝ :=
  z • ((Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ • c' x₀ xqStar -
    (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
      (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) • s2' x₀)

/-- Unfolding equation for `Papers.arxiv_2006_08037.reparamPathwiseGrad`. -/
lemma reparamPathwiseGrad_def {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T) (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ)
    (x₀ xqStar : E) (z : ℝ) :
    reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ xqStar z =
      z • ((Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ • c' x₀ xqStar -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) • s2' x₀) := rfl

/-- Scalar pathwise derivative integrand of $\tilde{g}^*(x, T, z)$ at $x_0$ and maximizer
$x_q^*$. -/
@[expose] noncomputable def reparamPathwiseDeriv {T : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ xqStar : ℝ) (z : ℝ) : ℝ :=
  z * ((Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ * c' x₀ xqStar -
    (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
      (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) * s2' x₀)

/-- Unfolding equation for `Papers.arxiv_2006_08037.reparamPathwiseDeriv`. -/
lemma reparamPathwiseDeriv_def {T : Type*}
    (k : (ℝ × T) → (ℝ × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (tNext T_hor : T) (c' : ℝ → ℝ → ℝ) (s2' : ℝ → ℝ)
    (x₀ xqStar : ℝ) (z : ℝ) :
    reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ xqStar z =
      z * ((Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ * c' x₀ xqStar -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) * s2' x₀) := rfl

private lemma lipschitzWith_sSup_of_slope_lip {E X : Type*}
    [NormedAddCommGroup E] [TopologicalSpace X]
    {Xset : Set X} (hX_comp : IsCompact Xset) {s : Set E}
    {μ : X → ℝ} (hμ_cont : Continuous μ)
    {w : E → X → ℝ} (hw_cont : ∀ x, Continuous (w x))
    {L : ℝ} (hL : 0 ≤ L)
    (hw_lip : ∀ x₁ ∈ s, ∀ x₂ ∈ s, ∀ xq ∈ Xset, |w x₁ xq - w x₂ xq| ≤ L * ‖x₁ - x₂‖) (z : ℝ) :
    LipschitzOnWith (Real.nnabs (L * |z|))
      (fun x ↦ sSup ((fun xq ↦ μ xq + w x xq * z) '' Xset)) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x₁ hx₁ x₂ hx₂
  rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hL (abs_nonneg z)), dist_eq_norm]
  rcases Set.eq_empty_or_nonempty Xset with rfl | hX_ne
  · simp only [Set.image_empty, Real.sSup_empty, sub_self, abs_zero]
    positivity
  · obtain ⟨xq₀, hxq₀⟩ := hX_ne
    have hstep : ∀ a ∈ s, ∀ b ∈ s,
        sSup ((fun xq ↦ μ xq + w a xq * z) '' Xset) -
          sSup ((fun xq ↦ μ xq + w b xq * z) '' Xset) ≤ L * |z| * ‖a - b‖ := by
      intro a ha b hb
      have hsup_le : sSup ((fun xq ↦ μ xq + w a xq * z) '' Xset) ≤
          sSup ((fun xq ↦ μ xq + w b xq * z) '' Xset) + L * |z| * ‖a - b‖ := by
        refine csSup_le ⟨_, Set.mem_image_of_mem _ hxq₀⟩ ?_
        rintro _ ⟨xq, hxq, rfl⟩
        have hb_le : μ xq + w b xq * z ≤ sSup ((fun xq' ↦ μ xq' + w b xq' * z) '' Xset) :=
          le_csSup (hX_comp.image (hμ_cont.add ((hw_cont b).mul continuous_const))).bddAbove
            ⟨xq, hxq, rfl⟩
        have hdiff : (μ xq + w a xq * z) - (μ xq + w b xq * z) ≤ L * |z| * ‖a - b‖ := by
          calc
            (μ xq + w a xq * z) - (μ xq + w b xq * z) = (w a xq - w b xq) * z := by ring
            _ ≤ |(w a xq - w b xq) * z| := le_abs_self _
            _ = |w a xq - w b xq| * |z| := abs_mul _ _
            _ ≤ (L * ‖a - b‖) * |z| := mul_le_mul_of_nonneg_right (hw_lip a ha b hb xq hxq)
              (abs_nonneg z)
            _ = L * |z| * ‖a - b‖ := by ring
        linarith
      linarith
    refine abs_sub_le_iff.mpr ⟨hstep x₁ hx₁ x₂ hx₂, ?_⟩
    simpa [norm_sub_rev] using hstep x₂ hx₂ x₁ hx₁

/-- Uniform local Lipschitz bound for `x ↦ reparamOptimalHorizonPayoff ... x z` on a ball
`Metric.ball x₀ r` derived from uniform derivative and observation-variance bounds. -/
theorem lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set E}
    (hX_comp : IsCompact Xset)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    {x₀ : E} {r sMin B_c B_s B_cov : ℝ} (hsMin : 0 < sMin)
    (hB_c : 0 ≤ B_c) (hB_s : 0 ≤ B_s) (hB_cov : 0 ≤ B_cov)
    (hs_lb : ∀ x ∈ Metric.ball x₀ r, sMin ≤ gpObsVar k noiseVar pts x tNext)
    {c' : E → E → E →L[ℝ] ℝ} {s2' : E → E →L[ℝ] ℝ}
    (hc' : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      HasFDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hs2' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hc'_bd : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset, ‖c' x xq‖ ≤ B_c)
    (hs2'_bd : ∀ x ∈ Metric.ball x₀ r, ‖s2' x‖ ≤ B_s)
    (hcov_bd : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      |gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)| ≤ B_cov)
    (z : ℝ) :
    LipschitzOnWith
      (Real.nnabs ((B_c / Real.sqrt sMin + B_cov * B_s / (2 * sMin * Real.sqrt sMin)) * |z|))
      (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
      (Metric.ball x₀ r) := by
  let L : ℝ := B_c / Real.sqrt sMin + B_cov * B_s / (2 * sMin * Real.sqrt sMin)
  have hL : 0 ≤ L := by positivity
  let w : E → E → ℝ := fun x xq ↦
    gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext) /
      Real.sqrt (gpObsVar k noiseVar pts x tNext)
  have hw_cont : ∀ x, Continuous (w x) := fun x ↦ by
    have hcov_cont :
        Continuous (fun xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)) := by
      have heq : (fun xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)) =
          fun xq ↦ k (xq, T_hor) (x, tNext) -
            ∑ i : Fin n, k (xq, T_hor) (pts i) *
              ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x tNext) i := by
        ext xq
        simp [gpPosteriorCov_apply, dotProduct, crossCovVec_apply]
      rw [heq]
      refine (hk_left (x, tNext)).sub ?_
      refine continuous_finsetSum Finset.univ fun i _ ↦ (hk_left (pts i)).mul continuous_const
    exact hcov_cont.div_const _
  have hw_lip : ∀ x₁ ∈ Metric.ball x₀ r, ∀ x₂ ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      |w x₁ xq - w x₂ xq| ≤ L * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂ xq hxq
    have hw_deriv : ∀ x ∈ Metric.ball x₀ r,
        HasFDerivWithinAt (fun y ↦ w y xq)
          ((Real.sqrt (gpObsVar k noiseVar pts x tNext))⁻¹ • c' x xq -
            (gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext) /
              (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3)) • s2' x)
          (Metric.ball x₀ r) x := by
      intro x hx
      have hs_pos : 0 < gpObsVar k noiseVar pts x tNext := hsMin.trans_le (hs_lb x hx)
      have hsqrt : HasFDerivAt (fun y ↦ Real.sqrt (gpObsVar k noiseVar pts y tNext))
          ((1 / (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext))) • s2' x) x :=
        (hs2' x hx).sqrt hs_pos.ne'
      have hsqrt_ne : Real.sqrt (gpObsVar k noiseVar pts x tNext) ≠ 0 :=
        (Real.sqrt_pos.mpr hs_pos).ne'
      have hinv := (hasDerivAt_inv hsqrt_ne).hasFDerivAt.comp x hsqrt
      have hprod := (hc' x hx xq hxq).mul hinv
      have hderiv_eq : HasFDerivAt (fun y ↦ w y xq)
          ((Real.sqrt (gpObsVar k noiseVar pts x tNext))⁻¹ • c' x xq -
            (gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext) /
              (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3)) • s2' x) x := by
        refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)).congr_fderiv
          ?_
        have hsq : Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 2 =
            gpObsVar k noiseVar pts x tNext := Real.sq_sqrt hs_pos.le
        ext v
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
        generalize Real.sqrt (gpObsVar k noiseVar pts x tNext) = σ at hsqrt_ne hsq ⊢
        field_simp
        ring
      exact hderiv_eq.hasFDerivWithinAt
    have hw_bound : ∀ x ∈ Metric.ball x₀ r,
        ‖(Real.sqrt (gpObsVar k noiseVar pts x tNext))⁻¹ • c' x xq -
          (gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext) /
            (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3)) • s2' x‖ ≤ L := by
      intro x hx
      have hs_ge : sMin ≤ gpObsVar k noiseVar pts x tNext := hs_lb x hx
      have hs_pos : 0 < gpObsVar k noiseVar pts x tNext := hsMin.trans_le hs_ge
      have hsqrt_pos : 0 < Real.sqrt sMin := Real.sqrt_pos.mpr hsMin
      have hsqrt_le : Real.sqrt sMin ≤ Real.sqrt (gpObsVar k noiseVar pts x tNext) :=
        Real.sqrt_le_sqrt hs_ge
      have hinv_le : (Real.sqrt (gpObsVar k noiseVar pts x tNext))⁻¹ ≤ (Real.sqrt sMin)⁻¹ :=
        inv_anti₀ hsqrt_pos hsqrt_le
      have hcub_pos : 0 < 2 * sMin * Real.sqrt sMin := by positivity
      have hcub_le : 2 * sMin * Real.sqrt sMin ≤
          2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3 := by
        have h3 : Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3 =
            gpObsVar k noiseVar pts x tNext * Real.sqrt (gpObsVar k noiseVar pts x tNext) := by
          rw [pow_succ, Real.sq_sqrt hs_pos.le]
        rw [h3]
        nlinarith [mul_le_mul hs_ge hsqrt_le (Real.sqrt_nonneg _) (hs_pos.le)]
      have ht1 : ‖(Real.sqrt (gpObsVar k noiseVar pts x tNext))⁻¹ • c' x xq‖ ≤
          B_c / Real.sqrt sMin := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        calc
          (Real.sqrt (gpObsVar k noiseVar pts x tNext))⁻¹ * ‖c' x xq‖
            ≤ (Real.sqrt sMin)⁻¹ * B_c := mul_le_mul hinv_le (hc'_bd x hx xq hxq) (norm_nonneg _)
              (inv_nonneg.mpr hsqrt_pos.le)
          _ = B_c / Real.sqrt sMin := by ring
      have ht2 : ‖(gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext) /
            (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3)) • s2' x‖ ≤
          B_cov * B_s / (2 * sMin * Real.sqrt sMin) := by
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) 3))]
        have hdiv : |gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)| /
            (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3) ≤
            B_cov / (2 * sMin * Real.sqrt sMin) :=
          div_le_div₀ hB_cov (hcov_bd x hx xq hxq) hcub_pos hcub_le
        calc
          (|gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)| /
              (2 * Real.sqrt (gpObsVar k noiseVar pts x tNext) ^ 3)) * ‖s2' x‖
            ≤ (B_cov / (2 * sMin * Real.sqrt sMin)) * B_s :=
              mul_le_mul hdiv (hs2'_bd x hx) (norm_nonneg _) (by positivity)
          _ = B_cov * B_s / (2 * sMin * Real.sqrt sMin) := by ring
      exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
    have hmvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hw_deriv hw_bound hx₂ hx₁
    simpa [Real.norm_eq_abs] using hmvt
  have hlip := lipschitzWith_sSup_of_slope_lip hX_comp
    (continuous_gpPosteriorMean T_hor hk_left noiseVar pts obs) hw_cont hL hw_lip z
  intro x₁ hx₁ x₂ hx₂
  have h1 := reparamOptimalHorizonPayoff_eq_sSup hk hK obs (T_hor := T_hor) Xset
    (hsMin.trans_le (hs_lb x₁ hx₁)) z
  have h2 := reparamOptimalHorizonPayoff_eq_sSup hk hK obs (T_hor := T_hor) Xset
    (hsMin.trans_le (hs_lb x₂ hx₂)) z
  simpa only [h1, h2] using hlip hx₁ hx₂

/-- Exact gradient-expectation interchange for `twoStepLookaheadPayoff` under the standard
Gaussian reparameterization:
$$D_x \alpha_{\mathrm{2LEY}}(x)\big|_{x = x_0} =
\int_{\mathbb{R}} \mathrm{reparamPathwiseGrad}(x_0, \mathbf{x}_q^*(z), z)\,
\mathrm{d}\mathcal{N}(0, 1)(z).$$ -/
theorem hasFDerivAt_reparamTwoStepLookahead {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set E}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hs_pos : ∀ x ∈ Metric.ball x₀ r, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : E → E → E →L[ℝ] ℝ}
    (hc' : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      HasFDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ∀ xq ∈ Xset, ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xq))
    {s2' : E → E →L[ℝ] ℝ}
    (hs2' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : E → E →L[ℝ] ℝ}
    (hμ' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀)
    {L : ℝ}
    (h_lip : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      LipschitzOnWith (Real.nnabs (L * |z|))
        (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
        (Metric.ball x₀ r))
    (xqStar : ℝ → E)
    (hxq_uniq : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      xqStar z ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq) Xset (xqStar z) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) (xqStar z) →
          xq = xqStar z))
    (hgrad_meas : AEStronglyMeasurable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    Integrable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1) ∧
    HasFDerivAt
      (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x)
      (∫ z : ℝ, reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1))
      x₀ := by
  let P01 : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let F : E → ℝ → ℝ := fun x z ↦
    reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z
  let F' : ℝ → E →L[ℝ] ℝ := fun z ↦
    reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
  have hball : Metric.ball x₀ r ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr
  have hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext := hs_pos x₀ (Metric.mem_ball_self hr)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) P01 := by
    refine Filter.eventually_of_mem hball fun x _ ↦ ?_
    have hcont_opt := continuous_optimalHorizonPayoff_obs
      noiseVar pts obs tNext T_hor hX_comp hk_left x
    have hcont_aff : Continuous (fun z : ℝ ↦
        gpPosteriorMean k noiseVar pts obs x tNext +
          Real.sqrt (gpObsVar k noiseVar pts x tNext) * z) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (hcont_opt.comp hcont_aff).aestronglyMeasurable
  have hF_int : Integrable (F x₀) P01 := by
    have hmap : P01.map (fun z : ℝ ↦ gpPosteriorMean k noiseVar pts obs x₀ tNext +
        Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) =
        ProbabilityTheory.gaussianReal (gpPosteriorMean k noiseVar pts obs x₀ tNext)
          (Real.toNNReal (gpObsVar k noiseVar pts x₀ tNext)) := by
      set s₂ := gpObsVar k noiseVar pts x₀ tNext
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · ring
      · ext
        simp [Real.sq_sqrt hs₀.le, Real.coe_toNNReal s₂ hs₀.le]
    have hg_int := integrable_optimalHorizonPayoff_gaussianReal
      noiseVar pts obs tNext T_hor hX_comp hk_left x₀
      (gpPosteriorMean k noiseVar pts obs x₀ tNext)
      (Real.toNNReal (gpObsVar k noiseVar pts x₀ tNext))
    rw [← hmap] at hg_int
    exact hg_int.comp_aemeasurable (by fun_prop)
  have hbound_int : Integrable (fun z : ℝ ↦ L * |z|) P01 :=
    ((ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul L
  have h_diff : ∀ᵐ z ∂P01, HasFDerivAt (F · z) (F' z) x₀ := by
    filter_upwards [hxq_uniq] with z ⟨hxq_mem, hxq_max, hxq_uniq_z⟩
    have hc'_ca : ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xqStar z) :=
      hc'_cont (xqStar z) hxq_mem
    exact hasFDerivAt_reparamOptimalHorizonPayoff hk noiseVar pts hK obs tNext T_hor
      hX_ne hX_comp z hs₀ hxq_mem hxq_max hxq_uniq_z hk_left hk_right hk_joint
      ⟨Metric.ball x₀ r, hball, hc'⟩ hc'_ca
      ⟨Metric.ball x₀ r, hball, hs2'⟩ hs2'_cont
      ⟨Metric.ball x₀ r, hball, hμ'⟩ hμ'_cont
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip
    hball hF_meas hF_int hgrad_meas h_lip hbound_int h_diff
  have heq : (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x) =ᶠ[𝓝 x₀]
      fun x ↦ ∫ z : ℝ, F x z ∂P01 := by
    filter_upwards [hball] with x hx
    exact twoStepLookaheadPayoff_eq_standardGaussian noiseVar pts obs tNext T_hor Xset x
      (hs_pos x hx).le hX_comp hk_left
  exact ⟨key.1, key.2.congr_of_eventuallyEq heq⟩

/-- Gradient-expectation interchange for `twoStepLookaheadPayoff` deriving the $|z|$-linear local
Lipschitz bound automatically from uniform derivative and observation-variance bounds via
`lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le`. -/
theorem hasFDerivAt_reparamTwoStepLookahead_of_deriv_le {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set E}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : E} {r sMin B_c B_s B_cov : ℝ} (hr : 0 < r) (hsMin : 0 < sMin)
    (hB_c : 0 ≤ B_c) (hB_s : 0 ≤ B_s) (hB_cov : 0 ≤ B_cov)
    (hs_lb : ∀ x ∈ Metric.ball x₀ r, sMin ≤ gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : E → E → E →L[ℝ] ℝ}
    (hc' : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      HasFDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ∀ xq ∈ Xset, ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xq))
    (hc'_bd : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset, ‖c' x xq‖ ≤ B_c)
    {s2' : E → E →L[ℝ] ℝ}
    (hs2' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    (hs2'_bd : ∀ x ∈ Metric.ball x₀ r, ‖s2' x‖ ≤ B_s)
    {μ' : E → E →L[ℝ] ℝ}
    (hμ' : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀)
    (hcov_bd : ∀ x ∈ Metric.ball x₀ r, ∀ xq ∈ Xset,
      |gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)| ≤ B_cov)
    (xqStar : ℝ → E)
    (hxq_uniq : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      xqStar z ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq) Xset (xqStar z) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) (xqStar z) →
          xq = xqStar z))
    (hgrad_meas : AEStronglyMeasurable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    Integrable
      (fun z ↦ reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1) ∧
    HasFDerivAt
      (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x)
      (∫ z : ℝ, reparamPathwiseGrad k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1))
      x₀ :=
  hasFDerivAt_reparamTwoStepLookahead hk noiseVar pts hK obs tNext T_hor hX_ne hX_comp hr
    (fun x hx ↦ hsMin.trans_le (hs_lb x hx)) hk_left hk_right hk_joint hc' hc'_cont hs2'
    hs2'_cont hμ' hμ'_cont
    (L := B_c / Real.sqrt sMin + B_cov * B_s / (2 * sMin * Real.sqrt sMin))
    (Filter.Eventually.of_forall fun z ↦
      lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le hk noiseVar pts hK obs tNext T_hor
        hX_comp hk_left hsMin hB_c hB_s hB_cov hs_lb hc' hs2' hc'_bd hs2'_bd hcov_bd z)
    xqStar hxq_uniq hgrad_meas

/-- Scalar derivative-expectation interchange for `twoStepLookaheadPayoff` under the standard
Gaussian reparameterization:
$$\frac{\mathrm{d}}{\mathrm{d}x} \alpha_{\mathrm{2LEY}}(x)\big|_{x = x_0} =
\int_{\mathbb{R}} \mathrm{reparamPathwiseDeriv}(x_0, x_q^*(z), z)\,
\mathrm{d}\mathcal{N}(0, 1)(z).$$ -/
theorem hasDerivAt_reparamTwoStepLookahead {T : Type*}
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
    (hc'_cont : ∀ xq ∈ Xset, ContinuousAt (fun p : ℝ × ℝ ↦ c' p.1 p.2) (x₀, xq))
    {s2' : ℝ → ℝ}
    (hs2' : ∀ x ∈ Metric.ball x₀ r, HasDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : ℝ → ℝ}
    (hμ' : ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀)
    {L : ℝ}
    (h_lip : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      LipschitzOnWith (Real.nnabs (L * |z|))
        (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
        (Metric.ball x₀ r))
    (xqStar : ℝ → ℝ)
    (hxq_uniq : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      xqStar z ∈ Xset ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq) Xset (xqStar z) ∧
        (∀ xq ∈ Xset,
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
          augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
            (gpPosteriorMean k noiseVar pts obs x₀ tNext +
              Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) (xqStar z) →
          xq = xqStar z))
    (hgrad_meas : AEStronglyMeasurable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1)) :
    Integrable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1) ∧
    HasDerivAt
      (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x)
      (∫ z : ℝ, reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z
        ∂(ProbabilityTheory.gaussianReal 0 1))
      x₀ := by
  let sm : ℝ → ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
  have hsm : Continuous sm := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  have heq_clm : ∀ z : ℝ,
      reparamPathwiseGrad k noiseVar pts tNext T_hor
        (fun x xq ↦ sm (c' x xq)) (fun x ↦ sm (s2' x)) x₀ (xqStar z) z =
        sm (reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z) := by
    intro z
    apply ContinuousLinearMap.ext
    intro v
    simp [reparamPathwiseGrad_def, reparamPathwiseDeriv_def, sm, smul_eq_mul]
    ring
  have hfderiv := hasFDerivAt_reparamTwoStepLookahead hk noiseVar pts hK obs tNext T_hor
    hX_ne hX_comp hr hs_pos hk_left hk_right hk_joint
    (c' := fun x xq ↦ sm (c' x xq))
    (fun x hx xq hxq ↦ (hc' x hx xq hxq).hasFDerivAt)
    (fun xq hxq ↦ hsm.continuousAt.comp (hc'_cont xq hxq))
    (s2' := fun x ↦ sm (s2' x))
    (fun x hx ↦ (hs2' x hx).hasFDerivAt)
    (hsm.continuousAt.comp hs2'_cont)
    (μ' := fun x ↦ sm (μ' x))
    (fun x hx ↦ (hμ' x hx).hasFDerivAt)
    (hsm.continuousAt.comp hμ'_cont)
    h_lip xqStar hxq_uniq
    (by
      have hcomp : AEStronglyMeasurable
          (fun z ↦ sm (reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z))
          (ProbabilityTheory.gaussianReal 0 1) :=
        hsm.comp_aestronglyMeasurable hgrad_meas
      simpa [heq_clm] using hcomp)
  have hint_real : Integrable
      (fun z ↦ reparamPathwiseDeriv k noiseVar pts tNext T_hor c' s2' x₀ (xqStar z) z)
      (ProbabilityTheory.gaussianReal 0 1) := by
    have happ := hfderiv.1.apply_continuousLinearMap (1 : ℝ)
    simpa [heq_clm, sm] using happ
  refine ⟨hint_real, hfderiv.2.hasDerivAt.congr_deriv ?_⟩
  have heval := ContinuousLinearMap.integral_apply hfderiv.1 (1 : ℝ)
  rw [heval]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [heq_clm, sm]

end ReparamGradient

end Papers.arxiv_2006_08037
