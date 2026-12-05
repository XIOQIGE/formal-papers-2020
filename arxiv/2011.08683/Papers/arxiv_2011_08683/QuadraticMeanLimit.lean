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

public import PaperLib.InformationTheory.FisherInformation.GeneralizedNormal
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2011_08683.FisherInformation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.GeneralizedNormal.Cdf

/-!
# Quadratic-Mean Fisher Information, Gaussian Specialization, and Uniform Limit

Completes Section III (Theorem 1 on canonical `PaperLib` Fisher information carriers,
Example 1, and Remark 1) and the Section I uniform non-regularity remarks of Precious Ugo Abara
and Sandra Hirche, *Fisher Information of a Family of Generalized Normal Distributions*
(`arXiv:2011.08683v1`):

- **Canonical quadratic-mean differentiability and Fisher information**: recalls and specializes
  `InformationTheory.hasScoreAt_generalizedNormalMeasure`,
  `InformationTheory.fisherInfo_generalizedNormalMeasure`, and
  `InformationTheory.fisherInfo_gaussianReal_stdDev` from
  `PaperLib.InformationTheory.FisherInformation.GeneralizedNormal` to the zero-mean
  generalized normal family $t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ \beta$, and proves
  full equivalence with the Section III score-variance and negative expected second-derivative
  characterizations (both on measures and for random variables via `ProbabilityTheory.HasLaw`).
- **Example 1 ($\beta = 2$ Gaussian specialization)**: evaluates
  $\mathcal{I}(\theta) = 2 / \theta^2$ both at $\beta = 2$ and for
  $t \mapsto \mathrm{gaussianReal}\ 0\ (t^2).\mathrm{toNNReal}$ parameterized by standard
  deviation $\theta > 0$ (and for `HasLaw` random variables).
- **Remark 1 ($\beta \to \infty$ uniform convergence and Fisher divergence)**: proves
  $L^1(\mathbb{R})$ density convergence via Scheffé's theorem and dominated convergence, uniform
  setwise (total variation) convergence across all measurable sets, pointwise CDF convergence,
  weak convergence in `MeasureTheory.ProbabilityMeasure ℝ`, and
  `MeasureTheory.TendstoInDistribution` to `uniformMeasure (-θ) θ`, together with
  $\lim_{\beta \to \infty} \mathcal{I}(\theta) = \infty$.
- **Section I & Remark 1 uniform non-regularity**: proves that the full-line uniform densities
  $x \mapsto \mathrm{uniformPDFReal}\ (-t)\ t\ x$ and
  $x \mapsto \mathrm{uniformPDFReal}\ a\ (a + t)\ x$ fail first- and second-order differentiation
  under the integral sign on $\mathbb{R}$, yield a strictly negative naive second-derivative value
  $-1 / \theta^2$ violating Eq. `(2)`, fail quadratic-mean differentiability, and have canonical
  `fisherInfo = ⊤`.

## Main declarations

- `Papers.arxiv_2011_08683.tilted_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.generalizedNormalScaleScore`,
  `Papers.arxiv_2011_08683.generalizedNormalScaleScore_ae_eq`,
  `Papers.arxiv_2011_08683.generalizedNormalScaleScoreFun_zero_eq_logDensityScore`,
  `Papers.arxiv_2011_08683.hasScoreAt_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.fisherInfo_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.toReal_fisherInfo_generalizedNormalMeasure_zero`,
  `Papers.arxiv_2011_08683.fisherInfo_generalizedNormalMeasure_zero_even`,
  `Papers.arxiv_2011_08683.toReal_fisherInfo_generalizedNormalMeasure_zero_even`,
  `Papers.arxiv_2011_08683.fisherInfo_eq_variance_and_neg_secondDeriv`,
  `Papers.arxiv_2011_08683.fisherInfo_eq_variance_and_neg_secondDeriv_of_hasLaw`.
- `Papers.arxiv_2011_08683.fisherInfo_generalizedNormalMeasure_zero_two`,
  `Papers.arxiv_2011_08683.toReal_fisherInfo_generalizedNormalMeasure_zero_two`,
  `Papers.arxiv_2011_08683.fisherInfo_gaussianReal_stdDev`,
  `Papers.arxiv_2011_08683.toReal_fisherInfo_gaussianReal_stdDev`.
- `Papers.arxiv_2011_08683.tendsto_div_sq_atTop`,
  `Papers.arxiv_2011_08683.tendsto_fisherInfo_generalizedNormalMeasure_zero_atTop`,
  `Papers.arxiv_2011_08683.tendsto_integral_abs_sub_generalizedNormalPDFReal_uniformPDFReal`,
  `Papers.arxiv_2011_08683.uniform_tendsto_generalizedNormalMeasure_real_apply_uniformMeasure`,
  `Papers.arxiv_2011_08683.tendsto_generalizedNormalMeasure_real_apply_uniformMeasure`,
  `Papers.arxiv_2011_08683.tendsto_cdf_generalizedNormalMeasure_zero_atTop_uniformMeasure`,
  `Papers.arxiv_2011_08683.tendsto_probabilityMeasure_generalizedNormalMeasure_zero_atTop`,
  `Papers.arxiv_2011_08683.tendstoInDistribution_of_hasLaw_generalizedNormalMeasure_zero_atTop`.
- `Papers.arxiv_2011_08683.uniform_integral_deriv_ne_deriv_integral`,
  `Papers.arxiv_2011_08683.uniform_integral_secondDeriv_ne_deriv_integral`,
  `Papers.arxiv_2011_08683.uniform_interval_integral_deriv_ne_deriv_integral`,
  `Papers.arxiv_2011_08683.uniform_neg_integral_logDensitySecondDeriv_ne_fisherInfo`,
  `Papers.arxiv_2011_08683.not_exists_hasScoreAt_uniformMeasure_symm`,
  `Papers.arxiv_2011_08683.fisherInfo_uniformMeasure_symm_eq_top`,
  `Papers.arxiv_2011_08683.not_exists_hasScoreAt_uniformMeasure_Ioc`,
  `Papers.arxiv_2011_08683.fisherInfo_uniformMeasure_Ioc_eq_top`,
  `Papers.arxiv_2011_08683.generalizedNormal_fisherInfo_witness`.

## Source correspondence

- `fisher.tex` (`arXiv:2011.08683v1`):
  - Theorem 1 (lines 185–190, 216–219): `hasScoreAt_generalizedNormalMeasure_zero`,
    `fisherInfo_generalizedNormalMeasure_zero_even`,
    `toReal_fisherInfo_generalizedNormalMeasure_zero_even`,
    `fisherInfo_generalizedNormalMeasure_zero`,
    `toReal_fisherInfo_generalizedNormalMeasure_zero`,
    `fisherInfo_eq_variance_and_neg_secondDeriv`,
    `fisherInfo_eq_variance_and_neg_secondDeriv_of_hasLaw`.
  - Example 1 (lines 220–222): `fisherInfo_generalizedNormalMeasure_zero_two`,
    `toReal_fisherInfo_generalizedNormalMeasure_zero_two`,
    `fisherInfo_gaussianReal_stdDev`, `toReal_fisherInfo_gaussianReal_stdDev`.
  - Remark 1 & Section I uniform non-regularity (lines 106, 135, 149, 223–225):
    `tendsto_div_sq_atTop`, `tendsto_fisherInfo_generalizedNormalMeasure_zero_atTop`,
    `tendsto_integral_abs_sub_generalizedNormalPDFReal_uniformPDFReal`,
    `uniform_tendsto_generalizedNormalMeasure_real_apply_uniformMeasure`,
    `tendsto_cdf_generalizedNormalMeasure_zero_atTop_uniformMeasure`,
    `tendsto_probabilityMeasure_generalizedNormalMeasure_zero_atTop`,
    `tendstoInDistribution_of_hasLaw_generalizedNormalMeasure_zero_atTop`,
    `uniform_integral_deriv_ne_deriv_integral`,
    `uniform_integral_secondDeriv_ne_deriv_integral`,
    `uniform_interval_integral_deriv_ne_deriv_integral`,
    `uniform_neg_integral_logDensitySecondDeriv_ne_fisherInfo`,
    `not_exists_hasScoreAt_uniformMeasure_symm`, `fisherInfo_uniformMeasure_symm_eq_top`,
    `not_exists_hasScoreAt_uniformMeasure_Ioc`, `fisherInfo_uniformMeasure_Ioc_eq_top`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2011_08683

/-! ### Canonical Quadratic-Mean Score (`HasScoreAt`) and Fisher Information (`fisherInfo`) -/

section CanonicalFisherInfo

/-- Exponential tilting of `generalizedNormalMeasure 0 θ β` along $|x|^\beta$ with natural
parameter shift $\theta^{-\beta} - s^{-\beta}$ yields `generalizedNormalMeasure 0 s β`, recalled
from `InformationTheory.tilted_generalizedNormalMeasure`. -/
theorem tilted_generalizedNormalMeasure_zero {θ s β : ℝ}
    (hθ : 0 < θ) (hs : 0 < s) (hβ : 0 < β) :
    (generalizedNormalMeasure 0 θ β).tilted
      (fun x ↦ (θ ^ (-β) - s ^ (-β)) * |x| ^ β) = generalizedNormalMeasure 0 s β := by
  simpa only [sub_zero] using InformationTheory.tilted_generalizedNormalMeasure 0 hθ hs hβ

/-- Canonical $L^2(\mathrm{generalizedNormalMeasure}\ 0\ \theta\ \beta)$ scale score recalled from
`InformationTheory.generalizedNormalScaleScore`. -/
public noncomputable abbrev generalizedNormalScaleScore (θ β : ℝ) :
    Lp ℝ 2 (generalizedNormalMeasure 0 θ β) :=
  InformationTheory.generalizedNormalScaleScore 0 θ β

/-- Almost-everywhere evaluation of `generalizedNormalScaleScore θ β` for $\theta > 0$ and
$\beta > 0$. -/
theorem generalizedNormalScaleScore_ae_eq {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    (generalizedNormalScaleScore θ β : ℝ → ℝ) =ᵐ[generalizedNormalMeasure 0 θ β]
      fun x ↦ -1 / θ + β * |x| ^ β / θ ^ (β + 1) := by
  filter_upwards [InformationTheory.generalizedNormalScaleScore_ae_eq 0 hθ hβ] with x hx
  rw [hx, InformationTheory.generalizedNormalScaleScoreFun_apply, sub_zero, ← one_div, ← neg_div]

/-- Exact equality between the canonical `PaperLib` score function and `logDensityScore` for
the zero-mean generalized normal family at $\theta > 0$ and $\beta > 0$. -/
theorem generalizedNormalScaleScoreFun_zero_eq_logDensityScore {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (x : ℝ) :
    generalizedNormalScaleScoreFun 0 θ β x =
      logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ := by
  rw [generalizedNormalScaleScoreFun_apply, sub_zero, ← one_div, ← neg_div,
    logDensityScore_generalizedNormalPDFReal_zero hθ hβ]

/-- **Quadratic-mean differentiability of the zero-mean generalized normal family**: for every
$\theta > 0$ and $\beta > 0$, $t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ \beta$ admits
parametric score `generalizedNormalScaleScore θ β` at $\theta$. -/
theorem hasScoreAt_generalizedNormalMeasure_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    HasScoreAt (fun t ↦ generalizedNormalMeasure 0 t β) θ
      (generalizedNormalScaleScore θ β) :=
  InformationTheory.hasScoreAt_generalizedNormalMeasure 0 hθ hβ

/-- **Theorem 1, Canonical Fisher Information (`ℝ` form)**: for $\theta > 0$ and $\beta > 0$,
$(\mathrm{fisherInfo}(t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ \beta,
\theta)).\mathrm{toReal} = \frac{\beta}{\theta^2}$. -/
theorem toReal_fisherInfo_generalizedNormalMeasure_zero {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) :
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal = β / θ ^ 2 :=
  InformationTheory.toReal_fisherInfo_generalizedNormalMeasure 0 hθ hβ

/-- **Theorem 1, Canonical Fisher Information (`ℝ≥0∞` form)**: for $\theta > 0$ and $\beta > 0$,
$\mathrm{fisherInfo}(t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ \beta, \theta) =
\mathrm{ENNReal.ofReal}(\beta / \theta^2)$. -/
theorem fisherInfo_generalizedNormalMeasure_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ =
      ENNReal.ofReal (β / θ ^ 2) :=
  InformationTheory.fisherInfo_generalizedNormalMeasure 0 hθ hβ

/-- **Theorem 1 for Even Shape $\beta = 2n$, Canonical Fisher Information (`ℝ≥0∞` form)**: for
$\theta > 0$ and any positive integer $n > 0$ with $\beta = 2n$,
$\mathrm{fisherInfo}(t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ (2n), \theta) =
\mathrm{ENNReal.ofReal}(2n / \theta^2)$. -/
theorem fisherInfo_generalizedNormalMeasure_zero_even {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) :
    fisherInfo (fun t ↦ generalizedNormalMeasure 0 t (2 * n)) θ =
      ENNReal.ofReal ((2 * n : ℝ) / θ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact fisherInfo_generalizedNormalMeasure_zero hθ (by positivity)

/-- **Theorem 1 for Even Shape $\beta = 2n$, Canonical Fisher Information (`ℝ` form)**: for
$\theta > 0$ and any positive integer $n > 0$ with $\beta = 2n$,
$(\mathrm{fisherInfo}(t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ (2n),
\theta)).\mathrm{toReal} = \frac{2n}{\theta^2}$. -/
theorem toReal_fisherInfo_generalizedNormalMeasure_zero_even {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} (hn : 0 < n) :
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t (2 * n)) θ).toReal =
      (2 * n : ℝ) / θ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact toReal_fisherInfo_generalizedNormalMeasure_zero hθ (by positivity)

/-- **Equivalence across all three Fisher information characterizations** on
`generalizedNormalMeasure 0 θ β`: canonical `fisherInfo`, score variance, and negative expected
second derivative of $\log f(x, \theta)$ all agree and equal $\beta / \theta^2$. -/
theorem fisherInfo_eq_variance_and_neg_secondDeriv {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal =
      variance (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ)
        (generalizedNormalMeasure 0 θ β) ∧
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal =
      -∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) x θ
        ∂generalizedNormalMeasure 0 θ β ∧
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal = β / θ ^ 2 := by
  rw [toReal_fisherInfo_generalizedNormalMeasure_zero hθ hβ,
    variance_logDensityScore_generalizedNormalMeasure_zero hθ hβ,
    neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero hθ hβ]
  exact ⟨rfl, rfl, rfl⟩

/-- **Random-variable (`HasLaw`) equivalence across all three Fisher information
characterizations** for $X \sim \mathrm{generalizedNormalMeasure}\ 0\ \theta\ \beta$. -/
theorem fisherInfo_eq_variance_and_neg_secondDeriv_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {θ β : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hX : HasLaw X (generalizedNormalMeasure 0 θ β) P) :
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal =
      variance (fun ω ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t β y) (X ω) θ)
        P ∧
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal =
      -∫ ω, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t β y) (X ω) θ ∂P ∧
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ).toReal = β / θ ^ 2 := by
  rw [toReal_fisherInfo_generalizedNormalMeasure_zero hθ hβ,
    variance_logDensityScore_of_hasLaw hθ hβ hX,
    neg_integral_logDensitySecondDeriv_of_hasLaw hθ hβ hX]
  exact ⟨rfl, rfl, rfl⟩

end CanonicalFisherInfo

/-! ### Example 1 ($\beta = 2$ Gaussian) and Remark 1 ($\beta \to \infty$ Uniform Convergence) -/

section ExampleAndRemark

/-- **Example 1: Gaussian specialization at $\beta = 2$ (`ℝ≥0∞` form)**: at shape $\beta = 2$,
the zero-mean generalized normal family has Fisher information
$\mathcal{I}(\theta) = 2 / \theta^2$. -/
theorem fisherInfo_generalizedNormalMeasure_zero_two {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t ↦ generalizedNormalMeasure 0 t 2) θ =
      ENNReal.ofReal (2 / θ ^ 2) :=
  fisherInfo_generalizedNormalMeasure_zero hθ two_pos

/-- **Example 1: Gaussian specialization at $\beta = 2$ (`ℝ` form)**: at shape $\beta = 2$,
$(I(\theta)).\mathrm{toReal} = \frac{2}{\theta^2}$. -/
theorem toReal_fisherInfo_generalizedNormalMeasure_zero_two {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t 2) θ).toReal = 2 / θ ^ 2 :=
  toReal_fisherInfo_generalizedNormalMeasure_zero hθ two_pos

/-- **Example 1: Zero-mean Gaussian family parameterized by standard deviation $\theta > 0$
(`ℝ≥0∞` form)**, recalled from `InformationTheory.fisherInfo_gaussianReal_stdDev`. -/
theorem fisherInfo_gaussianReal_stdDev {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t ↦ gaussianReal 0 (t ^ 2).toNNReal) θ =
      ENNReal.ofReal (2 / θ ^ 2) :=
  InformationTheory.fisherInfo_gaussianReal_stdDev 0 hθ

/-- **Example 1: Zero-mean Gaussian family parameterized by standard deviation $\theta > 0$
(`ℝ` form)**, recalled from `InformationTheory.toReal_fisherInfo_gaussianReal_stdDev`. -/
theorem toReal_fisherInfo_gaussianReal_stdDev {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo (fun t ↦ gaussianReal 0 (t ^ 2).toNNReal) θ).toReal = 2 / θ ^ 2 :=
  InformationTheory.toReal_fisherInfo_gaussianReal_stdDev 0 hθ

/-- **Divergence of $\beta / \theta^2$ as $\beta \to \infty$**: for any fixed scale $\theta > 0$,
$\lim_{\beta \to \infty} \frac{\beta}{\theta^2} = +\infty$. -/
theorem tendsto_div_sq_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun β : ℝ ↦ β / θ ^ 2) atTop atTop :=
  Tendsto.atTop_div_const (sq_pos_of_pos hθ) tendsto_id

/-- **Remark 1: Divergence of generalized normal Fisher information to $\infty$ as
$\beta \to \infty$**: for any fixed scale $\theta > 0$,
$\lim_{\beta \to \infty}
\mathrm{fisherInfo}(t \mapsto \mathrm{generalizedNormalMeasure}\ 0\ t\ \beta, \theta) = \infty$. -/
theorem tendsto_fisherInfo_generalizedNormalMeasure_zero_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun β : ℝ ↦ fisherInfo (fun t ↦ generalizedNormalMeasure 0 t β) θ)
      atTop (𝓝 ⊤) := by
  have hofReal : Tendsto (fun β : ℝ ↦ ENNReal.ofReal (β / θ ^ 2)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_div_sq_atTop hθ)
  refine hofReal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (fisherInfo_generalizedNormalMeasure_zero hθ hβ).symm

private lemma uniformPDFReal_nonneg (a b x : ℝ) : 0 ≤ uniformPDFReal a b x := by
  by_cases hx : x ∈ Ioc a b
  · have hab : a < b := lt_of_lt_of_le hx.1 hx.2
    rw [uniformPDFReal_of_mem hx]
    positivity
  · rw [uniformPDFReal_of_notMem hx]

private lemma integrable_uniformPDFReal {a b : ℝ} (hab : a < b) :
    Integrable (uniformPDFReal a b) volume := by
  have hprob : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hint_rn : Integrable (fun x ↦ ((uniformMeasure a b).rnDeriv volume x).toReal) volume :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv
      (measure_ne_top (uniformMeasure a b) univ))
  refine hint_rn.congr ?_
  filter_upwards [rnDeriv_uniformMeasure (a := a) (b := b)] with x hx
  rw [hx, uniformPDF_eq_ofReal_uniformPDFReal, ENNReal.toReal_ofReal (uniformPDFReal_nonneg a b x)]

private lemma uniformMeasure_eq_withDensity_ofReal (a b : ℝ) :
    uniformMeasure a b =
      volume.withDensity (fun x ↦ ENNReal.ofReal (uniformPDFReal a b x)) := by
  rw [uniformMeasure_eq_withDensity]
  congr 1
  ext x
  exact uniformPDF_eq_ofReal_uniformPDFReal x

private lemma integral_uniformPDFReal {a b : ℝ} (hab : a < b) :
    ∫ x, uniformPDFReal a b x = 1 := by
  have hprob := isProbabilityMeasure_uniformMeasure hab
  have h1 : (uniformMeasure a b).real univ = ∫ x, (1 : ℝ) ∂uniformMeasure a b := by
    rw [integral_const, probReal_univ, one_smul]
  have h2 : ∫ x, (1 : ℝ) ∂uniformMeasure a b = ∫ x, uniformPDFReal a b x := by
    rw [uniformMeasure_eq_withDensity_ofReal,
      integral_withDensity_ofReal measurable_uniformPDFReal.aemeasurable
        (ae_of_all _ (uniformPDFReal_nonneg a b))]
    simp only [smul_eq_mul, mul_one]
  rw [← h2, ← h1, probReal_univ]

private lemma generalizedNormalMeasure_zero_real_apply_eq {θ β : ℝ}
    {s : Set ℝ} (hs : MeasurableSet s) :
    (generalizedNormalMeasure 0 θ β).real s =
      ∫ x in s, generalizedNormalPDFReal 0 θ β x := by
  have hwith : generalizedNormalMeasure 0 θ β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (generalizedNormalPDFReal 0 θ β x)) := by
    rw [generalizedNormalMeasure_eq_withDensity 0 θ β]
    congr 1
    ext x
    exact generalizedNormalPDF_eq_ofReal 0 θ β x
  have hs_real : (generalizedNormalMeasure 0 θ β).real s =
      ∫ x in s, (1 : ℝ) ∂generalizedNormalMeasure 0 θ β := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [hs_real, ← integral_indicator hs, hwith,
    integral_withDensity_ofReal (measurable_generalizedNormalPDFReal 0 θ β).aemeasurable
      (ae_of_all _ (generalizedNormalPDFReal_nonneg 0 θ β)),
    ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma uniformMeasure_real_apply_eq {a b : ℝ} (hab : a < b)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (uniformMeasure a b).real s = ∫ x in s, uniformPDFReal a b x := by
  have hprob := isProbabilityMeasure_uniformMeasure hab
  have hs_real : (uniformMeasure a b).real s =
      ∫ x in s, (1 : ℝ) ∂uniformMeasure a b := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [hs_real, ← integral_indicator hs, uniformMeasure_eq_withDensity_ofReal,
    integral_withDensity_ofReal measurable_uniformPDFReal.aemeasurable
      (ae_of_all _ (uniformPDFReal_nonneg a b)),
    ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Remark 1 ($L^1(\mathbb{R})$ convergence of densities via Scheffé's theorem and dominated
convergence)**: for every $\theta > 0$,
$\lim_{\beta \to \infty} \int_{\mathbb{R}} |f(x, \theta) - u_\theta(x)|\,\mathrm{d}x = 0$. -/
theorem tendsto_integral_abs_sub_generalizedNormalPDFReal_uniformPDFReal {θ : ℝ}
    (hθ : 0 < θ) :
    Tendsto (fun β : ℝ ↦
        ∫ x, |generalizedNormalPDFReal 0 θ β x - uniformPDFReal (-θ) θ x|)
      atTop (𝓝 0) := by
  have hθ2 : -θ < θ := by linarith
  let u : ℝ → ℝ := uniformPDFReal (-θ) θ
  let g : ℝ → ℝ → ℝ := fun β x ↦ max 0 (u x - generalizedNormalPDFReal 0 θ β x)
  have hu_int : Integrable u volume := integrable_uniformPDFReal hθ2
  have hg_meas : ∀ β : ℝ, AEStronglyMeasurable (g β) volume := fun β ↦
    (measurable_const.max (measurable_uniformPDFReal.sub
      (measurable_generalizedNormalPDFReal 0 θ β))).aestronglyMeasurable
  have hg_bound : ∀ β : ℝ, ∀ᵐ x ∂volume, ‖g β x‖ ≤ u x := by
    intro β
    refine ae_of_all _ fun x ↦ ?_
    have hnn : 0 ≤ g β x := le_max_left _ _
    have hle : g β x ≤ u x := max_le (uniformPDFReal_nonneg (-θ) θ x)
      (sub_le_self _ (generalizedNormalPDFReal_nonneg 0 θ β x))
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hg_lim : ∀ᵐ x ∂volume, Tendsto (fun β ↦ g β x) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_generalizedNormalPDFReal_zero_atTop_uniformPDFReal hθ] with x hx
    have hsub : Tendsto (fun β ↦ u x - generalizedNormalPDFReal 0 θ β x) atTop (𝓝 0) := by
      simpa only [u, sub_self] using (tendsto_const_nhds (x := u x)).sub hx
    have hcont : Continuous fun y : ℝ ↦ max (0 : ℝ) y := continuous_const.max continuous_id
    simpa only [Function.comp_def, max_self] using (hcont.tendsto 0).comp hsub
  have hg_int_lim : Tendsto (fun β : ℝ ↦ ∫ x, g β x) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence u
      (Eventually.of_forall hg_meas) (Eventually.of_forall hg_bound) hu_int hg_lim
  have h2g : Tendsto (fun β : ℝ ↦ 2 * ∫ x, g β x) atTop (𝓝 0) := by
    simpa only [mul_zero] using hg_int_lim.const_mul 2
  refine h2g.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hf_int : Integrable (generalizedNormalPDFReal 0 θ β) volume :=
    integrable_generalizedNormalPDFReal 0 θ β
  have hg_int : Integrable (g β) volume := hu_int.mono' (hg_meas β) (hg_bound β)
  have hpt : ∀ x : ℝ, 2 * g β x + (generalizedNormalPDFReal 0 θ β x - u x) =
      |generalizedNormalPDFReal 0 θ β x - u x| := by
    intro x
    dsimp only [g]
    rcases le_or_gt (u x) (generalizedNormalPDFReal 0 θ β x) with hle | hlt
    · rw [max_eq_left (sub_nonpos.mpr hle), abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · rw [max_eq_right (sub_pos.mpr hlt).le, abs_of_neg (sub_neg.mpr hlt)]
      ring
  have hsub_int : Integrable (fun x ↦ generalizedNormalPDFReal 0 θ β x - u x) volume :=
    hf_int.sub hu_int
  calc 2 * ∫ x, g β x
      = (2 * ∫ x, g β x) + ((∫ x, generalizedNormalPDFReal 0 θ β x) - ∫ x, u x) := by
        rw [integral_generalizedNormalPDFReal_zero_eq_one hθ hβ,
          integral_uniformPDFReal hθ2, sub_self, add_zero]
    _ = (∫ x, 2 * g β x) + ∫ x, (generalizedNormalPDFReal 0 θ β x - u x) := by
        rw [← integral_const_mul, ← integral_sub hf_int hu_int]
    _ = ∫ x, (2 * g β x + (generalizedNormalPDFReal 0 θ β x - u x)) :=
        (integral_add (hg_int.const_mul 2) hsub_int).symm
    _ = ∫ x, |generalizedNormalPDFReal 0 θ β x - u x| :=
        integral_congr_ae (ae_of_all _ hpt)

private lemma abs_sub_generalizedNormalMeasure_real_le {θ β : ℝ} (hθ : 0 < θ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    |(generalizedNormalMeasure 0 θ β).real s - (uniformMeasure (-θ) θ).real s| ≤
      ∫ x, |generalizedNormalPDFReal 0 θ β x - uniformPDFReal (-θ) θ x| := by
  have hθ2 : -θ < θ := by linarith
  have hf_int := integrable_generalizedNormalPDFReal 0 θ β
  have hu_int := integrable_uniformPDFReal hθ2
  have hsub_int : Integrable (fun x ↦ generalizedNormalPDFReal 0 θ β x - uniformPDFReal (-θ) θ x)
      volume :=
    hf_int.sub hu_int
  rw [generalizedNormalMeasure_zero_real_apply_eq hs,
    uniformMeasure_real_apply_eq hθ2 hs,
    ← integral_sub hf_int.integrableOn hu_int.integrableOn]
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_le_integral hsub_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)

/-- **Remark 1 (Uniform setwise / total-variation convergence)**: for every $\theta > 0$,
`generalizedNormalMeasure 0 θ β` converges to `uniformMeasure (-θ) θ` uniformly over all
measurable sets $s \subseteq \mathbb{R}$ as $\beta \to \infty$. -/
theorem uniform_tendsto_generalizedNormalMeasure_real_apply_uniformMeasure {θ : ℝ}
    (hθ : 0 < θ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ s : Set ℝ, MeasurableSet s →
      |(generalizedNormalMeasure 0 θ β).real s - (uniformMeasure (-θ) θ).real s| < ε := by
  intro ε hε
  have hL1 := (tendsto_integral_abs_sub_generalizedNormalPDFReal_uniformPDFReal hθ).eventually
    (gt_mem_nhds hε)
  filter_upwards [hL1] with β hbound s hs
  exact (abs_sub_generalizedNormalMeasure_real_le hθ hs).trans_lt hbound

/-- **Remark 1 (Setwise convergence on measurable sets)**: for every $\theta > 0$ and measurable
set $s \subseteq \mathbb{R}$,
$\lim_{\beta \to \infty} (\mathrm{generalizedNormalMeasure}\ 0\ \theta\ \beta).\mathrm{real}\ s =
(\mathrm{uniformMeasure}\ (-\theta)\ \theta).\mathrm{real}\ s$. -/
theorem tendsto_generalizedNormalMeasure_real_apply_uniformMeasure {θ : ℝ} (hθ : 0 < θ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Tendsto (fun β : ℝ ↦ (generalizedNormalMeasure 0 θ β).real s)
      atTop (𝓝 ((uniformMeasure (-θ) θ).real s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform_tendsto_generalizedNormalMeasure_real_apply_uniformMeasure hθ ε hε] with
    β hβ
  rw [Real.dist_eq]
  exact hβ s hs

/-- **Remark 1 (Pointwise convergence of cumulative distribution functions)**: for every
$\theta > 0$ and $x \in \mathbb{R}$,
$\lim_{\beta \to \infty} \mathrm{cdf}(\mathrm{generalizedNormalMeasure}\ 0\ \theta\ \beta)\ x =
\mathrm{cdf}(\mathrm{uniformMeasure}\ (-\theta)\ \theta)\ x$. -/
theorem tendsto_cdf_generalizedNormalMeasure_zero_atTop_uniformMeasure {θ : ℝ} (hθ : 0 < θ)
    (x : ℝ) :
    Tendsto (fun β : ℝ ↦ cdf (generalizedNormalMeasure 0 θ β) x)
      atTop (𝓝 (cdf (uniformMeasure (-θ) θ) x)) := by
  have := isProbabilityMeasure_uniformMeasure (by linarith : -θ < θ)
  have hlim := tendsto_generalizedNormalMeasure_real_apply_uniformMeasure hθ (s := Iic x)
    measurableSet_Iic
  rw [cdf_eq_real]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have := isProbabilityMeasure_generalizedNormalMeasure hθ hβ 0
  exact (cdf_eq_real (generalizedNormalMeasure 0 θ β) x).symm

/-- **Remark 1 (Weak convergence in `ProbabilityMeasure ℝ`)**: for every $\theta > 0$, any family
`μs : ℝ → ProbabilityMeasure ℝ` eventually equal to `generalizedNormalMeasure 0 θ β` as
$\beta \to \infty$ converges weakly in `ProbabilityMeasure ℝ` to `uniformMeasure (-θ) θ`. -/
theorem tendsto_probabilityMeasure_generalizedNormalMeasure_zero_atTop {θ : ℝ} (hθ : 0 < θ)
    {μs : ℝ → ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ β in atTop, (μs β : Measure ℝ) = generalizedNormalMeasure 0 θ β) :
    let μlim : ProbabilityMeasure ℝ :=
      ⟨uniformMeasure (-θ) θ, isProbabilityMeasure_uniformMeasure (by linarith)⟩
    Tendsto μs atTop (𝓝 μlim) := by
  intro μlim
  rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  intro x _
  refine (tendsto_cdf_generalizedNormalMeasure_zero_atTop_uniformMeasure hθ x).congr' ?_
  filter_upwards [hμs] with β hβ
  rw [hβ]

/-- **Remark 1 (Convergence in distribution of random variables)**: if $X_\beta$ has law
`generalizedNormalMeasure 0 θ β` for $\beta > 0$ and
$U \sim \mathrm{uniformMeasure}\ (-\theta)\ \theta$, then $X_\beta \xrightarrow{d} U$ as
$\beta \to \infty$. -/
theorem tendstoInDistribution_of_hasLaw_generalizedNormalMeasure_zero_atTop
    {Ω : ℝ → Type*} {m : ∀ β, MeasurableSpace (Ω β)}
    {P : ∀ β, Measure (Ω β)} [∀ β, IsProbabilityMeasure (P β)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ β, Ω β → ℝ} {U : Ω' → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hX_meas : ∀ β, AEMeasurable (X β) (P β))
    (hX_law : ∀ᶠ β in atTop, HasLaw (X β) (generalizedNormalMeasure 0 θ β) (P β))
    (hU : HasLaw U (uniformMeasure (-θ) θ) Q) :
    TendstoInDistribution X atTop U P Q := by
  rw [tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hX_meas hU.aemeasurable]
  intro x _
  rw [hU.map_eq]
  refine (tendsto_cdf_generalizedNormalMeasure_zero_atTop_uniformMeasure hθ x).congr' ?_
  filter_upwards [hX_law] with β hβ
  rw [hβ.map_eq]

private lemma hasDerivAt_uniformPDFReal_symm_Ioo {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioo (-θ) θ) :
    HasDerivAt (fun t ↦ uniformPDFReal (-t) t x) (-(2 * θ ^ 2)⁻¹) θ := by
  have hx_abs : |x| < θ := abs_lt.mpr hx
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
    simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 * t)⁻¹) (-(2 * θ ^ 2)⁻¹) θ := by
    refine (h1.inv (by positivity)).congr_deriv ?_
    field_simp [hθ.ne']
  refine h2.congr_of_eventuallyEq ?_
  have hnhds : Ioo |x| (2 * θ) ∈ 𝓝 θ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨hx_abs, by linarith⟩
  filter_upwards [hnhds] with t ht
  have hx_lt_t : -t < x ∧ x < t := abs_lt.mp ht.1
  rw [uniformPDFReal_of_mem ⟨hx_lt_t.1, hx_lt_t.2.le⟩, show t - -t = 2 * t by ring]

private lemma hasDerivAt_deriv_uniformPDFReal_symm_Ioo {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioo (-θ) θ) :
    HasDerivAt (deriv (fun t ↦ uniformPDFReal (-t) t x)) (θ ^ 3)⁻¹ θ := by
  have hx_abs : |x| < θ := abs_lt.mpr hx
  have hsq : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * θ) θ := by
    simpa only [mul_one] using ((hasDerivAt_pow 2 θ).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun s : ℝ ↦ -(2 * s ^ 2)⁻¹) (θ ^ 3)⁻¹ θ := by
    refine ((hsq.inv (by positivity)).neg).congr_deriv ?_
    field_simp [hθ.ne']
    ring
  refine hinv.congr_of_eventuallyEq ?_
  have hnhds : Ioo |x| (2 * θ) ∈ 𝓝 θ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨hx_abs, by linarith⟩
  filter_upwards [hnhds] with s hs
  have hs_pos : 0 < s := (abs_nonneg x).trans_lt hs.1
  have hs_mem : x ∈ Ioo (-s) s := abs_lt.mp hs.1
  exact (hasDerivAt_uniformPDFReal_symm_Ioo hs_pos hs_mem).deriv

private lemma hasDerivAt_uniformPDFReal_symm_compl_Icc {θ x : ℝ}
    (hx : x ∉ Icc (-θ) θ) :
    HasDerivAt (fun t ↦ uniformPDFReal (-t) t x) 0 θ := by
  have hgt : θ < |x| := by
    rcases not_and_or.mp (by simpa only [mem_Icc] using hx) with h | h
    · have h1 : -x > θ := by linarith
      exact h1.trans_le (neg_le_abs x)
    · have h1 : x > θ := lt_of_not_ge h
      exact h1.trans_le (le_abs_self x)
  have heq : (fun t ↦ uniformPDFReal (-t) t x) =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hgt] with t ht
    have hnot : x ∉ Ioc (-t) t := by
      intro hmem
      have ht_pos : 0 < t := by linarith [hmem.1, hmem.2]
      have habs : |x| ≤ t := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
      linarith [mem_Iio.mp ht]
    exact uniformPDFReal_of_notMem hnot
  exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq heq

private lemma hasDerivAt_deriv_uniformPDFReal_symm_compl_Icc {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∉ Icc (-θ) θ) :
    HasDerivAt (deriv (fun t ↦ uniformPDFReal (-t) t x)) 0 θ := by
  have hgt : θ < |x| := by
    rcases not_and_or.mp (by simpa only [mem_Icc] using hx) with h | h
    · have h1 : -x > θ := by linarith
      exact h1.trans_le (neg_le_abs x)
    · have h1 : x > θ := lt_of_not_ge h
      exact h1.trans_le (le_abs_self x)
  have heq : deriv (fun t ↦ uniformPDFReal (-t) t x) =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
    have hnhds : Ioo (θ / 2) |x| ∈ 𝓝 θ :=
      IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, hgt⟩
    filter_upwards [hnhds] with s hs
    have hnot_s : x ∉ Icc (-s) s := fun hm ↦ by
      have habs : |x| ≤ s := abs_le.mpr hm
      linarith [hs.2]
    exact (hasDerivAt_uniformPDFReal_symm_compl_Icc hnot_s).deriv
  exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq heq

/-- **Section I & Remark 1: Full-line failure of derivative-integral interchange for the uniform
density on $(-\theta, \theta]$**: integrating the pointwise $\theta$-derivative of the full-line
density $t \mapsto \mathrm{uniformPDFReal}\ (-t)\ t\ x$ over $\mathbb{R}$ gives $-1/\theta \neq 0$,
while $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=\theta} \int_{\mathbb{R}} f(x, t)\,\mathrm{d}x$
equals $0$. -/
theorem uniform_integral_deriv_ne_deriv_integral {θ : ℝ} (hθ : 0 < θ) :
    (∫ x : ℝ, deriv (fun t ↦ uniformPDFReal (-t) t x) θ) = -1 / θ ∧
    deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) θ = 0 ∧
    (∫ x : ℝ, deriv (fun t ↦ uniformPDFReal (-t) t x) θ) ≠
      deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) θ := by
  have hnull : volume ({-θ, θ} : Set ℝ) = 0 :=
    (Set.toFinite ({-θ, θ} : Set ℝ)).measure_zero volume
  have hae_not : ∀ᵐ x : ℝ ∂volume, x ∉ ({-θ, θ} : Set ℝ) :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hnull)
  have hae_eq : (fun x : ℝ ↦ deriv (fun t ↦ uniformPDFReal (-t) t x) θ) =ᵐ[volume]
      (Ioo (-θ) θ).indicator (fun _ ↦ -(2 * θ ^ 2)⁻¹) := by
    filter_upwards [hae_not] with x hx
    by_cases hmem : x ∈ Ioo (-θ) θ
    · rw [indicator_of_mem hmem]
      exact (hasDerivAt_uniformPDFReal_symm_Ioo hθ hmem).deriv
    · rw [indicator_of_notMem hmem]
      have hnot_Icc : x ∉ Icc (-θ) θ := fun hc ↦ by
        rcases eq_or_lt_of_le hc.1 with rfl | hlt
        · simp at hx
        · rcases eq_or_lt_of_le hc.2 with rfl | hgt
          · simp at hx
          · exact hmem ⟨hlt, hgt⟩
      exact (hasDerivAt_uniformPDFReal_symm_compl_Icc hnot_Icc).deriv
  have hint1 : (∫ x : ℝ, deriv (fun t ↦ uniformPDFReal (-t) t x) θ) = -1 / θ := by
    rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    field_simp [hθ.ne']
    ring
  have hconst : (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact integral_uniformPDFReal (by linarith : -t < t)
  have hint2 : deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) θ = 0 := by
    rw [hconst.deriv_eq, deriv_const]
  refine ⟨hint1, hint2, ?_⟩
  rw [hint1, hint2]
  exact div_ne_zero (by norm_num) hθ.ne'

/-- **Section I & Remark 1: Full-line failure of second-order derivative-integral interchange for
the uniform density on $(-\theta, \theta]$**:
$\int_{\mathbb{R}} \partial_\theta^2 f(x, \theta)\,\mathrm{d}x = \frac{2}{\theta^2} \neq 0 =
\frac{\mathrm{d}^2}{\mathrm{d}\theta^2} \int_{\mathbb{R}} f(x, \theta)\,\mathrm{d}x$. -/
theorem uniform_integral_secondDeriv_ne_deriv_integral {θ : ℝ} (hθ : 0 < θ) :
    (∫ x : ℝ, deriv (fun s ↦ deriv (fun t ↦ uniformPDFReal (-t) t x) s) θ) = 2 / θ ^ 2 ∧
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) s) θ = 0 ∧
    (∫ x : ℝ, deriv (fun s ↦ deriv (fun t ↦ uniformPDFReal (-t) t x) s) θ) ≠
      deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) s) θ := by
  have hnull : volume ({-θ, θ} : Set ℝ) = 0 :=
    (Set.toFinite ({-θ, θ} : Set ℝ)).measure_zero volume
  have hae_not : ∀ᵐ x : ℝ ∂volume, x ∉ ({-θ, θ} : Set ℝ) :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hnull)
  have hae_eq : (fun x : ℝ ↦ deriv (fun s ↦ deriv (fun t ↦ uniformPDFReal (-t) t x) s) θ)
      =ᵐ[volume] (Ioo (-θ) θ).indicator (fun _ ↦ (θ ^ 3)⁻¹) := by
    filter_upwards [hae_not] with x hx
    by_cases hmem : x ∈ Ioo (-θ) θ
    · rw [indicator_of_mem hmem]
      exact (hasDerivAt_deriv_uniformPDFReal_symm_Ioo hθ hmem).deriv
    · rw [indicator_of_notMem hmem]
      have hnot_Icc : x ∉ Icc (-θ) θ := fun hc ↦ by
        rcases eq_or_lt_of_le hc.1 with rfl | hlt
        · simp at hx
        · rcases eq_or_lt_of_le hc.2 with rfl | hgt
          · simp at hx
          · exact hmem ⟨hlt, hgt⟩
      exact (hasDerivAt_deriv_uniformPDFReal_symm_compl_Icc hθ hnot_Icc).deriv
  have hint1 : (∫ x : ℝ, deriv (fun s ↦ deriv (fun t ↦ uniformPDFReal (-t) t x) s) θ) =
      2 / θ ^ 2 := by
    rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    field_simp [hθ.ne']
    ring
  have hconst1 : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) s) =ᶠ[𝓝 θ]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hθ] with s hs
    have hc : (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact integral_uniformPDFReal (by linarith : -t < t)
    rw [hc.deriv_eq, deriv_const]
  have hint2 : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal (-t) t x) s) θ =
      0 := by
    rw [hconst1.deriv_eq, deriv_const]
  refine ⟨hint1, hint2, ?_⟩
  rw [hint1, hint2]
  exact div_ne_zero two_ne_zero (pow_ne_zero 2 hθ.ne')

/-- **Section I failure of Eq. `(2)` for the uniform distribution**: applying the naive
second-derivative formula $-\mathbb{E}[\partial_\theta^2 \log f(X, \theta)]$ to
$f(x, t) = \mathrm{uniformPDFReal}\ (-t)\ t\ x$ yields $-1 / \theta^2 < 0$, strictly violating
the variance formula (`variance = 0`, second moment `1 / θ^2`) and the true canonical Fisher
information `⊤`. -/
theorem uniform_neg_integral_logDensitySecondDeriv_ne_fisherInfo {θ : ℝ} (hθ : 0 < θ) :
    -∫ x, logDensitySecondDeriv (fun y t ↦ uniformPDFReal (-t) t y) x θ
      ∂uniformMeasure (-θ) θ = -1 / θ ^ 2 ∧
    variance (fun x ↦ logDensityScore (fun y t ↦ uniformPDFReal (-t) t y) x θ)
      (uniformMeasure (-θ) θ) = 0 ∧
    (-∫ x, logDensitySecondDeriv (fun y t ↦ uniformPDFReal (-t) t y) x θ
      ∂uniformMeasure (-θ) θ : ℝ) < 0 := by
  have hθ2 : -θ < θ := by linarith
  have hprob := isProbabilityMeasure_uniformMeasure hθ2
  have hsingle : uniformMeasure (-θ) θ {θ} = 0 := by
    rw [uniformMeasure_apply,
      measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]
  have hae_not_top : ∀ᵐ x ∂uniformMeasure (-θ) θ, x ≠ θ :=
    ae_iff.mpr (by simpa only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton] using hsingle)
  have hae_Ioo : ∀ᵐ x ∂uniformMeasure (-θ) θ, x ∈ Ioo (-θ) θ := by
    filter_upwards [ae_mem_Ioc_uniformMeasure, hae_not_top] with x hx1 hx2
    exact ⟨hx1.1, lt_of_le_of_ne hx1.2 hx2⟩
  have hscore_ae : (fun x ↦ logDensityScore (fun y t ↦ uniformPDFReal (-t) t y) x θ)
      =ᵐ[uniformMeasure (-θ) θ] fun _ ↦ -1 / θ := by
    filter_upwards [hae_Ioo] with x hx
    have hlog : (fun t ↦ Real.log (uniformPDFReal (-t) t x)) =ᶠ[𝓝 θ]
        fun t ↦ -Real.log (2 * t) := by
      have hnhds : Ioo |x| (2 * θ) ∈ 𝓝 θ :=
        IsOpen.mem_nhds isOpen_Ioo ⟨abs_lt.mpr hx, by linarith⟩
      filter_upwards [hnhds] with t ht
      have hm : x ∈ Ioc (-t) t := ⟨(abs_lt.mp ht.1).1, (abs_lt.mp ht.1).2.le⟩
      rw [uniformPDFReal_of_mem hm, show t - -t = 2 * t by ring, Real.log_inv]
    have hd : HasDerivAt (fun t ↦ -Real.log (2 * t)) (-1 / θ) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (2 : ℝ)
      have h2 := (h1.log (by positivity)).neg
      refine h2.congr_deriv ?_
      field_simp [hθ.ne']
    rw [logDensityScore_def, (hd.congr_of_eventuallyEq hlog).deriv]
  have hd2_ae : (fun x ↦ logDensitySecondDeriv (fun y t ↦ uniformPDFReal (-t) t y) x θ)
      =ᵐ[uniformMeasure (-θ) θ] fun _ ↦ 1 / θ ^ 2 := by
    filter_upwards [hae_Ioo] with x hx
    have hnhds : Ioo |x| (2 * θ) ∈ 𝓝 θ :=
      IsOpen.mem_nhds isOpen_Ioo ⟨abs_lt.mpr hx, by linarith⟩
    have hscore_nhds : (fun s ↦ deriv (fun t ↦ Real.log (uniformPDFReal (-t) t x)) s) =ᶠ[𝓝 θ]
        fun s ↦ -1 / s := by
      filter_upwards [hnhds] with s hs
      have hs_pos : 0 < s := (abs_nonneg x).trans_lt hs.1
      have hlog_s : (fun t ↦ Real.log (uniformPDFReal (-t) t x)) =ᶠ[𝓝 s]
          fun t ↦ -Real.log (2 * t) := by
        have hnhds_s : Ioo |x| (2 * s) ∈ 𝓝 s :=
          IsOpen.mem_nhds isOpen_Ioo ⟨hs.1, by linarith⟩
        filter_upwards [hnhds_s] with t ht
        have hm : x ∈ Ioc (-t) t := ⟨(abs_lt.mp ht.1).1, (abs_lt.mp ht.1).2.le⟩
        rw [uniformPDFReal_of_mem hm, show t - -t = 2 * t by ring, Real.log_inv]
      have hd_s : HasDerivAt (fun t ↦ -Real.log (2 * t)) (-1 / s) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 : ℝ)
        refine ((h1.log (by positivity)).neg).congr_deriv ?_
        field_simp [hs_pos.ne']
      exact (hd_s.congr_of_eventuallyEq hlog_s).deriv
    have hd2 : HasDerivAt (fun s : ℝ ↦ -1 / s) (1 / θ ^ 2) θ := by
      have hinv := (hasDerivAt_inv hθ.ne').const_mul (-1 : ℝ)
      exact (hinv.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)
    rw [logDensitySecondDeriv_def, (hd2.congr_of_eventuallyEq hscore_nhds).deriv]
  have hint_d2 : -∫ x, logDensitySecondDeriv (fun y t ↦ uniformPDFReal (-t) t y) x θ
      ∂uniformMeasure (-θ) θ = -1 / θ ^ 2 := by
    rw [integral_congr_ae hd2_ae, integral_const, probReal_univ, one_smul]
    ring
  have hvar : variance (fun x ↦ logDensityScore (fun y t ↦ uniformPDFReal (-t) t y) x θ)
      (uniformMeasure (-θ) θ) = 0 := by
    rw [variance_congr hscore_ae]
    simp only [variance, evariance, integral_const, probReal_univ, one_smul, sub_self,
      eNorm_zero, zero_pow two_ne_zero, lintegral_zero, ENNReal.toReal_zero]
  refine ⟨hint_d2, hvar, ?_⟩
  rw [hint_d2]
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hθ)

/-- **Section I line 135 uniform non-regularity on $[a, a + \theta]$**: for $a \in \mathbb{R}$ and
$\theta > 0$, the uniform family $f(x, t) = \frac{1}{t} \mathbf{1}_{(a, a + t]}(x)$ satisfies
$\int_{\mathbb{R}} \partial_\theta f(x, \theta)\,\mathrm{d}x = -1/\theta \neq 0 =
\partial_\theta \int_{\mathbb{R}} f(x, \theta)\,\mathrm{d}x$. -/
theorem uniform_interval_integral_deriv_ne_deriv_integral (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (∫ x : ℝ, deriv (fun t ↦ uniformPDFReal a (a + t) x) θ) = -1 / θ ∧
    deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal a (a + t) x) θ = 0 ∧
    (∫ x : ℝ, deriv (fun t ↦ uniformPDFReal a (a + t) x) θ) ≠
      deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal a (a + t) x) θ := by
  have hnull : volume ({a, a + θ} : Set ℝ) = 0 :=
    (Set.toFinite ({a, a + θ} : Set ℝ)).measure_zero volume
  have hae_not : ∀ᵐ x : ℝ ∂volume, x ∉ ({a, a + θ} : Set ℝ) :=
    compl_mem_ae_iff.mpr (by simpa only [compl_compl] using hnull)
  have hae_eq : (fun x : ℝ ↦ deriv (fun t ↦ uniformPDFReal a (a + t) x) θ) =ᵐ[volume]
      (Ioo a (a + θ)).indicator (fun _ ↦ -(θ ^ 2)⁻¹) := by
    filter_upwards [hae_not] with x hx
    by_cases hmem : x ∈ Ioo a (a + θ)
    · rw [indicator_of_mem hmem]
      have hnhds : Ioi (x - a) ∈ 𝓝 θ := Ioi_mem_nhds (by linarith [hmem.2])
      have heq : (fun t ↦ uniformPDFReal a (a + t) x) =ᶠ[𝓝 θ] fun t ↦ t⁻¹ := by
        filter_upwards [hnhds] with t ht
        have hm : x ∈ Ioc a (a + t) := ⟨hmem.1, by linarith [mem_Ioi.mp ht]⟩
        rw [uniformPDFReal_of_mem hm, add_sub_cancel_left]
      have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(θ ^ 2)⁻¹) θ := hasDerivAt_inv hθ.ne'
      exact (hd.congr_of_eventuallyEq heq).deriv
    · rw [indicator_of_notMem hmem]
      have heq : (fun t ↦ uniformPDFReal a (a + t) x) =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
        rcases lt_or_ge x a with hxa | hax
        · refine Eventually.of_forall fun t ↦
            uniformPDFReal_of_notMem (fun hm ↦ by linarith [hm.1])
        · have hx_gt : a + θ < x := by
            rcases eq_or_lt_of_le hax with rfl | hgt
            · simp at hx
            · rcases le_or_gt x (a + θ) with hle | hlt
              · rcases eq_or_lt_of_le hle with rfl | hlt2
                · simp at hx
                · exact absurd ⟨hgt, hlt2⟩ hmem
              · exact hlt
          filter_upwards [Iio_mem_nhds (by linarith : θ < x - a)] with t ht
          exact uniformPDFReal_of_notMem (fun hm ↦ by linarith [hm.2, mem_Iio.mp ht])
      exact ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq heq).deriv
  have hint1 : (∫ x : ℝ, deriv (fun t ↦ uniformPDFReal a (a + t) x) θ) = -1 / θ := by
    rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    field_simp [hθ.ne']
    ring
  have hconst : (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal a (a + t) x) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    exact integral_uniformPDFReal (by linarith : a < a + t)
  have hint2 : deriv (fun t : ℝ ↦ ∫ x : ℝ, uniformPDFReal a (a + t) x) θ = 0 := by
    rw [hconst.deriv_eq, deriv_const]
  refine ⟨hint1, hint2, ?_⟩
  rw [hint1, hint2]
  exact div_ne_zero (by norm_num) hθ.ne'

private lemma sqHellingerDist_uniformMeasure_symm_ge {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) :
    h / (4 * (θ + h)) ≤
      sqHellingerDist (uniformMeasure (-θ) θ) (uniformMeasure (-(θ + h)) (θ + h)) := by
  have hθ2 : -θ < θ := by linarith
  have hθh2 : -(θ + h) < θ + h := by linarith
  have hP_prob : IsProbabilityMeasure (uniformMeasure (-θ) θ) :=
    isProbabilityMeasure_uniformMeasure hθ2
  have hQ_prob : IsProbabilityMeasure (uniformMeasure (-(θ + h)) (θ + h)) :=
    isProbabilityMeasure_uniformMeasure hθh2
  have hP_ac : uniformMeasure (-θ) θ ≪ volume := by
    rw [uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hQ_ac : uniformMeasure (-(θ + h)) (θ + h) ≪ volume := by
    rw [uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  rw [sqHellingerDist_eq_integral_of_ac hP_ac hQ_ac]
  have hrnP : (fun x ↦ ((uniformMeasure (-θ) θ).rnDeriv volume x).toReal) =ᵐ[volume]
      uniformPDFReal (-θ) θ := by
    filter_upwards [rnDeriv_uniformMeasure (a := -θ) (b := θ)] with x hx
    rw [hx, uniformPDF_eq_ofReal_uniformPDFReal,
      ENNReal.toReal_ofReal (uniformPDFReal_nonneg (-θ) θ x)]
  have hrnQ : (fun x ↦ ((uniformMeasure (-(θ + h)) (θ + h)).rnDeriv volume x).toReal) =ᵐ[volume]
      uniformPDFReal (-(θ + h)) (θ + h) := by
    filter_upwards [rnDeriv_uniformMeasure (a := -(θ + h)) (b := θ + h)] with x hx
    rw [hx, uniformPDF_eq_ofReal_uniformPDFReal,
      ENNReal.toReal_ofReal (uniformPDFReal_nonneg (-(θ + h)) (θ + h) x)]
  have h_ae : (fun x ↦ (√(((uniformMeasure (-θ) θ).rnDeriv volume x).toReal) -
        √(((uniformMeasure (-(θ + h)) (θ + h)).rnDeriv volume x).toReal)) ^ 2)
      =ᵐ[volume] fun x ↦
        (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2 := by
    filter_upwards [hrnP, hrnQ] with x hxP hxQ
    rw [hxP, hxQ]
  have hint_all : Integrable (fun x ↦
      (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2) volume := by
    have hdom : Integrable (fun x ↦ 2 * (uniformPDFReal (-θ) θ x +
        uniformPDFReal (-(θ + h)) (θ + h) x)) volume :=
      ((integrable_uniformPDFReal hθ2).add (integrable_uniformPDFReal hθh2)).const_mul 2
    have hmeas : AEStronglyMeasurable (fun x ↦
        (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2) volume :=
      (((Real.continuous_sqrt.measurable.comp measurable_uniformPDFReal).sub
        (Real.continuous_sqrt.measurable.comp measurable_uniformPDFReal)).pow_const
          2).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha := Real.sq_sqrt (uniformPDFReal_nonneg (-θ) θ x)
    have hb := Real.sq_sqrt (uniformPDFReal_nonneg (-(θ + h)) (θ + h) x)
    nlinarith [sq_nonneg (√(uniformPDFReal (-θ) θ x) + √(uniformPDFReal (-(θ + h)) (θ + h) x))]
  rw [integral_congr_ae h_ae]
  have hle_set : ∫ x in Ioc θ (θ + h),
      (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2 ≤
      ∫ x, (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2 :=
    setIntegral_le_integral hint_all (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hset_eq : ∫ x in Ioc θ (θ + h),
      (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2 =
      h / (2 * (θ + h)) := by
    have hcongr : EqOn (fun x ↦
        (√(uniformPDFReal (-θ) θ x) - √(uniformPDFReal (-(θ + h)) (θ + h) x)) ^ 2)
        (fun _ ↦ (2 * (θ + h))⁻¹) (Ioc θ (θ + h)) := by
      intro x hx
      dsimp only
      have hnotP : x ∉ Ioc (-θ) θ := fun hm ↦ by linarith [hx.1, hm.2]
      have hmemQ : x ∈ Ioc (-(θ + h)) (θ + h) := ⟨by linarith [hx.1], hx.2⟩
      rw [uniformPDFReal_of_notMem hnotP, uniformPDFReal_of_mem hmemQ, Real.sqrt_zero,
        zero_sub, neg_sq, show θ + h - -(θ + h) = 2 * (θ + h) by ring,
        Real.sq_sqrt (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    field_simp [(by positivity : 0 < θ + h).ne']
    ring
  have hhalf : h / (4 * (θ + h)) = (1 / 2) * (h / (2 * (θ + h))) := by
    field_simp [(by positivity : 0 < θ + h).ne']
    ring
  linarith

/-- **Non-regularity of the uniform distribution family on $[-\theta, \theta]$**: for $\theta > 0$,
the family $t \mapsto \mathrm{uniformMeasure}\ (-t)\ t$ is not differentiable in quadratic mean at
$\theta$. -/
theorem not_exists_hasScoreAt_uniformMeasure_symm {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ u : Lp ℝ 2 (uniformMeasure (-θ) θ),
      HasScoreAt (fun t ↦ uniformMeasure (-t) t) θ u := by
  rintro ⟨u, hu⟩
  have hlim := hu.tendsto_sqHellingerDist_div_sq
  set M := (1 / 8 : ℝ) * ‖u‖ ^ 2
  have hM_pos : 0 < M + 1 := by positivity
  have hev := hlim.eventually (gt_mem_nhds (lt_add_one M))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let h : ℝ := min (δ / 2) (min θ (1 / (8 * θ * (M + 1))))
  have hh_pos : 0 < h := by positivity
  have hh_lt_δ : dist h 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh_pos]
    have : h ≤ δ / 2 := min_le_left _ _
    linarith
  have hh_le_θ : h ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_bound : h ≤ 1 / (8 * θ * (M + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlt : h⁻¹ ^ 2 * sqHellingerDist (uniformMeasure (-θ) θ)
      (uniformMeasure (-(θ + h)) (θ + h)) < M + 1 :=
    hball hh_lt_δ hh_pos.ne'
  have hge := mul_le_mul_of_nonneg_left (sqHellingerDist_uniformMeasure_symm_ge hθ hh_pos)
    (sq_nonneg h⁻¹)
  have hlow : M + 1 ≤ h⁻¹ ^ 2 * (h / (4 * (θ + h))) := by
    have h1 : 4 * h * (θ + h) ≤ 8 * h * θ := by nlinarith [hh_pos, hh_le_θ]
    have h2 : 8 * h * θ * (M + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hh_le_bound (by positivity : 0 ≤ 8 * θ * (M + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have h3 : 4 * h * (θ + h) * (M + 1) ≤ 1 := by nlinarith
    have h4 : h⁻¹ ^ 2 * (h / (4 * (θ + h))) = 1 / (4 * h * (θ + h)) := by
      field_simp [hh_pos.ne', (by positivity : 0 < θ + h).ne']
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- **Remark 1: Canonical Fisher information of the uniform distribution on $[-\theta, \theta]$
is $\infty$**: for every $\theta > 0$,
$\mathrm{fisherInfo}(t \mapsto \mathrm{uniformMeasure}\ (-t)\ t, \theta) = \infty$. -/
theorem fisherInfo_uniformMeasure_symm_eq_top {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t ↦ uniformMeasure (-t) t) θ = ⊤ :=
  fisherInfo_eq_top_iff.mpr (not_exists_hasScoreAt_uniformMeasure_symm hθ)

private lemma sqHellingerDist_uniformMeasure_Ioc_ge (a : ℝ) {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) :
    h / (4 * (θ + h)) ≤
      sqHellingerDist (uniformMeasure a (a + θ)) (uniformMeasure a (a + θ + h)) := by
  have hθa : a < a + θ := by linarith
  have hθha : a < a + θ + h := by linarith
  have hP_prob : IsProbabilityMeasure (uniformMeasure a (a + θ)) :=
    isProbabilityMeasure_uniformMeasure hθa
  have hQ_prob : IsProbabilityMeasure (uniformMeasure a (a + θ + h)) :=
    isProbabilityMeasure_uniformMeasure hθha
  have hP_ac : uniformMeasure a (a + θ) ≪ volume := by
    rw [uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hQ_ac : uniformMeasure a (a + θ + h) ≪ volume := by
    rw [uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  rw [sqHellingerDist_eq_integral_of_ac hP_ac hQ_ac]
  have hrnP : (fun x ↦ ((uniformMeasure a (a + θ)).rnDeriv volume x).toReal) =ᵐ[volume]
      uniformPDFReal a (a + θ) := by
    filter_upwards [rnDeriv_uniformMeasure (a := a) (b := a + θ)] with x hx
    rw [hx, uniformPDF_eq_ofReal_uniformPDFReal,
      ENNReal.toReal_ofReal (uniformPDFReal_nonneg a (a + θ) x)]
  have hrnQ : (fun x ↦ ((uniformMeasure a (a + θ + h)).rnDeriv volume x).toReal) =ᵐ[volume]
      uniformPDFReal a (a + θ + h) := by
    filter_upwards [rnDeriv_uniformMeasure (a := a) (b := a + θ + h)] with x hx
    rw [hx, uniformPDF_eq_ofReal_uniformPDFReal,
      ENNReal.toReal_ofReal (uniformPDFReal_nonneg a (a + θ + h) x)]
  have h_ae : (fun x ↦ (√(((uniformMeasure a (a + θ)).rnDeriv volume x).toReal) -
        √(((uniformMeasure a (a + θ + h)).rnDeriv volume x).toReal)) ^ 2)
      =ᵐ[volume] fun x ↦
        (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2 := by
    filter_upwards [hrnP, hrnQ] with x hxP hxQ
    rw [hxP, hxQ]
  have hint_all : Integrable (fun x ↦
      (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2) volume := by
    have hdom : Integrable (fun x ↦ 2 * (uniformPDFReal a (a + θ) x +
        uniformPDFReal a (a + θ + h) x)) volume :=
      ((integrable_uniformPDFReal hθa).add (integrable_uniformPDFReal hθha)).const_mul 2
    have hmeas : AEStronglyMeasurable (fun x ↦
        (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2) volume :=
      (((Real.continuous_sqrt.measurable.comp measurable_uniformPDFReal).sub
        (Real.continuous_sqrt.measurable.comp measurable_uniformPDFReal)).pow_const
          2).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha := Real.sq_sqrt (uniformPDFReal_nonneg a (a + θ) x)
    have hb := Real.sq_sqrt (uniformPDFReal_nonneg a (a + θ + h) x)
    nlinarith [sq_nonneg (√(uniformPDFReal a (a + θ) x) + √(uniformPDFReal a (a + θ + h) x))]
  rw [integral_congr_ae h_ae]
  have hle_set : ∫ x in Ioc (a + θ) (a + θ + h),
      (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2 ≤
      ∫ x, (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2 :=
    setIntegral_le_integral hint_all (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hset_eq : ∫ x in Ioc (a + θ) (a + θ + h),
      (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2 =
      h / (θ + h) := by
    have hcongr : EqOn (fun x ↦
        (√(uniformPDFReal a (a + θ) x) - √(uniformPDFReal a (a + θ + h) x)) ^ 2)
        (fun _ ↦ (θ + h)⁻¹) (Ioc (a + θ) (a + θ + h)) := by
      intro x hx
      dsimp only
      have hnotP : x ∉ Ioc a (a + θ) := fun hm ↦ by linarith [hx.1, hm.2]
      have hmemQ : x ∈ Ioc a (a + θ + h) := ⟨by linarith [hx.1], hx.2⟩
      rw [uniformPDFReal_of_notMem hnotP, uniformPDFReal_of_mem hmemQ, Real.sqrt_zero,
        zero_sub, neg_sq, show a + θ + h - a = θ + h by ring, Real.sq_sqrt (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), show a + θ + h - (a + θ) = h by ring, smul_eq_mul]
    field_simp [(by positivity : 0 < θ + h).ne']
  have hquarter : h / (4 * (θ + h)) ≤ (1 / 2) * (h / (θ + h)) := by
    have hpos : 0 < h / (θ + h) := div_pos hh (by positivity)
    have hdiv : h / (4 * (θ + h)) = (1 / 4) * (h / (θ + h)) := by
      field_simp [(by positivity : 0 < θ + h).ne']
    linarith
  linarith

/-- **Section I non-regularity on $[a, a + \theta]$**: for any $a \in \mathbb{R}$ and
$\theta > 0$, $t \mapsto \mathrm{uniformMeasure}\ a\ (a + t)$ is not differentiable in quadratic
mean at $\theta$. -/
theorem not_exists_hasScoreAt_uniformMeasure_Ioc (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ u : Lp ℝ 2 (uniformMeasure a (a + θ)),
      HasScoreAt (fun t ↦ uniformMeasure a (a + t)) θ u := by
  rintro ⟨u, hu⟩
  have hlim := hu.tendsto_sqHellingerDist_div_sq
  set M := (1 / 8 : ℝ) * ‖u‖ ^ 2
  have hM_pos : 0 < M + 1 := by positivity
  have hev := hlim.eventually (gt_mem_nhds (lt_add_one M))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let h : ℝ := min (δ / 2) (min θ (1 / (8 * θ * (M + 1))))
  have hh_pos : 0 < h := by positivity
  have hh_lt_δ : dist h 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hh_pos]
    have : h ≤ δ / 2 := min_le_left _ _
    linarith
  have hh_le_θ : h ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_bound : h ≤ 1 / (8 * θ * (M + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlt : h⁻¹ ^ 2 * sqHellingerDist (uniformMeasure a (a + θ))
      (uniformMeasure a (a + (θ + h))) < M + 1 :=
    hball hh_lt_δ hh_pos.ne'
  have hge := mul_le_mul_of_nonneg_left (sqHellingerDist_uniformMeasure_Ioc_ge a hθ hh_pos)
    (sq_nonneg h⁻¹)
  have hlow : M + 1 ≤ h⁻¹ ^ 2 * (h / (4 * (θ + h))) := by
    have h1 : 4 * h * (θ + h) ≤ 8 * h * θ := by nlinarith [hh_pos, hh_le_θ]
    have h2 : 8 * h * θ * (M + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hh_le_bound (by positivity : 0 ≤ 8 * θ * (M + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have h3 : 4 * h * (θ + h) * (M + 1) ≤ 1 := by nlinarith
    have h4 : h⁻¹ ^ 2 * (h / (4 * (θ + h))) = 1 / (4 * h * (θ + h)) := by
      field_simp [hh_pos.ne', (by positivity : 0 < θ + h).ne']
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  rw [← add_assoc a θ h] at hlt
  linarith

/-- **Section I canonical Fisher information on $[a, a + \theta]$ is $\infty$**: for every
$a \in \mathbb{R}$ and $\theta > 0$,
$\mathrm{fisherInfo}(t \mapsto \mathrm{uniformMeasure}\ a\ (a + t), \theta) = \infty$. -/
theorem fisherInfo_uniformMeasure_Ioc_eq_top (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t ↦ uniformMeasure a (a + t)) θ = ⊤ :=
  fisherInfo_eq_top_iff.mpr (not_exists_hasScoreAt_uniformMeasure_Ioc a hθ)

/-- Concrete intended-domain non-vacuity and numerical verification witness at
$(\theta, n, \beta) = (2, 2, 4)$ and $(\theta, n, \beta) = (1, 1, 2)$ across all three Fisher
information representations, together with the uniform boundary $\mathcal{I} = \infty$. -/
theorem generalizedNormal_fisherInfo_witness :
    -∫ x, logDensitySecondDeriv (fun y t ↦ generalizedNormalPDFReal 0 t 4 y) x 2
      ∂generalizedNormalMeasure 0 2 4 = 1 ∧
    variance (fun x ↦ logDensityScore (fun y t ↦ generalizedNormalPDFReal 0 t 4 y) x 2)
      (generalizedNormalMeasure 0 2 4) = 1 ∧
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t 4) 2).toReal = 1 ∧
    (fisherInfo (fun t ↦ generalizedNormalMeasure 0 t 2) 1).toReal = 2 ∧
    (fisherInfo (fun t ↦ gaussianReal 0 (t ^ 2).toNNReal) 1).toReal = 2 ∧
    fisherInfo (fun t ↦ uniformMeasure (-t) t) 1 = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fisherInfo_uniformMeasure_symm_eq_top zero_lt_one⟩
  · rw [neg_integral_logDensitySecondDeriv_generalizedNormalMeasure_zero two_pos (by norm_num)]
    norm_num
  · rw [variance_logDensityScore_generalizedNormalMeasure_zero two_pos (by norm_num)]
    norm_num
  · rw [toReal_fisherInfo_generalizedNormalMeasure_zero two_pos (by norm_num)]
    norm_num
  · rw [toReal_fisherInfo_generalizedNormalMeasure_zero_two zero_lt_one]
    norm_num
  · rw [toReal_fisherInfo_gaussianReal_stdDev zero_lt_one]
    norm_num

end ExampleAndRemark

end Papers.arxiv_2011_08683
