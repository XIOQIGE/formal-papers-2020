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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2006_08037.AcquisitionBenchmarks
public import Papers.arxiv_2006_08037.AugmentedMeanGradient
public import Papers.arxiv_2006_08037.ConcreteGPModel
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.GradientUnbiasedness
public import Papers.arxiv_2006_08037.LookaheadAcquisition
public import Papers.arxiv_2006_08037.ScoreFunctionGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Formal Counterexamples for Compiled-TeX Discrepancies

This module formalizes concrete counterexamples establishing each compiled-TeX source discrepancy
documented in `README.md` (`## Formalization Notes`) for Renganathan, Larson, and Wild
(*Recursive
Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*,
`arXiv:2006.08037v1`, `neurips_2020.tex`), built on the concrete spatiotemporal GP model in
`Papers.arxiv_2006_08037.ConcreteGPModel`:

* **Eq. (10) and Supplementary Eq. (23) (`\label{e:2LEY-grad}`)**:
  `Papers.arxiv_2006_08037.erratum_eq10_plusSign_counterexample` shows that replacing the minus
  sign by $+$ in the matrix-inverse derivative formula yields $4049 / 4232$ instead of the true
  derivative $2759 / 4232$ on the concrete GP (`demoObs`, $y_{\mathrm{next}} = 2$, $x_q = 1$,
  $x_0 = 0$).
* **Eq. (12) (`\label{e:2LEY_grad_MC}`)**:
  `Papers.arxiv_2006_08037.erratum_eq12_unbiasedness_counterexample` shows that averaging the
  un-differentiated payoff $g^*(\mathbf{x}_{j+1}, T \mid y_{j+1}^i)$ (missing $\nabla$) has
  expectation $\alpha_{\mathrm{2LEY}}(0) \ge 9 / 41 > 0$, whereas the true derivative
  $\alpha_{\mathrm{2LEY}}'(0) < 0$, so Eq. (12) is a biased estimator of
  $\nabla \alpha_{\mathrm{2LEY}}$.
* **Theorem 3.1 (`\label{thm:grad_exp}`)**:
  - `Papers.arxiv_2006_08037.erratum_thm31_indexTypo_counterexample`: requiring
    $\int q_1 < \infty$ and $\int q_2 < \infty$ instead of $\int q_0 < \infty$ and
    $\int q_1 < \infty$ allows $g^*(x, y) p(y)$ to be non-integrable ($\int^- |g^* p| = \infty$)
    while all printed hypotheses hold.
  - `Papers.arxiv_2006_08037.erratum_thm31_scoreTerm_nonzero`: on the concrete spatiotemporal GP
    with $x$-dependent Gaussian density $p(y \mid \mu_2(x, 2), \sigma_{2,\mathrm{obs}}^2(x, 2))$,
    the omitted score-function term $\int_{\mathbb{R}} g^*(0, 3, y)\, (\partial_x p)(0,
    y)\,\mathrm{d}y$ is strictly positive ($> 0$), so differentiating under the integral without
    reparameterization or the score term fails.
* **Supplementary Eq. (16) (Expected Improvement closed form)**:
  `Papers.arxiv_2006_08037.erratum_suppEq16_eiSwap_counterexample` shows that swapping $\Phi$
  and $\phi$ gives $1 / 2$ at $(\mu, \sigma, \xi) = (0, 1, 0)$, whereas the true Expected
  Improvement is $1 / \sqrt{2\pi} \ne 1 / 2$.

## Main declarations

* `Papers.arxiv_2006_08037.erratum_eq10_plusSign_counterexample`.
* `Papers.arxiv_2006_08037.erratum_eq12_unbiasedness_counterexample`.
* `Papers.arxiv_2006_08037.erratum_thm31_indexTypo_counterexample`,
  `Papers.arxiv_2006_08037.erratum_thm31_scoreTerm_nonzero`.
* `Papers.arxiv_2006_08037.erratum_suppEq16_eiSwap_counterexample`.

## Source correspondence

* Section 2 (`neurips_2020.tex`, Eq. 10 `\label{e:2LEY-grad}`, Eq. 12 `\label{e:2LEY_grad_MC}`).
* Section 3 and Supplementary Material (`neurips_2020.tex`, Theorem 3.1 `\label{thm:grad_exp}`,
  Eq. 23 `\label{e:2LEY-grad}`).
* Supplementary Material (`neurips_2020.tex`, Eq. 16 Expected Improvement closed form).

## Formalization notes

All counterexamples in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2006_08037

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

section ErrataCounterexamples

private lemma disjoint_Iio_Ici (a : ℝ) : Disjoint (Set.Iio a) (Set.Ici a) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1

private lemma integrable_sub_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable
      (fun y : ℝ ↦ (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y) volume := by
  have hv_nz : Real.toNNReal v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv)
  have hP_int : Integrable (fun y : ℝ ↦ y - μ)
      (ProbabilityTheory.gaussianReal μ (Real.toNNReal v)) :=
    ((ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).sub
      (integrable_const μ)
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv_nz] at hP_int
  have hpdf_eq : ProbabilityTheory.gaussianPDF μ (Real.toNNReal v) =
      fun y ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y) := rfl
  rw [hpdf_eq, integrable_withDensity_iff
    (ProbabilityTheory.measurable_gaussianPDFReal μ (Real.toNNReal v)).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hP_int
  simpa [smul_eq_mul, mul_comm,
    ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg μ (Real.toNNReal v) _)]
    using hP_int

/-- Helper: $\int_{a}^{\infty} (y - \mu)\, \phi_{\mu, v}(y)\,\mathrm{d}y = v\, \phi_{\mu, v}(a)$
for $v > 0$. -/
private lemma integral_Ioi_sub_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) (a : ℝ) :
    ∫ y in Set.Ioi a,
        (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y =
      v * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) a := by
  let F : ℝ → ℝ := fun y ↦ -v * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y
  have hv_nn : (Real.toNNReal v : ℝ) = v := Real.coe_toNNReal v hv.le
  have hF_eq : F = fun y ↦ -(v * (Real.sqrt (2 * Real.pi * v))⁻¹) *
      Real.exp (-(y - μ) ^ 2 / (2 * v)) := by
    ext y
    simp only [F, ProbabilityTheory.gaussianPDFReal_def, hv_nn]
    ring
  have hderiv : ∀ y ∈ Set.Ici a,
      HasDerivAt F ((y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y) y := by
    intro y _
    rw [hF_eq]
    have hinner : HasDerivAt (fun t : ℝ ↦ -(t - μ) ^ 2 / (2 * v)) (-(y - μ) / v) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - μ) ^ 2) (2 * (y - μ) ^ 1 * 1) y :=
        (hasDerivAt_id y |>.sub_const μ).pow 2
      have h2 := (h1.neg).div_const (2 * v)
      refine h2.congr_deriv ?_
      field_simp [hv.ne']
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - μ) ^ 2 / (2 * v)))
        (Real.exp (-(y - μ) ^ 2 / (2 * v)) * (-(y - μ) / v)) y :=
      Real.hasDerivAt_exp _ |>.comp y hinner
    have hmul := hexp.const_mul (-(v * (Real.sqrt (2 * Real.pi * v))⁻¹))
    refine hmul.congr_deriv ?_
    simp only [ProbabilityTheory.gaussianPDFReal_def, hv_nn]
    field_simp [hv.ne']
  have hint : IntegrableOn
      (fun y : ℝ ↦ (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y)
      (Set.Ioi a) := (integrable_sub_mul_gaussianPDFReal μ hv).integrableOn
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [hF_eq]
    have hquad : Tendsto (fun y : ℝ ↦ -(y - μ) ^ 2 / (2 * v)) atTop atBot := by
      have hsub : Tendsto (fun y : ℝ ↦ y - μ) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hsq : Tendsto (fun y : ℝ ↦ (y - μ) ^ 2) atTop atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
      have hdiv : Tendsto (fun y : ℝ ↦ (y - μ) ^ 2 / (2 * v)) atTop atTop :=
        hsq.atTop_div_const (by positivity)
      have hneg : Tendsto (fun y : ℝ ↦ -((y - μ) ^ 2 / (2 * v))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hdiv
      refine hneg.congr fun y ↦ ?_
      ring
    have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-(y - μ) ^ 2 / (2 * v))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    simpa using hexp0.const_mul (-(v * (Real.sqrt (2 * Real.pi * v))⁻¹))
  have hmain := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hmain]
  simp only [F]
  ring

/-- Helper: $\int_{-\infty}^{a} (y - \mu)\, \phi_{\mu, v}(y)\,\mathrm{d}y = -v\, \phi_{\mu, v}(a)$
for $v > 0$. -/
private lemma integral_Iio_sub_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) (a : ℝ) :
    ∫ y in Set.Iio a,
        (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y =
      -v * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) a := by
  have hv_nz : Real.toNNReal v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv)
  have hfull_int := integrable_sub_mul_gaussianPDFReal μ hv
  have hzero : ∫ y : ℝ,
      (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y = 0 := by
    have hmean : ∫ y : ℝ, (y - μ) ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal v)) = 0 := by
      have hid_int : Integrable (fun y : ℝ ↦ y)
          (ProbabilityTheory.gaussianReal μ (Real.toNNReal v)) :=
        (ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      rw [MeasureTheory.integral_sub hid_int (integrable_const μ),
        MeasureTheory.integral_const, probReal_univ, one_smul]
      simp
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_nz] at hmean
    simpa [smul_eq_mul, mul_comm] using hmean
  have hsplit : (∫ y in Set.Iio a,
        (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y) +
      (∫ y in Set.Ici a,
        (y - μ) * ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal v) y) = 0 := by
    rw [← MeasureTheory.setIntegral_union (disjoint_Iio_Ici a) measurableSet_Ici
      hfull_int.integrableOn hfull_int.integrableOn, Set.Iio_union_Ici,
      MeasureTheory.setIntegral_univ, hzero]
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_Ioi_sub_mul_gaussianPDFReal μ hv a] at hsplit
  linarith

/-- Helper: exact evaluation of the standard Gaussian integral of `demo_reparamPathwiseDeriv`. -/
private lemma demo_reparam_integral_eq :
    ∫ z : ℝ,
      reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0
        (demoXqStarStd z) z
      ∂(ProbabilityTheory.gaussianReal 0 1) =
      (-10 / (23 * Real.sqrt (46 / 41))) *
        ProbabilityTheory.gaussianPDFReal 0 1 ((3 - 8 / 41) / Real.sqrt (46 / 41)) := by
  let σ₀ : ℝ := Real.sqrt (46 / 41)
  have hσ_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by norm_num)
  let zc : ℝ := (3 - 8 / 41) / σ₀
  have hlt_iff : ∀ z : ℝ, (8 / 41 + σ₀ * z < 3) ↔ z < zc := fun z ↦ by
    dsimp only [zc]
    rw [lt_div_iff₀ hσ_pos]
    constructor <;> intro h <;> linarith
  have hfun : (fun z : ℝ ↦
        reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
          (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0
          (demoXqStarStd z) z) =
      fun z ↦ if z < zc then (39 / (92 * σ₀)) * z else (-1 / (92 * σ₀)) * z := by
    ext z
    rw [demo_reparamPathwiseDeriv_eval]
    change (if 8 / 41 + σ₀ * z < 3 then (39 / (92 * σ₀)) * z else (-1 / (92 * σ₀)) * z) = _
    simp only [hlt_iff]
  rw [hfun, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : (∫ z : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 z •
        (if z < zc then (39 / (92 * σ₀)) * z else (-1 / (92 * σ₀)) * z)) =
      (∫ z in Set.Iio zc, (39 / (92 * σ₀)) * (z * ProbabilityTheory.gaussianPDFReal 0 1 z)) +
      (∫ z in Set.Ici zc, (-1 / (92 * σ₀)) * (z * ProbabilityTheory.gaussianPDFReal 0 1 z)) := by
    have hfull_int : Integrable (fun z : ℝ ↦ z * ProbabilityTheory.gaussianPDFReal 0 1 z)
        volume := by
      simpa using integrable_sub_mul_gaussianPDFReal 0 one_pos
    have hleft_int : IntegrableOn
        (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 z •
          (if z < zc then (39 / (92 * σ₀)) * z else (-1 / (92 * σ₀)) * z))
        (Set.Iio zc) := by
      refine (hfull_int.const_mul (39 / (92 * σ₀))).integrableOn.congr_fun (fun z hz ↦ ?_)
        measurableSet_Iio
      rw [Set.mem_Iio] at hz
      simp only [hz, ↓reduceIte, smul_eq_mul]
      ring
    have hright_int : IntegrableOn
        (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 z •
          (if z < zc then (39 / (92 * σ₀)) * z else (-1 / (92 * σ₀)) * z))
        (Set.Ici zc) := by
      refine (hfull_int.const_mul (-1 / (92 * σ₀))).integrableOn.congr_fun (fun z hz ↦ ?_)
        measurableSet_Ici
      have hnot : ¬ z < zc := not_lt.mpr hz
      simp only [hnot, ↓reduceIte, smul_eq_mul]
      ring
    rw [← MeasureTheory.setIntegral_univ, ← Set.Iio_union_Ici (a := zc),
      MeasureTheory.setIntegral_union (disjoint_Iio_Ici zc) measurableSet_Ici
        hleft_int hright_int]
    congr 1
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun z hz ↦ ?_
      rw [Set.mem_Iio] at hz
      simp only [hz, ↓reduceIte, smul_eq_mul]
      ring
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun z hz ↦ ?_
      have hnot : ¬ z < zc := not_lt.mpr hz
      simp only [hnot, ↓reduceIte, smul_eq_mul]
      ring
  rw [h1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hIio := integral_Iio_sub_mul_gaussianPDFReal 0 one_pos zc
  have hIoi := integral_Ioi_sub_mul_gaussianPDFReal 0 one_pos zc
  simp only [sub_zero, Real.toNNReal_one, one_mul, neg_mul] at hIio hIoi
  rw [hIio, hIoi]
  ring

private lemma demo_snoc_val (x : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ × ℝ) demoPts (x, (2 : ℝ)) 0 = ((0 : ℝ), (0 : ℝ)) ∧
      Fin.snoc (α := fun _ ↦ ℝ × ℝ) demoPts (x, (2 : ℝ)) 1 = ((1 : ℝ), (1 : ℝ)) ∧
      Fin.snoc (α := fun _ ↦ ℝ × ℝ) demoPts (x, (2 : ℝ)) 2 = (x, (2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · change Fin.snoc (α := fun _ ↦ ℝ × ℝ) demoPts (x, (2 : ℝ)) (Fin.castSucc 0) = (0, 0)
    rw [Fin.snoc_castSucc]; rfl
  · change Fin.snoc (α := fun _ ↦ ℝ × ℝ) demoPts (x, (2 : ℝ)) (Fin.castSucc 1) = (1, 1)
    rw [Fin.snoc_castSucc]; rfl
  · change Fin.snoc (α := fun _ ↦ ℝ × ℝ) demoPts (x, (2 : ℝ)) (Fin.last 2) = (x, 2)
    rw [Fin.snoc_last]

private lemma sum_fin_two_add_one (f : Fin (2 + 1) → ℝ) :
    ∑ i : Fin (2 + 1), f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  rfl

/-- Matrix-inverse sign counterexample on the concrete spatiotemporal GP (`demoKernel`, `demoPts`,
`demoObs`, `demoNoiseVar = 1/4`, $x_0 = 0$, $x_q = 1$, $t_{\mathrm{next}} = 2$, $T = 3$,
$y_{\mathrm{next}} = 2$): the true derivative of $\mu_3(1, 3 \mid (x, 2), 2) =
\mathbf{k}_3(x)^\top \mathbf{K}_3(x)^{-1} \mathbf{y}_3$ at $x = 0$ is $2759 / 4232$, whereas
replacing the minus sign on the matrix-inverse derivative term by $+$ yields
$4049 / 4232 \ne 2759 / 4232$. -/
theorem erratum_eq10_plusSign_counterexample :
    let K₀ := augNoisyCovMatrix demoKernel demoNoiseVar demoPts 0 2
    let k₀ := augCrossCovVec demoKernel demoPts 0 2 1 3
    let yVec : Fin 3 → ℝ := Fin.snoc demoObs 2
    let kVec' : Fin 3 → ℝ := ![0, 0, 1 / 2]
    let KMat' : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 0], ![0, 0, 1 / 2], ![0, 1 / 2, 0]]
    HasDerivAt
        (fun x ↦ gpPosteriorMean demoKernel demoNoiseVar (Fin.snoc demoPts (x, 2))
          (Fin.snoc demoObs 2) 1 3)
        (2759 / 4232) 0 ∧
      dotProduct kVec' (K₀⁻¹ *ᵥ yVec) -
        dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) = 2759 / 4232 ∧
      dotProduct kVec' (K₀⁻¹ *ᵥ yVec) +
        dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) = 4049 / 4232 ∧
      dotProduct kVec' (K₀⁻¹ *ᵥ yVec) +
        dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) ≠ 2759 / 4232 := by
  intro K₀ k₀ yVec kVec' KMat'
  have hs0 : 0 < gpObsVar demoKernel demoNoiseVar demoPts 0 2 :=
    demoKernel_gpObsVar_pos demoPts 0 2
  have hK1 : K₀.PosDef := posDef_noisyCovMatrix_snoc demoKernel_symm demoK2_posDef hs0
  have hkVec : ∀ i : Fin 3,
      HasDerivAt (fun x ↦ augCrossCovVec demoKernel demoPts x 2 1 3 i) (kVec' i) 0 := by
    intro i
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hfun : (fun x ↦ augCrossCovVec demoKernel demoPts x 2 1 3 0) = fun _ ↦ 1 / 8 := by
        ext x
        rw [augCrossCovVec_apply, (demo_snoc_val x).1, demoKernel_def,
          forgettingKernel_three_fourths_eq]
        norm_num
      rw [hfun]
      simpa [kVec'] using hasDerivAt_const (0 : ℝ) (1 / 8 : ℝ)
    · have hfun : (fun x ↦ augCrossCovVec demoKernel demoPts x 2 1 3 1) = fun _ ↦ 1 / 2 := by
        ext x
        rw [augCrossCovVec_apply, (demo_snoc_val x).2.1, demoKernel_def,
          forgettingKernel_three_fourths_eq]
        norm_num
      rw [hfun]
      simpa [kVec'] using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
    · have hfun : (fun x ↦ augCrossCovVec demoKernel demoPts x 2 1 3 2) =
          fun x ↦ (1 + x) / 2 := by
        ext x
        rw [augCrossCovVec_apply, (demo_snoc_val x).2.2, demoKernel_def,
          forgettingKernel_three_fourths_eq]
        norm_num
        ring
      rw [hfun]
      have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) ((0 + 1) / 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).div_const 2
      refine hd.congr_deriv ?_
      norm_num [kVec']
  have hKMat : ∀ i j : Fin 3,
      HasDerivAt (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 i j)
        (KMat' i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 0 0) =
          fun _ ↦ 5 / 4 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).1, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num
      rw [hfun]; simpa [KMat'] using hasDerivAt_const (0 : ℝ) (5 / 4 : ℝ)
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 0 1) =
          fun _ ↦ 1 / 2 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).1, (demo_snoc_val x).2.1, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num
      rw [hfun]; simpa [KMat'] using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 0 2) =
          fun _ ↦ 1 / 4 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).1, (demo_snoc_val x).2.2, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num
      rw [hfun]; simpa [KMat'] using hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 1 0) =
          fun _ ↦ 1 / 2 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).2.1, (demo_snoc_val x).1, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num
      rw [hfun]; simpa [KMat'] using hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 1 1) =
          fun _ ↦ 9 / 4 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).2.1, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num
      rw [hfun]; simpa [KMat'] using hasDerivAt_const (0 : ℝ) (9 / 4 : ℝ)
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 1 2) =
          fun x ↦ (1 + x) / 2 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).2.1, (demo_snoc_val x).2.2, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num; ring
      rw [hfun]
      have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) ((0 + 1) / 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).div_const 2
      refine hd.congr_deriv ?_; norm_num [KMat']
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 2 0) =
          fun _ ↦ 1 / 4 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).2.2, (demo_snoc_val x).1, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num
      rw [hfun]; simpa [KMat'] using hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 2 1) =
          fun x ↦ (1 + x) / 2 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).2.2, (demo_snoc_val x).2.1, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num; ring
      rw [hfun]
      have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) ((0 + 1) / 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).div_const 2
      refine hd.congr_deriv ?_; norm_num [KMat']
    · have hfun : (fun x ↦ augNoisyCovMatrix demoKernel demoNoiseVar demoPts x 2 2 2) =
          fun x ↦ 5 / 4 + x ^ 2 := by
        ext x
        rw [augNoisyCovMatrix_apply, (demo_snoc_val x).2.2, demoKernel_def,
          forgettingKernel_three_fourths_eq, demoNoiseVar_def]
        norm_num; ring
      rw [hfun]
      have hd : HasDerivAt (fun x : ℝ ↦ 5 / 4 + x ^ 2) (0 + 2 * (0 : ℝ) ^ 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (5 / 4 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))
      refine hd.congr_deriv ?_; norm_num [KMat']
  have hderiv_mat := hasDerivAt_augmentedHorizonMean_matrix demoKernel_symm demoNoiseVar demoPts
    demoObs 2 3 2 1 hK1 hkVec hKMat
  have hK₀_eq : K₀ = ![![5 / 4, 1 / 2, 1 / 4], ![1 / 2, 9 / 4, 1 / 2], ![1 / 4, 1 / 2, 5 / 4]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [K₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
       simp only [augNoisyCovMatrix_apply, (demo_snoc_val 0).1, (demo_snoc_val 0).2.1,
         (demo_snoc_val 0).2.2, demoKernel_def, forgettingKernel_three_fourths_eq, demoNoiseVar_def,
         Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one];
       norm_num)
  have hK₀_unit : IsUnit K₀.det := hK1.det_pos.ne'.isUnit
  have hmul_u : K₀ *ᵥ ![-11 / 368, 7 / 46, 127 / 368] = k₀ := by
    rw [hK₀_eq]
    ext i
    fin_cases i <;>
      (dsimp only [k₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
       change (∑ j : Fin (2 + 1),
         ![![5 / 4, 1 / 2, 1 / 4], ![1 / 2, 9 / 4, 1 / 2], ![1 / 4, 1 / 2, 5 / 4]] _ j *
           ![-11 / 368, 7 / 46, 127 / 368] j) = _;
       rw [sum_fin_two_add_one];
       simp only [augCrossCovVec_apply, (demo_snoc_val 0).1, (demo_snoc_val 0).2.1,
         (demo_snoc_val 0).2.2, demoKernel_def, forgettingKernel_three_fourths_eq,
         Matrix.cons_val_zero, Matrix.cons_val_one];
       norm_num)
  have hy_val : yVec 0 = 0 ∧ yVec 1 = 1 ∧ yVec 2 = 2 := by
    refine ⟨?_, ?_, ?_⟩
    · change Fin.snoc (α := fun _ ↦ ℝ) demoObs (2 : ℝ) (Fin.castSucc 0) = 0
      rw [Fin.snoc_castSucc]; rfl
    · change Fin.snoc (α := fun _ ↦ ℝ) demoObs (2 : ℝ) (Fin.castSucc 1) = 1
      rw [Fin.snoc_castSucc]; rfl
    · change Fin.snoc (α := fun _ ↦ ℝ) demoObs (2 : ℝ) (Fin.last 2) = 2
      rw [Fin.snoc_last]
  have hmul_v : K₀ *ᵥ ![-9 / 23, 4 / 23, 37 / 23] = yVec := by
    rw [hK₀_eq]
    ext i
    fin_cases i <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
       change (∑ j : Fin (2 + 1),
         ![![5 / 4, 1 / 2, 1 / 4], ![1 / 2, 9 / 4, 1 / 2], ![1 / 4, 1 / 2, 5 / 4]] _ j *
           ![-9 / 23, 4 / 23, 37 / 23] j) = _;
       rw [sum_fin_two_add_one];
       simp only [hy_val.1, hy_val.2.1, hy_val.2.2, Matrix.cons_val_zero, Matrix.cons_val_one];
       norm_num)
  have hu : K₀⁻¹ *ᵥ k₀ = ![-11 / 368, 7 / 46, 127 / 368] := by
    rw [← hmul_u, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK₀_unit, Matrix.one_mulVec]
  have hv : K₀⁻¹ *ᵥ yVec = ![-9 / 23, 4 / 23, 37 / 23] := by
    rw [← hmul_v, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK₀_unit, Matrix.one_mulVec]
  have hK₀_symm : K₀⁻¹.IsSymm := (isSymm_noisyCovMatrix demoKernel_symm demoNoiseVar _).inv
  have hlin : dotProduct kVec' (K₀⁻¹ *ᵥ yVec) = 37 / 46 := by
    rw [hv, dotProduct, Fin.sum_univ_three]
    simp only [kVec', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hquad : dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) = 645 / 4232 := by
    have hcomm : dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) =
        dotProduct (K₀⁻¹ *ᵥ k₀) (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK₀_symm.eq]
    rw [hcomm, hu, hv, dotProduct, sum_fin_two_add_one]
    simp only [KMat', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hsub : dotProduct kVec' (K₀⁻¹ *ᵥ yVec) -
      dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) = 2759 / 4232 := by
    rw [hlin, hquad]; norm_num
  have hadd : dotProduct kVec' (K₀⁻¹ *ᵥ yVec) +
      dotProduct k₀ (K₀⁻¹ *ᵥ (KMat' *ᵥ (K₀⁻¹ *ᵥ yVec))) = 4049 / 4232 := by
    rw [hlin, hquad]; norm_num
  refine ⟨hderiv_mat.congr_deriv hsub, hsub, hadd, by rw [hadd]; norm_num⟩

/-- Counterexample showing that averaging the un-differentiated optimal horizon payoff
$g^*(0, 3 \mid y_3^i)$ over $M > 0$ i.i.d. predictive draws on the concrete spatiotemporal GP
(`demoKernel`, `demoPts`, `demoObs`) yields a strictly biased estimator for
$\alpha_{\mathrm{2LEY}}'(0)$: the sample average has expectation $\alpha_{\mathrm{2LEY}}(0) \ge
9 / 41 > 0$, whereas the true derivative satisfies $\alpha_{\mathrm{2LEY}}'(0) < 0$. -/
theorem erratum_eq12_unbiasedness_counterexample (M : ℕ) (hM : 0 < M) :
    let P : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦
      ProbabilityTheory.gaussianReal
        (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2)
        (Real.toNNReal (gpObsVar demoKernel demoNoiseVar demoPts 0 2))
    let D : ℝ := ∫ z : ℝ,
      reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0
        (demoXqStarStd z) z
      ∂(ProbabilityTheory.gaussianReal 0 1)
    HasDerivAt
        (fun x ↦ twoStepLookaheadPayoff demoKernel demoNoiseVar demoPts demoObs 2 3
          demoActionSet x) D 0 ∧
      D < 0 ∧
      (9 / 41 : ℝ) ≤
        ∫ ω : Fin M → ℝ,
          mcTwoStepLookahead demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 M
            (fun i ω' ↦ ω' i) ω ∂P ∧
      (∫ ω : Fin M → ℝ,
          mcTwoStepLookahead demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 M
            (fun i ω' ↦ ω' i) ω ∂P) ≠ D := by
  intro P D
  have hjoint := demoGP_joint_main_theorems M hM
  have hD_neg : D < 0 := by
    change ∫ z : ℝ,
      reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0
        (demoXqStarStd z) z
      ∂(ProbabilityTheory.gaussianReal 0 1) < 0
    rw [demo_reparam_integral_eq]
    have hσ_pos : 0 < Real.sqrt (46 / 41) := Real.sqrt_pos.mpr (by norm_num)
    have hpdf_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1
        ((3 - 8 / 41) / Real.sqrt (46 / 41)) :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hneg : -10 / (23 * Real.sqrt (46 / 41)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) hσ_pos)
    exact mul_neg_of_neg_of_pos hneg hpdf_pos
  have hk_left : ∀ p, Continuous (fun xq ↦ demoKernel (xq, 3) p) := fun p ↦ by
    change Continuous (fun xq ↦ (1 + xq * p.1) * forgettingKernel (3 / 4) 3 p.2)
    exact (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  have hmc_eq : ∫ ω : Fin M → ℝ,
        mcTwoStepLookahead demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 M
          (fun i ω' ↦ ω' i) ω ∂P =
      twoStepLookaheadPayoff demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 :=
    integral_mcTwoStepLookahead_canonicalMCSampleSpace demoNoiseVar demoPts demoObs 2 3
      isCompact_Icc hk_left 0 hM
  have hvoi := sSup_gpPosteriorMean_le_twoStepLookaheadPayoff demoKernel_symm demoK2_posDef demoObs
    (Xset := demoActionSet) ⟨0, by norm_num [demoActionSet_def]⟩ isCompact_Icc hk_left
    (demoKernel_gpObsVar_pos demoPts 0 2)
  have h941 : (9 / 41 : ℝ) ≤
      sSup ((fun xq ↦ gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs xq 3) ''
        demoActionSet) := by
    have hcont := continuous_gpPosteriorMean 3 hk_left demoNoiseVar demoPts demoObs
    have h1_mem : (1 : ℝ) ∈ demoActionSet := by norm_num [demoActionSet_def]
    have hle := le_csSup (isCompact_Icc.image hcont).bddAbove ⟨1, h1_mem, rfl⟩
    have hval : gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 1 3 = 9 / 41 := by
      rw [demo_gpPosteriorMean_t3]; norm_num
    change (9 / 41 : ℝ) ≤
      sSup ((fun xq ↦ gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs xq 3) '' Icc 0 1)
    linarith
  have hge : (9 / 41 : ℝ) ≤ ∫ ω : Fin M → ℝ,
      mcTwoStepLookahead demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 M
        (fun i ω' ↦ ω' i) ω ∂P := by
    rw [hmc_eq]
    exact h941.trans hvoi
  exact ⟨hjoint.1, hD_neg, hge, by linarith⟩

/-- Counterexample showing that requiring integrability of $q_1$ and an auxiliary $q_2$ without
requiring integrability of the payoff dominating function $q_0$ fails to guarantee integrability of
the expected-payoff integrand: on $X = (-1, 1)$ with $p = \phi_{0, 1}$, $g^*(x, y) = \exp(y^2 / 2)$,
$q_0(y) = (2\pi)^{-1/2}$, and $q_1(y) = q_2(y) = 0$, the continuity, domination, and $q_1, q_2$
integrability bounds hold while $y \mapsto g^*(x, y) p(y) \equiv (2\pi)^{-1/2}$ is non-integrable
on $\mathbb{R}$ with infinite Lebesgue integral $\infty$. -/
theorem erratum_thm31_indexTypo_counterexample :
    let Xset : Set ℝ := Set.Ioo (-1) 1
    let gStar : ℝ → ℝ → ℝ := fun _ y ↦ Real.exp (y ^ 2 / 2)
    let p : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
    let q₀ : ℝ → ℝ := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹
    let q₁ : ℝ → ℝ := fun _ ↦ 0
    let q₂ : ℝ → ℝ := fun _ ↦ 0
    IsOpen Xset ∧
      (∀ x ∈ Xset, ∀ y : ℝ, HasDerivAt (fun x' ↦ gStar x' y) 0 x) ∧
      ContinuousOn (fun u : ℝ × ℝ ↦ gStar u.1 u.2 * p u.2) (Xset ×ˢ Set.univ) ∧
      ContinuousOn (fun u : ℝ × ℝ ↦ (0 : ℝ) * p u.2) (Xset ×ˢ Set.univ) ∧
      (∀ x ∈ Xset, ∀ y : ℝ, |gStar x y * p y| ≤ q₀ y) ∧
      (∀ x ∈ Xset, ∀ y : ℝ, |(0 : ℝ) * p y| ≤ q₁ y) ∧
      Integrable q₁ volume ∧
      Integrable q₂ volume ∧
      (∀ x ∈ Xset, ¬ Integrable (fun y ↦ gStar x y * p y) volume) ∧
      (∀ x ∈ Xset, ∫⁻ y : ℝ, ENNReal.ofReal (gStar x y * p y) = ⊤) := by
  intro Xset gStar p q₀ q₁ q₂
  have hprod : ∀ x y : ℝ, gStar x y * p y = (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro x y
    dsimp only [gStar, p]
    rw [ProbabilityTheory.gaussianPDFReal_def]
    have hmul : Real.exp (y ^ 2 / 2) * Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ≥0))) = 1 := by
      rw [← Real.exp_add]
      have hexp0 : y ^ 2 / 2 + -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = 0 := by simp; ring
      rw [hexp0, Real.exp_zero]
    calc
      Real.exp (y ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (y ^ 2 / 2) * Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) := by
          simp only [NNReal.coe_one, mul_one]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hmul, mul_one]
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨isOpen_Ioo, fun x _ y ↦ hasDerivAt_const x _, ?_, ?_, ?_, ?_,
    integrable_zero _ _ _, integrable_zero _ _ _, ?_, ?_⟩
  · have hfun : (fun u : ℝ × ℝ ↦ gStar u.1 u.2 * p u.2) = fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹ :=
      funext fun u ↦ hprod u.1 u.2
    rw [hfun]
    exact continuousOn_const
  · simp only [zero_mul]
    exact continuousOn_const
  · intro x _ y
    rw [hprod x y, abs_of_pos hc_pos]
  · intro _ _ _
    simp [q₁]
  · intro x _
    have hfun : (fun y : ℝ ↦ gStar x y * p y) = fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹ :=
      funext fun y ↦ hprod x y
    rw [hfun]
    intro hint
    have hfin := (integrable_const_iff.mp hint).resolve_left hc_pos.ne'
    have hlt : (volume : Measure ℝ) Set.univ < ⊤ := hfin.measure_univ_lt_top
    rw [Real.volume_univ] at hlt
    exact lt_irrefl _ hlt
  · intro x _
    have hfun : (fun y : ℝ ↦ ENNReal.ofReal (gStar x y * p y)) =
        fun _ ↦ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ :=
      funext fun y ↦ congr_arg ENNReal.ofReal (hprod x y)
    rw [hfun, lintegral_const]
    have hne : ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hc_pos).ne'
    change ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * (volume : Measure ℝ) Set.univ = ⊤
    rw [Real.volume_univ, ENNReal.mul_top hne]

/-- Counterexample showing that under a candidate-dependent Gaussian predictive density
$p(x, y) = \phi_{\mu_2(x, 2), \sigma_{2,\mathrm{obs}}^2(x, 2)}(y)$ on the concrete spatiotemporal
GP (`demoKernel`, `demoPts`, `demoObs`), the score-function integral
$\int_{\mathbb{R}} g^*(0, 3, y)\, (\partial_x p)(0, y)\,\mathrm{d}y$ is strictly positive ($> 0$),
so differentiating under the un-reparameterized integral without including the score-function term
does not equal the true derivative $\alpha_{\mathrm{2LEY}}'(0)$. -/
theorem erratum_thm31_scoreTerm_nonzero :
    let c' : ℝ → ℝ → ℝ := fun _ xq ↦ (-16 + 144 * xq) / 328
    let s2' : ℝ → ℝ := fun x ↦ (-8 + 72 * x) / 41
    let μ' : ℝ → ℝ := fun _ ↦ 10 / 41
    0 < (∫ y : ℝ,
      optimalHorizonPayoff demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 y *
        gaussianPDFDerivMuVar
          (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2) (μ' 0)
          (gpObsVar demoKernel demoNoiseVar demoPts 0 2) (s2' 0) y) ∧
    (∫ z : ℝ,
        reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3 c' s2' 0 (demoXqStarStd z) z
        ∂(ProbabilityTheory.gaussianReal 0 1)) ≠
      (∫ y : ℝ,
        optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3 c' s2' μ' 0
            (demoXqStarObs y) y *
          ProbabilityTheory.gaussianPDFReal
            (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2)
            (Real.toNNReal (gpObsVar demoKernel demoNoiseVar demoPts 0 2)) y) := by
  intro c' s2' μ'
  have hjoint := demoGP_joint_main_theorems 1 one_pos
  have huniq := hjoint.1.unique hjoint.2.1
  set I_reparam := ∫ z : ℝ,
    reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3 c' s2' 0 (demoXqStarStd z) z
    ∂(ProbabilityTheory.gaussianReal 0 1)
  set I_naive := ∫ y : ℝ,
    optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3 c' s2' μ' 0
        (demoXqStarObs y) y *
      ProbabilityTheory.gaussianPDFReal
        (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2)
        (Real.toNNReal (gpObsVar demoKernel demoNoiseVar demoPts 0 2)) y
  set I_score := ∫ y : ℝ,
    optimalHorizonPayoff demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 y *
      gaussianPDFDerivMuVar
        (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2) (μ' 0)
        (gpObsVar demoKernel demoNoiseVar demoPts 0 2) (s2' 0) y
  have hscore_eq : I_score = I_reparam - I_naive := by linarith
  let μ₀ : ℝ := 8 / 41
  let v₀ : ℝ := 46 / 41
  let σ₀ : ℝ := Real.sqrt v₀
  have hv₀ : 0 < v₀ := by norm_num [v₀]
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr hv₀
  have hμ0_eq : gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2 = μ₀ := by
    rw [demo_gpPosteriorMean_t2]; norm_num [μ₀]
  have hs0_eq : gpObsVar demoKernel demoNoiseVar demoPts 0 2 = v₀ := by
    rw [demo_gpObsVar_t2]; norm_num [v₀]
  set pL : ℝ := ∫ y in Set.Iio (3 : ℝ), ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y
  set pR : ℝ := ∫ y in Set.Ici (3 : ℝ), ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y
  have hnaive_eval :
      I_naive = (-203 / 529) * v₀ * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) 3 -
        (10 / 41) * ((127 / 368) * pL + (143 / 368) * pR) := by
    have hpdf_int : Integrable (ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀)) volume :=
      ProbabilityTheory.integrable_gaussianPDFReal μ₀ (Real.toNNReal v₀)
    have hlin_int := integrable_sub_mul_gaussianPDFReal μ₀ hv₀
    have hleft_int : IntegrableOn
        (fun y : ℝ ↦ optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
          c' s2' μ' 0 (demoXqStarObs y) y *
            ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y)
        (Set.Iio 3) := by
      have hdom : IntegrableOn
          (fun y : ℝ ↦ (863 / 2116) *
              ((y - μ₀) * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) -
            ((127 / 368) * (10 / 41)) * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y)
          (Set.Iio 3) :=
        ((hlin_int.const_mul _).sub (hpdf_int.const_mul _)).integrableOn
      refine hdom.congr_fun (fun y hy ↦ ?_) measurableSet_Iio
      rw [Set.mem_Iio] at hy
      rw [demo_optimalHorizonPayoffDeriv_eval]
      simp only [hy, ↓reduceIte]
      dsimp only [μ₀]
      ring
    have hright_int : IntegrableOn
        (fun y : ℝ ↦ optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
          c' s2' μ' 0 (demoXqStarObs y) y *
            ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y)
        (Set.Ici 3) := by
      have hdom : IntegrableOn
          (fun y : ℝ ↦ (51 / 2116) *
              ((y - μ₀) * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) -
            ((143 / 368) * (10 / 41)) * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y)
          (Set.Ici 3) :=
        ((hlin_int.const_mul _).sub (hpdf_int.const_mul _)).integrableOn
      refine hdom.congr_fun (fun y hy ↦ ?_) measurableSet_Ici
      have hnot : ¬ y < 3 := not_lt.mpr hy
      rw [demo_optimalHorizonPayoffDeriv_eval]
      simp only [hnot, ↓reduceIte]
      dsimp only [μ₀]
      ring
    have hsplit : I_naive =
        (∫ y in Set.Iio (3 : ℝ),
          optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
            c' s2' μ' 0 (demoXqStarObs y) y *
            ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) +
        (∫ y in Set.Ici (3 : ℝ),
          optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
            c' s2' μ' 0 (demoXqStarObs y) y *
            ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) := by
      dsimp only [I_naive]
      rw [hμ0_eq, hs0_eq, ← MeasureTheory.setIntegral_univ, ← Set.Iio_union_Ici (a := (3 : ℝ)),
        MeasureTheory.setIntegral_union (disjoint_Iio_Ici 3) measurableSet_Ici
          hleft_int hright_int]
    have hleft_val :
        ∫ y in Set.Iio (3 : ℝ),
          optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
            c' s2' μ' 0 (demoXqStarObs y) y *
            ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y =
        (863 / 2116) * (-v₀ * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) 3) -
          ((127 / 368) * (10 / 41)) * pL := by
      have hcongr :
          ∫ y in Set.Iio (3 : ℝ),
            optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
              c' s2' μ' 0 (demoXqStarObs y) y *
              ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y =
          ∫ y in Set.Iio (3 : ℝ),
            ((863 / 2116) * ((y - μ₀) * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) -
              ((127 / 368) * (10 / 41)) *
                ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun y hy ↦ ?_
        rw [Set.mem_Iio] at hy
        rw [demo_optimalHorizonPayoffDeriv_eval]
        simp only [hy, ↓reduceIte]
        dsimp only [μ₀]
        ring
      rw [hcongr, MeasureTheory.integral_sub (hlin_int.const_mul _).integrableOn
        (hpdf_int.const_mul _).integrableOn,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_Iio_sub_mul_gaussianPDFReal μ₀ hv₀ 3]
    have hright_val :
        ∫ y in Set.Ici (3 : ℝ),
          optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
            c' s2' μ' 0 (demoXqStarObs y) y *
            ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y =
        (51 / 2116) * (v₀ * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) 3) -
          ((143 / 368) * (10 / 41)) * pR := by
      have hcongr :
          ∫ y in Set.Ici (3 : ℝ),
            optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
              c' s2' μ' 0 (demoXqStarObs y) y *
              ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y =
          ∫ y in Set.Ici (3 : ℝ),
            ((51 / 2116) * ((y - μ₀) * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) -
              ((143 / 368) * (10 / 41)) *
                ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) y) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun y hy ↦ ?_
        have hnot : ¬ y < 3 := not_lt.mpr hy
        rw [demo_optimalHorizonPayoffDeriv_eval]
        simp only [hnot, ↓reduceIte]
        dsimp only [μ₀]
        ring
      rw [hcongr, MeasureTheory.integral_sub (hlin_int.const_mul _).integrableOn
        (hpdf_int.const_mul _).integrableOn,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_Ici_eq_integral_Ioi,
        integral_Ioi_sub_mul_gaussianPDFReal μ₀ hv₀ 3]
    rw [hsplit, hleft_val, hright_val]
    ring
  have hpdf_scale :
      v₀ * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) 3 =
        σ₀ * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) := by
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have hv_nn : (Real.toNNReal v₀ : ℝ) = v₀ := Real.coe_toNNReal v₀ hv₀.le
    rw [hv_nn]
    have hsq : σ₀ ^ 2 = v₀ := Real.sq_sqrt hv₀.le
    have hsqrt_mul : Real.sqrt (2 * Real.pi * v₀) = Real.sqrt (2 * Real.pi) * σ₀ := by
      rw [Real.sqrt_mul (by positivity)]
    have hexp_eq : -(3 - μ₀) ^ 2 / (2 * v₀) = -((3 - μ₀) / σ₀ - 0) ^ 2 / (2 * (1 : ℝ≥0)) := by
      simp only [sub_zero, NNReal.coe_one, mul_one, div_pow, hsq]
      field_simp [hv₀.ne']
    rw [hsqrt_mul, hexp_eq]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hsqrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc
      v₀ * ((Real.sqrt (2 * Real.pi) * σ₀)⁻¹ *
          Real.exp (-((3 - μ₀) / σ₀) ^ 2 / 2))
        = (σ₀ ^ 2 * (Real.sqrt (2 * Real.pi) * σ₀)⁻¹) *
            Real.exp (-((3 - μ₀) / σ₀) ^ 2 / 2) := by rw [hsq]; ring
      _ = σ₀ * ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((3 - μ₀) / σ₀) ^ 2 / 2)) := by
          field_simp [hσ₀.ne', hsqrt2pi]
  have hpdf_sum_one : pL + pR = 1 := by
    have hpdf_int : Integrable (ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀)) volume :=
      ProbabilityTheory.integrable_gaussianPDFReal μ₀ (Real.toNNReal v₀)
    have hv_nz : Real.toNNReal v₀ ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv₀)
    dsimp only [pL, pR]
    rw [← MeasureTheory.setIntegral_union (disjoint_Iio_Ici 3) measurableSet_Ici
      hpdf_int.integrableOn hpdf_int.integrableOn, Set.Iio_union_Ici,
      MeasureTheory.setIntegral_univ, ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₀ hv_nz]
  have hIci_nn : 0 ≤ pR :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ici fun y _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ y
  have hpdf_le_one :
      ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) ≤ 1 := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    have h1 : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
      have hge1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
        rw [Real.one_le_sqrt]
        simp only [NNReal.coe_one, mul_one]
        nlinarith [Real.pi_gt_three]
      exact inv_le_one_of_one_le₀ hge1
    have h2 : Real.exp (-((3 - μ₀) / σ₀ - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc
      (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-((3 - μ₀) / σ₀ - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hσ₀_ge_one : 1 ≤ σ₀ := by
    dsimp only [σ₀, v₀]
    rw [Real.one_le_sqrt]
    norm_num
  have hdiff_coeff :
      -10 / (23 * σ₀) - (-203 / 529) * σ₀ = -4 / (943 * σ₀) := by
    have hsq : σ₀ ^ 2 = 46 / 41 := Real.sq_sqrt (by norm_num)
    field_simp [hσ₀.ne']
    nlinarith [hsq]
  have hreparam_eval : I_reparam =
      (-10 / (23 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) :=
    demo_reparam_integral_eq
  have hscore_pos : 0 < I_score := by
    rw [hscore_eq, hreparam_eval, hnaive_eval]
    have hcomb :
        (-10 / (23 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) -
          ((-203 / 529) * (σ₀ * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀)) -
            (10 / 41) * ((127 / 368) * pL + (143 / 368) * pR)) =
        (-4 / (943 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) +
          (10 / 41) * ((127 / 368) * pL + (143 / 368) * pR) := by
      have hlin := congr_arg
        (· * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀)) hdiff_coeff
      linarith
    have hsub_assoc :
        (-203 / 529) * v₀ * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) 3 =
          (-203 / 529) * (σ₀ * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀)) := by
      rw [mul_assoc, hpdf_scale]
    have hstep1 :
        (-10 / (23 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) -
          ((-203 / 529) * v₀ * ProbabilityTheory.gaussianPDFReal μ₀ (Real.toNNReal v₀) 3 -
            (10 / 41) * ((127 / 368) * pL + (143 / 368) * pR)) =
        (-4 / (943 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) +
          (10 / 41) * ((127 / 368) * pL + (143 / 368) * pR) := by
      rw [hsub_assoc]
      exact hcomb
    rw [hstep1]
    have hterm1 : -4 / 943 ≤ (-4 / (943 * σ₀)) *
        ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) := by
      have hpos_ratio : 4 / (943 * σ₀) ≤ 4 / 943 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hprod_le : (4 / (943 * σ₀)) *
          ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) ≤ 4 / 943 := by
        calc
          (4 / (943 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀)
            ≤ (4 / (943 * σ₀)) * 1 :=
              mul_le_mul_of_nonneg_left hpdf_le_one (by positivity)
          _ = 4 / (943 * σ₀) := mul_one _
          _ ≤ 4 / 943 := hpos_ratio
      have hneg_eq : (-4 / (943 * σ₀)) *
          ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀) =
          -((4 / (943 * σ₀)) * ProbabilityTheory.gaussianPDFReal 0 1 ((3 - μ₀) / σ₀)) := by ring
      linarith
    have hterm2 : 127 / 368 ≤ (127 / 368) * pL + (143 / 368) * pR := by
      nlinarith [hpdf_sum_one, hIci_nn]
    linarith
  exact ⟨hscore_pos, by linarith⟩

/-- Counterexample showing that swapping the standard normal CDF $\Phi$ and PDF $\phi$ in the
Expected Improvement closed form to $\sigma \Phi((\xi - \mu) / \sigma) + (\mu - \xi) \phi((\xi -
\mu) / \sigma)$ disagrees with `maxExpectedImprovement`: at $(\mu, \sigma, \xi) = (0, 1, 0)$, the
swapped expression evaluates to $1 / 2$, whereas `maxExpectedImprovement 0 1 0 = 1 / √(2π) ≠ 1 / 2`.
-/
theorem erratum_suppEq16_eiSwap_counterexample :
    let printedFormula (μ σ ξ : ℝ) : ℝ :=
      σ * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((ξ - μ) / σ) +
        (μ - ξ) * ProbabilityTheory.gaussianPDFReal 0 1 ((ξ - μ) / σ)
    printedFormula 0 1 0 = 1 / 2 ∧
      maxExpectedImprovement 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ ∧
      printedFormula 0 1 0 ≠ maxExpectedImprovement 0 1 0 := by
  intro printedFormula
  have hprinted : printedFormula 0 1 0 = 1 / 2 := by
    dsimp only [printedFormula]
    simp only [sub_self, zero_div, one_mul, zero_mul, add_zero]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have htrue : maxExpectedImprovement 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [maxExpectedImprovement_eq_closedForm 0 one_pos 0]
    simp
  have hne : (1 / 2 : ℝ) ≠ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro heq
    have hsq : Real.sqrt (2 * Real.pi) = 2 := by
      have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne'] at heq
      linarith
    have h2pi : 2 * Real.pi = 4 := by
      calc
        2 * Real.pi = Real.sqrt (2 * Real.pi) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ = 4 := by rw [hsq]; norm_num
    linarith [Real.pi_gt_three]
  exact ⟨hprinted, htrue, by rw [hprinted, htrue]; exact hne⟩

end ErrataCounterexamples

end Papers.arxiv_2006_08037
