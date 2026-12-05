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

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2005_06860.Model
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Approximate and Bootstrap Confidence Intervals and Moment Calibration

Formalization of Section IV (Eqs. (24)–(25), Bootstrap Sample Steps 1–7, Percentile Bootstrap CI),
Section V (one-sided lower confidence bound and hypothesis test), and Section VI (lognormal moment
and change-time quantile calibration) of Aida Calviño, *Inference for a Step-Stress Model With
Type-II and Progressive Type-II Censoring and Lognormally Distributed Lifetimes*
(`arXiv:2005.06860v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2005_06860.stdNormUpperQuantile`,
  `Papers.arxiv_2005_06860.approxAsympCov`, `Papers.arxiv_2005_06860.approxPivot`,
  `Papers.arxiv_2005_06860.approxConfidenceInterval`: two-sided $100(1 - \alpha)\%$ normal
  approximation confidence intervals (Eqs. (24)–(25)), diagonal variance positivity from
  positive-definite observed Fisher information, exact Gaussian coverage, and Studentized
  asymptotic normality via Slutsky's theorem.
- `Papers.arxiv_2005_06860.stdNormOneSidedQuantile`,
  `Papers.arxiv_2005_06860.approxLowerBound`: one-sided lower confidence bound and hypothesis
  test rejection equivalence $0 < \hat\theta_i - z_{1-\alpha}\sqrt{V_{ii}} \iff
  z_{1-\alpha} < Z_{\theta_i}$ used in Section V (Illustrative example).
- `Papers.arxiv_2005_06860.balakrishnanSandhuBeta`,
  `Papers.arxiv_2005_06860.balakrishnanSandhuOrderStat`: Balakrishnan–Sandhu (1995) algorithm
  generating progressive Type-II censored uniform order statistics in $(0, 1)$ in strictly
  increasing order (Section IV-B, Step 2).
- `Papers.arxiv_2005_06860.StepStressDesign.stepInverseCdf`,
  `Papers.arxiv_2005_06860.StepStressDesign.cumExposureCdf_stepInverseCdf_eq`: exact step-wise
  quantile inversion of the cumulative exposure CDF $G(t)$ (corrected Steps 3–5).
- `Papers.arxiv_2005_06860.StepStressDesign.step4BootstrapCdf`,
  `Papers.arxiv_2005_06860.StepStressDesign.step4BootstrapSource`: formalization of the source
  Step 4 formulas (`StepStressCalvino.tex:334, 337`) using $x_1$ instead of $x_i$, together with
  the genuine `m = 3` Formalization Note 3 counterexample (`step4Bootstrap_counterexample`).
- `Papers.arxiv_2005_06860.percentileBootstrapCI`: two-sided $100(1 - \alpha)\%$ percentile
  bootstrap confidence interval and order-statistic monotonicity (Section IV-B, Step 7).
- `Papers.arxiv_2005_06860.integral_id_logNormalStepMeasure`,
  `Papers.arxiv_2005_06860.variance_id_logNormalStepMeasure`,
  `Papers.arxiv_2005_06860.calibSigma`, `Papers.arxiv_2005_06860.calibMu`: Section VI (Simulation
  study) lognormal mean and variance formulas, closed-form moment inversion, and step change-time
  quantile calibration.

## Source correspondence

Compiled source `StepStressCalvino.tex` (`arXiv:2005.06860v1`):
- Section IV-A (Section 4.1; Eqs. (24)–(25), lines 301–318): `stdNormUpperQuantile`,
  `approxAsympCov`, `approxAsympCov_diag_pos`, `approxPivot`, `approxConfidenceInterval`,
  `mem_approxConfidenceInterval_iff_abs_pivot_le`, `gaussian_approxPivot_coverage`,
  `slutsky_approxPivot_tendstoInDistribution`.
- Section IV-B (Section 4.2; Steps 1–7 and Percentile Bootstrap CI, lines 319–353):
  `balakrishnanSandhuBeta`, `balakrishnanSandhuOrderStat`,
  `strictMono_balakrishnanSandhuOrderStat`, `stepInverseCdf`, `cumExposureCdf_stepInverseCdf_eq`,
  `percentileBootstrapCI`, `percentileBootstrapCI_le`.
- Section V (Section 5, Illustrative example; lines 379–380):
  `approxLowerBound_pos_iff_quantile_lt_pivot`.
- Section VI (Section 6, Simulation study; lines 423–425): `integral_id_logNormalStepMeasure`,
  `variance_id_logNormalStepMeasure`, `integral_id_logNormalMeasure_calib`,
  `variance_id_logNormalMeasure_calib`, `cumExposureCdf_two_step_calibration`.

## Formalization notes

- **Note 3 (Section IV-B, Bootstrap Sample Step 4, lines 334 and 337 of
  `StepStressCalvino.tex`)**: For interior steps $i = 2, \dots, m - 1$, the source writes
  $\hat\gamma_0 + \hat\gamma_1 x_1$ instead of $\hat\gamma_0 + \hat\gamma_1 x_i$ in both the
  step-boundary threshold CDF and the bootstrap lifetime inversion formula, whereas Step 3 uses
  $x_1$ and Step 5 uses $x_m$. On the `3`-step design `step4CounterexampleDesign` (`m = 3`,
  `x = (0, 1, 2)`, `τ = (0, 1, 3/2)`), at interior step $i = 2$ (`0`-indexed `1`) and upper
  boundary $t = \tau_2 = 3/2$: (a) for $(\gamma_0, \gamma_1, \sigma) = (0, 1, 1)$, the true CDF is
  $G(\tau_2) = \Phi(\log(1/2 + e) - 1) < \Phi(\log(1/2 + e))$ (the verbatim Step 4 threshold), and
  at the midpoint $u = (G(\tau_1) + G(\tau_2))/2$, `step4BootstrapSource` fails to invert $G$;
  (b) for $(\gamma_0, \gamma_1, \sigma) = (0, -1, 1)$, the verbatim Step 4 threshold at $\tau_2$
  drops strictly below the Step 3 threshold $G(\tau_1) < G(\tau_2)$
  (`step4Bootstrap_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2005_06860

/-- Identification of `stdNormCdf` with `ProbabilityTheory.cdf (gaussianReal 0 1)` on `ℝ`. -/
theorem stdNormCdf_eq_cdf_gaussianReal (z : ℝ) :
    stdNormCdf z = cdf (gaussianReal 0 1) z := by
  let f : ℝ → ℝ := fun x ↦ stdNormCdf x - cdf (gaussianReal 0 1) x
  have hderiv : ∀ x : ℝ, HasDerivAt f 0 x := by
    intro x
    have h1 : HasDerivAt stdNormCdf (stdNormPdf x) x := hasDerivAt_stdNormCdf x
    have h2 : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    have hpdf : stdNormPdf x = gaussianPDFReal 0 1 x := by
      rw [stdNormPdf_eq, gaussianPDFReal]
      simp
    have hsub : HasDerivAt (fun t ↦ stdNormCdf t - cdf (gaussianReal 0 1) t)
        (stdNormPdf x - gaussianPDFReal 0 1 x) x := h1.sub h2
    rw [hpdf, sub_self] at hsub
    exact hsub
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := z) (fun x _ ↦ hderiv x) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hconst : f z = f 0 := by linarith
  have h0a : stdNormCdf 0 = 1 / 2 := by
    have hneg := stdNormCdf_neg 0
    rw [neg_zero] at hneg
    linarith
  have h0b : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  dsimp [f] at hconst
  linarith

/-! ### Section IV-A: Normal Approximation Confidence Intervals (Eqs. (24)–(25)) -/

section NormalApproximation

/-- Upper $\alpha/2$ standard normal quantile $z_{1 - \alpha/2} = \Phi^{-1}(1 - \alpha/2)$
(Section IV-A, Eq. (25), `StepStressCalvino.tex:315`). -/
def stdNormUpperQuantile (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α / 2)

/-- Closed-form expression $z_{1 - \alpha/2} = \sqrt{2}\,\mathrm{erf}^{-1}(1 - \alpha)$
for `0 < α < 1`. -/
theorem stdNormUpperQuantile_eq_erfInv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stdNormUpperQuantile α = √2 * Real.erfInv (1 - α) := by
  have hmem : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [stdNormUpperQuantile, TauCeti.Probability.quantile_gaussianReal_zero_one hmem]
  congr 1
  ring_nf

/-- Strict positivity $z_{1 - \alpha/2} > 0$ for `0 < α < 1`. -/
theorem stdNormUpperQuantile_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stdNormUpperQuantile α := by
  rw [stdNormUpperQuantile_eq_erfInv hα0 hα1]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two)
    (Real.erfInv_pos_iff.mpr ⟨by linarith, by linarith⟩)

/-- Quantile inversion $\Phi(z_{1 - \alpha/2}) = 1 - \alpha / 2$ for `0 < α < 1`. -/
theorem stdNormCdf_stdNormUpperQuantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stdNormCdf (stdNormUpperQuantile α) = 1 - α / 2 := by
  rw [stdNormCdf_eq_cdf_gaussianReal, TauCeti.Probability.cdf_gaussianReal_zero_one,
    stdNormUpperQuantile_eq_erfInv hα0 hα1,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
    Real.erf_erfInv ⟨by linarith, by linarith⟩]
  ring_nf

/-- Lower-tail symmetry $\Phi(-z_{1 - \alpha/2}) = \alpha / 2$ for `0 < α < 1`. -/
theorem stdNormCdf_neg_stdNormUpperQuantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stdNormCdf (-stdNormUpperQuantile α) = α / 2 := by
  rw [stdNormCdf_neg, stdNormCdf_stdNormUpperQuantile hα0 hα1]
  ring

/-- Central coverage probability $\Phi(z_{1 - \alpha/2}) - \Phi(-z_{1 - \alpha/2}) = 1 - \alpha$
for `0 < α < 1`. -/
theorem stdNorm_central_coverage {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stdNormCdf (stdNormUpperQuantile α) - stdNormCdf (-stdNormUpperQuantile α) = 1 - α := by
  rw [stdNormCdf_stdNormUpperQuantile hα0 hα1, stdNormCdf_neg_stdNormUpperQuantile hα0 hα1]
  ring

/-- Approximate asymptotic variance-covariance matrix $V = \mathcal{I}_{\mathrm{obs}}^{-1}$ of
$(\hat\gamma_0, \hat\gamma_1, \hat\sigma)$ (Eq. (24)). -/
def approxAsympCov (Iobs : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Iobs⁻¹

/-- When the observed Fisher information matrix $\mathcal{I}_{\mathrm{obs}}$ is positive
definite, every diagonal variance entry $V_{ii}$ of $\mathcal{I}_{\mathrm{obs}}^{-1}$ is
strictly positive (Eq. (24)). -/
theorem approxAsympCov_diag_pos {Iobs : Matrix (Fin 3) (Fin 3) ℝ} (hIobs : Iobs.PosDef)
    (i : Fin 3) : 0 < (approxAsympCov Iobs) i i :=
  hIobs.inv.diag_pos

/-- Approximate Studentized pivotal quantity
$Z_{\theta_i} = (\hat\theta_i - \theta_i) / \sqrt{V_{ii}}$
(Section IV-A, `StepStressCalvino.tex:313`). -/
def approxPivot (θhat θ Vii : ℝ) : ℝ :=
  (θhat - θ) / √Vii

/-- Two-sided $100(1 - \alpha)\%$ normal approximation confidence interval
$(\hat\theta_i - z_{1 - \alpha/2}\sqrt{V_{ii}}, \hat\theta_i + z_{1 - \alpha/2}\sqrt{V_{ii}})$
(Section IV-A, Eq. (25), `StepStressCalvino.tex:315`). -/
def approxConfidenceInterval (θhat Vii α : ℝ) : ℝ × ℝ :=
  (θhat - stdNormUpperQuantile α * √Vii, θhat + stdNormUpperQuantile α * √Vii)

/-- Width $2 z_{1 - \alpha/2} \sqrt{V_{ii}}$ of the two-sided normal approximation confidence
interval. -/
theorem approxConfidenceInterval_width (θhat Vii α : ℝ) :
    (approxConfidenceInterval θhat Vii α).2 - (approxConfidenceInterval θhat Vii α).1 =
      2 * stdNormUpperQuantile α * √Vii := by
  dsimp [approxConfidenceInterval]
  ring

/-- Equivalence between parameter containment in the closed two-sided normal approximation CI and
the pivotal bound $|Z_{\theta_i}| \le z_{1 - \alpha/2}$ for `0 < Vii`. -/
theorem mem_approxConfidenceInterval_iff_abs_pivot_le {θhat θ Vii α : ℝ} (hV : 0 < Vii) :
    θ ∈ Set.Icc (approxConfidenceInterval θhat Vii α).1
        (approxConfidenceInterval θhat Vii α).2 ↔
      |approxPivot θhat θ Vii| ≤ stdNormUpperQuantile α := by
  have hsqrt : 0 < √Vii := Real.sqrt_pos.mpr hV
  dsimp [approxConfidenceInterval, approxPivot]
  rw [Set.mem_Icc, abs_le, le_div_iff₀ hsqrt, div_le_iff₀ hsqrt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Exact $1 - \alpha$ coverage probability of a standard normal pivot on
$[-z_{1 - \alpha/2}, z_{1 - \alpha/2}]$ for `0 < α < 1`. -/
theorem gaussian_approxPivot_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | |Z ω| ≤ stdNormUpperQuantile α} = 1 - α := by
  let z := stdNormUpperQuantile α
  have hz : 0 < z := stdNormUpperQuantile_pos hα0 hα1
  have hset : {ω | |Z ω| ≤ z} = Z ⁻¹' Set.Icc (-z) z := by
    ext ω
    simp [abs_le]
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc, ← measureReal_def,
    hZ.map_eq, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith) Set.Ioo_subset_Icc_self Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, ← stdNormCdf_eq_cdf_gaussianReal]
  exact stdNorm_central_coverage hα0 hα1

/-- **Asymptotic normality of the Studentized pivot (`Slutsky's theorem`, Section IV-A)**:
if $\hat\theta_{i,n} - \theta_i \xrightarrow{d} \mathcal{N}(0, v)$ with $v > 0$ and the variance
estimator $\hat V_{ii,n} \ge 0$ converges in probability to $v$, then
$Z_{\theta_i,n} = (\hat\theta_{i,n} - \theta_i) / \sqrt{\hat V_{ii,n}} \xrightarrow{d}
\mathcal{N}(0, 1)$. -/
theorem slutsky_approxPivot_tendstoInDistribution
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θhat Vhat : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    {l : Filter ι} [l.IsCountablyGenerated] {θ v : ℝ} (hv : 0 < v)
    (hθ : TendstoInDistribution (fun i ω ↦ θhat i ω - θ) l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨v, hv.le⟩) P')
    (hW : HasLaw W (gaussianReal 0 1) P'')
    (hV_meas : ∀ i, AEMeasurable (Vhat i) (P i))
    (hV_nonneg : ∀ i ω, 0 ≤ Vhat i ω)
    (hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Vhat i ω - v|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ approxPivot (θhat i ω) θ (Vhat i ω)) l W P P'' := by
  let c : ℝ := √v
  have hc : 0 < c := Real.sqrt_pos.mpr hv
  have hcsq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = ⟨v, hv.le⟩ := by
    ext
    exact Real.sq_sqrt hv.le
  have hs_meas : ∀ i, AEMeasurable (fun ω ↦ √(Vhat i ω)) (P i) := fun i ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable (hV_meas i)
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |√(Vhat i ω) - c|}) l (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hV_prob (ε * c) (mul_pos hε hc)) (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum_ge : c ≤ √(Vhat i ω) + c := by linarith [Real.sqrt_nonneg (Vhat i ω)]
    have hprod : (√(Vhat i ω) - c) * (√(Vhat i ω) + c) = Vhat i ω - v := by
      have h1 : √(Vhat i ω) ^ 2 = Vhat i ω := Real.sq_sqrt (hV_nonneg i ω)
      have h2 : c ^ 2 = v := Real.sq_sqrt hv.le
      nlinarith
    calc ε * c ≤ |√(Vhat i ω) - c| * (√(Vhat i ω) + c) :=
          mul_le_mul hω hsum_ge hc.le (abs_nonneg _)
      _ = |(√(Vhat i ω) - c) * (√(Vhat i ω) + c)| := by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc hsum_ge)]
      _ = |Vhat i ω - v| := by rw [hprod]
  simpa [approxPivot] using
    ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std hc hθ (hcsq ▸ hZ) hW hs_meas
      hs_prob

/-- Upper $1 - \alpha$ standard normal quantile $z_{1 - \alpha} = \Phi^{-1}(1 - \alpha)$ used in
one-sided tests (Section V, `StepStressCalvino.tex:379-380`). -/
def stdNormOneSidedQuantile (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α)

/-- One-sided lower confidence bound $\hat\theta_i - z_{1 - \alpha}\sqrt{V_{ii}}$ for testing
$H_0 : \theta_i \le 0$ versus $H_1 : \theta_i > 0$ (Section V, `StepStressCalvino.tex:379-380`). -/
def approxLowerBound (θhat Vii α : ℝ) : ℝ :=
  θhat - stdNormOneSidedQuantile α * √Vii

/-- Equivalence between positivity of the one-sided lower confidence bound and rejection of
$H_0 : \theta_i \le 0$ via $Z_{\theta_i}(\theta_i = 0) > z_{1 - \alpha}$ for `0 < Vii`. -/
theorem approxLowerBound_pos_iff_quantile_lt_pivot {θhat Vii α : ℝ} (hV : 0 < Vii) :
    0 < approxLowerBound θhat Vii α ↔ stdNormOneSidedQuantile α < approxPivot θhat 0 Vii := by
  have hsqrt : 0 < √Vii := Real.sqrt_pos.mpr hV
  dsimp [approxLowerBound, approxPivot]
  rw [sub_zero, lt_div_iff₀ hsqrt]
  constructor <;> intro h <;> linarith

end NormalApproximation

/-! ### Section IV-B: Bootstrap Sample & Percentile Bootstrap CI (Steps 1–7) -/

section Bootstrap

/-- Intermediate Beta-transformed uniform draw
$V_j = W_j^{1 / (j + 1 + \sum_{k = r - 1 - j}^{r - 1} R_k)}$ in the Balakrishnan–Sandhu (1995)
algorithm for simulating progressive Type-II censored uniform order statistics (`0`-indexed
`j : Fin r`). -/
def balakrishnanSandhuBeta {r : ℕ} (R : Fin r → ℕ) (W : Fin r → ℝ) (j : Fin r) : ℝ :=
  (W j) ^ ((1 : ℝ) / ((j.val + 1 : ℕ) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - 1 - j.val ≤ k.val), R k))

/-- Progressive Type-II censored uniform order statistic
$U_{l+1:r} = 1 - \prod_{j = r - 1 - l}^{r - 1} V_j$ produced by the Balakrishnan–Sandhu (1995)
algorithm (`0`-indexed `l : Fin r`, Section IV-B, Step 2). -/
def balakrishnanSandhuOrderStat {r : ℕ} (R : Fin r → ℕ) (W : Fin r → ℝ) (l : Fin r) : ℝ :=
  1 - ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ r - 1 - l.val ≤ j.val),
    balakrishnanSandhuBeta R W j

private lemma balakrishnanSandhuBeta_mem_Ioo {r : ℕ} (R : Fin r → ℕ) {W : Fin r → ℝ}
    (hW : ∀ j : Fin r, 0 < W j ∧ W j < 1) (j : Fin r) :
    0 < balakrishnanSandhuBeta R W j ∧ balakrishnanSandhuBeta R W j < 1 := by
  have hden : (0 : ℝ) < (j.val + 1 : ℕ) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - 1 - j.val ≤ k.val), R k := by
    have h1 : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j.val)
    have h2 : (0 : ℝ) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - 1 - j.val ≤ k.val), (R k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
    simpa [Nat.cast_sum] using add_pos_of_pos_of_nonneg h1 h2
  have hexp : (0 : ℝ) < 1 / ((j.val + 1 : ℕ) +
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - 1 - j.val ≤ k.val), R k) :=
    div_pos zero_lt_one hden
  refine ⟨Real.rpow_pos_of_pos (hW j).1 _, Real.rpow_lt_one (hW j).1.le (hW j).2 hexp⟩

private lemma prod_Ioo_lt_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ j ∈ s, 0 < f j ∧ f j < 1) : ∏ j ∈ s, f j < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem := hf a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using ha_mem.2
    · have hprod_pos : 0 < ∏ j ∈ s, f j :=
        Finset.prod_pos fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).1
      have hprod_lt : ∏ j ∈ s, f j < 1 :=
        ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      calc f a * ∏ j ∈ s, f j < 1 * ∏ j ∈ s, f j := mul_lt_mul_of_pos_right ha_mem.2 hprod_pos
        _ = ∏ j ∈ s, f j := one_mul _
        _ < 1 := hprod_lt

/-- Every progressive uniform order statistic produced by the Balakrishnan–Sandhu algorithm is
strictly positive when `W_j ∈ (0, 1)`. -/
theorem balakrishnanSandhuOrderStat_pos {r : ℕ} (R : Fin r → ℕ) {W : Fin r → ℝ}
    (hW : ∀ j : Fin r, 0 < W j ∧ W j < 1) (l : Fin r) :
    0 < balakrishnanSandhuOrderStat R W l := by
  dsimp [balakrishnanSandhuOrderStat]
  rw [sub_pos]
  let S := Finset.univ.filter (fun j : Fin r ↦ r - 1 - l.val ≤ j.val)
  have hS : S.Nonempty := ⟨⟨r - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le l.val) l.isLt)
    zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le _ _⟩⟩
  exact prod_Ioo_lt_one S hS _ fun j _ ↦ balakrishnanSandhuBeta_mem_Ioo R hW j

/-- Every progressive uniform order statistic produced by the Balakrishnan–Sandhu algorithm is
strictly less than `1` when `W_j ∈ (0, 1)`. -/
theorem balakrishnanSandhuOrderStat_lt_one {r : ℕ} (R : Fin r → ℕ) {W : Fin r → ℝ}
    (hW : ∀ j : Fin r, 0 < W j ∧ W j < 1) (l : Fin r) :
    balakrishnanSandhuOrderStat R W l < 1 := by
  dsimp [balakrishnanSandhuOrderStat]
  rw [sub_lt_self_iff]
  exact Finset.prod_pos fun j _ ↦ (balakrishnanSandhuBeta_mem_Ioo R hW j).1

/-- Strict ordering $U_{1:r} < U_{2:r} < \dots < U_{r:r}$ of the Balakrishnan–Sandhu progressive
uniform order statistics when `W_j ∈ (0, 1)`. -/
theorem strictMono_balakrishnanSandhuOrderStat {r : ℕ} (R : Fin r → ℕ) {W : Fin r → ℝ}
    (hW : ∀ j : Fin r, 0 < W j ∧ W j < 1) :
    StrictMono (balakrishnanSandhuOrderStat R W) := by
  intro l₁ l₂ hl
  dsimp [balakrishnanSandhuOrderStat]
  rw [sub_lt_sub_iff_left]
  let S₁ := Finset.univ.filter (fun j : Fin r ↦ r - 1 - l₁.val ≤ j.val)
  let S₂ := Finset.univ.filter (fun j : Fin r ↦ r - 1 - l₂.val ≤ j.val)
  have hsub : S₁ ⊆ S₂ := by
    intro j hj
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have hsdiff_ne : (S₂ \ S₁).Nonempty := by
    refine ⟨⟨r - 1 - l₂.val, by omega⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, le_rfl]
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hprod_sdiff_lt : ∏ j ∈ S₂ \ S₁, balakrishnanSandhuBeta R W j < 1 :=
    prod_Ioo_lt_one (S₂ \ S₁) hsdiff_ne _ fun j _ ↦ balakrishnanSandhuBeta_mem_Ioo R hW j
  have hprod_S₁_pos : 0 < ∏ j ∈ S₁, balakrishnanSandhuBeta R W j :=
    Finset.prod_pos fun j _ ↦ (balakrishnanSandhuBeta_mem_Ioo R hW j).1
  rw [← Finset.prod_sdiff hsub]
  calc (∏ j ∈ S₂ \ S₁, balakrishnanSandhuBeta R W j) * (∏ j ∈ S₁, balakrishnanSandhuBeta R W j)
      < 1 * (∏ j ∈ S₁, balakrishnanSandhuBeta R W j) :=
        mul_lt_mul_of_pos_right hprod_sdiff_lt hprod_S₁_pos
    _ = ∏ j ∈ S₁, balakrishnanSandhuBeta R W j := one_mul _

namespace StepStressDesign

variable {m : ℕ} (d : StepStressDesign m)

/-- Step-`i` inverse cumulative exposure quantile map
$t^* = \tau_i - s_{i-1} + \exp(\sigma \Phi^{-1}(u) + \gamma_0 + \gamma_1 x_{i+1})$ (`0`-indexed
`i : Fin m`, corrected Steps 3–5 of Section IV-B). -/
def stepInverseCdf (γ₀ γ₁ σ : ℝ) (i : Fin m) (u : ℝ) : ℝ :=
  d.changeTime i - d.equivStartTime γ₁ i +
    Real.exp (σ * (gaussianReal 0 1).quantile u + linearLink γ₀ γ₁ (d.stress i))

/-- **Exact quantile inversion of the cumulative exposure CDF (`Steps 3–5`)**: whenever
$G(\tau_i) < u \le G(\tau_{i+1})$ (with $u < 1$ when $i = m - 1$), `stepInverseCdf d γ₀ γ₁ σ i u`
belongs to the active step interval `d.stepInterval i` and satisfies
$G(\text{stepInverseCdf } d\ \gamma_0\ \gamma_1\ \sigma\ i\ u) = u$. -/
theorem cumExposureCdf_stepInverseCdf_eq (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) {i : Fin m}
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hlo : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime i) < u)
    (hhi : ∀ (h : i.val + 1 < m), u ≤ d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨i.val + 1, h⟩)) :
    d.stepInverseCdf γ₀ γ₁ σ i u ∈ d.stepInterval i ∧
      d.cumExposureCdf γ₀ γ₁ σ (d.stepInverseCdf γ₀ γ₁ σ i u) = u := by
  let s : ℝ := Real.exp (σ * (gaussianReal 0 1).quantile u + linearLink γ₀ γ₁ (d.stress i))
  have hs_pos : 0 < s := Real.exp_pos _
  have hstep_u : logNormalStepCdf γ₀ γ₁ σ (d.stress i) s = u := by
    rw [logNormalStepCdf_eq_stdNormCdf hσ hs_pos, stdNormCdf_eq_cdf_gaussianReal]
    dsimp [s]
    rw [Real.log_exp, add_sub_cancel_right, mul_div_cancel_left₀ _ hσ.ne',
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.quantile_gaussianReal_zero_one hu,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    linarith
  have hmono_step : StrictMonoOn (logNormalStepCdf γ₀ γ₁ σ (d.stress i)) (Set.Ioi 0) := by
    intro a ha b hb hab
    rw [logNormalStepCdf_eq_stdNormCdf hσ ha, logNormalStepCdf_eq_stdNormCdf hσ hb]
    exact strictMono_stdNormCdf
      (div_lt_div_of_pos_right (sub_lt_sub_right (Real.log_lt_log ha hab) _) hσ)
  have ht_lo : d.changeTime i < d.stepInverseCdf γ₀ γ₁ σ i u := by
    dsimp [stepInverseCdf]
    rcases i with ⟨_ | k, hi_lt⟩
    · have hi0 : (⟨0, hi_lt⟩ : Fin m) = ⟨0, d.hm⟩ := rfl
      rw [hi0, d.equivStartTime_zero]
      linarith
    · have hG_succ : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ⟨k + 1, hi_lt⟩) =
          logNormalStepCdf γ₀ γ₁ σ (d.stress ⟨k + 1, hi_lt⟩)
            (d.equivStartTime γ₁ ⟨k + 1, hi_lt⟩) :=
        d.cumExposureCdf_changeTime_succ γ₀ γ₁ hσ hi_lt
      rw [hG_succ, ← hstep_u] at hlo
      have hs_gt : d.equivStartTime γ₁ ⟨k + 1, hi_lt⟩ < s := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hlo
          exact lt_irrefl _ hlo
        · exact not_lt.mpr (hmono_step hs_pos
            (d.equivStartTime_pos γ₁ (Nat.succ_pos k)) hlt).le hlo
      linarith
  have ht_hi : ∀ (h : i.val + 1 < m),
      d.stepInverseCdf γ₀ γ₁ σ i u ≤ d.changeTime ⟨i.val + 1, h⟩ := by
    intro h
    let ik1 : Fin m := ⟨i.val + 1, h⟩
    have hτ_lt : d.changeTime i < d.changeTime ik1 := d.strictMono_changeTime (Nat.lt_succ_self _)
    have hΔ_pos : 0 < d.changeTime ik1 + d.equivStartTime γ₁ i - d.changeTime i := by
      linarith [d.equivStartTime_nonneg γ₁ i]
    have hG_ik1 : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime ik1) =
        logNormalStepCdf γ₀ γ₁ σ (d.stress i)
          (d.changeTime ik1 + d.equivStartTime γ₁ i - d.changeTime i) := by
      rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hτ_lt (fun _ ↦ le_rfl), d.shiftedTime_apply]
    have hu_le := hhi h
    rw [← hstep_u, hG_ik1] at hu_le
    have hs_le : s ≤ d.changeTime ik1 + d.equivStartTime γ₁ i - d.changeTime i := by
      by_contra hgt
      push Not at hgt
      exact not_lt.mpr hu_le (hmono_step hΔ_pos hs_pos hgt)
    dsimp [stepInverseCdf]
    linarith
  have ht_pos : 0 < d.stepInverseCdf γ₀ γ₁ σ i u :=
    lt_of_le_of_lt (d.changeTime_nonneg i) ht_lo
  refine ⟨d.mem_stepInterval_iff.mpr
    ⟨ht_pos, (d.activeStep_eq_iff ht_pos i).mpr ⟨ht_lo, ht_hi⟩⟩, ?_⟩
  rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ ht_lo ht_hi, d.shiftedTime_apply]
  have hshift_s :
      d.stepInverseCdf γ₀ γ₁ σ i u + d.equivStartTime γ₁ i - d.changeTime i = s := by
    dsimp [stepInverseCdf]
    ring
  rw [hshift_s, hstep_u]

/-- **Formalization Note 3 source threshold formula (`StepStressCalvino.tex:334`)**: for interior
step `i : Fin m`, the source text evaluates the Step 4 quantile threshold using the initial stress
level $x_1 = \text{d.stress } 0$ instead of $x_{i+1} = \text{d.stress } i$. -/
def step4BootstrapCdf (γ₀ γ₁ σ : ℝ) (i : Fin m) (t : ℝ) : ℝ :=
  stdNormCdf ((Real.log (d.shiftedTime γ₁ i t) - linearLink γ₀ γ₁ (d.stress ⟨0, d.hm⟩)) / σ)

/-- **Formalization Note 3 source bootstrap lifetime inversion (`StepStressCalvino.tex:337`)**: for
interior step `i : Fin m`, the source text generates bootstrap lifetimes using
$x_1 = \text{d.stress } 0$ instead of $x_{i+1} = \text{d.stress } i$. -/
def step4BootstrapSource (γ₀ γ₁ σ : ℝ) (i : Fin m) (u : ℝ) : ℝ :=
  d.changeTime i - d.equivStartTime γ₁ i +
    Real.exp (σ * (gaussianReal 0 1).quantile u + linearLink γ₀ γ₁ (d.stress ⟨0, d.hm⟩))

end StepStressDesign

/-- Explicit `3`-step design (`m = 3`, `x = (0, 1, 2)`, `τ = (0, 1, 3/2)`) witnessing
Formalization Note 3 in Section IV-B, Step 4 (`StepStressCalvino.tex:334, 337`), where the
Step 4 loop $i = 2, \dots, m - 1$ executes at interior step $i = 2$ (`0`-indexed `1`) with
upper boundary $t = \tau_2 = 3/2$. -/
def step4CounterexampleDesign : StepStressDesign 3 where
  hm := by omega
  stress := ![0, 1, 2]
  changeTime := ![0, 1, 3 / 2]
  changeTime_zero := rfl
  strictMono_changeTime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num

/-- **Formalization Note 3 counterexample (`StepStressCalvino.tex:334, 337`)**: on the `3`-step
design `step4CounterexampleDesign` (`m = 3`, `x = (0, 1, 2)`, `τ = (0, 1, 3/2)`), at interior
step $i = 2$ (`0`-indexed `1`, where Step 4's loop $i = 2, \dots, m - 1$ executes) and upper
boundary $t = \tau_2 = 3/2$:
1. For $(\gamma_0, \gamma_1, \sigma) = (0, 1, 1)$, the true CDF is
   $G(\tau_2) = \Phi(\log(1/2 + e) - 1)$, whereas the source Step 4 threshold evaluates to
   $\Phi(\log(1/2 + e)) > G(\tau_2)$; moreover, at the interior midpoint quantile
   $u = (G(\tau_1) + G(\tau_2)) / 2$, the corrected `stepInverseCdf` lands in step 2 and inverts
   $G$, whereas the source formula `step4BootstrapSource` fails to invert $G$.
2. For $(\gamma_0, \gamma_1, \sigma) = (0, -1, 1)$, the source Step 4 threshold at $\tau_2$
   evaluates to $\Phi(\log(1/2 + e^{-1})) < \Phi(0) = G(\tau_1) < G(\tau_2)$, directly violating
   step-boundary threshold monotonicity. -/
theorem step4Bootstrap_counterexample :
    let d := step4CounterexampleDesign
    let u := (d.cumExposureCdf 0 1 1 (d.changeTime 1) +
      d.cumExposureCdf 0 1 1 (d.changeTime 2)) / 2
    d.cumExposureCdf 0 1 1 (d.changeTime 2) = stdNormCdf (Real.log (1 / 2 + Real.exp 1) - 1) ∧
      d.step4BootstrapCdf 0 1 1 1 (d.changeTime 2) = stdNormCdf (Real.log (1 / 2 + Real.exp 1)) ∧
      d.cumExposureCdf 0 1 1 (d.changeTime 2) < d.step4BootstrapCdf 0 1 1 1 (d.changeTime 2) ∧
      d.stepInverseCdf 0 1 1 1 u ∈ d.stepInterval 1 ∧
      d.cumExposureCdf 0 1 1 (d.stepInverseCdf 0 1 1 1 u) = u ∧
      d.cumExposureCdf 0 1 1 (d.step4BootstrapSource 0 1 1 1 u) ≠ u ∧
      d.step4BootstrapCdf 0 (-1) 1 1 (d.changeTime 2) <
        d.cumExposureCdf 0 (-1) 1 (d.changeTime 1) ∧
      d.cumExposureCdf 0 (-1) 1 (d.changeTime 1) <
        d.cumExposureCdf 0 (-1) 1 (d.changeTime 2) := by
  let d := step4CounterexampleDesign
  set u := (d.cumExposureCdf 0 1 1 (d.changeTime 1) +
    d.cumExposureCdf 0 1 1 (d.changeTime 2)) / 2 with hu_def
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hct0 : d.changeTime 0 = 0 := rfl
  have hct1 : d.changeTime 1 = 1 := rfl
  have hct2 : d.changeTime 2 = 3 / 2 := rfl
  have hs0_eq : d.stress 0 = 0 := rfl
  have hs1_eq : d.stress 1 = 1 := rfl
  have heq0_pos : d.equivStartTime 1 0 = 0 := d.equivStartTime_zero 1
  have heq0_neg : d.equivStartTime (-1) 0 = 0 := d.equivStartTime_zero (-1)
  have hs1_pos : d.equivStartTime 1 1 = Real.exp 1 := by
    have hsucc := d.equivStartTime_succ 0 1 (by omega : 0 + 1 < 3)
    change d.equivStartTime 1 1 =
      (d.changeTime 1 + d.equivStartTime 1 0 - d.changeTime 0) *
      Real.exp (linearLink 0 1 (d.stress 1) - linearLink 0 1 (d.stress 0)) at hsucc
    rw [heq0_pos, hct0, hct1, linearLink_apply, linearLink_apply, hs0_eq, hs1_eq] at hsucc
    simpa using hsucc
  have hs1_neg : d.equivStartTime (-1) 1 = Real.exp (-1) := by
    have hsucc := d.equivStartTime_succ 0 (-1) (by omega : 0 + 1 < 3)
    change d.equivStartTime (-1) 1 =
      (d.changeTime 1 + d.equivStartTime (-1) 0 - d.changeTime 0) *
      Real.exp (linearLink 0 (-1) (d.stress 1) - linearLink 0 (-1) (d.stress 0)) at hsucc
    rw [heq0_neg, hct0, hct1, linearLink_apply, linearLink_apply, hs0_eq, hs1_eq] at hsucc
    simpa using hsucc
  have hsh_pos : d.shiftedTime 1 1 (d.changeTime 2) = 1 / 2 + Real.exp 1 := by
    rw [d.shiftedTime_apply, hs1_pos, hct1, hct2]
    ring
  have hsh_neg : d.shiftedTime (-1) 1 (d.changeTime 2) = 1 / 2 + Real.exp (-1) := by
    rw [d.shiftedTime_apply, hs1_neg, hct1, hct2]
    ring
  have hG2 : d.cumExposureCdf 0 1 1 (d.changeTime 2) =
      stdNormCdf (Real.log (1 / 2 + Real.exp 1) - 1) := by
    have hlo : d.changeTime 1 < d.changeTime 2 := by rw [hct1, hct2]; norm_num
    have hhi : ∀ (h : (1 : Fin 3).val + 1 < 3),
        d.changeTime 2 ≤ d.changeTime ⟨(1 : Fin 3).val + 1, h⟩ := fun _ ↦ le_rfl
    rw [d.cumExposureCdf_eq_on_step 0 1 1 hlo hhi,
      logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos 1 hlo),
      hsh_pos, linearLink_apply, hs1_eq]
    ring_nf
  have hB2 : d.step4BootstrapCdf 0 1 1 1 (d.changeTime 2) =
      stdNormCdf (Real.log (1 / 2 + Real.exp 1)) := by
    dsimp [StepStressDesign.step4BootstrapCdf]
    rw [hsh_pos, linearLink_apply]
    change stdNormCdf ((Real.log (1 / 2 + Real.exp 1) - (0 + 1 * d.stress 0)) / 1) = _
    rw [hs0_eq]
    ring_nf
  have hG1_lt_G2 : d.cumExposureCdf 0 1 1 (d.changeTime 1) <
      d.cumExposureCdf 0 1 1 (d.changeTime 2) :=
    d.strictMonoOn_cumExposureCdf 0 1 hσ (by rw [hct1]; norm_num) (by rw [hct2]; norm_num)
      (by rw [hct1, hct2]; norm_num)
  have hu_pos : 0 < u := by
    have h1 := d.cumExposureCdf_pos 0 1 hσ (t := d.changeTime 1) (by rw [hct1]; norm_num)
    linarith [hu_def, hG1_lt_G2]
  have hu_lt1 : u < 1 := by
    have h1 := d.cumExposureCdf_lt_one 0 1 hσ (d.changeTime 2)
    linarith [hu_def, hG1_lt_G2]
  have hinv := d.cumExposureCdf_stepInverseCdf_eq 0 1 hσ (i := (1 : Fin 3)) (u := u)
    ⟨hu_pos, hu_lt1⟩ (by linarith [hu_def, hG1_lt_G2])
    (by intro _; change u ≤ d.cumExposureCdf 0 1 1 (d.changeTime 2); linarith [hu_def, hG1_lt_G2])
  have hsrc_ne : d.cumExposureCdf 0 1 1 (d.step4BootstrapSource 0 1 1 1 u) ≠ u := by
    intro heq
    have hsrc_lt : d.step4BootstrapSource 0 1 1 1 u < d.stepInverseCdf 0 1 1 1 u := by
      rw [StepStressDesign.step4BootstrapSource, StepStressDesign.stepInverseCdf,
        linearLink_apply, linearLink_apply]
      change d.changeTime 1 - d.equivStartTime 1 1 +
          Real.exp (1 * (gaussianReal 0 1).quantile u + (0 + 1 * d.stress 0)) <
        d.changeTime 1 - d.equivStartTime 1 1 +
          Real.exp (1 * (gaussianReal 0 1).quantile u + (0 + 1 * d.stress 1))
      rw [hs0_eq, hs1_eq]
      have hexp : Real.exp (1 * (gaussianReal 0 1).quantile u + (0 + 1 * 0)) <
          Real.exp (1 * (gaussianReal 0 1).quantile u + (0 + 1 * 1)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hinv_pos : 0 < d.stepInverseCdf 0 1 1 1 u := d.pos_of_mem_stepInterval hinv.1
    by_cases hpos : 0 ≤ d.step4BootstrapSource 0 1 1 1 u
    · have hlt := d.strictMonoOn_cumExposureCdf 0 1 hσ hpos hinv_pos.le hsrc_lt
      linarith [hinv.2]
    · push Not at hpos
      rw [d.cumExposureCdf_of_nonpos 0 1 1 hpos.le] at heq
      linarith
  have hG1_neg : d.cumExposureCdf 0 (-1) 1 (d.changeTime 1) = stdNormCdf 0 := by
    have hlo : d.changeTime 0 < d.changeTime 1 := by rw [hct0, hct1]; norm_num
    have hhi : ∀ (h : (0 : Fin 3).val + 1 < 3),
        d.changeTime 1 ≤ d.changeTime ⟨(0 : Fin 3).val + 1, h⟩ := fun _ ↦ le_rfl
    rw [d.cumExposureCdf_eq_on_step 0 (-1) 1 hlo hhi,
      logNormalStepCdf_eq_stdNormCdf hσ (d.shiftedTime_pos (-1) hlo),
      d.shiftedTime_apply, heq0_neg, hct0, hct1, linearLink_apply, hs0_eq]
    simp
  have hB2_neg : d.step4BootstrapCdf 0 (-1) 1 1 (d.changeTime 2) =
      stdNormCdf (Real.log (1 / 2 + Real.exp (-1))) := by
    dsimp [StepStressDesign.step4BootstrapCdf]
    rw [hsh_neg, linearLink_apply]
    change stdNormCdf ((Real.log (1 / 2 + Real.exp (-1)) - (0 + -1 * d.stress 0)) / 1) = _
    rw [hs0_eq]
    ring_nf
  have hB2_lt_G1_neg : d.step4BootstrapCdf 0 (-1) 1 1 (d.changeTime 2) <
      d.cumExposureCdf 0 (-1) 1 (d.changeTime 1) := by
    rw [hB2_neg, hG1_neg]
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hinv_e : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    exact strictMono_stdNormCdf (Real.log_neg (by positivity) (by linarith))
  have hG1_lt_G2_neg : d.cumExposureCdf 0 (-1) 1 (d.changeTime 1) <
      d.cumExposureCdf 0 (-1) 1 (d.changeTime 2) :=
    d.strictMonoOn_cumExposureCdf 0 (-1) hσ (by rw [hct1]; norm_num) (by rw [hct2]; norm_num)
      (by rw [hct1, hct2]; norm_num)
  refine ⟨hG2, hB2, ?_, hinv.1, hinv.2, hsrc_ne, hB2_lt_G1_neg, hG1_lt_G2_neg⟩
  rw [hG2, hB2]
  exact strictMono_stdNormCdf (by linarith)

/-- Clamped index in `Fin B` for the `p`-quantile order statistic of `B ≥ 1` sorted bootstrap
replicates (`⌊B * p⌋` clamped to `[0, B - 1]`). -/
def bootstrapOrderIndex (B : ℕ) (hB : 1 ≤ B) (p : ℝ) : Fin B :=
  ⟨min (Nat.floor ((B : ℝ) * p)) (B - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hB zero_lt_one)⟩

/-- Two-sided $100(1 - \alpha)\%$ percentile bootstrap confidence interval
$(\hat\theta_k^{*[B \alpha / 2]}, \hat\theta_k^{*[B (1 - \alpha / 2)]})$
(Section IV-B, eq. on line 352 of `StepStressCalvino.tex`). -/
def percentileBootstrapCI {B : ℕ} (θstar : Fin B → ℝ) (hB : 1 ≤ B) (α : ℝ) : ℝ × ℝ :=
  (θstar (bootstrapOrderIndex B hB (α / 2)), θstar (bootstrapOrderIndex B hB (1 - α / 2)))

/-- Endpoint ordering $\hat\theta_k^{*[B \alpha / 2]} \le \hat\theta_k^{*[B (1 - \alpha / 2)]}$
for monotone sorted bootstrap replicates `θstar` whenever `α ≤ 1`. -/
theorem percentileBootstrapCI_le {B : ℕ} {θstar : Fin B → ℝ} (hθ : Monotone θstar)
    (hB : 1 ≤ B) {α : ℝ} (hα1 : α ≤ 1) :
    (percentileBootstrapCI θstar hB α).1 ≤ (percentileBootstrapCI θstar hB α).2 := by
  refine hθ ?_
  rw [Fin.le_def]
  dsimp [bootstrapOrderIndex]
  exact min_le_min_right (B - 1)
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B)))

end Bootstrap

/-! ### Section VI: Lognormal Moment & Change-Time Quantile Calibrations -/

section Calibration

/-- Expected lifetime $\mathbb{E}[T_i] = \exp(\mu_i + \sigma^2 / 2)$ at stress level $x$ under
$\mu_i = \gamma_0 + \gamma_1 x$ (Section VI, `StepStressCalvino.tex:423-424`). -/
theorem integral_id_logNormalStepMeasure (γ₀ γ₁ σ x : ℝ) :
    ∫ t, t ∂logNormalStepMeasure γ₀ γ₁ σ x =
      Real.exp (linearLink γ₀ γ₁ x + σ ^ 2 / 2) := by
  rw [logNormalStepMeasure_def, TauCeti.Probability.integral_id_logNormalMeasure, coe_scaleSq]

/-- Lifetime variance $\mathrm{Var}(T_i) = (\exp(\sigma^2) - 1)\exp(2\mu_i + \sigma^2)$ at
stress level $x$ under $\mu_i = \gamma_0 + \gamma_1 x$ (Section VI, `StepStressCalvino.tex:424`). -/
theorem variance_id_logNormalStepMeasure (γ₀ γ₁ σ x : ℝ) :
    Var[id; logNormalStepMeasure γ₀ γ₁ σ x] =
      (Real.exp (σ ^ 2) - 1) * Real.exp (2 * linearLink γ₀ γ₁ x + σ ^ 2) := by
  rw [logNormalStepMeasure_def, TauCeti.Probability.variance_id_logNormalMeasure, coe_scaleSq]

/-- Lognormal scale parameter $\sigma = \sqrt{\log(1 + v / m^2)}$ recovered from target mean
$m > 0$ and variance $v > 0$ (Section VI, `StepStressCalvino.tex:424`). -/
def calibSigma (m v : ℝ) : ℝ :=
  √(Real.log (1 + v / m ^ 2))

/-- Lognormal location parameter $\mu = \log m - \sigma^2 / 2$ recovered from target mean
$m > 0$ and variance $v > 0$ (Section VI, `StepStressCalvino.tex:424`). -/
def calibMu (m v : ℝ) : ℝ :=
  Real.log m - calibSigma m v ^ 2 / 2

/-- Positivity of the calibrated scale parameter $\sigma = \sqrt{\log(1 + v / m^2)}$ for
`0 < m` and `0 < v`. -/
theorem calibSigma_pos {m v : ℝ} (hm : 0 < m) (hv : 0 < v) : 0 < calibSigma m v := by
  dsimp [calibSigma]
  refine Real.sqrt_pos.mpr (Real.log_pos ?_)
  have hvm : 0 < v / m ^ 2 := div_pos hv (sq_pos_of_pos hm)
  linarith

/-- Squared calibrated scale parameter $\sigma^2 = \log(1 + v / m^2)$ for `0 < m` and `0 < v`. -/
theorem calibSigma_sq {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    calibSigma m v ^ 2 = Real.log (1 + v / m ^ 2) := by
  dsimp [calibSigma]
  refine Real.sq_sqrt (Real.log_nonneg ?_)
  have hvm : 0 < v / m ^ 2 := div_pos hv (sq_pos_of_pos hm)
  linarith

/-- Moment inversion (mean): a lognormal distribution with parameters $(\mu, \sigma)$ from
`calibMu m v` and `calibSigma m v` has mean $m$ whenever `0 < m` and `0 < v`. -/
theorem integral_id_logNormalMeasure_calib {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    ∫ t, t ∂TauCeti.Probability.logNormalMeasure (calibMu m v)
        ⟨calibSigma m v ^ 2, sq_nonneg _⟩ = m := by
  have _ := calibSigma_pos hm hv
  rw [TauCeti.Probability.integral_id_logNormalMeasure (calibMu m v)
    ⟨calibSigma m v ^ 2, sq_nonneg _⟩]
  change Real.exp (calibMu m v + calibSigma m v ^ 2 / 2) = m
  dsimp [calibMu]
  have hlin : Real.log m - calibSigma m v ^ 2 / 2 + calibSigma m v ^ 2 / 2 = Real.log m := by ring
  rw [hlin, Real.exp_log hm]

/-- Moment inversion (variance): a lognormal distribution with parameters $(\mu, \sigma)$ from
`calibMu m v` and `calibSigma m v` has variance $v$ whenever `0 < m` and `0 < v`. -/
theorem variance_id_logNormalMeasure_calib {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Var[id; TauCeti.Probability.logNormalMeasure (calibMu m v)
        ⟨calibSigma m v ^ 2, sq_nonneg _⟩] = v := by
  rw [TauCeti.Probability.variance_id_logNormalMeasure (calibMu m v)
    ⟨calibSigma m v ^ 2, sq_nonneg _⟩]
  change (Real.exp (calibSigma m v ^ 2) - 1) * Real.exp (2 * calibMu m v + calibSigma m v ^ 2) = v
  have hsq : calibSigma m v ^ 2 = Real.log (1 + v / m ^ 2) := calibSigma_sq hm hv
  have h1vm : 0 < 1 + v / m ^ 2 := by positivity
  have hlin : 2 * calibMu m v + calibSigma m v ^ 2 = 2 * Real.log m := by
    dsimp [calibMu]
    ring
  rw [hlin, hsq, Real.exp_log h1vm,
    show (2 : ℝ) * Real.log m = ((2 : ℕ) : ℝ) * Real.log m by norm_num,
    Real.exp_nat_mul, Real.exp_log hm]
  have hm2 : m ^ 2 ≠ 0 := (sq_pos_of_pos hm).ne'
  field_simp
  ring

/-- **Change-time quantile calibration (`StepStressCalvino.tex:425`)**: given cumulative failure
probabilities $0 < p_1 < p_2 < 1$ (such as $p_1 = 0.20$ and $p_2 = 0.60$, giving $20\%$ failure
before $\tau_1$ and $40\%$ failure between $\tau_1$ and $\tau_2$), setting
$\tau_1 = \text{stepInverseCdf } d\ \gamma_0\ \gamma_1\ \sigma\ 0\ p_1$ and
$\tau_2 = \text{stepInverseCdf } d\ \gamma_0\ \gamma_1\ \sigma\ 1\ p_2$ calibrates the step
failure probabilities $G(\tau_1) = p_1$ and $G(\tau_2) - G(\tau_1) = p_2 - p_1$. -/
theorem cumExposureCdf_two_step_calibration (d : StepStressDesign 3) (γ₀ γ₁ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {p₁ p₂ : ℝ} (hp₁0 : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂1 : p₂ < 1)
    (hτ₁ : d.stepInverseCdf γ₀ γ₁ σ 0 p₁ = d.changeTime 1)
    (hτ₂ : d.stepInverseCdf γ₀ γ₁ σ 1 p₂ = d.changeTime 2) :
    d.cumExposureCdf γ₀ γ₁ σ (d.changeTime 1) = p₁ ∧
      d.cumExposureCdf γ₀ γ₁ σ (d.changeTime 2) -
        d.cumExposureCdf γ₀ γ₁ σ (d.changeTime 1) = p₂ - p₁ := by
  have hG1 : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime 1) = p₁ := by
    have hlo1 : d.changeTime 0 < d.changeTime 1 :=
      d.strictMono_changeTime (by decide : (0 : Fin 3) < 1)
    have hhi1 : ∀ (h : (0 : Fin 3).val + 1 < 3),
        d.changeTime 1 ≤ d.changeTime ⟨(0 : Fin 3).val + 1, h⟩ := fun _ ↦ le_rfl
    have h0 : d.changeTime 0 = 0 := d.changeTime_zero
    have hs0 : d.equivStartTime γ₁ 0 = 0 := d.equivStartTime_zero γ₁
    dsimp [StepStressDesign.stepInverseCdf] at hτ₁
    rw [h0, hs0, zero_sub, neg_zero, zero_add] at hτ₁
    rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hlo1 hhi1, d.shiftedTime_apply, h0, hs0,
      add_zero, sub_zero, ← hτ₁,
      logNormalStepCdf_eq_stdNormCdf hσ (Real.exp_pos _), stdNormCdf_eq_cdf_gaussianReal,
      Real.log_exp, add_sub_cancel_right, mul_div_cancel_left₀ _ hσ.ne',
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.quantile_gaussianReal_zero_one ⟨hp₁0, lt_trans hp₁₂ hp₂1⟩,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.erf_erfInv ⟨by linarith, by linarith⟩]
    ring_nf
  have hG2 : d.cumExposureCdf γ₀ γ₁ σ (d.changeTime 2) = p₂ := by
    have hlo2 : d.changeTime 1 < d.changeTime 2 :=
      d.strictMono_changeTime (by decide : (1 : Fin 3) < 2)
    have hhi2 : ∀ (h : (1 : Fin 3).val + 1 < 3),
        d.changeTime 2 ≤ d.changeTime ⟨(1 : Fin 3).val + 1, h⟩ := fun _ ↦ le_rfl
    dsimp [StepStressDesign.stepInverseCdf] at hτ₂
    rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ hlo2 hhi2, d.shiftedTime_apply, ← hτ₂]
    have hcancel :
        d.changeTime 1 - d.equivStartTime γ₁ 1 +
          Real.exp (σ * (gaussianReal 0 1).quantile p₂ + linearLink γ₀ γ₁ (d.stress 1)) +
          d.equivStartTime γ₁ 1 - d.changeTime 1 =
        Real.exp (σ * (gaussianReal 0 1).quantile p₂ + linearLink γ₀ γ₁ (d.stress 1)) := by ring
    rw [hcancel, logNormalStepCdf_eq_stdNormCdf hσ (Real.exp_pos _), stdNormCdf_eq_cdf_gaussianReal,
      Real.log_exp, add_sub_cancel_right, mul_div_cancel_left₀ _ hσ.ne',
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.quantile_gaussianReal_zero_one ⟨lt_trans hp₁0 hp₁₂, hp₂1⟩,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.erf_erfInv ⟨by linarith, by linarith⟩]
    ring_nf
  exact ⟨hG1, by linarith⟩

end Calibration

end Papers.arxiv_2005_06860
