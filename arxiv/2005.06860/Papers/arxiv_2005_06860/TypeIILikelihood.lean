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

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2005_06860.Model

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-II Censoring Likelihood, Score Equations, and Observed Fisher Information

Formalization of Section II-A (Section 2.1, Eqs. (6)–(11)) and Section II-B (Section 2.2,
Eqs. (12)–(13) and (17)–(22)) of Aida Calviño, *Inference for a Step-Stress Model With Type-II and
Progressive Type-II Censoring and Lognormally Distributed Lifetimes* (`arXiv:2005.06860v1`).

## Main declarations

- `Papers.arxiv_2005_06860.TypeIICensoredSample`, `Papers.arxiv_2005_06860.transformedTime`,
  `Papers.arxiv_2005_06860.stdResidual`, `Papers.arxiv_2005_06860.maxTransformedTime`,
  `Papers.arxiv_2005_06860.maxStdResidual`: Type-II censored sample (`1 ≤ r ≤ n`) with largest
  observed failure time $t_{(r)}$ pinned to the last failure in the last nonempty step, and
  standardized log-shifted residuals $z_{i,j}, z_{(r)}$.
- `Papers.arxiv_2005_06860.typeIILikelihood`, `Papers.arxiv_2005_06860.typeIILogLikelihood`,
  `Papers.arxiv_2005_06860.typeIILikelihood_pos`,
  `Papers.arxiv_2005_06860.log_typeIILikelihood`: likelihood (Eq. (6)), log-likelihood (Eq. (7)),
  positivity, and exact logarithmic relation.
- `Papers.arxiv_2005_06860.beta3`, `Papers.arxiv_2005_06860.beta2`,
  `Papers.arxiv_2005_06860.beta1`, `Papers.arxiv_2005_06860.stdNormHazard`,
  `Papers.arxiv_2005_06860.typeIIScoreGamma0`, `Papers.arxiv_2005_06860.typeIIScoreGamma1`,
  `Papers.arxiv_2005_06860.typeIIScoreSigma`, `Papers.arxiv_2005_06860.typeIIScoreVec`:
  first-order sensitivity terms, hazard $\phi/(1-\Phi)$, score vector (Eqs. (8)–(11)),
  `HasDerivAt` proofs, and complete-sample (`r = n`) score characterizations.
- `Papers.arxiv_2005_06860.beta5`, `Papers.arxiv_2005_06860.beta4`,
  `Papers.arxiv_2005_06860.typeIILogLikHessian`,
  `Papers.arxiv_2005_06860.typeIIObservedFisher`: second-order sensitivities, Hessian
  (Eqs. (17)–(22)), observed Fisher matrix (Eq. (13)), symmetry, and all nine second-order
  `HasDerivAt` proofs.
- `Papers.arxiv_2005_06860.beta5Source_ne_deriv_beta2`,
  `Papers.arxiv_2005_06860.typeIIObservedFisher_zero_zero_ne_hessian`: counterexamples to the two
  typographical discrepancies in Section II-B (Section 2.2).

## Source correspondence

Compiled source `StepStressCalvino.tex` (`arXiv:2005.06860v1`):
- Section II-A (Section 2.1, Eqs. (6)–(11)): `TypeIICensoredSample`, `typeIILikelihood`,
  `typeIILogLikelihood`, `log_typeIILikelihood`, `beta3`–`beta1`, `typeIIScore*`, first-order
  `HasDerivAt` theorems, and complete-sample score characterizations.
- Section II-B (Section 2.2, Eqs. (12)–(13) and (17)–(22)): `beta5`, `beta4`,
  `typeIILogLikHessian`, `typeIIObservedFisher`, symmetry theorems, and second-order `HasDerivAt`
  theorems.

## Formalization notes

1. Note 1 (`StepStressCalvino.tex`, Section II-B, line 202): $\beta_{i,j}^5$ writes
   $-(\beta_i^3)^2$ outside the fraction instead of inside the numerator
   (`beta5Source_ne_deriv_beta2`: `-2/3 ≠ 2/9`).
2. Note 2 (`StepStressCalvino.tex`, Section II-B, Eqs. (17)–(22) vs Eq. (13)): Eqs. (17)–(22)
   write $O_{ij} = \partial^2 l/\partial\theta_i\partial\theta_j$, omitting the minus sign in
   Eq. (13)'s definition $O_{ij} = -\partial^2 l/\partial\theta_i\partial\theta_j$
   (`typeIIObservedFisher_zero_zero_ne_hessian`: `1 ≠ -1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2005_06860

/-! ### Calculus helper lemmas -/

section CalculusHelpers

/-- Derivative of `u ↦ c / u` at `σ ≠ 0`. -/
private lemma hasDerivAt_const_div (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u) (-c / σ ^ 2) σ := by
  have hfun : (fun u : ℝ ↦ c / u) = fun u : ℝ ↦ c * u⁻¹ := funext fun u ↦ div_eq_mul_inv c u
  rw [hfun]; exact (((hasDerivAt_id' σ).inv hσ).const_mul c).congr_deriv (by ring)

/-- Derivative of a double finite sum `u ↦ ∑ i ∈ s, ∑ j ∈ t i, f i j u`. -/
private lemma hasDerivAt_double_sum {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (t : ∀ i, Finset (κ i)) (f : ∀ i, κ i → ℝ → ℝ) (f' : ∀ i, κ i → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t i, HasDerivAt (f i j) (f' i j) x) :
    HasDerivAt (fun u ↦ ∑ i ∈ s, ∑ j ∈ t i, f i j u) (∑ i ∈ s, ∑ j ∈ t i, f' i j) x := by
  convert HasDerivAt.sum fun i hi ↦ HasDerivAt.sum fun j hj ↦ hf i hi j hj using 1
  ext u; simp only [Finset.sum_apply]

/-- Derivative of a single finite sum `u ↦ ∑ i ∈ s, f i u`. -/
private lemma hasDerivAt_single_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) x := by
  convert HasDerivAt.sum fun i hi ↦ hf i hi using 1; ext u; simp only [Finset.sum_apply]

/-- Derivative of `u ↦ ∑ h ∈ (Finset.Iio i).attach, c h * Real.exp (u * Δ h)`. -/
private lemma hasDerivAt_Iio_exp_sum {m : ℕ} (i : Fin m)
    (c Δ : {x : Fin m // x ∈ Finset.Iio i} → ℝ) (γ₁ : ℝ) :
    HasDerivAt (fun g₁ ↦ ∑ h ∈ (Finset.Iio i).attach, c h * Real.exp (g₁ * Δ h))
      (∑ h ∈ (Finset.Iio i).attach, c h * Δ h * Real.exp (γ₁ * Δ h)) γ₁ := by
  refine hasDerivAt_single_sum (Finset.Iio i).attach _ _ γ₁ fun h _ ↦ ?_
  have hexp : HasDerivAt (fun g₁ ↦ Real.exp (g₁ * Δ h)) (Real.exp (γ₁ * Δ h) * Δ h) γ₁ :=
    (Real.hasDerivAt_exp _).comp γ₁ (by simpa using (hasDerivAt_id' γ₁).mul_const (Δ h))
  exact (hexp.const_mul (c h)).congr_deriv (by ring)

end CalculusHelpers

/-! ### Type-II censored step-stress sample and log-likelihood (Section 2.1) -/

section TypeIILikelihood

/-- Observed Type-II censored sample from an `m`-step accelerated life test design `d`:
`n` units placed on test, `1 ≤ r ≤ n` observed failures partitioned into step counts
`stepCount i` summing to `r`, strictly increasing failure times inside each step interval,
and last nonempty step `maxFailureStep` whose final failure is the largest observed failure time
`maxFailureTime` (coinciding with $t_{m, n_m}$ whenever `0 < stepCount ⟨m - 1, _⟩`, and pinned
to the true maximum observed failure even when $n_m = 0$). -/
structure TypeIICensoredSample {m : ℕ} (d : StepStressDesign m) where
  /-- Total number of test units `n`. -/
  n : ℕ
  /-- Number of observed failures `r`. -/
  r : ℕ
  /-- At least one failure is observed (`1 ≤ r`). -/
  hr_pos : 1 ≤ r
  /-- At most `n` failures are observed (`r ≤ n`). -/
  hr_le : r ≤ n
  /-- Number of failures `n_i` observed during stress step `i`. -/
  stepCount : Fin m → ℕ
  /-- Failure counts across all steps sum to `r`. -/
  sum_stepCount : ∑ i : Fin m, stepCount i = r
  /-- Observed failure times $t_{i,j}$ during step `i`. -/
  failureTime : (i : Fin m) → Fin (stepCount i) → ℝ
  /-- Lower step boundary $\tau_i < t_{i,j}$. -/
  changeTime_lt_failureTime :
    ∀ (i : Fin m) (j : Fin (stepCount i)), d.changeTime i < failureTime i j
  /-- Upper step boundary $t_{i,j} \le \tau_{i+1}$ for non-terminal steps. -/
  failureTime_le_changeTime : ∀ (i : Fin m) (j : Fin (stepCount i)) (h : i.val + 1 < m),
    failureTime i j ≤ d.changeTime ⟨i.val + 1, h⟩
  /-- Strict monotonicity of failure times within each step. -/
  strictMono_failureTime : ∀ (i : Fin m), StrictMono (failureTime i)
  /-- Last step containing at least one observed failure (holding $t_{(r)}$). -/
  maxFailureStep : Fin m
  /-- The step containing $t_{(r)}$ has at least one observed failure (`0 < n_{i^*}`). -/
  stepCount_maxFailureStep_pos : 0 < stepCount maxFailureStep
  /-- No failures occur in any step strictly after `maxFailureStep`. -/
  stepCount_eq_zero_of_gt : ∀ i : Fin m, maxFailureStep < i → stepCount i = 0

namespace TypeIICensoredSample

variable {m : ℕ} {d : StepStressDesign m} (s : TypeIICensoredSample d)

/-- Largest observed failure time $t_{(r)}$, defined as the last ordered failure time in
`s.maxFailureStep` (coinciding with $t_{m, n_m}$ whenever $n_m > 0$). -/
def maxFailureTime : ℝ :=
  s.failureTime s.maxFailureStep
    ⟨s.stepCount s.maxFailureStep - 1, Nat.sub_lt s.stepCount_maxFailureStep_pos zero_lt_one⟩

/-- Definitional unfolding of `maxFailureTime`. -/
theorem maxFailureTime_def :
    s.maxFailureTime = s.failureTime s.maxFailureStep
      ⟨s.stepCount s.maxFailureStep - 1,
        Nat.sub_lt s.stepCount_maxFailureStep_pos zero_lt_one⟩ := by
  unfold maxFailureTime; rfl

/-- Lower step boundary for the largest observed failure $t_{(r)}$. -/
theorem changeTime_lt_maxFailureTime : d.changeTime s.maxFailureStep < s.maxFailureTime :=
  s.changeTime_lt_failureTime s.maxFailureStep _

/-- Upper step boundary for $t_{(r)}$ when `maxFailureStep` is non-terminal. -/
theorem maxFailureTime_le_changeTime (h : s.maxFailureStep.val + 1 < m) :
    s.maxFailureTime ≤ d.changeTime ⟨s.maxFailureStep.val + 1, h⟩ :=
  s.failureTime_le_changeTime s.maxFailureStep _ h

/-- Uniqueness of `maxFailureStep` as the last step with a positive failure count. -/
theorem maxFailureStep_unique {i : Fin m} (hpos : 0 < s.stepCount i)
    (hgt : ∀ k : Fin m, i < k → s.stepCount k = 0) : i = s.maxFailureStep := by
  apply le_antisymm
  · by_contra h
    push Not at h
    exact hpos.ne' (s.stepCount_eq_zero_of_gt i h)
  · by_contra h
    push Not at h
    exact s.stepCount_maxFailureStep_pos.ne' (hgt s.maxFailureStep h)

/-- When the final step has at least one failure, `maxFailureStep` is the final step. -/
theorem maxFailureStep_eq_last (hlast : 0 < s.stepCount ⟨m - 1, Nat.sub_lt d.hm zero_lt_one⟩) :
    s.maxFailureStep = ⟨m - 1, Nat.sub_lt d.hm zero_lt_one⟩ :=
  (s.maxFailureStep_unique hlast fun k hk ↦ by
    exfalso; have := k.isLt; simp [Fin.lt_def] at hk; omega).symm

/-- When the final step has at least one failure, `maxFailureTime` equals $t_{m, n_m}$. -/
theorem maxFailureTime_eq_last (hlast : 0 < s.stepCount ⟨m - 1, Nat.sub_lt d.hm zero_lt_one⟩) :
    s.maxFailureTime = s.failureTime ⟨m - 1, Nat.sub_lt d.hm zero_lt_one⟩
      ⟨s.stepCount ⟨m - 1, Nat.sub_lt d.hm zero_lt_one⟩ - 1, Nat.sub_lt hlast zero_lt_one⟩ := by
  have hstep := s.maxFailureStep_eq_last hlast
  rcases s with ⟨n, r, hr_pos, hr_le, stepCount, sum_stepCount, failureTime,
    changeTime_lt_failureTime, failureTime_le_changeTime, strictMono_failureTime,
    maxFailureStep, stepCount_maxFailureStep_pos, stepCount_eq_zero_of_gt⟩
  dsimp only at hstep hlast ⊢
  subst hstep
  rfl

/-- Every observed failure time is bounded above by `s.maxFailureTime`. -/
theorem failureTime_le_maxFailureTime (i : Fin m) (j : Fin (s.stepCount i)) :
    s.failureTime i j ≤ s.maxFailureTime := by
  rcases lt_trichotomy i s.maxFailureStep with hlt | rfl | hgt
  · have hi1 : i.val + 1 < m := Nat.lt_of_le_of_lt hlt s.maxFailureStep.isLt
    have h1 := s.failureTime_le_changeTime i j hi1
    have h2 : d.changeTime ⟨i.val + 1, hi1⟩ ≤ d.changeTime s.maxFailureStep :=
      d.strictMono_changeTime.monotone (Fin.le_def.mpr hlt)
    exact le_trans (le_trans h1 h2) s.changeTime_lt_maxFailureTime.le
  · refine (s.strictMono_failureTime s.maxFailureStep).monotone ?_
    rw [Fin.le_def]
    exact Nat.le_sub_one_of_lt j.isLt
  · have h0 := s.stepCount_eq_zero_of_gt i hgt
    have hj := j.isLt
    omega

/-- Strict positivity of every observed failure time `0 < t_{i,j}`. -/
theorem failureTime_pos (i : Fin m) (j : Fin (s.stepCount i)) : 0 < s.failureTime i j :=
  lt_of_le_of_lt (d.changeTime_nonneg i) (s.changeTime_lt_failureTime i j)
/-- Strict positivity of the largest observed failure time `0 < t_{(r)}`. -/
theorem maxFailureTime_pos : 0 < s.maxFailureTime :=
  lt_of_le_of_lt (d.changeTime_nonneg s.maxFailureStep) s.changeTime_lt_maxFailureTime
/-- Strict positivity of the shifted effective time $t_{i,j} + s_{i-1} - \tau_{i-1}$. -/
theorem shiftedTime_failureTime_pos (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    0 < d.shiftedTime γ₁ i (s.failureTime i j) :=
  d.shiftedTime_pos γ₁ (s.changeTime_lt_failureTime i j)
/-- Strict positivity of the shifted effective time $t_{(r)} + s_{i^*-1} - \tau_{i^*-1}$. -/
theorem shiftedTime_maxFailureTime_pos (γ₁ : ℝ) :
    0 < d.shiftedTime γ₁ s.maxFailureStep s.maxFailureTime :=
  d.shiftedTime_pos γ₁ s.changeTime_lt_maxFailureTime

end TypeIICensoredSample

variable {m : ℕ} (d : StepStressDesign m) (s : TypeIICensoredSample d)

/-- Log-transformed shifted failure time $t'_{i,j} = \log(t_{i,j} + s_{i-1} - \tau_{i-1})$
(Section II-A, Eq. (7) display). -/
def transformedTime (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  Real.log (d.shiftedTime γ₁ i (s.failureTime i j))
/-- Standardized residual $z_{i,j} = (t'_{i,j} - (\gamma_0 + \gamma_1 x_i)) / \sigma$
(Section II-A, Eq. (7) display). -/
def stdResidual (γ₀ γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  (transformedTime d s γ₁ i j - linearLink γ₀ γ₁ (d.stress i)) / σ
/-- Log-transformed shifted time $t'_{(r)}$ at the largest observed failure $t_{(r)}$. -/
def maxTransformedTime (γ₁ : ℝ) : ℝ :=
  Real.log (d.shiftedTime γ₁ s.maxFailureStep s.maxFailureTime)
/-- Standardized residual $z_{(r)}$ at the largest observed failure $t_{(r)}$. -/
def maxStdResidual (γ₀ γ₁ σ : ℝ) : ℝ :=
  (maxTransformedTime d s γ₁ - linearLink γ₀ γ₁ (d.stress s.maxFailureStep)) / σ
/-- Type-II censored likelihood function $L(\gamma_0, \gamma_1, \sigma)$ (Eq. (6)). -/
def typeIILikelihood (γ₀ γ₁ σ : ℝ) : ℝ :=
  ((s.n.factorial : ℝ) / ((s.n - s.r).factorial : ℝ)) *
    (∏ i : Fin m, ∏ j : Fin (s.stepCount i), d.cumExposurePdf γ₀ γ₁ σ (s.failureTime i j)) *
    (1 - d.cumExposureCdf γ₀ γ₁ σ s.maxFailureTime) ^ (s.n - s.r)
/-- Type-II censored log-likelihood function $l(\gamma_0, \gamma_1, \sigma)$ (Eq. (7)). -/
def typeIILogLikelihood (γ₀ γ₁ σ : ℝ) : ℝ :=
  -(s.r : ℝ) * Real.log σ -
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (stdResidual d s γ₀ γ₁ σ i j) ^ 2 -
    (∑ i : Fin m, ∑ j : Fin (s.stepCount i), transformedTime d s γ₁ i j) +
    ((s.n - s.r : ℕ) : ℝ) * Real.log (1 - stdNormCdf (maxStdResidual d s γ₀ γ₁ σ))

@[simp]
theorem transformedTime_apply (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    transformedTime d s γ₁ i j = Real.log (d.shiftedTime γ₁ i (s.failureTime i j)) := by
  unfold transformedTime; rfl

@[simp]
theorem stdResidual_apply (γ₀ γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    stdResidual d s γ₀ γ₁ σ i j =
      (transformedTime d s γ₁ i j - linearLink γ₀ γ₁ (d.stress i)) / σ := by
  unfold stdResidual; rfl

theorem typeIILikelihood_def (γ₀ γ₁ σ : ℝ) :
    typeIILikelihood d s γ₀ γ₁ σ =
      ((s.n.factorial : ℝ) / ((s.n - s.r).factorial : ℝ)) *
        (∏ i : Fin m, ∏ j : Fin (s.stepCount i), d.cumExposurePdf γ₀ γ₁ σ (s.failureTime i j)) *
        (1 - d.cumExposureCdf γ₀ γ₁ σ s.maxFailureTime) ^ (s.n - s.r) := by
  unfold typeIILikelihood; rfl

private lemma prod_cumExposurePdf_pos (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < ∏ i : Fin m, ∏ j : Fin (s.stepCount i),
      d.cumExposurePdf γ₀ γ₁ σ (s.failureTime i j) :=
  Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
    d.cumExposurePdf_pos γ₀ γ₁ hσ (s.failureTime_pos i j)

/-- Strict positivity of the Type-II censored likelihood `0 < L(γ₀, γ₁, σ)` when `0 < σ`. -/
theorem typeIILikelihood_pos (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < typeIILikelihood d s γ₀ γ₁ σ := by
  rw [typeIILikelihood]
  have hfac : 0 < (s.n.factorial : ℝ) / ((s.n - s.r).factorial : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hprod := prod_cumExposurePdf_pos d s γ₀ γ₁ hσ
  have hsurv : 0 < (1 - d.cumExposureCdf γ₀ γ₁ σ s.maxFailureTime) ^ (s.n - s.r) :=
    pow_pos (sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ s.maxFailureTime)) _
  positivity

/-- Exact logarithmic relation between `typeIILikelihood` (Eq. (6)) and
`typeIILogLikelihood` (Eq. (7)) up to the parameter-independent constants
$\log(n!/(n-r)!)$ and $-r \log \sqrt{2\pi}$. -/
theorem log_typeIILikelihood (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (typeIILikelihood d s γ₀ γ₁ σ) =
      Real.log ((s.n.factorial : ℝ) / ((s.n - s.r).factorial : ℝ)) -
        (s.r : ℝ) * Real.log (√(2 * π)) + typeIILogLikelihood d s γ₀ γ₁ σ := by
  have hfac : 0 < (s.n.factorial : ℝ) / ((s.n - s.r).factorial : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hprod_pos := prod_cumExposurePdf_pos d s γ₀ γ₁ hσ
  have hsurv_pos : 0 < (1 - d.cumExposureCdf γ₀ γ₁ σ s.maxFailureTime) ^ (s.n - s.r) :=
    pow_pos (sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ s.maxFailureTime)) _
  rw [typeIILikelihood, Real.log_mul (mul_pos hfac hprod_pos).ne' hsurv_pos.ne',
    Real.log_mul hfac.ne' hprod_pos.ne', Real.log_pow, Real.log_prod]
  · have hterm : ∀ i : Fin m,
        Real.log (∏ j : Fin (s.stepCount i), d.cumExposurePdf γ₀ γ₁ σ (s.failureTime i j)) =
          ∑ j : Fin (s.stepCount i), (-Real.log σ - Real.log (√(2 * π)) -
            transformedTime d s γ₁ i j - (1 / 2 : ℝ) * (stdResidual d s γ₀ γ₁ σ i j) ^ 2) := by
      intro i; rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hshift := s.shiftedTime_failureTime_pos γ₁ i j
        have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
        rw [d.cumExposurePdf_eq_on_step γ₀ γ₁ σ (s.changeTime_lt_failureTime i j)
            (s.failureTime_le_changeTime i j),
          logNormalStepPdf_eq_stdNormPdf hσ hshift, stdNormPdf_eq]
        change Real.log ((σ * d.shiftedTime γ₁ i (s.failureTime i j))⁻¹ *
          ((√(2 * π))⁻¹ * Real.exp (-(stdResidual d s γ₀ γ₁ σ i j) ^ 2 / 2))) = _
        rw [Real.log_mul (inv_ne_zero (mul_pos hσ hshift).ne')
            (mul_pos (inv_pos.mpr hsqrt_pos) (Real.exp_pos _)).ne',
          Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne',
          Real.log_inv, Real.log_inv, Real.log_mul hσ.ne' hshift.ne', Real.log_exp, transformedTime]
        ring
      · intro j _; exact (d.cumExposurePdf_pos γ₀ γ₁ hσ (s.failureTime_pos i j)).ne'
    have hsum_r : ∑ i : Fin m, (s.stepCount i : ℝ) = s.r := by exact_mod_cast s.sum_stepCount
    have hcdf_max : d.cumExposureCdf γ₀ γ₁ σ s.maxFailureTime =
        stdNormCdf (maxStdResidual d s γ₀ γ₁ σ) := by
      rw [d.cumExposureCdf_eq_on_step γ₀ γ₁ σ s.changeTime_lt_maxFailureTime
          s.maxFailureTime_le_changeTime,
        logNormalStepCdf_eq_stdNormCdf hσ (s.shiftedTime_maxFailureTime_pos γ₁)]; rfl
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hcdf_max, typeIILogLikelihood]
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_r]; ring
  · intro i _; exact (Finset.prod_pos fun j _ ↦
      d.cumExposurePdf_pos γ₀ γ₁ hσ (s.failureTime_pos i j)).ne'

/-! ### First-order sensitivity terms, hazard rate, and score equations (Eqs. (8)–(11)) -/

/-- First derivative $\beta_i^3 = \partial s_{i-1} / \partial \gamma_1$
(Section II-A, Eqs. (8)–(10) display). -/
def beta3 (γ₁ : ℝ) (i : Fin m) : ℝ :=
  ∑ h ∈ (Finset.Iio i).attach,
    (d.changeTime ⟨h.1.val + 1,
      Nat.lt_of_le_of_lt (Fin.lt_def.mp (Finset.mem_Iio.mp h.property)) i.isLt⟩ -
      d.changeTime h.1) * (d.stress i - d.stress h.1) *
      Real.exp (γ₁ * (d.stress i - d.stress h.1))

/-- First derivative $\beta_{i,j}^2 = \partial t'_{i,j} / \partial \gamma_1$ (Eq. (9)). -/
def beta2 (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  beta3 d γ₁ i / d.shiftedTime γ₁ i (s.failureTime i j)
/-- First derivative $\beta_{i,j}^1 = \partial z_{i,j} / \partial \gamma_1$ (Eq. (9)). -/
def beta1 (γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  (beta2 d s γ₁ i j - d.stress i) / σ
/-- First derivative $\beta_{(r)}^2 = \partial t'_{(r)} / \partial \gamma_1$ at $t_{(r)}$. -/
def maxBeta2 (γ₁ : ℝ) : ℝ :=
  beta3 d γ₁ s.maxFailureStep / d.shiftedTime γ₁ s.maxFailureStep s.maxFailureTime
/-- First derivative $\beta_{(r)}^1 = \partial z_{(r)} / \partial \gamma_1$ at $t_{(r)}$. -/
def maxBeta1 (γ₁ σ : ℝ) : ℝ :=
  (maxBeta2 d s γ₁ - d.stress s.maxFailureStep) / σ
/-- Standard normal hazard rate $\lambda(z) = \phi(z) / (1 - \Phi(z))$. -/
def stdNormHazard (z : ℝ) : ℝ :=
  stdNormPdf z / (1 - stdNormCdf z)

theorem stdNormHazard_apply (z : ℝ) : stdNormHazard z = stdNormPdf z / (1 - stdNormCdf z) := by
  unfold stdNormHazard; rfl

/-- Derivative of the standard normal hazard rate: $\lambda'(z) = -\lambda(z)(z - \lambda(z))$. -/
theorem hasDerivAt_stdNormHazard (z : ℝ) :
    HasDerivAt stdNormHazard (-stdNormHazard z * (z - stdNormHazard z)) z := by
  have hden : 1 - stdNormCdf z ≠ 0 := (sub_pos.mpr (stdNormCdf_lt_one z)).ne'
  refine ((hasDerivAt_stdNormPdf z).div ((hasDerivAt_stdNormCdf z).const_sub 1) hden).congr_deriv ?_
  rw [stdNormHazard]; field_simp [hden]; ring

/-- Chain-rule derivative $\frac{d}{du} \log(1 - \Phi(z(u))) = -\lambda(z(u)) z'(u)$. -/
private lemma hasDerivAt_log_one_sub_stdNormCdf {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x ↦ Real.log (1 - stdNormCdf (f x))) (-stdNormHazard (f u) * f') u := by
  have h1 : HasDerivAt (fun x ↦ 1 - stdNormCdf (f x)) (-stdNormPdf (f u) * f') u :=
    (((hasDerivAt_stdNormCdf (f u)).comp u hf).const_sub 1).congr_deriv (by ring)
  have hpos : 0 < 1 - stdNormCdf (f u) := sub_pos.mpr (stdNormCdf_lt_one (f u))
  refine (h1.log hpos.ne').congr_deriv ?_; rw [stdNormHazard]; field_simp [hpos.ne']

/-- Derivative of $\gamma_1 \mapsto s_{i-1}(\gamma_1)$ equals $\beta_i^3$. -/
theorem hasDerivAt_equivStartTime (γ₁ : ℝ) (i : Fin m) :
    HasDerivAt (fun g₁ ↦ d.equivStartTime g₁ i) (beta3 d γ₁ i) γ₁ := by
  have hfun : (fun g₁ ↦ d.equivStartTime g₁ i) = fun g₁ ↦ ∑ h ∈ (Finset.Iio i).attach,
      (d.changeTime ⟨h.1.val + 1,
        Nat.lt_of_le_of_lt (Fin.lt_def.mp (Finset.mem_Iio.mp h.property)) i.isLt⟩ -
        d.changeTime h.1) * Real.exp (g₁ * (d.stress i - d.stress h.1)) :=
    funext fun g₁ ↦ d.equivStartTime_def g₁ i
  rw [hfun, beta3]; exact hasDerivAt_Iio_exp_sum i _ _ γ₁

/-- Helper: derivative of $\gamma_1 \mapsto t + s_{i-1}(\gamma_1) - \tau_{i-1}$. -/
private lemma hasDerivAt_shiftedTime_gamma1 (γ₁ : ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun g₁ ↦ d.shiftedTime g₁ i t) (beta3 d γ₁ i) γ₁ := by
  have hfun : (fun g₁ ↦ d.shiftedTime g₁ i t) =
      fun g₁ ↦ t + d.equivStartTime g₁ i - d.changeTime i :=
    funext fun g₁ ↦ d.shiftedTime_apply g₁ i t
  rw [hfun]; simpa using ((hasDerivAt_equivStartTime d γ₁ i).const_add t).sub_const (d.changeTime i)

/-- Helper: derivative of $\gamma_0 \mapsto (t' - (\gamma_0 + \gamma_1 x)) / \sigma$. -/
private lemma hasDerivAt_zQuot_gamma0 (t' γ₀ γ₁ x σ : ℝ) :
    HasDerivAt (fun g₀ ↦ (t' - linearLink g₀ γ₁ x) / σ) (-1 / σ) γ₀ := by
  have hfun : (fun g₀ ↦ (t' - linearLink g₀ γ₁ x) / σ) = fun g₀ ↦ (t' - (g₀ + γ₁ * x)) / σ := by
    ext g₀; simp
  rw [hfun]
  exact (((by simpa using (hasDerivAt_id' γ₀).add_const (γ₁ * x) :
    HasDerivAt (fun g₀ ↦ g₀ + γ₁ * x) 1 γ₀).const_sub t').div_const σ).congr_deriv (by ring)

/-- Helper: derivative of $\gamma_1 \mapsto (t'(\gamma_1) - (\gamma_0 + \gamma_1 x)) / \sigma$. -/
private lemma hasDerivAt_zQuot_gamma1 {t' : ℝ → ℝ} {t'' γ₀ γ₁ x σ : ℝ}
    (ht' : HasDerivAt t' t'' γ₁) :
    HasDerivAt (fun g₁ ↦ (t' g₁ - linearLink γ₀ g₁ x) / σ) ((t'' - x) / σ) γ₁ := by
  have hfun : (fun g₁ ↦ (t' g₁ - linearLink γ₀ g₁ x) / σ) =
      fun g₁ ↦ (t' g₁ - (γ₀ + g₁ * x)) / σ := by ext g₁; simp
  rw [hfun]
  exact (ht'.sub (by simpa using ((hasDerivAt_id' γ₁).mul_const x).const_add γ₀ :
    HasDerivAt (fun g₁ ↦ γ₀ + g₁ * x) x γ₁)).div_const σ

/-- Derivative of $\gamma_1 \mapsto t'_{i,j}(\gamma_1)$ equals $\beta_{i,j}^2$. -/
theorem hasDerivAt_transformedTime_gamma1 (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun g₁ ↦ transformedTime d s g₁ i j) (beta2 d s γ₁ i j) γ₁ :=
  (hasDerivAt_shiftedTime_gamma1 d γ₁ i _).log (s.shiftedTime_failureTime_pos γ₁ i j).ne'

/-- Derivative of $\gamma_1 \mapsto t'_{(r)}(\gamma_1)$ equals $\beta_{(r)}^2$. -/
theorem hasDerivAt_maxTransformedTime_gamma1 (γ₁ : ℝ) :
    HasDerivAt (fun g₁ ↦ maxTransformedTime d s g₁) (maxBeta2 d s γ₁) γ₁ :=
  (hasDerivAt_shiftedTime_gamma1 d γ₁ _ _).log (s.shiftedTime_maxFailureTime_pos γ₁).ne'

/-- Derivative of $\gamma_0 \mapsto z_{i,j}(\gamma_0, \gamma_1, \sigma)$ equals $-1/\sigma$. -/
theorem hasDerivAt_stdResidual_gamma0 (γ₀ γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun g₀ ↦ stdResidual d s g₀ γ₁ σ i j) (-1 / σ) γ₀ :=
  hasDerivAt_zQuot_gamma0 _ γ₀ γ₁ _ σ
/-- Derivative of $\gamma_0 \mapsto z_{(r)}(\gamma_0, \gamma_1, \sigma)$ equals $-1/\sigma$. -/
theorem hasDerivAt_maxStdResidual_gamma0 (γ₀ γ₁ σ : ℝ) :
    HasDerivAt (fun g₀ ↦ maxStdResidual d s g₀ γ₁ σ) (-1 / σ) γ₀ :=
  hasDerivAt_zQuot_gamma0 _ γ₀ γ₁ _ σ
/-- Derivative of $\gamma_1 \mapsto z_{i,j}(\gamma_0, \gamma_1, \sigma)$ equals $\beta_{i,j}^1$. -/
theorem hasDerivAt_stdResidual_gamma1 (γ₀ γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun g₁ ↦ stdResidual d s γ₀ g₁ σ i j) (beta1 d s γ₁ σ i j) γ₁ :=
  hasDerivAt_zQuot_gamma1 (hasDerivAt_transformedTime_gamma1 d s γ₁ i j)
/-- Derivative of $\gamma_1 \mapsto z_{(r)}(\gamma_0, \gamma_1, \sigma)$ equals $\beta_{(r)}^1$. -/
theorem hasDerivAt_maxStdResidual_gamma1 (γ₀ γ₁ σ : ℝ) :
    HasDerivAt (fun g₁ ↦ maxStdResidual d s γ₀ g₁ σ) (maxBeta1 d s γ₁ σ) γ₁ :=
  hasDerivAt_zQuot_gamma1 (hasDerivAt_maxTransformedTime_gamma1 d s γ₁)
/-- Derivative of $\sigma \mapsto z_{i,j}(\gamma_0, \gamma_1, \sigma)$ equals $-z_{i,j}/\sigma$. -/
theorem hasDerivAt_stdResidual_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun u ↦ stdResidual d s γ₀ γ₁ u i j) (-stdResidual d s γ₀ γ₁ σ i j / σ) σ :=
  (hasDerivAt_const_div _ hσ).congr_deriv (by rw [stdResidual]; ring)
/-- Derivative of $\sigma \mapsto z_{(r)}(\gamma_0, \gamma_1, \sigma)$ equals $-z_{(r)}/\sigma$. -/
theorem hasDerivAt_maxStdResidual_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ maxStdResidual d s γ₀ γ₁ u) (-maxStdResidual d s γ₀ γ₁ σ / σ) σ :=
  (hasDerivAt_const_div _ hσ).congr_deriv (by rw [maxStdResidual]; ring)

/-- Score component $\partial l(\bm\theta) / \partial \gamma_0$ (Eq. (8)). -/
def typeIIScoreGamma0 (γ₀ γ₁ σ : ℝ) : ℝ :=
  (1 / σ) * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), stdResidual d s γ₀ γ₁ σ i j +
    ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))
/-- Score component $\partial l(\bm\theta) / \partial \gamma_1$ (Eq. (9)). -/
def typeIIScoreGamma1 (γ₀ γ₁ σ : ℝ) : ℝ :=
  -(∑ i : Fin m, ∑ j : Fin (s.stepCount i), stdResidual d s γ₀ γ₁ σ i j * beta1 d s γ₁ σ i j) -
    (∑ i : Fin m, ∑ j : Fin (s.stepCount i), beta2 d s γ₁ i j) -
    ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) * maxBeta1 d s γ₁ σ
/-- Score component $\partial l(\bm\theta) / \partial \sigma$ (Eq. (10)). -/
def typeIIScoreSigma (γ₀ γ₁ σ : ℝ) : ℝ :=
  (1 / σ) * (-(s.r : ℝ) +
    ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (stdResidual d s γ₀ γ₁ σ i j) ^ 2 +
    ((s.n - s.r : ℕ) : ℝ) * maxStdResidual d s γ₀ γ₁ σ *
      stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))
/-- Score vector $\nabla l(\bm\theta) \in \mathbb{R}^3$ (Eq. (11)). -/
def typeIIScoreVec (γ₀ γ₁ σ : ℝ) : Fin 3 → ℝ :=
  ![typeIIScoreGamma0 d s γ₀ γ₁ σ, typeIIScoreGamma1 d s γ₀ γ₁ σ, typeIIScoreSigma d s γ₀ γ₁ σ]

/-- Helper: derivative of `u ↦ c₀ u - (1/2) * ∑ z(u)^2 - ∑ t'(u) + (n - r) * log(1 - Φ(zMax(u)))`
along any smooth parameter direction. -/
private lemma hasDerivAt_logLik_of_param {c₀ : ℝ → ℝ} {c₀' : ℝ}
    {z : ∀ i, Fin (s.stepCount i) → ℝ → ℝ} {z' : ∀ i, Fin (s.stepCount i) → ℝ}
    {t : ∀ i, Fin (s.stepCount i) → ℝ → ℝ} {t' : ∀ i, Fin (s.stepCount i) → ℝ}
    {zMax : ℝ → ℝ} {zMax' u : ℝ} (hc : HasDerivAt c₀ c₀' u)
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) u) (ht : ∀ i j, HasDerivAt (t i j) (t' i j) u)
    (hzmax : HasDerivAt zMax zMax' u) :
    HasDerivAt (fun x ↦ c₀ x - (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (z i j x) ^ 2 -
      (∑ i : Fin m, ∑ j : Fin (s.stepCount i), t i j x) +
      ((s.n - s.r : ℕ) : ℝ) * Real.log (1 - stdNormCdf (zMax x)))
      (c₀' - (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), 2 * z i j u * z' i j -
        (∑ i : Fin m, ∑ j : Fin (s.stepCount i), t' i j) +
        ((s.n - s.r : ℕ) : ℝ) * (-stdNormHazard (zMax u) * zMax')) u := by
  have hsq := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ)
    (fun i j x ↦ (z i j x) ^ 2) (fun i j ↦ 2 * z i j u * z' i j) u
    fun i _ j _ ↦ ((hz i j).pow 2).congr_deriv (by norm_num)
  have hts := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ) t t' u fun i _ j _ ↦ ht i j
  exact ((hc.sub (hsq.const_mul (1 / 2 : ℝ))).sub hts).add
    ((hasDerivAt_log_one_sub_stdNormCdf hzmax).const_mul ((s.n - s.r : ℕ) : ℝ))

/-- Partial derivative of `typeIILogLikelihood` w.r.t. $\gamma_0$ equals `typeIIScoreGamma0`
(Eq. (8)). -/
theorem hasDerivAt_typeIILogLikelihood_gamma0 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₀ ↦ typeIILogLikelihood d s g₀ γ₁ σ) (typeIIScoreGamma0 d s γ₀ γ₁ σ) γ₀ := by
  refine (hasDerivAt_logLik_of_param d s (hasDerivAt_const γ₀ _)
    (hasDerivAt_stdResidual_gamma0 d s γ₀ γ₁ σ) (fun i j ↦ hasDerivAt_const γ₀ _)
    (hasDerivAt_maxStdResidual_gamma0 d s γ₀ γ₁ σ)).congr_deriv ?_
  rw [typeIIScoreGamma0]
  have hterm : ∀ i j, 2 * stdResidual d s γ₀ γ₁ σ i j * (-1 / σ) =
      (-2 / σ) * stdResidual d s γ₀ γ₁ σ i j := fun i j ↦ by ring
  simp_rw [hterm, Finset.sum_const_zero, ← Finset.mul_sum]; field_simp; ring

/-- Partial derivative of `typeIILogLikelihood` w.r.t. $\gamma_1$ equals `typeIIScoreGamma1`
(Eq. (9)). -/
theorem hasDerivAt_typeIILogLikelihood_gamma1 (γ₀ γ₁ σ : ℝ) :
    HasDerivAt (fun g₁ ↦ typeIILogLikelihood d s γ₀ g₁ σ) (typeIIScoreGamma1 d s γ₀ γ₁ σ) γ₁ := by
  refine (hasDerivAt_logLik_of_param d s (hasDerivAt_const γ₁ _)
    (hasDerivAt_stdResidual_gamma1 d s γ₀ γ₁ σ) (hasDerivAt_transformedTime_gamma1 d s γ₁)
    (hasDerivAt_maxStdResidual_gamma1 d s γ₀ γ₁ σ)).congr_deriv ?_
  rw [typeIIScoreGamma1]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring

/-- Partial derivative of `typeIILogLikelihood` w.r.t. $\sigma$ equals `typeIIScoreSigma`
(Eq. (10)). -/
theorem hasDerivAt_typeIILogLikelihood_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun u ↦ typeIILogLikelihood d s γ₀ γ₁ u) (typeIIScoreSigma d s γ₀ γ₁ σ) σ := by
  have hne : σ ≠ 0 := hσ.ne'
  refine (hasDerivAt_logLik_of_param d s ((Real.hasDerivAt_log hne).const_mul (-(s.r : ℝ)))
    (hasDerivAt_stdResidual_sigma d s γ₀ γ₁ hne) (fun i j ↦ hasDerivAt_const σ _)
    (hasDerivAt_maxStdResidual_sigma d s γ₀ γ₁ hne)).congr_deriv ?_
  rw [typeIIScoreSigma]
  have hterm : ∀ i j, 2 * stdResidual d s γ₀ γ₁ σ i j * (-stdResidual d s γ₀ γ₁ σ i j / σ) =
      (-2 / σ) * (stdResidual d s γ₀ γ₁ σ i j) ^ 2 := fun i j ↦ by ring
  simp_rw [hterm, Finset.sum_const_zero, ← Finset.mul_sum]; field_simp; ring

/-- Complete-sample (`s.r = s.n`) characterization of the $\gamma_0$ score equation (Eq. (11)). -/
theorem complete_sample_scoreGamma0_eq_zero_iff (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hrn : s.r = s.n) :
    typeIIScoreGamma0 d s γ₀ γ₁ σ = 0 ↔
      ∑ i : Fin m, ∑ j : Fin (s.stepCount i), stdResidual d s γ₀ γ₁ σ i j = 0 := by
  have hsub : ((s.n - s.r : ℕ) : ℝ) = 0 := by simp [hrn]
  rw [typeIIScoreGamma0, hsub, zero_mul, add_zero, mul_eq_zero, one_div, inv_eq_zero]
  simp [hσ.ne']

/-- Complete-sample (`s.r = s.n`) characterization of the $\sigma$ score equation (Eq. (11)). -/
theorem complete_sample_scoreSigma_eq_zero_iff (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hrn : s.r = s.n) :
    typeIIScoreSigma d s γ₀ γ₁ σ = 0 ↔
      ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (stdResidual d s γ₀ γ₁ σ i j) ^ 2 = (s.r : ℝ) := by
  have hsub : ((s.n - s.r : ℕ) : ℝ) = 0 := by simp [hrn]
  rw [typeIIScoreSigma, hsub, zero_mul, zero_mul, add_zero, mul_eq_zero, one_div, inv_eq_zero]
  simp only [hσ.ne', false_or]; constructor <;> intro h <;> linarith

/-! ### Hessian and observed Fisher information matrix (Eq. (13), Eqs. (17)–(22)) -/

/-- Derivative $\partial \beta_i^3 / \partial \gamma_1$. -/
def beta3Deriv (γ₁ : ℝ) (i : Fin m) : ℝ :=
  ∑ h ∈ (Finset.Iio i).attach,
    (d.changeTime ⟨h.1.val + 1,
      Nat.lt_of_le_of_lt (Fin.lt_def.mp (Finset.mem_Iio.mp h.property)) i.isLt⟩ -
      d.changeTime h.1) * (d.stress i - d.stress h.1) ^ 2 *
      Real.exp (γ₁ * (d.stress i - d.stress h.1))

/-- Second derivative $\beta_{i,j}^5 = \partial \beta_{i,j}^2 / \partial \gamma_1$
(corrected quotient-rule numerator for Section 2.2, line 202). -/
def beta5 (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  (d.shiftedTime γ₁ i (s.failureTime i j) * beta3Deriv d γ₁ i - (beta3 d γ₁ i) ^ 2) /
    (d.shiftedTime γ₁ i (s.failureTime i j)) ^ 2
/-- Second derivative $\beta_{i,j}^4 = \partial \beta_{i,j}^1 / \partial \gamma_1 =
\beta_{i,j}^5 / \sigma$ (Section 2.2, line 201). -/
def beta4 (γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  beta5 d s γ₁ i j / σ
/-- Second derivative $\beta_{(r)}^5 = \partial \beta_{(r)}^2 / \partial \gamma_1$ at $t_{(r)}$. -/
def maxBeta5 (γ₁ : ℝ) : ℝ :=
  (d.shiftedTime γ₁ s.maxFailureStep s.maxFailureTime * beta3Deriv d γ₁ s.maxFailureStep -
    (beta3 d γ₁ s.maxFailureStep) ^ 2) /
    (d.shiftedTime γ₁ s.maxFailureStep s.maxFailureTime) ^ 2
/-- Second derivative $\beta_{(r)}^4 = \partial \beta_{(r)}^1 / \partial \gamma_1$ at $t_{(r)}$. -/
def maxBeta4 (γ₁ σ : ℝ) : ℝ :=
  maxBeta5 d s γ₁ / σ

/-- Derivative of $\gamma_1 \mapsto \beta_i^3(\gamma_1)$. -/
theorem hasDerivAt_beta3 (γ₁ : ℝ) (i : Fin m) :
    HasDerivAt (fun g₁ ↦ beta3 d g₁ i) (beta3Deriv d γ₁ i) γ₁ := by
  rw [beta3Deriv]
  exact (hasDerivAt_Iio_exp_sum i _ _ γ₁).congr_deriv (Finset.sum_congr rfl fun h _ ↦ by ring)

/-- Derivative of $\gamma_1 \mapsto \beta_{i,j}^2(\gamma_1)$ equals $\beta_{i,j}^5$. -/
theorem hasDerivAt_beta2 (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun g₁ ↦ beta2 d s g₁ i j) (beta5 d s γ₁ i j) γ₁ := by
  refine ((hasDerivAt_beta3 d γ₁ i).div (hasDerivAt_shiftedTime_gamma1 d γ₁ i _)
    (s.shiftedTime_failureTime_pos γ₁ i j).ne').congr_deriv ?_; rw [beta5]; ring
/-- Derivative of $\gamma_1 \mapsto \beta_{(r)}^2(\gamma_1)$ equals $\beta_{(r)}^5$. -/
theorem hasDerivAt_maxBeta2 (γ₁ : ℝ) :
    HasDerivAt (fun g₁ ↦ maxBeta2 d s g₁) (maxBeta5 d s γ₁) γ₁ := by
  refine ((hasDerivAt_beta3 d γ₁ s.maxFailureStep).div (hasDerivAt_shiftedTime_gamma1 d γ₁ _ _)
    (s.shiftedTime_maxFailureTime_pos γ₁).ne').congr_deriv ?_; rw [maxBeta5]; ring
/-- Derivative of $\gamma_1 \mapsto \beta_{i,j}^1(\gamma_1, \sigma)$ equals $\beta_{i,j}^4$. -/
theorem hasDerivAt_beta1_gamma1 (γ₁ σ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun g₁ ↦ beta1 d s g₁ σ i j) (beta4 d s γ₁ σ i j) γ₁ := by
  rw [beta4]; exact ((hasDerivAt_beta2 d s γ₁ i j).sub_const (d.stress i)).div_const σ
/-- Derivative of $\gamma_1 \mapsto \beta_{(r)}^1(\gamma_1, \sigma)$ equals $\beta_{(r)}^4$. -/
theorem hasDerivAt_maxBeta1_gamma1 (γ₁ σ : ℝ) :
    HasDerivAt (fun g₁ ↦ maxBeta1 d s g₁ σ) (maxBeta4 d s γ₁ σ) γ₁ := by
  rw [maxBeta4]
  exact ((hasDerivAt_maxBeta2 d s γ₁).sub_const (d.stress s.maxFailureStep)).div_const σ
/-- Derivative of $\sigma \mapsto \beta_{i,j}^1(\gamma_1, \sigma)$ equals $-\beta_{i,j}^1/\sigma$.
-/
theorem hasDerivAt_beta1_sigma (γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (i : Fin m) (j : Fin (s.stepCount i)) :
    HasDerivAt (fun u ↦ beta1 d s γ₁ u i j) (-beta1 d s γ₁ σ i j / σ) σ :=
  (hasDerivAt_const_div _ hσ).congr_deriv (by rw [beta1]; ring)
/-- Derivative of $\sigma \mapsto \beta_{(r)}^1(\gamma_1, \sigma)$ equals $-\beta_{(r)}^1/\sigma$.
-/
theorem hasDerivAt_maxBeta1_sigma (γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ maxBeta1 d s γ₁ u) (-maxBeta1 d s γ₁ σ / σ) σ :=
  (hasDerivAt_const_div _ hσ).congr_deriv (by rw [maxBeta1]; ring)

/-- Hessian matrix
$(\partial^2 l(\bm\theta) / \partial\theta_a\partial\theta_b)_{a,b \in \{0,1,2\}}$
of the Type-II censored log-likelihood (Eqs. (17)–(22)). -/
def typeIILogLikHessian (γ₀ γ₁ σ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let zMax := maxStdResidual d s γ₀ γ₁ σ
  let lam := stdNormHazard zMax
  let b1Max := maxBeta1 d s γ₁ σ
  let b4Max := maxBeta4 d s γ₁ σ
  let h00 := (1 / σ ^ 2) * (-(s.r : ℝ) + ((s.n - s.r : ℕ) : ℝ) * lam * (zMax - lam))
  let h11 := -(∑ i : Fin m, ∑ j : Fin (s.stepCount i), ((beta1 d s γ₁ σ i j) ^ 2 +
      stdResidual d s γ₀ γ₁ σ i j * beta4 d s γ₁ σ i j + beta5 d s γ₁ i j)) -
    ((s.n - s.r : ℕ) : ℝ) * lam * (b4Max - b1Max ^ 2 * (zMax - lam))
  let h22 := -(1 / σ ^ 2) * (-(s.r : ℝ) +
    3 * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (stdResidual d s γ₀ γ₁ σ i j) ^ 2 +
    ((s.n - s.r : ℕ) : ℝ) * zMax * lam * (2 - zMax * (zMax - lam)))
  let h01 := (1 / σ) * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), beta1 d s γ₁ σ i j -
    ((s.n - s.r : ℕ) : ℝ) * b1Max * lam * (zMax - lam))
  let h02 := -(1 / σ ^ 2) * (((s.n - s.r : ℕ) : ℝ) * lam * (1 - zMax * (zMax - lam)) +
    2 * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), stdResidual d s γ₀ γ₁ σ i j)
  let h12 := (1 / σ) * (((s.n - s.r : ℕ) : ℝ) * b1Max * lam * (1 - zMax * (zMax - lam)) +
    2 * ∑ i : Fin m, ∑ j : Fin (s.stepCount i),
      stdResidual d s γ₀ γ₁ σ i j * beta1 d s γ₁ σ i j)
  !![h00, h01, h02; h01, h11, h12; h02, h12, h22]
/-- Observed Fisher information matrix
$\mathcal{I}_{obs}(\bm\theta) = -\nabla^2 l(\bm\theta)$ (Eq. (13)). -/
def typeIIObservedFisher (γ₀ γ₁ σ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -typeIILogLikHessian d s γ₀ γ₁ σ
/-- Symmetry of the log-likelihood Hessian matrix. -/
theorem isSymm_typeIILogLikHessian (γ₀ γ₁ σ : ℝ) : (typeIILogLikHessian d s γ₀ γ₁ σ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Symmetry of the observed Fisher information matrix (Eq. (13)). -/
theorem isSymm_typeIIObservedFisher (γ₀ γ₁ σ : ℝ) :
    (typeIIObservedFisher d s γ₀ γ₁ σ).IsSymm := by
  rw [typeIIObservedFisher]; exact (isSymm_typeIILogLikHessian d s γ₀ γ₁ σ).neg

private lemma hess_00 (γ₀ γ₁ σ : ℝ) : typeIILogLikHessian d s γ₀ γ₁ σ 0 0 =
    (1 / σ ^ 2) * (-(s.r : ℝ) + ((s.n - s.r : ℕ) : ℝ) *
      stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) *
      (maxStdResidual d s γ₀ γ₁ σ - stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))) := rfl
private lemma hess_01 (γ₀ γ₁ σ : ℝ) : typeIILogLikHessian d s γ₀ γ₁ σ 0 1 =
    (1 / σ) * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), beta1 d s γ₁ σ i j -
      ((s.n - s.r : ℕ) : ℝ) * maxBeta1 d s γ₁ σ * stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) *
        (maxStdResidual d s γ₀ γ₁ σ - stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))) := rfl
private lemma hess_02 (γ₀ γ₁ σ : ℝ) : typeIILogLikHessian d s γ₀ γ₁ σ 0 2 =
    -(1 / σ ^ 2) * (((s.n - s.r : ℕ) : ℝ) * stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) *
      (1 - maxStdResidual d s γ₀ γ₁ σ *
        (maxStdResidual d s γ₀ γ₁ σ - stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))) +
      2 * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), stdResidual d s γ₀ γ₁ σ i j) := rfl
private lemma hess_11 (γ₀ γ₁ σ : ℝ) : typeIILogLikHessian d s γ₀ γ₁ σ 1 1 =
    -(∑ i : Fin m, ∑ j : Fin (s.stepCount i), ((beta1 d s γ₁ σ i j) ^ 2 +
        stdResidual d s γ₀ γ₁ σ i j * beta4 d s γ₁ σ i j + beta5 d s γ₁ i j)) -
      ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) *
        (maxBeta4 d s γ₁ σ - (maxBeta1 d s γ₁ σ) ^ 2 *
          (maxStdResidual d s γ₀ γ₁ σ - stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))) := rfl
private lemma hess_12 (γ₀ γ₁ σ : ℝ) : typeIILogLikHessian d s γ₀ γ₁ σ 1 2 =
    (1 / σ) * (((s.n - s.r : ℕ) : ℝ) * maxBeta1 d s γ₁ σ *
      stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) *
      (1 - maxStdResidual d s γ₀ γ₁ σ *
        (maxStdResidual d s γ₀ γ₁ σ - stdNormHazard (maxStdResidual d s γ₀ γ₁ σ))) +
      2 * ∑ i : Fin m, ∑ j : Fin (s.stepCount i),
        stdResidual d s γ₀ γ₁ σ i j * beta1 d s γ₁ σ i j) := rfl
private lemma hess_22 (γ₀ γ₁ σ : ℝ) : typeIILogLikHessian d s γ₀ γ₁ σ 2 2 =
    -(1 / σ ^ 2) * (-(s.r : ℝ) +
      3 * ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (stdResidual d s γ₀ γ₁ σ i j) ^ 2 +
      ((s.n - s.r : ℕ) : ℝ) * maxStdResidual d s γ₀ γ₁ σ *
        stdNormHazard (maxStdResidual d s γ₀ γ₁ σ) *
        (2 - maxStdResidual d s γ₀ γ₁ σ *
          (maxStdResidual d s γ₀ γ₁ σ - stdNormHazard (maxStdResidual d s γ₀ γ₁ σ)))) := rfl
/-- Helper: derivative of `u ↦ invSig u * (∑ z(u) + (n - r) * λ(zMax(u)))`. -/
private lemma hasDerivAt_scoreGamma0_of_param {invSig : ℝ → ℝ} {invSig' : ℝ}
    {z : ∀ i, Fin (s.stepCount i) → ℝ → ℝ} {z' : ∀ i, Fin (s.stepCount i) → ℝ}
    {zMax : ℝ → ℝ} {zMax' u : ℝ} (hinv : HasDerivAt invSig invSig' u)
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) u) (hzmax : HasDerivAt zMax zMax' u) :
    HasDerivAt (fun x ↦ invSig x * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), z i j x +
      ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (zMax x)))
      (invSig' * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), z i j u +
        ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (zMax u)) +
      invSig u * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), z' i j +
        ((s.n - s.r : ℕ) : ℝ) *
          (-stdNormHazard (zMax u) * (zMax u - stdNormHazard (zMax u)) * zMax'))) u := by
  have hsum := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ) z z' u fun i _ j _ ↦ hz i j
  have hhaz := ((hasDerivAt_stdNormHazard (zMax u)).comp u hzmax).const_mul ((s.n - s.r : ℕ) : ℝ)
  exact (hinv.mul (hsum.add hhaz)).congr_deriv
    (by dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply])
/-- Helper: derivative of `u ↦ -∑ z(u) * b1(u) - ∑ beta2 - (n - r) * λ(zMax(u)) * b1Max(u)`. -/
private lemma hasDerivAt_scoreGamma1_constBeta2_of_param
    {z b1 : ∀ i, Fin (s.stepCount i) → ℝ → ℝ} {z' b1' : ∀ i, Fin (s.stepCount i) → ℝ}
    {zMax b1Max : ℝ → ℝ} {zMax' b1Max' u : ℝ} (c : ℝ)
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) u) (hb1 : ∀ i j, HasDerivAt (b1 i j) (b1' i j) u)
    (hzmax : HasDerivAt zMax zMax' u) (hb1max : HasDerivAt b1Max b1Max' u) :
    HasDerivAt (fun x ↦ -(∑ i : Fin m, ∑ j : Fin (s.stepCount i), z i j x * b1 i j x) - c -
      ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (zMax x) * b1Max x)
      (-(∑ i : Fin m, ∑ j : Fin (s.stepCount i), (z' i j * b1 i j u + z i j u * b1' i j)) - 0 -
        (((s.n - s.r : ℕ) : ℝ) *
          (-stdNormHazard (zMax u) * (zMax u - stdNormHazard (zMax u)) * zMax') * b1Max u +
          ((s.n - s.r : ℕ) : ℝ) * stdNormHazard (zMax u) * b1Max')) u := by
  have ht1 := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ)
    (fun i j x ↦ z i j x * b1 i j x) (fun i j ↦ z' i j * b1 i j u + z i j u * b1' i j) u
    fun i _ j _ ↦ (hz i j).mul (hb1 i j)
  exact ((ht1.neg.sub (hasDerivAt_const u c)).sub
    ((((hasDerivAt_stdNormHazard (zMax u)).comp u hzmax).const_mul ((s.n - s.r : ℕ) : ℝ)).mul
      hb1max)).congr_deriv (by dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply])
/-- Helper: derivative of `u ↦ invSig u * (-r + ∑ z(u)^2 + (n - r) * zMax(u) * λ(zMax(u)))`. -/
private lemma hasDerivAt_scoreSigma_of_param {invSig : ℝ → ℝ} {invSig' : ℝ}
    {z : ∀ i, Fin (s.stepCount i) → ℝ → ℝ} {z' : ∀ i, Fin (s.stepCount i) → ℝ}
    {zMax : ℝ → ℝ} {zMax' u : ℝ} (hinv : HasDerivAt invSig invSig' u)
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) u) (hzmax : HasDerivAt zMax zMax' u) :
    HasDerivAt (fun x ↦ invSig x * (-(s.r : ℝ) +
      ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (z i j x) ^ 2 +
      ((s.n - s.r : ℕ) : ℝ) * zMax x * stdNormHazard (zMax x)))
      (invSig' * (-(s.r : ℝ) +
        ∑ i : Fin m, ∑ j : Fin (s.stepCount i), (z i j u) ^ 2 +
        ((s.n - s.r : ℕ) : ℝ) * zMax u * stdNormHazard (zMax u)) +
      invSig u * (∑ i : Fin m, ∑ j : Fin (s.stepCount i), 2 * z i j u * z' i j +
        (((s.n - s.r : ℕ) : ℝ) * zMax' * stdNormHazard (zMax u) +
          ((s.n - s.r : ℕ) : ℝ) * zMax u *
            (-stdNormHazard (zMax u) * (zMax u - stdNormHazard (zMax u)) * zMax')))) u := by
  have hsq := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ)
    (fun i j x ↦ (z i j x) ^ 2) (fun i j ↦ 2 * z i j u * z' i j) u
    fun i _ j _ ↦ ((hz i j).pow 2).congr_deriv (by norm_num)
  exact (hinv.mul ((hsq.const_add (-(s.r : ℝ))).add
    ((hzmax.const_mul ((s.n - s.r : ℕ) : ℝ)).mul
      ((hasDerivAt_stdNormHazard (zMax u)).comp u hzmax)))).congr_deriv
    (by dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply])

/-- Second partial derivative $\partial^2 l / \partial\gamma_0^2 = H_{00}$. -/
theorem hasDerivAt_scoreGamma0_gamma0 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₀ ↦ typeIIScoreGamma0 d s g₀ γ₁ σ)
      (typeIILogLikHessian d s γ₀ γ₁ σ 0 0) γ₀ := by
  refine (hasDerivAt_scoreGamma0_of_param d s (hasDerivAt_const γ₀ (1 / σ))
    (hasDerivAt_stdResidual_gamma0 d s γ₀ γ₁ σ)
    (hasDerivAt_maxStdResidual_gamma0 d s γ₀ γ₁ σ)).congr_deriv ?_
  have hsum_r : ∑ i : Fin m, (s.stepCount i : ℝ) = s.r := by exact_mod_cast s.sum_stepCount
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    hsum_r, hess_00]; field_simp; ring

/-- Mixed second partial derivative $\partial^2 l / \partial\gamma_1\partial\gamma_0 = H_{01}$. -/
theorem hasDerivAt_scoreGamma0_gamma1 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₁ ↦ typeIIScoreGamma0 d s γ₀ g₁ σ)
      (typeIILogLikHessian d s γ₀ γ₁ σ 0 1) γ₁ := by
  refine (hasDerivAt_scoreGamma0_of_param d s (hasDerivAt_const γ₁ (1 / σ))
    (hasDerivAt_stdResidual_gamma1 d s γ₀ γ₁ σ)
    (hasDerivAt_maxStdResidual_gamma1 d s γ₀ γ₁ σ)).congr_deriv ?_
  rw [hess_01]; field_simp; ring
/-- Mixed second partial derivative $\partial^2 l / \partial\sigma\partial\gamma_0 = H_{02}$. -/
theorem hasDerivAt_scoreGamma0_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ typeIIScoreGamma0 d s γ₀ γ₁ u)
      (typeIILogLikHessian d s γ₀ γ₁ σ 0 2) σ := by
  refine (hasDerivAt_scoreGamma0_of_param d s (hasDerivAt_const_div 1 hσ)
    (hasDerivAt_stdResidual_sigma d s γ₀ γ₁ hσ)
    (hasDerivAt_maxStdResidual_sigma d s γ₀ γ₁ hσ)).congr_deriv ?_
  rw [hess_02]; simp_rw [div_eq_mul_inv, mul_comm _ σ⁻¹, ← Finset.mul_sum, Finset.sum_neg_distrib]
  field_simp; ring
/-- Second partial derivative $\partial^2 l / \partial\gamma_1^2 = H_{11}$. -/
theorem hasDerivAt_scoreGamma1_gamma1 (γ₀ γ₁ σ : ℝ) :
    HasDerivAt (fun g₁ ↦ typeIIScoreGamma1 d s γ₀ g₁ σ)
      (typeIILogLikHessian d s γ₀ γ₁ σ 1 1) γ₁ := by
  have ht1 := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ)
    (fun i j g₁ ↦ stdResidual d s γ₀ g₁ σ i j * beta1 d s g₁ σ i j)
    (fun i j ↦ beta1 d s γ₁ σ i j * beta1 d s γ₁ σ i j +
      stdResidual d s γ₀ γ₁ σ i j * beta4 d s γ₁ σ i j) γ₁
    fun i _ j _ ↦ (hasDerivAt_stdResidual_gamma1 d s γ₀ γ₁ σ i j).mul
      (hasDerivAt_beta1_gamma1 d s γ₁ σ i j)
  have ht2 := hasDerivAt_double_sum Finset.univ (fun _ ↦ Finset.univ)
    (fun i j g₁ ↦ beta2 d s g₁ i j) (fun i j ↦ beta5 d s γ₁ i j) γ₁
    fun i _ j _ ↦ hasDerivAt_beta2 d s γ₁ i j
  have hhaz := ((hasDerivAt_stdNormHazard (maxStdResidual d s γ₀ γ₁ σ)).comp γ₁
    (hasDerivAt_maxStdResidual_gamma1 d s γ₀ γ₁ σ)).const_mul ((s.n - s.r : ℕ) : ℝ)
  refine ((ht1.neg.sub ht2).sub (hhaz.mul (hasDerivAt_maxBeta1_gamma1 d s γ₁ σ))).congr_deriv ?_
  rw [hess_11]; dsimp only [Function.comp_apply]; simp_rw [sq, Finset.sum_add_distrib]; ring
/-- Mixed second partial derivative $\partial^2 l / \partial\gamma_0\partial\gamma_1 = H_{10}$. -/
theorem hasDerivAt_scoreGamma1_gamma0 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₀ ↦ typeIIScoreGamma1 d s g₀ γ₁ σ)
      (typeIILogLikHessian d s γ₀ γ₁ σ 1 0) γ₀ := by
  refine (hasDerivAt_scoreGamma1_constBeta2_of_param d s _
    (hasDerivAt_stdResidual_gamma0 d s γ₀ γ₁ σ) (fun i j ↦ hasDerivAt_const γ₀ _)
    (hasDerivAt_maxStdResidual_gamma0 d s γ₀ γ₁ σ) (hasDerivAt_const γ₀ _)).congr_deriv ?_
  rw [← (isSymm_typeIILogLikHessian d s γ₀ γ₁ σ).apply 1 0, hess_01]
  simp_rw [mul_zero, add_zero, ← Finset.mul_sum]; field_simp; ring
/-- Mixed second partial derivative $\partial^2 l / \partial\sigma\partial\gamma_1 = H_{12}$. -/
theorem hasDerivAt_scoreGamma1_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ typeIIScoreGamma1 d s γ₀ γ₁ u)
      (typeIILogLikHessian d s γ₀ γ₁ σ 1 2) σ := by
  refine (hasDerivAt_scoreGamma1_constBeta2_of_param d s _
    (hasDerivAt_stdResidual_sigma d s γ₀ γ₁ hσ) (hasDerivAt_beta1_sigma d s γ₁ hσ)
    (hasDerivAt_maxStdResidual_sigma d s γ₀ γ₁ hσ)
    (hasDerivAt_maxBeta1_sigma d s γ₁ hσ)).congr_deriv ?_
  rw [hess_12]
  have hterm : ∀ i j, (-stdResidual d s γ₀ γ₁ σ i j / σ) * beta1 d s γ₁ σ i j +
      stdResidual d s γ₀ γ₁ σ i j * (-beta1 d s γ₁ σ i j / σ) =
    (-2 / σ) * (stdResidual d s γ₀ γ₁ σ i j * beta1 d s γ₁ σ i j) := fun i j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; field_simp; ring
/-- Second partial derivative $\partial^2 l / \partial\sigma^2 = H_{22}$. -/
theorem hasDerivAt_scoreSigma_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ typeIIScoreSigma d s γ₀ γ₁ u)
      (typeIILogLikHessian d s γ₀ γ₁ σ 2 2) σ := by
  refine (hasDerivAt_scoreSigma_of_param d s (hasDerivAt_const_div 1 hσ)
    (hasDerivAt_stdResidual_sigma d s γ₀ γ₁ hσ)
    (hasDerivAt_maxStdResidual_sigma d s γ₀ γ₁ hσ)).congr_deriv ?_
  rw [hess_22]
  have hterm : ∀ i j, 2 * stdResidual d s γ₀ γ₁ σ i j * (-stdResidual d s γ₀ γ₁ σ i j / σ) =
      (-2 / σ) * (stdResidual d s γ₀ γ₁ σ i j) ^ 2 := fun i j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; field_simp; ring
/-- Mixed second partial derivative $\partial^2 l / \partial\gamma_0\partial\sigma = H_{20}$. -/
theorem hasDerivAt_scoreSigma_gamma0 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₀ ↦ typeIIScoreSigma d s g₀ γ₁ σ)
      (typeIILogLikHessian d s γ₀ γ₁ σ 2 0) γ₀ := by
  refine (hasDerivAt_scoreSigma_of_param d s (hasDerivAt_const γ₀ (1 / σ))
    (hasDerivAt_stdResidual_gamma0 d s γ₀ γ₁ σ)
    (hasDerivAt_maxStdResidual_gamma0 d s γ₀ γ₁ σ)).congr_deriv ?_
  rw [← (isSymm_typeIILogLikHessian d s γ₀ γ₁ σ).apply 2 0, hess_02]
  have hterm : ∀ i j, 2 * stdResidual d s γ₀ γ₁ σ i j * (-1 / σ) =
      (-2 / σ) * stdResidual d s γ₀ γ₁ σ i j := fun i j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; field_simp; ring
/-- Mixed second partial derivative $\partial^2 l / \partial\gamma_1\partial\sigma = H_{21}$. -/
theorem hasDerivAt_scoreSigma_gamma1 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₁ ↦ typeIIScoreSigma d s γ₀ g₁ σ)
      (typeIILogLikHessian d s γ₀ γ₁ σ 2 1) γ₁ := by
  refine (hasDerivAt_scoreSigma_of_param d s (hasDerivAt_const γ₁ (1 / σ))
    (hasDerivAt_stdResidual_gamma1 d s γ₀ γ₁ σ)
    (hasDerivAt_maxStdResidual_gamma1 d s γ₀ γ₁ σ)).congr_deriv ?_
  rw [← (isSymm_typeIILogLikHessian d s γ₀ γ₁ σ).apply 2 1, hess_12]
  simp_rw [mul_assoc, ← Finset.mul_sum]; field_simp; ring

/-! ### Counterexamples to the two typographical discrepancies in Section II-B (Section 2.2) -/

/-- Unparenthesized formula for $\beta_{i,j}^5$ printed in `StepStressCalvino.tex` (Section II-B,
line 202), where $-(\beta_i^3)^2$ sits outside the fraction instead of inside the numerator. -/
def beta5Source (γ₁ : ℝ) (i : Fin m) (j : Fin (s.stepCount i)) : ℝ :=
  (d.shiftedTime γ₁ i (s.failureTime i j) / (d.shiftedTime γ₁ i (s.failureTime i j)) ^ 2) *
    beta3Deriv d γ₁ i - (beta3 d γ₁ i) ^ 2

/-- Concrete 2-step design (`τ = (0, 1)`, `x = (0, 1)`) for verifying the Section II-B notes. -/
def erratumDesign2 : StepStressDesign 2 where
  hm := by omega
  stress := ![0, 1]; changeTime := ![0, 1]; changeTime_zero := rfl
  strictMono_changeTime := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- Concrete complete sample (`n = r = 1`, failure at `t = 3` in step `1`) on `erratumDesign2`. -/
def erratumSample2 : TypeIICensoredSample erratumDesign2 where
  n := 1; r := 1; hr_pos := le_rfl; hr_le := le_rfl
  stepCount := ![0, 1]; sum_stepCount := by simp [Fin.sum_univ_two]
  failureTime := fun i j ↦ match i with | ⟨0, _⟩ => Fin.elim0 j | ⟨1, _⟩ => 3
  changeTime_lt_failureTime := by
    intro i j; fin_cases i <;> [exact Fin.elim0 j; simp [erratumDesign2]]
  failureTime_le_changeTime := by
    intro i j h; fin_cases i <;> [exact Fin.elim0 j; simp at h]
  strictMono_failureTime := by
    intro i a b hab
    fin_cases i <;> [exact Fin.elim0 a; (fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim)]
  maxFailureStep := ⟨1, by omega⟩
  stepCount_maxFailureStep_pos := by simp
  stepCount_eq_zero_of_gt := fun i hi ↦ by fin_cases i <;> simp at hi

/-- **Formalization Note 1 counterexample (`StepStressCalvino.tex`, Section II-B, line 202)**:
on the 2-step design `τ = (0, 1)`, `x = (0, 1)` at `γ₁ = 0` and failure time `t = 3` in step 2,
the unparenthesized source expression `beta5Source` evaluates to `-2/3`, whereas the true
derivative $\partial \beta_{2,1}^2 / \partial \gamma_1$ equals `2/9`. -/
theorem beta5Source_ne_deriv_beta2 :
    beta5Source erratumDesign2 erratumSample2 0 ⟨1, by omega⟩ ⟨0, by simp [erratumSample2]⟩ ≠
      deriv (fun g₁ ↦ beta2 erratumDesign2 erratumSample2 g₁ ⟨1, by omega⟩
        ⟨0, by simp [erratumSample2]⟩) 0 := by
  let i1 : Fin 2 := ⟨1, by omega⟩; let j0 : Fin (erratumSample2.stepCount i1) := ⟨0, by decide⟩
  have hIio : (Finset.Iio i1).attach = {⟨⟨0, by omega⟩, Finset.mem_Iio.mpr (by decide)⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> [simp [i1]; simp [Finset.mem_Iio, i1] at hx]
  have hb3 : beta3 erratumDesign2 0 i1 = 1 := by
    rw [beta3, hIio, Finset.sum_singleton]; norm_num [erratumDesign2, i1]
  have hb3d : beta3Deriv erratumDesign2 0 i1 = 1 := by
    rw [beta3Deriv, hIio, Finset.sum_singleton]; norm_num [erratumDesign2, i1]
  have heq0 : erratumDesign2.equivStartTime 0 i1 = 1 := by
    rw [erratumDesign2.equivStartTime_def, hIio, Finset.sum_singleton]
    norm_num [erratumDesign2, i1]
  have hsh : erratumDesign2.shiftedTime 0 i1 (erratumSample2.failureTime i1 j0) = 3 := by
    rw [erratumDesign2.shiftedTime_apply, heq0]; change 3 + 1 - 1 = 3; norm_num
  have hsrc : beta5Source erratumDesign2 erratumSample2 0 i1 j0 = -2 / 3 := by
    rw [beta5Source, hsh, hb3d, hb3]; norm_num
  have htrue : beta5 erratumDesign2 erratumSample2 0 i1 j0 = 2 / 9 := by
    rw [beta5, hsh, hb3d, hb3]; norm_num
  rw [hsrc, (hasDerivAt_beta2 erratumDesign2 erratumSample2 0 i1 j0).deriv, htrue]; norm_num

/-- **Formalization Note 2 counterexample (`StepStressCalvino.tex`, Section II-B, Eq. (17))**:
on a complete sample (`r = n = 1`, `σ = 1`), the observed Fisher information entry
$O_{11} = -\partial^2 l / \partial\gamma_0^2 = 1 > 0$ is strictly positive while
$\partial^2 l / \partial\gamma_0^2 = -1 < 0$, refuting the source equality
$O_{11} = \partial^2 l / \partial\gamma_0^2$ in Eq. (17). -/
theorem typeIIObservedFisher_zero_zero_ne_hessian :
    typeIIObservedFisher erratumDesign2 erratumSample2 0 0 1 0 0 ≠
      typeIILogLikHessian erratumDesign2 erratumSample2 0 0 1 0 0 := by
  have hhess : typeIILogLikHessian erratumDesign2 erratumSample2 0 0 1 0 0 = -1 := by
    simp [typeIILogLikHessian, erratumSample2]
  rw [typeIIObservedFisher, Matrix.neg_apply, hhess]; norm_num
end TypeIILikelihood
end Papers.arxiv_2005_06860
