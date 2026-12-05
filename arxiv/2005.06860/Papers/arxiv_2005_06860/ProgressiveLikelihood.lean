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
public import Papers.arxiv_2005_06860.TypeIILikelihood

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Progressive Type-II Censoring Likelihood, Score Equations, and Observed Fisher Information

Formalization of Section III (Section 3; Eq. (14), Eqs. (15)–(16), Eq. (23), Eqs. (26)–(31)) and
the concrete 3-step illustrative model of Section V (Section 5, Table I; with Arrhenius
temperature parameters from Section I and Section VI) of Aida Calviño, *Inference for a
Step-Stress Model With Type-II and Progressive Type-II Censoring and Lognormally Distributed
Lifetimes* (`arXiv:2005.06860v1`).

## Main declarations

- `Papers.arxiv_2005_06860.ProgressiveCensoredSample`, `Papers.arxiv_2005_06860.progNormConst`:
  progressive Type-II censored sample with removal scheme $R_1, \dots, R_r$ satisfying
  $\sum_{k=1}^r R_k = n - r$ and normalizing constant $C = \prod_{j=1}^r \sum_{k=j}^r (R_k + 1)$.
- `Papers.arxiv_2005_06860.progLikelihood`, `Papers.arxiv_2005_06860.progLogLikelihood`,
  `Papers.arxiv_2005_06860.progLikelihood_pos`, `Papers.arxiv_2005_06860.log_progLikelihood`:
  progressive Type-II censored likelihood (Eq. (14)), log-likelihood, positivity, and
  logarithmic relation.
- `Papers.arxiv_2005_06860.progScoreGamma0`, `Papers.arxiv_2005_06860.progScoreGamma1`,
  `Papers.arxiv_2005_06860.progScoreSigma`, `Papers.arxiv_2005_06860.progScoreVec`:
  score system (Eqs. (15)–(16) and Eq. (23)) and first-order `HasDerivAt` proofs.
- `Papers.arxiv_2005_06860.progLogLikHessian`, `Papers.arxiv_2005_06860.progObservedFisher`:
  Hessian (Eqs. (26)–(31)), observed Fisher matrix (Eq. (13)), symmetry, and second-order
  `HasDerivAt` proofs.
- `Papers.arxiv_2005_06860.progLikelihood_complete`,
  `Papers.arxiv_2005_06860.progLikelihood_typeII`: exact reduction of progressive Type-II
  censoring to complete samples ($R_1 = \dots = R_r = 0$) and conventional Type-II censoring
  ($R_1 = \dots = R_{r-1} = 0, R_r = n - r$).
- `Papers.arxiv_2005_06860.illustrativeDesign`, `Papers.arxiv_2005_06860.illustrativeSample`,
  `Papers.arxiv_2005_06860.illustrative_joint_witness`: concrete 3-step witness from Section V
  (Table I) using the physical Kelvin Arrhenius covariates $x_i = 1 / (k V_i)$ ($50^\circ\text{C}$,
  $150^\circ\text{C}$, $300^\circ\text{C}$), jointly satisfying all design and progressive
  censoring hypotheses.

## Source correspondence

Compiled source `StepStressCalvino.tex` (`arXiv:2005.06860v1`):
- Section III (Section 3; Eq. (14), normalizing constant $C$, Eqs. (15)–(16), Eq. (23),
  Eqs. (26)–(31)): `ProgressiveCensoredSample`, `progNormConst`, `progLikelihood`,
  `progLogLikelihood`, `progScore*`, `progLogLikHessian`, `progObservedFisher`, and
  specialization theorems.
- Section V (Section 5, Table I): `illustrativeDesign`, `illustrativeSample`,
  `illustrative_joint_witness`.

## Formalization notes

None in Section III beyond the corrected $\beta_{i,j}^5$ from Section II-B (unlike Eqs. (17)–(22)
in Section II-B, Eqs. (26)–(31) state $\partial^2 l / \partial\theta_i\partial\theta_j$ directly
without conflating signs with $O_{ij} = -\partial^2 l / \partial\theta_i\partial\theta_j$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2005_06860

/-! ### Calculus helper lemmas -/

section ProgCalculusHelpers

private lemma hasDerivAt_const_div_prog (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u) (-c / σ ^ 2) σ := by
  have hfun : (fun u : ℝ ↦ c / u) = fun u : ℝ ↦ c * u⁻¹ := funext fun u ↦ div_eq_mul_inv c u
  rw [hfun]; exact (((hasDerivAt_id' σ).inv hσ).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_double_sum_prog {ι : Type*} (s : Finset ι) {κ : ι → Type*}
    (t : ∀ i, Finset (κ i)) (f : ∀ i, κ i → ℝ → ℝ) (f' : ∀ i, κ i → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t i, HasDerivAt (f i j) (f' i j) x) :
    HasDerivAt (fun u ↦ ∑ i ∈ s, ∑ j ∈ t i, f i j u) (∑ i ∈ s, ∑ j ∈ t i, f' i j) x := by
  convert HasDerivAt.sum fun i hi ↦ HasDerivAt.sum fun j hj ↦ hf i hi j hj using 1
  ext u; simp only [Finset.sum_apply]

private lemma hasDerivAt_log_one_sub_cdf {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun x ↦ Real.log (1 - stdNormCdf (f x))) (-stdNormHazard (f u) * f') u := by
  have h1 : HasDerivAt (fun x ↦ 1 - stdNormCdf (f x)) (-stdNormPdf (f u) * f') u :=
    (((hasDerivAt_stdNormCdf (f u)).comp u hf).const_sub 1).congr_deriv (by ring)
  have hpos : 0 < 1 - stdNormCdf (f u) := sub_pos.mpr (stdNormCdf_lt_one (f u))
  refine (h1.log hpos.ne').congr_deriv ?_; rw [stdNormHazard_apply]; field_simp [hpos.ne']

end ProgCalculusHelpers

/-! ### Progressive Type-II censored sample, normalizing constant, and likelihood (Eq. (14)) -/

section ProgressiveLikelihood

/-- Progressively Type-II censored sample from an `m`-step design `d`: extends the underlying
failure-time data `toSample : TypeIICensoredSample d` with a global failure-order bijection
$k(i, j) \in \{0, \dots, r-1\}$ and a pre-fixed removal scheme $R_0, \dots, R_{r-1}$ summing to
$n - r$ (Section III, Eq. (14)). -/
structure ProgressiveCensoredSample {m : ℕ} (d : StepStressDesign m) where
  /-- Underlying failure counts, step-ordered failure times, and largest failure $t_{(r)}$. -/
  toSample : TypeIICensoredSample d
  /-- Global order position $k(i, j) \in \{0, \dots, r-1\}$ of the $(i, j)$-th failure. -/
  globalOrder : (i : Fin m) → Fin (toSample.stepCount i) → Fin toSample.r
  /-- Global order positions enumerate the `r` observed failures bijectively. -/
  globalOrder_bij :
    Function.Bijective (fun p : Σ i : Fin m, Fin (toSample.stepCount i) ↦ globalOrder p.1 p.2)
  /-- The unique failure with global order $r - 1$ is the largest observed failure $t_{(r)}$. -/
  maxFailure_globalOrder : ∀ i j,
    globalOrder i j = ⟨toSample.r - 1, Nat.sub_lt toSample.hr_pos zero_lt_one⟩ →
      toSample.maxFailureStep = i ∧ toSample.maxFailureTime = toSample.failureTime i j
  /-- Pre-fixed progressive removal counts $R_1, \dots, R_r$ (`0`-indexed). -/
  removal : Fin toSample.r → ℕ
  /-- Total removed units equal $n - r$, i.e. $R_r = n - r - R_1 - \dots - R_{r-1}$. -/
  sum_removal : ∑ k : Fin toSample.r, removal k = toSample.n - toSample.r

namespace ProgressiveCensoredSample

variable {m : ℕ} {d : StepStressDesign m} (s : ProgressiveCensoredSample d)

/-- Number of units removed immediately after the $(i, j)$-th failure, $R_{k(i, j)}$. -/
def stepRemoval (i : Fin m) (j : Fin (s.toSample.stepCount i)) : ℕ :=
  s.removal (s.globalOrder i j)

/-- Bijection between the sigma-type of step-indexed failures and `Fin s.toSample.r`. -/
noncomputable def orderEquiv :
    (Σ i : Fin m, Fin (s.toSample.stepCount i)) ≃ Fin s.toSample.r :=
  Equiv.ofBijective _ s.globalOrder_bij

end ProgressiveCensoredSample

variable {m : ℕ} (d : StepStressDesign m) (s : ProgressiveCensoredSample d)

/-- Progressive censoring normalizing constant
$C = \prod_{j=1}^r \sum_{k=j}^r (R_k + 1)$ (Section III, Eq. (14) display). -/
def progNormConst : ℝ :=
  ∏ j : Fin s.toSample.r,
    ∑ k ∈ Finset.univ.filter (fun k : Fin s.toSample.r ↦ j.val ≤ k.val),
      ((s.removal k : ℝ) + 1)

/-- Strict positivity of the progressive normalizing constant `0 < C`. -/
theorem progNormConst_pos : 0 < progNormConst d s := by
  refine Finset.prod_pos fun j _ ↦ ?_
  refine Finset.sum_pos (fun k _ ↦ by positivity) ?_
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩

/-- Progressive Type-II censored likelihood function $L(\gamma_0, \gamma_1, \sigma)$
(Eq. (14)). -/
def progLikelihood (γ₀ γ₁ σ : ℝ) : ℝ :=
  progNormConst d s *
    ∏ i : Fin m, ∏ j : Fin (s.toSample.stepCount i),
      (d.cumExposurePdf γ₀ γ₁ σ (s.toSample.failureTime i j) *
        (1 - d.cumExposureCdf γ₀ γ₁ σ (s.toSample.failureTime i j)) ^ (s.stepRemoval i j))

/-- Progressive Type-II censored log-likelihood function $l(\gamma_0, \gamma_1, \sigma)$
(up to the additive constant $\log C - r \log \sqrt{2\pi}$). -/
def progLogLikelihood (γ₀ γ₁ σ : ℝ) : ℝ :=
  -(s.toSample.r : ℝ) * Real.log σ -
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 -
    (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      transformedTime d s.toSample γ₁ i j) +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * Real.log (1 - stdNormCdf (stdResidual d s.toSample γ₀ γ₁ σ i j))

/-- Strict positivity of `progLikelihood` whenever `0 < σ`. -/
theorem progLikelihood_pos (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < progLikelihood d s γ₀ γ₁ σ := by
  rw [progLikelihood]
  refine mul_pos (progNormConst_pos d s) (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_)
  exact mul_pos (d.cumExposurePdf_pos γ₀ γ₁ hσ (s.toSample.failureTime_pos i j))
    (pow_pos (sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ (s.toSample.failureTime i j))) _)

/-- Exact logarithmic relation between `progLikelihood` (Eq. (14)) and `progLogLikelihood`. -/
theorem log_progLikelihood (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (progLikelihood d s γ₀ γ₁ σ) =
      Real.log (progNormConst d s) - (s.toSample.r : ℝ) * Real.log (√(2 * π)) +
        progLogLikelihood d s γ₀ γ₁ σ := by
  have hprod_pos :
      0 < ∏ i : Fin m, ∏ j : Fin (s.toSample.stepCount i),
        (d.cumExposurePdf γ₀ γ₁ σ (s.toSample.failureTime i j) *
          (1 - d.cumExposureCdf γ₀ γ₁ σ (s.toSample.failureTime i j)) ^ (s.stepRemoval i j)) := by
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
    exact mul_pos (d.cumExposurePdf_pos γ₀ γ₁ hσ (s.toSample.failureTime_pos i j))
      (pow_pos (sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ (s.toSample.failureTime i j))) _)
  rw [progLikelihood, Real.log_mul (progNormConst_pos d s).ne' hprod_pos.ne', Real.log_prod]
  · have hstep : ∀ i : Fin m,
        Real.log (∏ j : Fin (s.toSample.stepCount i),
          (d.cumExposurePdf γ₀ γ₁ σ (s.toSample.failureTime i j) *
            (1 - d.cumExposureCdf γ₀ γ₁ σ (s.toSample.failureTime i j)) ^ (s.stepRemoval i j))) =
        ∑ j : Fin (s.toSample.stepCount i),
          (-Real.log σ - Real.log (√(2 * π)) - transformedTime d s.toSample γ₁ i j -
            (1 / 2 : ℝ) * (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 +
            (s.stepRemoval i j : ℝ) *
              Real.log (1 - stdNormCdf (stdResidual d s.toSample γ₀ γ₁ σ i j))) := by
      intro i
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpdf := d.cumExposurePdf_pos γ₀ γ₁ hσ (s.toSample.failureTime_pos i j)
        have hsurv := sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ (s.toSample.failureTime i j))
        have hshift := s.toSample.shiftedTime_failureTime_pos γ₁ i j
        have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
        rw [Real.log_mul hpdf.ne' (pow_pos hsurv _).ne', Real.log_pow,
          d.cumExposurePdf_eq_on_step γ₀ γ₁ σ (s.toSample.changeTime_lt_failureTime i j)
            (s.toSample.failureTime_le_changeTime i j),
          d.cumExposureCdf_eq_on_step γ₀ γ₁ σ (s.toSample.changeTime_lt_failureTime i j)
            (s.toSample.failureTime_le_changeTime i j),
          logNormalStepPdf_eq_stdNormPdf hσ hshift,
          logNormalStepCdf_eq_stdNormCdf hσ hshift, stdNormPdf_eq,
          ← transformedTime_apply d s.toSample γ₁ i j,
          ← stdResidual_apply d s.toSample γ₀ γ₁ σ i j,
          Real.log_mul (inv_ne_zero (mul_pos hσ hshift).ne')
            (mul_pos (inv_pos.mpr hsqrt_pos) (Real.exp_pos _)).ne',
          Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne',
          Real.log_inv, Real.log_inv, Real.log_mul hσ.ne' hshift.ne', Real.log_exp,
          transformedTime_apply]
        ring
      · intro j _
        exact (mul_pos (d.cumExposurePdf_pos γ₀ γ₁ hσ (s.toSample.failureTime_pos i j))
          (pow_pos (sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ
            (s.toSample.failureTime i j))) _)).ne'
    have hsum_r : ∑ i : Fin m, (s.toSample.stepCount i : ℝ) = s.toSample.r := by
      exact_mod_cast s.toSample.sum_stepCount
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [progLogLikelihood]
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_r]
    ring
  · intro i _
    refine (Finset.prod_pos fun j _ ↦ ?_).ne'
    exact mul_pos (d.cumExposurePdf_pos γ₀ γ₁ hσ (s.toSample.failureTime_pos i j))
      (pow_pos (sub_pos.mpr (d.cumExposureCdf_lt_one γ₀ γ₁ hσ (s.toSample.failureTime i j))) _)

/-! ### Progressive score equations (Eqs. (15)–(16) and Eq. (23)) -/

/-- Score component $\partial l(\bm\theta) / \partial \gamma_0$ (Eq. (15)). -/
def progScoreGamma0 (γ₀ γ₁ σ : ℝ) : ℝ :=
  (1 / σ) * (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      stdResidual d s.toSample γ₀ γ₁ σ i j +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))

/-- Score component $\partial l(\bm\theta) / \partial \gamma_1$ (Eq. (16)). -/
def progScoreGamma1 (γ₀ γ₁ σ : ℝ) : ℝ :=
  -(∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      stdResidual d s.toSample γ₀ γ₁ σ i j * beta1 d s.toSample γ₁ σ i j) -
    (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), beta2 d s.toSample γ₁ i j) -
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        beta1 d s.toSample γ₁ σ i j

/-- Score component $\partial l(\bm\theta) / \partial \sigma$ (Eq. (23)). -/
def progScoreSigma (γ₀ γ₁ σ : ℝ) : ℝ :=
  (1 / σ) * (-(s.toSample.r : ℝ) +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))

/-- Progressive score vector $\nabla l(\bm\theta) \in \mathbb{R}^3$
(Eqs. (15)–(16) and Eq. (23)). -/
def progScoreVec (γ₀ γ₁ σ : ℝ) : Fin 3 → ℝ :=
  ![progScoreGamma0 d s γ₀ γ₁ σ, progScoreGamma1 d s γ₀ γ₁ σ, progScoreSigma d s γ₀ γ₁ σ]

private lemma hasDerivAt_progLogLik_of_param {c₀ : ℝ → ℝ} {c₀' : ℝ}
    {z : ∀ i, Fin (s.toSample.stepCount i) → ℝ → ℝ}
    {z' : ∀ i, Fin (s.toSample.stepCount i) → ℝ}
    {t : ∀ i, Fin (s.toSample.stepCount i) → ℝ → ℝ}
    {t' : ∀ i, Fin (s.toSample.stepCount i) → ℝ} {u : ℝ}
    (hc : HasDerivAt c₀ c₀' u)
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) u)
    (ht : ∀ i j, HasDerivAt (t i j) (t' i j) u) :
    HasDerivAt (fun x ↦ c₀ x -
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), (z i j x) ^ 2 -
      (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), t i j x) +
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * Real.log (1 - stdNormCdf (z i j x)))
      (c₀' - (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
          2 * z i j u * z' i j -
        (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), t' i j) +
        ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
          (s.stepRemoval i j : ℝ) * (-stdNormHazard (z i j u) * z' i j)) u := by
  have hsq := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j x ↦ (z i j x) ^ 2) (fun i j ↦ 2 * z i j u * z' i j) u
    fun i _ j _ ↦ ((hz i j).pow 2).congr_deriv (by norm_num)
  have hts := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ) t t' u
    fun i _ j _ ↦ ht i j
  have hrem := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j x ↦ (s.stepRemoval i j : ℝ) * Real.log (1 - stdNormCdf (z i j x)))
    (fun i j ↦ (s.stepRemoval i j : ℝ) * (-stdNormHazard (z i j u) * z' i j)) u
    fun i _ j _ ↦ (hasDerivAt_log_one_sub_cdf (hz i j)).const_mul _
  exact ((hc.sub (hsq.const_mul (1 / 2 : ℝ))).sub hts).add hrem

/-- Partial derivative of `progLogLikelihood` w.r.t. $\gamma_0$ equals `progScoreGamma0`
(Eq. (15)). -/
theorem hasDerivAt_progLogLikelihood_gamma0 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₀ ↦ progLogLikelihood d s g₀ γ₁ σ)
      (progScoreGamma0 d s γ₀ γ₁ σ) γ₀ := by
  refine (hasDerivAt_progLogLik_of_param d s (hasDerivAt_const γ₀ _)
    (hasDerivAt_stdResidual_gamma0 d s.toSample γ₀ γ₁ σ)
    (fun i j ↦ hasDerivAt_const γ₀ _)).congr_deriv ?_
  rw [progScoreGamma0]
  have h1 : ∀ i j, 2 * stdResidual d s.toSample γ₀ γ₁ σ i j * (-1 / σ) =
      (-2 / σ) * stdResidual d s.toSample γ₀ γ₁ σ i j := fun i j ↦ by ring
  have h2 : ∀ i j, (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) * (-1 / σ)) =
      (1 / σ) * ((s.stepRemoval i j : ℝ) *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) := fun i j ↦ by ring
  simp_rw [h1, h2, Finset.sum_const_zero, ← Finset.mul_sum]; field_simp; ring

/-- Partial derivative of `progLogLikelihood` w.r.t. $\gamma_1$ equals `progScoreGamma1`
(Eq. (16)). -/
theorem hasDerivAt_progLogLikelihood_gamma1 (γ₀ γ₁ σ : ℝ) :
    HasDerivAt (fun g₁ ↦ progLogLikelihood d s γ₀ g₁ σ)
      (progScoreGamma1 d s γ₀ γ₁ σ) γ₁ := by
  refine (hasDerivAt_progLogLik_of_param d s (hasDerivAt_const γ₁ _)
    (hasDerivAt_stdResidual_gamma1 d s.toSample γ₀ γ₁ σ)
    (hasDerivAt_transformedTime_gamma1 d s.toSample γ₁)).congr_deriv ?_
  rw [progScoreGamma1]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring_nf
  simp_rw [← Finset.sum_neg_distrib]
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]

/-- Partial derivative of `progLogLikelihood` w.r.t. $\sigma$ equals `progScoreSigma`
(Eq. (23)). -/
theorem hasDerivAt_progLogLikelihood_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun u ↦ progLogLikelihood d s γ₀ γ₁ u)
      (progScoreSigma d s γ₀ γ₁ σ) σ := by
  have hne : σ ≠ 0 := hσ.ne'
  refine (hasDerivAt_progLogLik_of_param d s
    ((Real.hasDerivAt_log hne).const_mul (-(s.toSample.r : ℝ)))
    (hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hne)
    (fun i j ↦ hasDerivAt_const σ _)).congr_deriv ?_
  rw [progScoreSigma]
  have h1 : ∀ i j, 2 * stdResidual d s.toSample γ₀ γ₁ σ i j *
      (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ) =
      (-2 / σ) * (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 := fun i j ↦ by ring
  have h2 : ∀ i j, (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ)) =
      (1 / σ) * ((s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) := fun i j ↦ by ring
  simp_rw [h1, h2, Finset.sum_const_zero, ← Finset.mul_sum]; field_simp; ring

/-! ### Hessian and observed Fisher information matrix (Eqs. (26)–(31), Eq. (13)) -/

/-- Hessian matrix
$(\partial^2 l(\bm\theta) / \partial\theta_a\partial\theta_b)_{a,b \in \{0,1,2\}}$
of the progressive Type-II censored log-likelihood (Eqs. (26)–(31)). -/
def progLogLikHessian (γ₀ γ₁ σ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let h00 := (1 / σ ^ 2) * (-(s.toSample.r : ℝ) +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))
  let h11 := -(∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      ((beta1 d s.toSample γ₁ σ i j) ^ 2 +
        stdResidual d s.toSample γ₀ γ₁ σ i j * beta4 d s.toSample γ₁ σ i j +
        beta5 d s.toSample γ₁ i j)) -
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (beta4 d s.toSample γ₁ σ i j - (beta1 d s.toSample γ₁ σ i j) ^ 2 *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))
  let h22 := -(1 / σ ^ 2) * (-(s.toSample.r : ℝ) +
    3 * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (2 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))))
  let h01 := (1 / σ) * (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      beta1 d s.toSample γ₁ σ i j -
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * beta1 d s.toSample γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))
  let h02 := -(1 / σ ^ 2) * (2 * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      stdResidual d s.toSample γ₀ γ₁ σ i j +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))))
  let h12 := (1 / σ) * (2 * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      stdResidual d s.toSample γ₀ γ₁ σ i j * beta1 d s.toSample γ₁ σ i j +
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * beta1 d s.toSample γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))))
  !![h00, h01, h02; h01, h11, h12; h02, h12, h22]

/-- Observed Fisher information matrix
$\mathcal{I}_{obs}(\bm\theta) = -\nabla^2 l(\bm\theta)$ (Eq. (13)). -/
def progObservedFisher (γ₀ γ₁ σ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -progLogLikHessian d s γ₀ γ₁ σ

/-- Symmetry of the progressive log-likelihood Hessian matrix. -/
theorem isSymm_progLogLikHessian (γ₀ γ₁ σ : ℝ) :
    (progLogLikHessian d s γ₀ γ₁ σ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of the progressive observed Fisher information matrix (Eq. (13)). -/
theorem isSymm_progObservedFisher (γ₀ γ₁ σ : ℝ) :
    (progObservedFisher d s γ₀ γ₁ σ).IsSymm := by
  rw [progObservedFisher]; exact (isSymm_progLogLikHessian d s γ₀ γ₁ σ).neg

private lemma prog_hess_00 (γ₀ γ₁ σ : ℝ) : progLogLikHessian d s γ₀ γ₁ σ 0 0 =
    (1 / σ ^ 2) * (-(s.toSample.r : ℝ) +
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))) := rfl

private lemma prog_hess_01 (γ₀ γ₁ σ : ℝ) : progLogLikHessian d s γ₀ γ₁ σ 0 1 =
    (1 / σ) * (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        beta1 d s.toSample γ₁ σ i j -
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * beta1 d s.toSample γ₁ σ i j *
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))) := rfl

private lemma prog_hess_02 (γ₀ γ₁ σ : ℝ) : progLogLikHessian d s γ₀ γ₁ σ 0 2 =
    -(1 / σ ^ 2) * (2 * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        stdResidual d s.toSample γ₀ γ₁ σ i j +
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
            (stdResidual d s.toSample γ₀ γ₁ σ i j -
              stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))) := rfl

private lemma prog_hess_11 (γ₀ γ₁ σ : ℝ) : progLogLikHessian d s γ₀ γ₁ σ 1 1 =
    -(∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        ((beta1 d s.toSample γ₁ σ i j) ^ 2 +
          stdResidual d s.toSample γ₀ γ₁ σ i j * beta4 d s.toSample γ₁ σ i j +
          beta5 d s.toSample γ₁ i j)) -
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (beta4 d s.toSample γ₁ σ i j - (beta1 d s.toSample γ₁ σ i j) ^ 2 *
            (stdResidual d s.toSample γ₀ γ₁ σ i j -
              stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))) := rfl

private lemma prog_hess_12 (γ₀ γ₁ σ : ℝ) : progLogLikHessian d s γ₀ γ₁ σ 1 2 =
    (1 / σ) * (2 * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        stdResidual d s.toSample γ₀ γ₁ σ i j * beta1 d s.toSample γ₁ σ i j +
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * beta1 d s.toSample γ₁ σ i j *
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
            (stdResidual d s.toSample γ₀ γ₁ σ i j -
              stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))) := rfl

private lemma prog_hess_22 (γ₀ γ₁ σ : ℝ) : progLogLikHessian d s γ₀ γ₁ σ 2 2 =
    -(1 / σ ^ 2) * (-(s.toSample.r : ℝ) +
      3 * ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 +
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (2 - stdResidual d s.toSample γ₀ γ₁ σ i j *
            (stdResidual d s.toSample γ₀ γ₁ σ i j -
              stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))) := rfl

private lemma hasDerivAt_progScoreGamma0_of_param {invSig : ℝ → ℝ} {invSig' : ℝ}
    {z : ∀ i, Fin (s.toSample.stepCount i) → ℝ → ℝ}
    {z' : ∀ i, Fin (s.toSample.stepCount i) → ℝ} {u : ℝ}
    (hinv : HasDerivAt invSig invSig' u) (hz : ∀ i j, HasDerivAt (z i j) (z' i j) u) :
    HasDerivAt (fun x ↦ invSig x * (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), z i j x +
      ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
        (s.stepRemoval i j : ℝ) * stdNormHazard (z i j x)))
      (invSig' * (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), z i j u +
        ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
          (s.stepRemoval i j : ℝ) * stdNormHazard (z i j u)) +
      invSig u * (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i), z' i j +
        ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
          (s.stepRemoval i j : ℝ) *
            (-stdNormHazard (z i j u) * (z i j u - stdNormHazard (z i j u)) * z' i j))) u := by
  have hsum := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ) z z' u
    fun i _ j _ ↦ hz i j
  have hhaz := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j x ↦ (s.stepRemoval i j : ℝ) * stdNormHazard (z i j x))
    (fun i j ↦ (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (z i j u) * (z i j u - stdNormHazard (z i j u)) * z' i j)) u
    fun i _ j _ ↦ ((hasDerivAt_stdNormHazard (z i j u)).comp u (hz i j)).const_mul _
  exact (hinv.mul (hsum.add hhaz)).congr_deriv
    (by dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply])

/-- Second partial derivative $\partial^2 l / \partial\gamma_0^2 = H_{00}$ (Eq. (26)). -/
theorem hasDerivAt_progScoreGamma0_gamma0 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₀ ↦ progScoreGamma0 d s g₀ γ₁ σ)
      (progLogLikHessian d s γ₀ γ₁ σ 0 0) γ₀ := by
  refine (hasDerivAt_progScoreGamma0_of_param d s (hasDerivAt_const γ₀ (1 / σ))
    (hasDerivAt_stdResidual_gamma0 d s.toSample γ₀ γ₁ σ)).congr_deriv ?_
  have hsum_r : ∑ i : Fin m, (s.toSample.stepCount i : ℝ) = s.toSample.r := by
    exact_mod_cast s.toSample.sum_stepCount
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    hsum_r, prog_hess_00]
  have hterm : ∀ i j, (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) * (-1 / σ)) =
      (1 / σ) * ((s.stepRemoval i j : ℝ) *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))) := fun i j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; field_simp; ring

/-- Mixed second partial derivative $\partial^2 l / \partial\gamma_1\partial\gamma_0 = H_{01}$
(Eq. (29)). -/
theorem hasDerivAt_progScoreGamma0_gamma1 (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun g₁ ↦ progScoreGamma0 d s γ₀ g₁ σ)
      (progLogLikHessian d s γ₀ γ₁ σ 0 1) γ₁ := by
  refine (hasDerivAt_progScoreGamma0_of_param d s (hasDerivAt_const γ₁ (1 / σ))
    (hasDerivAt_stdResidual_gamma1 d s.toSample γ₀ γ₁ σ)).congr_deriv ?_
  rw [prog_hess_01]; field_simp
  ring_nf
  simp_rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Mixed second partial derivative $\partial^2 l / \partial\sigma\partial\gamma_0 = H_{02}$
(Eq. (30)). -/
theorem hasDerivAt_progScoreGamma0_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ progScoreGamma0 d s γ₀ γ₁ u)
      (progLogLikHessian d s γ₀ γ₁ σ 0 2) σ := by
  refine (hasDerivAt_progScoreGamma0_of_param d s (hasDerivAt_const_div_prog 1 hσ)
    (hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hσ)).congr_deriv ?_
  rw [prog_hess_02]
  have hterm : ∀ i j, (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) *
        (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ)) =
      (1 / σ) * ((s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))) := fun i j ↦ by ring
  simp_rw [hterm, div_eq_mul_inv, mul_comm _ σ⁻¹, ← Finset.mul_sum]; field_simp
  simp_rw [sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second partial derivative $\partial^2 l / \partial\gamma_1^2 = H_{11}$ (Eq. (27)). -/
theorem hasDerivAt_progScoreGamma1_gamma1 (γ₀ γ₁ σ : ℝ) :
    HasDerivAt (fun g₁ ↦ progScoreGamma1 d s γ₀ g₁ σ)
      (progLogLikHessian d s γ₀ γ₁ σ 1 1) γ₁ := by
  have ht1 := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j g₁ ↦ stdResidual d s.toSample γ₀ g₁ σ i j * beta1 d s.toSample g₁ σ i j)
    (fun i j ↦ beta1 d s.toSample γ₁ σ i j * beta1 d s.toSample γ₁ σ i j +
      stdResidual d s.toSample γ₀ γ₁ σ i j * beta4 d s.toSample γ₁ σ i j) γ₁
    fun i _ j _ ↦ (hasDerivAt_stdResidual_gamma1 d s.toSample γ₀ γ₁ σ i j).mul
      (hasDerivAt_beta1_gamma1 d s.toSample γ₁ σ i j)
  have ht2 := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j g₁ ↦ beta2 d s.toSample g₁ i j) (fun i j ↦ beta5 d s.toSample γ₁ i j) γ₁
    fun i _ j _ ↦ hasDerivAt_beta2 d s.toSample γ₁ i j
  have hhaz := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j g₁ ↦ (s.stepRemoval i j : ℝ) *
      stdNormHazard (stdResidual d s.toSample γ₀ g₁ σ i j) * beta1 d s.toSample g₁ σ i j)
    (fun i j ↦ (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) *
        beta1 d s.toSample γ₁ σ i j) * beta1 d s.toSample γ₁ σ i j +
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        beta4 d s.toSample γ₁ σ i j) γ₁
    fun i _ j _ ↦ (((hasDerivAt_stdNormHazard _).comp γ₁
      (hasDerivAt_stdResidual_gamma1 d s.toSample γ₀ γ₁ σ i j)).const_mul _).mul
      (hasDerivAt_beta1_gamma1 d s.toSample γ₁ σ i j)
  refine ((ht1.neg.sub ht2).sub hhaz).congr_deriv ?_
  rw [prog_hess_11]
  simp_rw [sq, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Mixed second partial derivative $\partial^2 l / \partial\sigma\partial\gamma_1 = H_{12}$
(Eq. (31)). -/
theorem hasDerivAt_progScoreGamma1_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ progScoreGamma1 d s γ₀ γ₁ u)
      (progLogLikHessian d s γ₀ γ₁ σ 1 2) σ := by
  have ht1 := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j u ↦ stdResidual d s.toSample γ₀ γ₁ u i j * beta1 d s.toSample γ₁ u i j)
    (fun i j ↦ (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ) * beta1 d s.toSample γ₁ σ i j +
      stdResidual d s.toSample γ₀ γ₁ σ i j * (-beta1 d s.toSample γ₁ σ i j / σ)) σ
    fun i _ j _ ↦ (hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hσ i j).mul
      (hasDerivAt_beta1_sigma d s.toSample γ₁ hσ i j)
  have hhaz := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j u ↦ (s.stepRemoval i j : ℝ) *
      stdNormHazard (stdResidual d s.toSample γ₀ γ₁ u i j) * beta1 d s.toSample γ₁ u i j)
    (fun i j ↦ (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) *
        (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ)) * beta1 d s.toSample γ₁ σ i j +
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (-beta1 d s.toSample γ₁ σ i j / σ)) σ
    fun i _ j _ ↦ (((hasDerivAt_stdNormHazard _).comp σ
      (hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hσ i j)).const_mul _).mul
      (hasDerivAt_beta1_sigma d s.toSample γ₁ hσ i j)
  refine ((ht1.neg.sub (hasDerivAt_const σ _)).sub hhaz).congr_deriv ?_
  rw [prog_hess_12]
  have hterm1 : ∀ i j, (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ) *
      beta1 d s.toSample γ₁ σ i j + stdResidual d s.toSample γ₀ γ₁ σ i j *
      (-beta1 d s.toSample γ₁ σ i j / σ) =
      (-2 / σ) * (stdResidual d s.toSample γ₀ γ₁ σ i j * beta1 d s.toSample γ₁ σ i j) :=
    fun i j ↦ by ring
  have hterm2 : ∀ i j, (s.stepRemoval i j : ℝ) *
      (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (stdResidual d s.toSample γ₀ γ₁ σ i j -
          stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) *
        (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ)) * beta1 d s.toSample γ₁ σ i j +
      (s.stepRemoval i j : ℝ) * stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (-beta1 d s.toSample γ₁ σ i j / σ) =
      (-1 / σ) * ((s.stepRemoval i j : ℝ) * beta1 d s.toSample γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))) := fun i j ↦ by ring
  simp_rw [hterm1, hterm2, ← Finset.mul_sum]; field_simp; ring

/-- Second partial derivative $\partial^2 l / \partial\sigma^2 = H_{22}$ (Eq. (28)). -/
theorem hasDerivAt_progScoreSigma_sigma (γ₀ γ₁ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ progScoreSigma d s γ₀ γ₁ u)
      (progLogLikHessian d s γ₀ γ₁ σ 2 2) σ := by
  have hsq := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j u ↦ (stdResidual d s.toSample γ₀ γ₁ u i j) ^ 2)
    (fun i j ↦ 2 * stdResidual d s.toSample γ₀ γ₁ σ i j *
      (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ)) σ
    fun i _ j _ ↦ ((hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hσ i j).pow 2).congr_deriv
      (by norm_num)
  have hhaz := hasDerivAt_double_sum_prog Finset.univ (fun _ ↦ Finset.univ)
    (fun i j u ↦ (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ u i j *
      stdNormHazard (stdResidual d s.toSample γ₀ γ₁ u i j))
    (fun i j ↦ (s.stepRemoval i j : ℝ) * (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ) *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) +
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) *
          (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ))) σ
    fun i _ j _ ↦ ((hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hσ i j).const_mul _).mul
      ((hasDerivAt_stdNormHazard _).comp σ
        (hasDerivAt_stdResidual_sigma d s.toSample γ₀ γ₁ hσ i j))
  refine ((hasDerivAt_const_div_prog 1 hσ).mul
    ((hsq.const_add (-(s.toSample.r : ℝ))).add hhaz)).congr_deriv ?_
  rw [prog_hess_22]
  dsimp only [Pi.add_apply]
  have hterm1 : ∀ i j, 2 * stdResidual d s.toSample γ₀ γ₁ σ i j *
      (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ) =
      (-2 / σ) * (stdResidual d s.toSample γ₀ γ₁ σ i j) ^ 2 := fun i j ↦ by ring
  have hterm2 : ∀ i j, (s.stepRemoval i j : ℝ) * (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ) *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) +
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        (-stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) *
          (-stdResidual d s.toSample γ₀ γ₁ σ i j / σ)) =
      (-1 / σ) * ((s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))) := fun i j ↦ by ring
  simp_rw [hterm1, hterm2, ← Finset.mul_sum]; field_simp
  have hS : (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)) +
    (∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (1 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j)))) =
    ∑ i : Fin m, ∑ j : Fin (s.toSample.stepCount i),
      (s.stepRemoval i j : ℝ) * stdResidual d s.toSample γ₀ γ₁ σ i j *
        stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j) *
        (2 - stdResidual d s.toSample γ₀ γ₁ σ i j *
          (stdResidual d s.toSample γ₀ γ₁ σ i j -
            stdNormHazard (stdResidual d s.toSample γ₀ γ₁ σ i j))) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hS]

/-! ### Specializations to complete samples and conventional Type-II censoring (Section III) -/

private lemma prod_sub_factorial (r n : ℕ) (hrn : r ≤ n) :
    (∏ j : Fin r, ((n - j.val : ℕ) : ℝ)) = (n.factorial : ℝ) / ((n - r).factorial : ℝ) := by
  induction r with
  | zero =>
    simp only [Fin.prod_univ_zero, Nat.sub_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).symm
  | succ r ih =>
    have hrn' : r ≤ n := Nat.le_of_succ_le hrn
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih hrn']
    have hfac : (n - r).factorial = (n - r) * (n - (r + 1)).factorial := by
      have h1 : n - r = (n - (r + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    have hne1 : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((n - (r + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, Nat.cast_mul]
    field_simp [hne1, hne2]

/-- **Conventional Type-II censoring reduction (Section III, line 236)**:
when $R_1 = \dots = R_{r-1} = 0$ and $R_r = n - r$, the progressive normalizing constant equals
$n! / (n - r)!$, and `progLikelihood` coincides with `typeIILikelihood`. -/
theorem progNormConst_typeII
    (hR : ∀ k : Fin s.toSample.r,
      s.removal k = if k.val + 1 = s.toSample.r then s.toSample.n - s.toSample.r else 0) :
    progNormConst d s =
      (s.toSample.n.factorial : ℝ) / ((s.toSample.n - s.toSample.r).factorial : ℝ) := by
  rw [progNormConst, ← prod_sub_factorial s.toSample.r s.toSample.n s.toSample.hr_le]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let klast : Fin s.toSample.r := ⟨s.toSample.r - 1, Nat.sub_lt s.toSample.hr_pos zero_lt_one⟩
  have hmem_last : klast ∈ Finset.univ.filter (fun k : Fin s.toSample.r ↦ j.val ≤ k.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [klast]; omega⟩
  rw [← Finset.add_sum_erase _ _ hmem_last]
  have hlast_val : (s.removal klast : ℝ) + 1 = (s.toSample.n - s.toSample.r : ℕ) + 1 := by
    have hk_eq : klast.val + 1 = s.toSample.r := by
      have := s.toSample.hr_pos
      dsimp [klast]; omega
    rw [hR klast, ite_eq_left hk_eq]
  have herase_val :
      ∑ k ∈ (Finset.univ.filter (fun k : Fin s.toSample.r ↦ j.val ≤ k.val)).erase klast,
        ((s.removal k : ℝ) + 1) = (s.toSample.r - 1 - j.val : ℕ) := by
    have h1 : ∀ k ∈ (Finset.univ.filter (fun k : Fin s.toSample.r ↦ j.val ≤ k.val)).erase klast,
        ((s.removal k : ℝ) + 1) = 1 := by
      intro k hk
      have hne : k ≠ klast := (Finset.mem_erase.mp hk).1
      have hk_ne : ¬ k.val + 1 = s.toSample.r := by
        intro h; apply hne; ext; dsimp [klast]; omega
      rw [hR k, ite_eq_right hk_ne, Nat.cast_zero, zero_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard :
        ((Finset.univ.filter (fun k : Fin s.toSample.r ↦ j.val ≤ k.val)).erase klast).card =
          s.toSample.r - 1 - j.val := by
      rw [Finset.card_erase_of_mem hmem_last]
      have hfilt : (Finset.univ.filter (fun k : Fin s.toSample.r ↦ j.val ≤ k.val)).card =
          s.toSample.r - j.val := by
        rw [← Fin.card_Ici]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici,
          Fin.le_iff_val_le_val]
      rw [hfilt]; omega
    rw [hcard]
  rw [hlast_val, herase_val]
  have hcast : ((s.toSample.n - s.toSample.r : ℕ) : ℝ) + 1 +
      ((s.toSample.r - 1 - j.val : ℕ) : ℝ) = ((s.toSample.n - j.val : ℕ) : ℝ) := by
    have h1 : s.toSample.n - s.toSample.r + 1 + (s.toSample.r - 1 - j.val) =
        s.toSample.n - j.val := by
      have := s.toSample.hr_le; have := j.isLt; omega
    exact_mod_cast h1
  exact hcast

/-- Exact reduction of `progLikelihood` (Eq. (14)) to `typeIILikelihood` (Eq. (6))
under conventional Type-II censoring ($R_1 = \dots = R_{r-1} = 0, R_r = n - r$). -/
theorem progLikelihood_typeII (γ₀ γ₁ σ : ℝ)
    (hR : ∀ k : Fin s.toSample.r,
      s.removal k = if k.val + 1 = s.toSample.r then s.toSample.n - s.toSample.r else 0) :
    progLikelihood d s γ₀ γ₁ σ = typeIILikelihood d s.toSample γ₀ γ₁ σ := by
  rw [progLikelihood, progNormConst_typeII d s hR, typeIILikelihood_def, mul_assoc]
  congr 1
  let klast : Fin s.toSample.r := ⟨s.toSample.r - 1, Nat.sub_lt s.toSample.hr_pos zero_lt_one⟩
  let plast : Σ i : Fin m, Fin (s.toSample.stepCount i) := s.orderEquiv.symm klast
  have hplast_ord : s.globalOrder plast.1 plast.2 = klast := s.orderEquiv.apply_symm_apply klast
  obtain ⟨hstep_eq, htime_eq⟩ := s.maxFailure_globalOrder plast.1 plast.2 hplast_ord
  have hprod : (∏ i : Fin m, ∏ j : Fin (s.toSample.stepCount i),
      (d.cumExposurePdf γ₀ γ₁ σ (s.toSample.failureTime i j) *
        (1 - d.cumExposureCdf γ₀ γ₁ σ (s.toSample.failureTime i j)) ^ (s.stepRemoval i j))) =
      (∏ i : Fin m, ∏ j : Fin (s.toSample.stepCount i),
        d.cumExposurePdf γ₀ γ₁ σ (s.toSample.failureTime i j)) *
      (∏ i : Fin m, ∏ j : Fin (s.toSample.stepCount i),
        (1 - d.cumExposureCdf γ₀ γ₁ σ (s.toSample.failureTime i j)) ^ (s.stepRemoval i j)) := by
    simp_rw [Finset.prod_mul_distrib]
  rw [hprod]
  congr 1
  rw [← Fintype.prod_sigma (fun p : Σ i : Fin m, Fin (s.toSample.stepCount i) ↦
      (1 - d.cumExposureCdf γ₀ γ₁ σ (s.toSample.failureTime p.1 p.2)) ^ (s.stepRemoval p.1 p.2)),
    Finset.prod_eq_single plast]
  · have hk_eq : klast.val + 1 = s.toSample.r := by
      have := s.toSample.hr_pos; dsimp [klast]; omega
    rw [ProgressiveCensoredSample.stepRemoval, hplast_ord, hR klast, ite_eq_left hk_eq, ← htime_eq]
  · intro p _ hp
    have hne : s.globalOrder p.1 p.2 ≠ klast := by
      intro heq; apply hp; exact s.orderEquiv.injective (heq.trans hplast_ord.symm)
    have hk_ne : ¬ (s.globalOrder p.1 p.2).val + 1 = s.toSample.r := by
      intro h; apply hne; ext; dsimp [klast]; omega
    rw [ProgressiveCensoredSample.stepRemoval, hR (s.globalOrder p.1 p.2), ite_eq_right hk_ne,
      pow_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Exact reduction of `progLikelihood` (Eq. (14)) to `typeIILikelihood` (Eq. (6))
in the complete-sample case ($R_1 = \dots = R_r = 0$, hence $n = r$). -/
theorem progLikelihood_complete (γ₀ γ₁ σ : ℝ)
    (hR : ∀ k : Fin s.toSample.r, s.removal k = 0) :
    progLikelihood d s γ₀ γ₁ σ = typeIILikelihood d s.toSample γ₀ γ₁ σ := by
  have hrn : s.toSample.n = s.toSample.r := by
    have hsum := s.sum_removal
    simp [hR] at hsum
    have := s.toSample.hr_le
    omega
  refine progLikelihood_typeII d s γ₀ γ₁ σ fun k ↦ ?_
  rw [hR k, hrn, Nat.sub_self, ite_self]

/-! ### Concrete 3-step intended-domain witness (Section V, Table I) -/

/-- Concrete 3-step Arrhenius design from Section V (Table I) and Section VI:
change times $\tau_0 = 0, \tau_1 = 95, \tau_2 = 97.5$ and strictly decreasing Kelvin Arrhenius
stress covariates $x_i = 1 / (k V_i)$ with $k = 8.6173 \times 10^{-5}\,\text{eV/K}$
and temperatures $50^\circ\text{C} = 323.15\,\text{K}$, $150^\circ\text{C} = 423.15\,\text{K}$,
and $300^\circ\text{C} = 573.15\,\text{K}$. -/
def illustrativeDesign : StepStressDesign 3 where
  hm := by omega
  stress := ![arrheniusStress 8.6173e-5 323.15, arrheniusStress 8.6173e-5 423.15,
    arrheniusStress 8.6173e-5 573.15]
  changeTime := ![0, 95, 97.5]
  changeTime_zero := rfl
  strictMono_changeTime := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

/-- The Arrhenius covariates $x_i = 1 / (k V_i)$ of `illustrativeDesign` strictly decrease across
steps as temperature increases (Section V, footnote 4). -/
theorem illustrativeDesign_stress_strictAnti : StrictAnti illustrativeDesign.stress := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [illustrativeDesign, arrheniusStress_apply] <;> norm_num

/-- Concrete 3-step progressive Type-II censored sample ($n = 35, r = 3$, censoring scheme
$(32, 0, 0)$) on `illustrativeDesign` with one failure in each stress step from Table I. -/
def illustrativeSample : ProgressiveCensoredSample illustrativeDesign where
  toSample :=
    { n := 35
      r := 3
      hr_pos := by omega
      hr_le := by omega
      stepCount := ![1, 1, 1]
      sum_stepCount := by simp [Fin.sum_univ_three]
      failureTime := fun i _ ↦ match i with
        | ⟨0, _⟩ => 89.406
        | ⟨1, _⟩ => 95.018
        | ⟨2, _⟩ => 97.509
      changeTime_lt_failureTime := by
        intro i j; fin_cases i <;> simp [illustrativeDesign] <;> norm_num
      failureTime_le_changeTime := by
        intro i j h; fin_cases i <;> simp [illustrativeDesign] at h ⊢ <;> norm_num
      strictMono_failureTime := by
        intro i a b hab; fin_cases i <;> (fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim)
      maxFailureStep := ⟨2, by omega⟩
      stepCount_maxFailureStep_pos := by simp
      stepCount_eq_zero_of_gt := fun i hi ↦ by fin_cases i <;> simp at hi }
  globalOrder := fun i _ ↦ ⟨i.val, i.isLt⟩
  globalOrder_bij := by
    refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
    · rcases a with ⟨ia, ja⟩; rcases b with ⟨ib, jb⟩
      fin_cases ia <;> fin_cases ib <;> fin_cases ja <;> fin_cases jb <;> simp at hab ⊢
    · fin_cases k
      · exact ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, rfl⟩
      · exact ⟨⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩, rfl⟩
      · exact ⟨⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩, rfl⟩
  maxFailure_globalOrder := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, TypeIICensoredSample.maxFailureTime_def] at h ⊢
  removal := ![32, 0, 0]
  sum_removal := by simp [Fin.sum_univ_three]

/-- **Intended-domain joint witness (Section V, Table I)**: under the Section V parameter setting
$(\gamma_0, \gamma_1, \sigma) = (0.76, 0.107, 0.05)$ on `illustrativeDesign` and
`illustrativeSample`, the progressive likelihood is strictly positive and the observed Fisher
information matrix is symmetric. -/
theorem illustrative_joint_witness :
    0 < progLikelihood illustrativeDesign illustrativeSample 0.76 0.107 0.05 ∧
      (progObservedFisher illustrativeDesign illustrativeSample 0.76 0.107 0.05).IsSymm :=
  ⟨progLikelihood_pos illustrativeDesign illustrativeSample 0.76 0.107 (by norm_num),
   isSymm_progObservedFisher illustrativeDesign illustrativeSample 0.76 0.107 0.05⟩

end ProgressiveLikelihood

end Papers.arxiv_2005_06860
