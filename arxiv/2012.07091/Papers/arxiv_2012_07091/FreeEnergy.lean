module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Ghorbani, Reshad Hosseini, Seyed
   Pooya Shariatpanahi, Majid Nili Ahmadabadi, "Reinforcement Learning with Subspaces using Free
   Energy Paradigm", arXiv:2012.07091 (v1), https://arxiv.org/abs/2012.07091. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Free Energy Decision Making, Subspace Selection, and FETS Algorithms

Formalization of the single-step and two-step free energy decision-making models, subspace
free energy with Thompson sampling utility and perceptual aliasing regularization, Algorithm 1
(`FreeEnergy`), Algorithm 2 (`FETS` in discrete and continuous domains), and benchmark reward
functions from Ghorbani et al., *Reinforcement Learning with Subspaces using Free Energy Paradigm*.

## Main declarations

- `Papers.arxiv_2012_07091.singleStepFreeEnergy`, `Papers.arxiv_2012_07091.priorPartitionFn`,
  `Papers.arxiv_2012_07091.priorGibbsWeight`, `Papers.arxiv_2012_07091.priorGibbsPMF`,
  `Papers.arxiv_2012_07091.optimalSingleStepFreeEnergy`: single-step free energy functional,
  Boltzmann--Gibbs optimal policy, partition function, and variational optimality theorems
  bridged directly to `ProbabilityTheory.gibbsWeight` and `ProbabilityTheory.softMax`.
- `Papers.arxiv_2012_07091.twoStepFreeEnergy`,
  `Papers.arxiv_2012_07091.generalizedBellmanUtility`,
  `Papers.arxiv_2012_07091.twoStepFreeEnergy_inner_min_eq_singleStep`: two-step free energy
  under model uncertainty and generalized Bellman utility.
- `Papers.arxiv_2012_07091.HasPerceptualAliasing`,
  `Papers.arxiv_2012_07091.smoothedTSProb`, `Papers.arxiv_2012_07091.smoothedTSUtility`,
  `Papers.arxiv_2012_07091.effectiveUtility`,
  `Papers.arxiv_2012_07091.SatisfiesPAConstraint`,
  `Papers.arxiv_2012_07091.SatisfiesBehavioralKLConstraint`,
  `Papers.arxiv_2012_07091.subspaceFreeEnergy`,
  `Papers.arxiv_2012_07091.subspacePartitionFn`,
  `Papers.arxiv_2012_07091.optimalSubspaceWeight`,
  `Papers.arxiv_2012_07091.optimalSubspacePMF`,
  `Papers.arxiv_2012_07091.optimalSubspaceFreeEnergy`,
  `Papers.arxiv_2012_07091.freeEnergyEval`: subspace free energy formulation and Algorithm 1.
- `Papers.arxiv_2012_07091.selectBestModel`, `Papers.arxiv_2012_07091.dropoutTSPMF`,
  `Papers.arxiv_2012_07091.fetsStepDiscrete`, `Papers.arxiv_2012_07091.fetsStepContinuous`:
  Algorithm 2 (`FETS`) model selection and action policy computation.
- `Papers.arxiv_2012_07091.maze2DReward`, `Papers.arxiv_2012_07091.starcraftBWReward`,
  `Papers.arxiv_2012_07091.continuousMazeReward`: benchmark environment reward functions.

## Source correspondence

Corresponds to `tex/`
(`Preliminaries.tex`, `ProposedMethod.tex`, `Experiments.tex`, `Appendices.tex`):
- `Preliminaries.tex` (Section 3.1.3), Eq. (13): `dropoutTSPMF`.
- `Preliminaries.tex` (Section 3.2), Eqs. (14)--(16): `singleStepFreeEnergy`,
  `priorPartitionFn`, `priorGibbsWeight`, `priorGibbsPMF`, `optimalSingleStepFreeEnergy`,
  `singleStepFreeEnergy_sub_optimal_eq_kl`, `optimalSingleStepFreeEnergy_le`,
  `singleStepFreeEnergy_eq_optimal_iff`, `twoStepFreeEnergy`, `generalizedBellmanUtility`,
  `twoStepFreeEnergy_inner_min_eq_singleStep`.
- `ProposedMethod.tex` (Section 4), Eqs. (17)--(24), Footnotes 1--2, Algorithm 1,
  and Algorithm 2: `HasPerceptualAliasing`, `smoothedTSProb`,
  `smoothedTSUtility`, `effectiveUtility`, `SatisfiesPAConstraint`, `satisfiesPAConstraint_main`,
  `SatisfiesBehavioralKLConstraint`, `subspaceFreeEnergy`,
  `subspaceFreeEnergy_eq_singleStepFreeEnergy`, `subspacePartitionFn`, `optimalSubspaceWeight`,
  `optimalSubspacePMF`, `optimalSubspaceFreeEnergy`, `freeEnergyEval`,
  `optimalSubspaceFreeEnergy_le`, `subspaceFreeEnergy_eq_optimal_iff`, `selectBestModel`,
  `fetsStepDiscrete`, `fetsStepContinuous`.
- `Experiments.tex` (Section 5.2), Eq. (25):
  `subspaceFreeEnergy_eq_entropy_add_kl_of_ts_behavioral`.
- `Appendices.tex`, Appendices B, C (Eq. (27)), and D (Eq. (28)): `maze2DReward`,
  `starcraftBWReward`, `continuousMazeReward`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_07091

/-! ### Single-Step and Two-Step Free Energy Decision Making -/

section SingleStepFreeEnergy

/-- Single-step informational free energy
$F(\pi) = \sum_{a \in A} \pi(a)\left(\frac{1}{\alpha}\log\frac{\pi(a)}{p_0(a)} - U(a)\right)$. -/
def singleStepFreeEnergy {A : Type*} [Fintype A] (π p₀ : PMF A) (U : A → ℝ) (α : ℝ) : ℝ :=
  ∑ a : A, (π a).toReal * ((1 / α) * Real.log ((π a).toReal / (p₀ a).toReal) - U a)

/-- Definitional unfolding of `singleStepFreeEnergy`. -/
lemma singleStepFreeEnergy_def {A : Type*} [Fintype A] (π p₀ : PMF A) (U : A → ℝ) (α : ℝ) :
    singleStepFreeEnergy π p₀ U α =
      ∑ a : A, (π a).toReal * ((1 / α) * Real.log ((π a).toReal / (p₀ a).toReal) - U a) :=
  (rfl)

/-- Prior-weighted partition function $Z = \sum_{a \in A} p_0(a) \exp(\alpha U(a))$. -/
def priorPartitionFn {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) : ℝ :=
  ∑ a : A, (p₀ a).toReal * Real.exp (α * U a)

/-- Definitional unfolding of `priorPartitionFn`. -/
lemma priorPartitionFn_def {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) :
    priorPartitionFn p₀ U α = ∑ a : A, (p₀ a).toReal * Real.exp (α * U a) := (rfl)

/-- Nonnegativity of `priorPartitionFn`. -/
lemma priorPartitionFn_nonneg {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) :
    0 ≤ priorPartitionFn p₀ U α :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-- Strict positivity of `priorPartitionFn` on a finite nonempty action space when $p_0 > 0$. -/
lemma priorPartitionFn_pos {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A)
    (hp₀ : ∀ a, p₀ a ≠ 0) (U : A → ℝ) (α : ℝ) :
    0 < priorPartitionFn p₀ U α :=
  Finset.sum_pos (fun a _ ↦
    mul_pos (ENNReal.toReal_pos (hp₀ a) (p₀.apply_ne_top a)) (Real.exp_pos _))
    Finset.univ_nonempty

/-- Optimal prior-tilted Boltzmann--Gibbs action weight
$\pi^*(a) = p_0(a)\exp(\alpha U(a)) / Z$. -/
def priorGibbsWeight {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) (a : A) : ℝ :=
  (p₀ a).toReal * Real.exp (α * U a) / priorPartitionFn p₀ U α

/-- Definitional unfolding of `priorGibbsWeight`. -/
lemma priorGibbsWeight_def {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) (a : A) :
    priorGibbsWeight p₀ U α a = (p₀ a).toReal * Real.exp (α * U a) / priorPartitionFn p₀ U α :=
  (rfl)

/-- Nonnegativity of `priorGibbsWeight`. -/
lemma priorGibbsWeight_nonneg {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) (a : A) :
    0 ≤ priorGibbsWeight p₀ U α a :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (priorPartitionFn_nonneg p₀ U α)

/-- Strict positivity of `priorGibbsWeight` when $p_0 > 0$. -/
lemma priorGibbsWeight_pos {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A)
    (hp₀ : ∀ a, p₀ a ≠ 0) (U : A → ℝ) (α : ℝ) (a : A) :
    0 < priorGibbsWeight p₀ U α a :=
  div_pos (mul_pos (ENNReal.toReal_pos (hp₀ a) (p₀.apply_ne_top a)) (Real.exp_pos _))
    (priorPartitionFn_pos p₀ hp₀ U α)

/-- Normalization of `priorGibbsWeight` over a finite nonempty action space. -/
@[simp]
lemma sum_priorGibbsWeight {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A)
    (hp₀ : ∀ a, p₀ a ≠ 0) (U : A → ℝ) (α : ℝ) :
    ∑ a : A, priorGibbsWeight p₀ U α a = 1 := by
  simp only [priorGibbsWeight_def, ← Finset.sum_div, ← priorPartitionFn_def,
    div_self (priorPartitionFn_pos p₀ hp₀ U α).ne']

/-- Optimal prior-tilted Boltzmann--Gibbs policy as a `PMF A`. -/
def priorGibbsPMF {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0)
    (U : A → ℝ) (α : ℝ) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (priorGibbsWeight p₀ U α a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ priorGibbsWeight_nonneg p₀ U α a,
      sum_priorGibbsWeight p₀ hp₀ U α, ENNReal.ofReal_one])

/-- Definitional unfolding of `priorGibbsPMF`. -/
lemma priorGibbsPMF_def {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0)
    (U : A → ℝ) (α : ℝ) :
    priorGibbsPMF p₀ hp₀ U α =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (priorGibbsWeight p₀ U α a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ priorGibbsWeight_nonneg p₀ U α a,
          sum_priorGibbsWeight p₀ hp₀ U α, ENNReal.ofReal_one]) :=
  (rfl)

/-- Evaluation formula for `priorGibbsPMF` at an action `a`. -/
lemma priorGibbsPMF_apply {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0)
    (U : A → ℝ) (α : ℝ) (a : A) :
    priorGibbsPMF p₀ hp₀ U α a = ENNReal.ofReal (priorGibbsWeight p₀ U α a) :=
  (rfl)

/-- Converting `priorGibbsPMF p₀ hp₀ U α a` to `ℝ` recovers `priorGibbsWeight p₀ U α a`. -/
@[simp]
lemma toReal_priorGibbsPMF_apply {A : Type*} [Fintype A] [Nonempty A] (p₀ : PMF A)
    (hp₀ : ∀ a, p₀ a ≠ 0) (U : A → ℝ) (α : ℝ) (a : A) :
    (priorGibbsPMF p₀ hp₀ U α a).toReal = priorGibbsWeight p₀ U α a :=
  ENNReal.toReal_ofReal (priorGibbsWeight_nonneg p₀ U α a)

/-- Optimal single-step free energy $F^* = -\frac{1}{\alpha} \log Z$. -/
def optimalSingleStepFreeEnergy {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) : ℝ :=
  -(1 / α) * Real.log (priorPartitionFn p₀ U α)

/-- Definitional unfolding of `optimalSingleStepFreeEnergy`. -/
lemma optimalSingleStepFreeEnergy_def {A : Type*} [Fintype A] (p₀ : PMF A) (U : A → ℝ) (α : ℝ) :
    optimalSingleStepFreeEnergy p₀ U α = -(1 / α) * Real.log (priorPartitionFn p₀ U α) :=
  (rfl)

private lemma exp_shifted_utility_eq {A : Type*} (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (U : A → ℝ) (a : A) :
    Real.exp ((U a + (1 / α) * Real.log (p₀ a).toReal) / (1 / α)) =
      (p₀ a).toReal * Real.exp (α * U a) := by
  have hp : 0 < (p₀ a).toReal := ENNReal.toReal_pos (hp₀ a) (p₀.apply_ne_top a)
  have hexp : (U a + (1 / α) * Real.log (p₀ a).toReal) / (1 / α) =
      α * U a + Real.log (p₀ a).toReal := by
    field_simp
  rw [hexp, Real.exp_add, Real.exp_log hp, mul_comm]

/-- Bridge between `priorGibbsWeight` and `ProbabilityTheory.gibbsWeight` at temperature
$\tau = 1 / \alpha$ and shifted utility $q(a) = U(a) + \frac{1}{\alpha}\log p_0(a)$. -/
theorem priorGibbsWeight_eq_gibbsWeight {A : Type*} [Fintype A] (p₀ : PMF A)
    (hp₀ : ∀ a, p₀ a ≠ 0) {α : ℝ} (hα : α ≠ 0) (U : A → ℝ) (a : A) :
    priorGibbsWeight p₀ U α a =
      ProbabilityTheory.gibbsWeight (1 / α)
        (fun b ↦ U b + (1 / α) * Real.log (p₀ b).toReal) a := by
  rw [priorGibbsWeight_def, priorPartitionFn_def, ProbabilityTheory.gibbsWeight_def]
  simp only [exp_shifted_utility_eq p₀ hp₀ hα U]

/-- Bridge between `optimalSingleStepFreeEnergy` and `-ProbabilityTheory.softMax` at
temperature $\tau = 1 / \alpha$ and shifted utility $q(a) = U(a) + \frac{1}{\alpha}\log p_0(a)$. -/
theorem optimalSingleStepFreeEnergy_eq_neg_softMax {A : Type*} [Fintype A] (p₀ : PMF A)
    (hp₀ : ∀ a, p₀ a ≠ 0) {α : ℝ} (hα : α ≠ 0) (U : A → ℝ) :
    optimalSingleStepFreeEnergy p₀ U α =
      -ProbabilityTheory.softMax (1 / α)
        (fun b ↦ U b + (1 / α) * Real.log (p₀ b).toReal) := by
  rw [optimalSingleStepFreeEnergy_def, priorPartitionFn_def, ProbabilityTheory.softMax_def]
  simp only [exp_shifted_utility_eq p₀ hp₀ hα U]
  ring

private lemma singleStepFreeEnergy_eq_neg_expectation_add_entropy {A : Type*} [Fintype A]
    (π p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0) (U : A → ℝ) (α : ℝ) :
    singleStepFreeEnergy π p₀ U α =
      -(∑ a : A, (π a).toReal * (U a + (1 / α) * Real.log (p₀ a).toReal) +
        (1 / α) * ∑ a : A, Real.negMulLog (π a).toReal) := by
  rw [singleStepFreeEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (π a).toReal 0 with hπ | hπ
  · simp [hπ]
  · have hp : 0 < (p₀ a).toReal := ENNReal.toReal_pos (hp₀ a) (p₀.apply_ne_top a)
    rw [Real.log_div hπ hp.ne', Real.negMulLog_def]
    ring

/-- Exact KL divergence identity
$F(\pi) - F^* = \frac{1}{\alpha} D_{\mathrm{KL}}(\pi \,\|\, \pi^*)$. -/
theorem singleStepFreeEnergy_sub_optimal_eq_kl {A : Type*} [Fintype A] [Nonempty A]
    (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0) {α : ℝ} (hα : 0 < α) (π : PMF A) (U : A → ℝ) :
    singleStepFreeEnergy π p₀ U α - optimalSingleStepFreeEnergy p₀ U α =
      (1 / α) * ∑ a : A, (π a).toReal * Real.log ((π a).toReal / priorGibbsWeight p₀ U α a) := by
  set q : A → ℝ := fun b ↦ U b + (1 / α) * Real.log (p₀ b).toReal
  have h1 : singleStepFreeEnergy π p₀ U α - optimalSingleStepFreeEnergy p₀ U α =
      ProbabilityTheory.softMax (1 / α) q -
        (∑ a : A, (π a).toReal * q a + (1 / α) * ∑ a : A, Real.negMulLog (π a).toReal) := by
    rw [singleStepFreeEnergy_eq_neg_expectation_add_entropy π p₀ hp₀ U α,
      optimalSingleStepFreeEnergy_eq_neg_softMax p₀ hp₀ hα.ne' U]
    ring
  rw [h1, ProbabilityTheory.softMax_sub_expectation_add_entropy (one_div_pos.mpr hα) q π]
  refine congr_arg ((1 / α) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [priorGibbsWeight_eq_gibbsWeight p₀ hp₀ hα.ne' U a]

/-- Variational lower bound $F^* \le F(\pi)$ for $\alpha > 0$. -/
theorem optimalSingleStepFreeEnergy_le {A : Type*} [Fintype A] [Nonempty A]
    (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0) {α : ℝ} (hα : 0 < α) (π : PMF A) (U : A → ℝ) :
    optimalSingleStepFreeEnergy p₀ U α ≤ singleStepFreeEnergy π p₀ U α := by
  set q : A → ℝ := fun b ↦ U b + (1 / α) * Real.log (p₀ b).toReal
  rw [singleStepFreeEnergy_eq_neg_expectation_add_entropy π p₀ hp₀ U α,
    optimalSingleStepFreeEnergy_eq_neg_softMax p₀ hp₀ hα.ne' U, neg_le_neg_iff]
  exact ProbabilityTheory.expectation_add_entropy_le_softMax (one_div_pos.mpr hα) q π

/-- Equality characterization $F(\pi) = F^* \iff \pi = \pi^*$ for $\alpha > 0$. -/
theorem singleStepFreeEnergy_eq_optimal_iff {A : Type*} [Fintype A] [Nonempty A]
    (p₀ : PMF A) (hp₀ : ∀ a, p₀ a ≠ 0) {α : ℝ} (hα : 0 < α) (π : PMF A) (U : A → ℝ) :
    singleStepFreeEnergy π p₀ U α = optimalSingleStepFreeEnergy p₀ U α ↔
      π = priorGibbsPMF p₀ hp₀ U α := by
  set q : A → ℝ := fun b ↦ U b + (1 / α) * Real.log (p₀ b).toReal
  have hg : ProbabilityTheory.gibbsPMF (1 / α) q = priorGibbsPMF p₀ hp₀ U α := by
    ext a
    rw [ProbabilityTheory.gibbsPMF_apply, priorGibbsPMF_apply,
      priorGibbsWeight_eq_gibbsWeight p₀ hp₀ hα.ne' U a]
  rw [← sub_eq_zero, singleStepFreeEnergy_eq_neg_expectation_add_entropy π p₀ hp₀ U α,
    optimalSingleStepFreeEnergy_eq_neg_softMax p₀ hp₀ hα.ne' U]
  have hsub : -(∑ a : A, (π a).toReal * q a + (1 / α) * ∑ a : A, Real.negMulLog (π a).toReal) -
      -ProbabilityTheory.softMax (1 / α) q =
      ProbabilityTheory.softMax (1 / α) q -
        (∑ a : A, (π a).toReal * q a + (1 / α) * ∑ a : A, Real.negMulLog (π a).toReal) := by
    ring
  rw [hsub, ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
    (one_div_pos.mpr hα) q π, hg]

end SingleStepFreeEnergy

section TwoStepFreeEnergy

/-- Two-step nested free energy functional under latent model uncertainty $\theta \in \Theta$:
$F(\pi, p) = \mathbb{E}_\pi\left[\frac{1}{\alpha}\log\frac{\pi(a)}{p_0(a)} +
\mathbb{E}_{p(\cdot|a)}\left[\frac{1}{\beta}\log\frac{p(\theta|a)}{p_0(\theta|a)} -
U(a, \theta)\right]\right]$. -/
def twoStepFreeEnergy {A Θ : Type*} [Fintype A] [Fintype Θ]
    (π p₀ : PMF A) (p p₀_lat : A → PMF Θ) (U : A → Θ → ℝ) (α β : ℝ) : ℝ :=
  ∑ a : A, (π a).toReal * ((1 / α) * Real.log ((π a).toReal / (p₀ a).toReal) +
    singleStepFreeEnergy (p a) (p₀_lat a) (fun θ ↦ U a θ) β)

/-- Definitional unfolding of `twoStepFreeEnergy`. -/
lemma twoStepFreeEnergy_def {A Θ : Type*} [Fintype A] [Fintype Θ]
    (π p₀ : PMF A) (p p₀_lat : A → PMF Θ) (U : A → Θ → ℝ) (α β : ℝ) :
    twoStepFreeEnergy π p₀ p p₀_lat U α β =
      ∑ a : A, (π a).toReal * ((1 / α) * Real.log ((π a).toReal / (p₀ a).toReal) +
        singleStepFreeEnergy (p a) (p₀_lat a) (fun θ ↦ U a θ) β) :=
  (rfl)

/-- Generalized Bellman utility
$U(a, \theta, s) = \mathbb{E}_{T_\theta(s'|a,s)}[R_{s,a}^{s'} - \gamma F(s')]$. -/
def generalizedBellmanUtility {S A Θ : Type*} [Fintype S]
    (T : Θ → S → A → PMF S) (R : S → A → S → ℝ) (γ : ℝ) (F : S → ℝ)
    (a : A) (θ : Θ) (s : S) : ℝ :=
  ∑ s' : S, (T θ s a s').toReal * (R s a s' - γ * F s')

/-- Definitional unfolding of `generalizedBellmanUtility`. -/
lemma generalizedBellmanUtility_def {S A Θ : Type*} [Fintype S]
    (T : Θ → S → A → PMF S) (R : S → A → S → ℝ) (γ : ℝ) (F : S → ℝ)
    (a : A) (θ : Θ) (s : S) :
    generalizedBellmanUtility T R γ F a θ s =
      ∑ s' : S, (T θ s a s').toReal * (R s a s' - γ * F s') :=
  (rfl)

/-- Evaluation formula for `generalizedBellmanUtility`. -/
@[simp]
lemma generalizedBellmanUtility_apply {S A Θ : Type*} [Fintype S]
    (T : Θ → S → A → PMF S) (R : S → A → S → ℝ) (γ : ℝ) (F : S → ℝ)
    (a : A) (θ : Θ) (s : S) :
    generalizedBellmanUtility T R γ F a θ s =
      ∑ s' : S, (T θ s a s').toReal * (R s a s' - γ * F s') :=
  (rfl)

/-- Lower bound reducing two-step free energy over any latent belief $p(\cdot|a)$ to single-step
free energy with effective utility $-F^*_\beta(a)$. -/
theorem singleStepFreeEnergy_le_twoStepFreeEnergy {A Θ : Type*} [Fintype A] [Fintype Θ]
    [Nonempty Θ] (π p₀ : PMF A) (p p₀_lat : A → PMF Θ)
    (hp₀_lat : ∀ a θ, p₀_lat a θ ≠ 0) (U : A → Θ → ℝ) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    singleStepFreeEnergy π p₀
        (fun a ↦ -optimalSingleStepFreeEnergy (p₀_lat a) (fun θ ↦ U a θ) β) α ≤
      twoStepFreeEnergy π p₀ p p₀_lat U α β := by
  rw [singleStepFreeEnergy_def, twoStepFreeEnergy_def]
  refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hmin := optimalSingleStepFreeEnergy_le (p₀_lat a) (hp₀_lat a) hβ (p a) (fun θ ↦ U a θ)
  linarith

/-- Inner minimization of `twoStepFreeEnergy` over latent beliefs attains the single-step free
energy with effective utility $-F^*_\beta(a)$ at the posterior Gibbs belief. -/
theorem twoStepFreeEnergy_inner_min_eq_singleStep {A Θ : Type*} [Fintype A] [Fintype Θ]
    [Nonempty Θ] (π p₀ : PMF A) (p₀_lat : A → PMF Θ)
    (hp₀_lat : ∀ a θ, p₀_lat a θ ≠ 0) (U : A → Θ → ℝ) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    twoStepFreeEnergy π p₀
        (fun a ↦ priorGibbsPMF (p₀_lat a) (hp₀_lat a) (fun θ ↦ U a θ) β) p₀_lat U α β =
      singleStepFreeEnergy π p₀
        (fun a ↦ -optimalSingleStepFreeEnergy (p₀_lat a) (fun θ ↦ U a θ) β) α := by
  rw [twoStepFreeEnergy_def, singleStepFreeEnergy_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have heq := (singleStepFreeEnergy_eq_optimal_iff (p₀_lat a) (hp₀_lat a) hβ
    (priorGibbsPMF (p₀_lat a) (hp₀_lat a) (fun θ ↦ U a θ) β) (fun θ ↦ U a θ)).mpr rfl
  rw [heq]
  ring

end TwoStepFreeEnergy

/-! ### Subspace Free Energy, Algorithm 1, and Algorithm 2 (FETS) -/

section SubspaceFreeEnergy

/-- Perceptual aliasing predicate for a feature projection $\Phi : S \to S_{\mathrm{sub}}$ and a
state-dependent mapping $\pi : S \to \alpha$: two states with identical projection $\Phi(s_1) =
\Phi(s_2)$ have distinct values $\pi(s_1) \ne \pi(s_2)$. -/
def HasPerceptualAliasing {S S_sub α : Type*} (Φ : S → S_sub) (π : S → α) : Prop :=
  ∃ s₁ s₂ : S, Φ s₁ = Φ s₂ ∧ π s₁ ≠ π s₂

/-- Definitional unfolding of `HasPerceptualAliasing`. -/
lemma hasPerceptualAliasing_def {S S_sub α : Type*} (Φ : S → S_sub) (π : S → α) :
    HasPerceptualAliasing Φ π = (∃ s₁ s₂ : S, Φ s₁ = Φ s₂ ∧ π s₁ ≠ π s₂) :=
  (rfl)

/-- Characterization of `HasPerceptualAliasing`. -/
@[simp]
lemma hasPerceptualAliasing_iff {S S_sub α : Type*} {Φ : S → S_sub} {π : S → α} :
    HasPerceptualAliasing Φ π ↔ ∃ s₁ s₂ : S, Φ s₁ = Φ s₂ ∧ π s₁ ≠ π s₂ :=
  Iff.rfl

/-- The identity state space projection has no perceptual aliasing. -/
theorem not_hasPerceptualAliasing_id {S α : Type*} (π : S → α) :
    ¬ HasPerceptualAliasing (id : S → S) π := by
  rintro ⟨s₁, s₂, hEq, hNe⟩
  exact hNe (congr_arg π hEq)

/-- Smoothed Thompson sampling action probability $\max(\pi_{TS}(a), \xi)$ avoiding $\log 0$. -/
def smoothedTSProb {A : Type*} (ξ : ℝ) (πTS : PMF A) (a : A) : ℝ :=
  max (πTS a).toReal ξ

/-- Definitional unfolding of `smoothedTSProb`. -/
lemma smoothedTSProb_def {A : Type*} (ξ : ℝ) (πTS : PMF A) (a : A) :
    smoothedTSProb ξ πTS a = max (πTS a).toReal ξ := (rfl)

/-- `smoothedTSProb` is strictly positive whenever $\xi > 0$. -/
lemma smoothedTSProb_pos {A : Type*} {ξ : ℝ} (hξ : 0 < ξ) (πTS : PMF A) (a : A) :
    0 < smoothedTSProb ξ πTS a :=
  lt_of_lt_of_le hξ (le_max_right _ _)

/-- `smoothedTSProb` is at most $1$ when $\xi \le 1$. -/
lemma smoothedTSProb_le_one {A : Type*} {ξ : ℝ} (hξ₁ : ξ ≤ 1) (πTS : PMF A) (a : A) :
    smoothedTSProb ξ πTS a ≤ 1 :=
  max_le ((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one πTS a)).trans_eq
    ENNReal.toReal_one) hξ₁

/-- Smoothed Thompson sampling utility $U(a) = \log \max(\pi_{TS}(a), \xi)$. -/
def smoothedTSUtility {A : Type*} (ξ : ℝ) (πTS : PMF A) (a : A) : ℝ :=
  Real.log (smoothedTSProb ξ πTS a)

/-- Definitional unfolding of `smoothedTSUtility`. -/
lemma smoothedTSUtility_def {A : Type*} (ξ : ℝ) (πTS : PMF A) (a : A) :
    smoothedTSUtility ξ πTS a = Real.log (smoothedTSProb ξ πTS a) := (rfl)

/-- Lower bound $\log \xi \le U(a)$ for $0 < \xi$. -/
lemma log_le_smoothedTSUtility {A : Type*} {ξ : ℝ} (hξ : 0 < ξ) (πTS : PMF A) (a : A) :
    Real.log ξ ≤ smoothedTSUtility ξ πTS a :=
  Real.log_le_log hξ (le_max_right _ _)

/-- Nonpositivity $U(a) \le 0$ for $0 < \xi \le 1$. -/
lemma smoothedTSUtility_nonpos {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (πTS : PMF A) (a : A) :
    smoothedTSUtility ξ πTS a ≤ 0 :=
  Real.log_nonpos (smoothedTSProb_pos hξ₀ πTS a).le (smoothedTSProb_le_one hξ₁ πTS a)

/-- Effective regularized utility
$\tilde{U}(a, s, m) = U(a, s, m) - \frac{1}{\beta}(U(a, s, m) - U(a, s, m_{\mathrm{Main}}))$. -/
def effectiveUtility {A : Type*} (ξ β : ℝ) (πTS_m πTS_main : PMF A) (a : A) : ℝ :=
  smoothedTSUtility ξ πTS_m a -
    (1 / β) * (smoothedTSUtility ξ πTS_m a - smoothedTSUtility ξ πTS_main a)

/-- Definitional unfolding of `effectiveUtility`. -/
lemma effectiveUtility_def {A : Type*} (ξ β : ℝ) (πTS_m πTS_main : PMF A) (a : A) :
    effectiveUtility ξ β πTS_m πTS_main a =
      smoothedTSUtility ξ πTS_m a -
        (1 / β) * (smoothedTSUtility ξ πTS_m a - smoothedTSUtility ξ πTS_main a) :=
  (rfl)

/-- On the main space ($\pi_{TS,m} = \pi_{TS,\mathrm{Main}}$), `effectiveUtility` coincides with
`smoothedTSUtility`. -/
@[simp]
lemma effectiveUtility_self {A : Type*} (ξ β : ℝ) (πTS_main : PMF A) (a : A) :
    effectiveUtility ξ β πTS_main πTS_main a = smoothedTSUtility ξ πTS_main a := by
  simp [effectiveUtility_def]

/-- Convex-combination identity
$\tilde{U}(a) = \frac{1}{\beta} U_{\mathrm{Main}}(a) + \frac{\beta - 1}{\beta} U_m(a)$
for $\beta \ne 0$. -/
theorem effectiveUtility_eq_weighted_log {A : Type*} (ξ : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (πTS_m πTS_main : PMF A) (a : A) :
    effectiveUtility ξ β πTS_m πTS_main a =
      (1 / β) * smoothedTSUtility ξ πTS_main a +
        ((β - 1) / β) * smoothedTSUtility ξ πTS_m a := by
  rw [effectiveUtility_def]
  field_simp
  ring

/-- Nonpositivity $\tilde{U}(a) \le 0$ for $0 < \xi \le 1$ and $1 \le \beta$. -/
lemma effectiveUtility_nonpos {A : Type*} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    {β : ℝ} (hβ : 1 ≤ β) (πTS_m πTS_main : PMF A) (a : A) :
    effectiveUtility ξ β πTS_m πTS_main a ≤ 0 := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  rw [effectiveUtility_eq_weighted_log ξ hβpos.ne' πTS_m πTS_main a]
  have h1 : 0 ≤ 1 / β := div_nonneg zero_le_one hβpos.le
  have h2 : 0 ≤ (β - 1) / β := div_nonneg (sub_nonneg.mpr hβ) hβpos.le
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos h1 (smoothedTSUtility_nonpos hξ₀ hξ₁ πTS_main a))
    (mul_nonpos_of_nonneg_of_nonpos h2 (smoothedTSUtility_nonpos hξ₀ hξ₁ πTS_m a))

/-- Perceptual aliasing consistency constraint
$\mathbb{E}_\pi[U(a, s, m)] - \mathbb{E}_\pi[U(a, s, m_{\mathrm{Main}})] < K_1$. -/
def SatisfiesPAConstraint {A : Type*} [Fintype A]
    (ξ K₁ : ℝ) (π πTS_m πTS_main : PMF A) : Prop :=
  (∑ a : A, (π a).toReal * smoothedTSUtility ξ πTS_m a) -
    (∑ a : A, (π a).toReal * smoothedTSUtility ξ πTS_main a) < K₁

/-- Definitional unfolding of `SatisfiesPAConstraint`. -/
lemma satisfiesPAConstraint_def {A : Type*} [Fintype A]
    (ξ K₁ : ℝ) (π πTS_m πTS_main : PMF A) :
    SatisfiesPAConstraint ξ K₁ π πTS_m πTS_main =
      ((∑ a : A, (π a).toReal * smoothedTSUtility ξ πTS_m a) -
        (∑ a : A, (π a).toReal * smoothedTSUtility ξ πTS_main a) < K₁) :=
  (rfl)

/-- Characterization of `SatisfiesPAConstraint`. -/
@[simp]
lemma satisfiesPAConstraint_iff {A : Type*} [Fintype A]
    {ξ K₁ : ℝ} {π πTS_m πTS_main : PMF A} :
    SatisfiesPAConstraint ξ K₁ π πTS_m πTS_main ↔
      (∑ a : A, (π a).toReal * smoothedTSUtility ξ πTS_m a) -
        (∑ a : A, (π a).toReal * smoothedTSUtility ξ πTS_main a) < K₁ :=
  Iff.rfl

/-- For the main space ($m = m_{\mathrm{Main}}$), the perceptual aliasing constraint holds for any
$K_1 > 0$. -/
theorem satisfiesPAConstraint_main {A : Type*} [Fintype A]
    {ξ K₁ : ℝ} (hK₁ : 0 < K₁) (π πTS_main : PMF A) :
    SatisfiesPAConstraint ξ K₁ π πTS_main πTS_main := by
  rw [satisfiesPAConstraint_iff, sub_self]
  exact hK₁

/-- Behavioral policy proximity constraint
$D_{\mathrm{KL}}(\pi(\cdot|s,m) \,\|\, \pi_B(\cdot|s,m)) < K_2$. -/
def SatisfiesBehavioralKLConstraint {A : Type*} [Fintype A]
    (K₂ : ℝ) (π πB : PMF A) : Prop :=
  (∑ a : A, (π a).toReal * Real.log ((π a).toReal / (πB a).toReal)) < K₂

/-- Definitional unfolding of `SatisfiesBehavioralKLConstraint`. -/
lemma satisfiesBehavioralKLConstraint_def {A : Type*} [Fintype A]
    (K₂ : ℝ) (π πB : PMF A) :
    SatisfiesBehavioralKLConstraint K₂ π πB =
      ((∑ a : A, (π a).toReal * Real.log ((π a).toReal / (πB a).toReal)) < K₂) :=
  (rfl)

/-- Characterization of `SatisfiesBehavioralKLConstraint`. -/
@[simp]
lemma satisfiesBehavioralKLConstraint_iff {A : Type*} [Fintype A]
    {K₂ : ℝ} {π πB : PMF A} :
    SatisfiesBehavioralKLConstraint K₂ π πB ↔
      (∑ a : A, (π a).toReal * Real.log ((π a).toReal / (πB a).toReal)) < K₂ :=
  Iff.rfl

/-- Subspace free energy objective
$F(s, m, \pi) = \mathbb{E}_\pi\left[\frac{1}{\alpha}\log\frac{\pi(a)}{\pi_B(a)} +
\frac{1}{\beta}\log\frac{\pi_{TS}(a|s,m)}{\pi_{TS}(a|s,m_{\mathrm{Main}})} -
\log\pi_{TS}(a|s,m)\right]$. -/
def subspaceFreeEnergy {A : Type*} [Fintype A]
    (ξ α β : ℝ) (π πB πTS_m πTS_main : PMF A) : ℝ :=
  ∑ a : A, (π a).toReal * ((1 / α) * Real.log ((π a).toReal / (πB a).toReal) +
    (1 / β) * Real.log (smoothedTSProb ξ πTS_m a / smoothedTSProb ξ πTS_main a) -
    smoothedTSUtility ξ πTS_m a)

/-- Definitional unfolding of `subspaceFreeEnergy`. -/
lemma subspaceFreeEnergy_def {A : Type*} [Fintype A]
    (ξ α β : ℝ) (π πB πTS_m πTS_main : PMF A) :
    subspaceFreeEnergy ξ α β π πB πTS_m πTS_main =
      ∑ a : A, (π a).toReal * ((1 / α) * Real.log ((π a).toReal / (πB a).toReal) +
        (1 / β) * Real.log (smoothedTSProb ξ πTS_m a / smoothedTSProb ξ πTS_main a) -
        smoothedTSUtility ξ πTS_m a) :=
  (rfl)

/-- Equivalence of `subspaceFreeEnergy` with `singleStepFreeEnergy` under `effectiveUtility`
for $\xi > 0$. -/
theorem subspaceFreeEnergy_eq_singleStepFreeEnergy {A : Type*} [Fintype A]
    {ξ : ℝ} (hξ : 0 < ξ) (α β : ℝ) (π πB πTS_m πTS_main : PMF A) :
    subspaceFreeEnergy ξ α β π πB πTS_m πTS_main =
      singleStepFreeEnergy π πB (effectiveUtility ξ β πTS_m πTS_main) α := by
  rw [subspaceFreeEnergy_def, singleStepFreeEnergy_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hm : (smoothedTSProb ξ πTS_m a) ≠ 0 := (smoothedTSProb_pos hξ πTS_m a).ne'
  have hmain : (smoothedTSProb ξ πTS_main a) ≠ 0 := (smoothedTSProb_pos hξ πTS_main a).ne'
  rw [Real.log_div hm hmain, ← smoothedTSUtility_def, ← smoothedTSUtility_def,
    effectiveUtility_def]
  ring

/-- Continuous-domain specialization when $\pi_B = \pi_{TS,m}$ and $\beta = \alpha$:
$F(s, m, \pi) = \mathbb{E}_\pi[-\log \pi_{TS}(a|s,m)] +
\frac{1}{\alpha} D_{\mathrm{KL}}(\pi \,\|\, \pi_{TS}(\cdot|s,m_{\mathrm{Main}}))$. -/
theorem subspaceFreeEnergy_eq_entropy_add_kl_of_ts_behavioral {A : Type*} [Fintype A]
    {ξ : ℝ} (hξ : 0 < ξ) (α : ℝ) (π πTS_m πTS_main : PMF A)
    (hfloor_m : ∀ a, ξ ≤ (πTS_m a).toReal) (hfloor_main : ∀ a, ξ ≤ (πTS_main a).toReal) :
    subspaceFreeEnergy ξ α α π πTS_m πTS_m πTS_main =
      (∑ a : A, (π a).toReal * (-smoothedTSUtility ξ πTS_m a)) +
        (1 / α) * ∑ a : A, (π a).toReal * Real.log ((π a).toReal / (πTS_main a).toReal) := by
  rw [subspaceFreeEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (π a).toReal 0 with hπ | hπ
  · simp [hπ]
  · have hm_eq : smoothedTSProb ξ πTS_m a = (πTS_m a).toReal := max_eq_left (hfloor_m a)
    have hmain_eq : smoothedTSProb ξ πTS_main a = (πTS_main a).toReal :=
      max_eq_left (hfloor_main a)
    have hm_ne : (πTS_m a).toReal ≠ 0 := (lt_of_lt_of_le hξ (hfloor_m a)).ne'
    have hmain_ne : (πTS_main a).toReal ≠ 0 := (lt_of_lt_of_le hξ (hfloor_main a)).ne'
    rw [hm_eq, hmain_eq, Real.log_div hπ hm_ne, Real.log_div hm_ne hmain_ne,
      Real.log_div hπ hmain_ne]
    ring

/-- Subspace partition function $Z(s, m) = \sum_a \pi_B(a) \exp(\alpha \tilde{U}(a, s, m))$. -/
def subspacePartitionFn {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) : ℝ :=
  priorPartitionFn πB (effectiveUtility ξ β πTS_m πTS_main) α

/-- Definitional unfolding of `subspacePartitionFn`. -/
lemma subspacePartitionFn_def {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) :
    subspacePartitionFn ξ α β πB πTS_m πTS_main =
      priorPartitionFn πB (effectiveUtility ξ β πTS_m πTS_main) α :=
  (rfl)

/-- Optimal subspace policy weight $\pi^*(a|s,m) = \pi_B(a)\exp(\alpha\tilde{U}(a,s,m))/Z(s,m)$. -/
def optimalSubspaceWeight {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) (a : A) : ℝ :=
  priorGibbsWeight πB (effectiveUtility ξ β πTS_m πTS_main) α a

/-- Definitional unfolding of `optimalSubspaceWeight`. -/
lemma optimalSubspaceWeight_def {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) (a : A) :
    optimalSubspaceWeight ξ α β πB πTS_m πTS_main a =
      priorGibbsWeight πB (effectiveUtility ξ β πTS_m πTS_main) α a :=
  (rfl)

/-- Strict positivity of `optimalSubspaceWeight` when $\pi_B > 0$. -/
lemma optimalSubspaceWeight_pos {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) (a : A) :
    0 < optimalSubspaceWeight ξ α β πB πTS_m πTS_main a :=
  priorGibbsWeight_pos πB hπB _ α a

/-- Normalization of `optimalSubspaceWeight`. -/
@[simp]
lemma sum_optimalSubspaceWeight {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    ∑ a : A, optimalSubspaceWeight ξ α β πB πTS_m πTS_main a = 1 :=
  sum_priorGibbsWeight πB hπB _ α

/-- Optimal subspace policy $\pi^*(\cdot|s,m)$ as a `PMF A`. -/
def optimalSubspacePMF {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) : PMF A :=
  priorGibbsPMF πB hπB (effectiveUtility ξ β πTS_m πTS_main) α

/-- Definitional unfolding of `optimalSubspacePMF`. -/
lemma optimalSubspacePMF_def {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    optimalSubspacePMF ξ α β πB hπB πTS_m πTS_main =
      priorGibbsPMF πB hπB (effectiveUtility ξ β πTS_m πTS_main) α :=
  (rfl)

/-- Evaluation of `(optimalSubspacePMF ... a).toReal` as `optimalSubspaceWeight`. -/
@[simp]
lemma toReal_optimalSubspacePMF_apply {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) (a : A) :
    (optimalSubspacePMF ξ α β πB hπB πTS_m πTS_main a).toReal =
      optimalSubspaceWeight ξ α β πB πTS_m πTS_main a :=
  toReal_priorGibbsPMF_apply πB hπB _ α a

/-- Optimal subspace free energy $F^*(s, m) = -\frac{1}{\alpha}\log Z(s, m)$. -/
def optimalSubspaceFreeEnergy {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) : ℝ :=
  optimalSingleStepFreeEnergy πB (effectiveUtility ξ β πTS_m πTS_main) α

/-- Definitional unfolding of `optimalSubspaceFreeEnergy`. -/
lemma optimalSubspaceFreeEnergy_def {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) :
    optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main =
      optimalSingleStepFreeEnergy πB (effectiveUtility ξ β πTS_m πTS_main) α :=
  (rfl)

/-- Algorithm 1 (`FreeEnergy` evaluation): computes the optimal free energy $F^*(s,m)$ and
optimal policy $\pi^*(\cdot|s,m)$ for a candidate model $m$. -/
def freeEnergyEval {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    ℝ × PMF A :=
  (optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main,
    optimalSubspacePMF ξ α β πB hπB πTS_m πTS_main)

/-- Definitional unfolding of `freeEnergyEval`. -/
lemma freeEnergyEval_def {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    freeEnergyEval ξ α β πB hπB πTS_m πTS_main =
      (optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main,
        optimalSubspacePMF ξ α β πB hπB πTS_m πTS_main) :=
  (rfl)

/-- First projection of `freeEnergyEval` is `optimalSubspaceFreeEnergy`. -/
@[simp]
lemma fst_freeEnergyEval {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    (freeEnergyEval ξ α β πB hπB πTS_m πTS_main).1 =
      optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main :=
  (rfl)

/-- Second projection of `freeEnergyEval` is `optimalSubspacePMF`. -/
@[simp]
lemma snd_freeEnergyEval {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    (freeEnergyEval ξ α β πB hπB πTS_m πTS_main).2 =
      optimalSubspacePMF ξ α β πB hπB πTS_m πTS_main :=
  (rfl)

/-- Variational lower bound $F^*(s, m) \le F(s, m, \pi)$ for $\xi > 0$ and $\alpha > 0$. -/
theorem optimalSubspaceFreeEnergy_le {A : Type*} [Fintype A] [Nonempty A]
    {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (β : ℝ)
    (π πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main ≤
      subspaceFreeEnergy ξ α β π πB πTS_m πTS_main := by
  rw [subspaceFreeEnergy_eq_singleStepFreeEnergy hξ, optimalSubspaceFreeEnergy_def]
  exact optimalSingleStepFreeEnergy_le πB hπB hα π _

/-- Equality characterization $F(s, m, \pi) = F^*(s, m) \iff \pi = \pi^*(\cdot|s,m)$ for
$\xi > 0$ and $\alpha > 0$. -/
theorem subspaceFreeEnergy_eq_optimal_iff {A : Type*} [Fintype A] [Nonempty A]
    {ξ α : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (β : ℝ)
    (π πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    subspaceFreeEnergy ξ α β π πB πTS_m πTS_main =
      optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main ↔
      π = optimalSubspacePMF ξ α β πB hπB πTS_m πTS_main := by
  rw [subspaceFreeEnergy_eq_singleStepFreeEnergy hξ, optimalSubspaceFreeEnergy_def,
    optimalSubspacePMF_def]
  exact singleStepFreeEnergy_eq_optimal_iff πB hπB hα π _

/-- Upper bound $Z(s, m) \le 1$ when $0 < \xi \le 1$, $\alpha \ge 0$, and $\beta \ge 1$. -/
theorem subspacePartitionFn_le_one {A : Type*} [Fintype A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β)
    (πB πTS_m πTS_main : PMF A) :
    subspacePartitionFn ξ α β πB πTS_m πTS_main ≤ 1 := by
  rw [subspacePartitionFn_def, priorPartitionFn_def]
  calc
    ∑ a : A, (πB a).toReal * Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a)
      ≤ ∑ a : A, (πB a).toReal * 1 := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hα (effectiveUtility_nonpos hξ₀ hξ₁ hβ πTS_m πTS_main a))
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- Strict positivity of `subspacePartitionFn` when $\pi_B > 0$. -/
lemma subspacePartitionFn_pos {A : Type*} [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) :
    0 < subspacePartitionFn ξ α β πB πTS_m πTS_main :=
  priorPartitionFn_pos πB hπB _ α

/-- Log-partition formula $F^*(s, m) = -\frac{1}{\alpha} \log Z(s, m)$. -/
theorem optimalSubspaceFreeEnergy_eq {A : Type*} [Fintype A]
    (ξ α β : ℝ) (πB πTS_m πTS_main : PMF A) :
    optimalSubspaceFreeEnergy ξ α β πB πTS_m πTS_main =
      -(1 / α) * Real.log (subspacePartitionFn ξ α β πB πTS_m πTS_main) :=
  (rfl)

/-- For $\alpha > 0$, strictly smaller free energy $F^*(m_1) < F^*(m_2)$ is equivalent to strictly
larger partition function $Z(m_2) < Z(m_1)$. -/
theorem optimalSubspaceFreeEnergy_lt_iff_partitionFn_lt {A : Type*} [Fintype A] [Nonempty A]
    {ξ α : ℝ} {β : ℝ} (hα : 0 < α)
    (πB₁ : PMF A) (hπB₁ : ∀ a, πB₁ a ≠ 0) (πB₂ : PMF A) (hπB₂ : ∀ a, πB₂ a ≠ 0)
    (πTS₁ πTS₂ πTS_main : PMF A) :
    optimalSubspaceFreeEnergy ξ α β πB₁ πTS₁ πTS_main <
      optimalSubspaceFreeEnergy ξ α β πB₂ πTS₂ πTS_main ↔
      subspacePartitionFn ξ α β πB₂ πTS₂ πTS_main <
        subspacePartitionFn ξ α β πB₁ πTS₁ πTS_main := by
  have hZ₁ := subspacePartitionFn_pos ξ α β πB₁ hπB₁ πTS₁ πTS_main
  have hZ₂ := subspacePartitionFn_pos ξ α β πB₂ hπB₂ πTS₂ πTS_main
  rw [optimalSubspaceFreeEnergy_eq, optimalSubspaceFreeEnergy_eq, neg_mul, neg_mul,
    neg_lt_neg_iff, mul_lt_mul_iff_right₀ (one_div_pos.mpr hα), Real.log_lt_log_iff hZ₂ hZ₁]

/-- Lower bound $\log \xi \le \tilde{U}(a, s, m)$ for $0 < \xi$ and $1 \le \beta$. -/
lemma log_le_effectiveUtility {A : Type*} {ξ : ℝ} (hξ : 0 < ξ) {β : ℝ} (hβ : 1 ≤ β)
    (πTS_m πTS_main : PMF A) (a : A) :
    Real.log ξ ≤ effectiveUtility ξ β πTS_m πTS_main a := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  rw [effectiveUtility_eq_weighted_log ξ hβpos.ne' πTS_m πTS_main a]
  have h1 : 0 ≤ 1 / β := div_nonneg zero_le_one hβpos.le
  have h2 : 0 ≤ (β - 1) / β := div_nonneg (sub_nonneg.mpr hβ) hβpos.le
  have hcomb : (1 / β) * Real.log ξ + ((β - 1) / β) * Real.log ξ = Real.log ξ := by
    field_simp
    ring
  calc
    Real.log ξ = (1 / β) * Real.log ξ + ((β - 1) / β) * Real.log ξ := hcomb.symm
    _ ≤ (1 / β) * smoothedTSUtility ξ πTS_main a +
          ((β - 1) / β) * smoothedTSUtility ξ πTS_m a :=
        add_le_add (mul_le_mul_of_nonneg_left (log_le_smoothedTSUtility hξ πTS_main a) h1)
          (mul_le_mul_of_nonneg_left (log_le_smoothedTSUtility hξ πTS_m a) h2)

/-- Persistent exploration lower bound
$c \cdot \exp(\alpha \log \xi) \le \pi^*(a|s,m)$ whenever $c \le \pi_B(a)$, $0 < \xi \le 1$,
$\alpha \ge 0$, and $\beta \ge 1$. -/
theorem optimalSubspaceWeight_ge_of_lower_bound {A : Type*} [Fintype A] [Nonempty A]
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) {α : ℝ} (hα : 0 ≤ α) {β : ℝ} (hβ : 1 ≤ β)
    (πB : PMF A) (hπB : ∀ a, πB a ≠ 0) (πTS_m πTS_main : PMF A) (a : A)
    {c : ℝ} (hc : c ≤ (πB a).toReal) :
    c * Real.exp (α * Real.log ξ) ≤ optimalSubspaceWeight ξ α β πB πTS_m πTS_main a := by
  have hZpos := subspacePartitionFn_pos ξ α β πB hπB πTS_m πTS_main
  have hZle := subspacePartitionFn_le_one hξ₀ hξ₁ hα hβ πB πTS_m πTS_main
  have hexp : Real.exp (α * Real.log ξ) ≤
      Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (log_le_effectiveUtility hξ₀ hβ πTS_m πTS_main a) hα)
  have hnum : c * Real.exp (α * Real.log ξ) ≤
      (πB a).toReal * Real.exp (α * effectiveUtility ξ β πTS_m πTS_main a) :=
    mul_le_mul hc hexp (Real.exp_pos _).le ENNReal.toReal_nonneg
  rw [optimalSubspaceWeight_def, priorGibbsWeight_def, ← subspacePartitionFn_def]
  exact hnum.trans ((le_div_iff₀ hZpos).mpr
    (mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hZle))

/-- Algorithm 2 (`FETS`) model selector choosing $m^* \in \arg\min_{m \in M} F^*(m)$. -/
def selectBestModel {M : Type*} [Fintype M] [Nonempty M] (F_models : M → ℝ) : M :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty F_models).choose

/-- Definitional unfolding of `selectBestModel`. -/
lemma selectBestModel_def {M : Type*} [Fintype M] [Nonempty M] (F_models : M → ℝ) :
    selectBestModel F_models =
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty F_models).choose :=
  (rfl)

/-- `selectBestModel` attains the minimum free energy across all models. -/
lemma apply_selectBestModel {M : Type*} [Fintype M] [Nonempty M] (F_models : M → ℝ) :
    F_models (selectBestModel F_models) = Finset.univ.inf' Finset.univ_nonempty F_models :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty F_models).choose_spec.2.symm

/-- `selectBestModel` has free energy at most that of every model $m \in M$. -/
lemma selectBestModel_le {M : Type*} [Fintype M] [Nonempty M] (F_models : M → ℝ) (m : M) :
    F_models (selectBestModel F_models) ≤ F_models m := by
  rw [apply_selectBestModel F_models]
  exact Finset.inf'_le F_models (Finset.mem_univ m)

/-- If $m_0$ has strictly smaller free energy than every $m \ne m_0$, `selectBestModel` selects
$m_0$. -/
theorem selectBestModel_eq_of_lt {M : Type*} [Fintype M] [Nonempty M]
    (F_models : M → ℝ) (m₀ : M) (hlt : ∀ m, m ≠ m₀ → F_models m₀ < F_models m) :
    selectBestModel F_models = m₀ := by
  by_contra hne
  exact not_lt_of_ge (selectBestModel_le F_models m₀) (hlt _ hne)

/-- Empirical dropout Thompson sampling distribution $\pi_{TS}(a_i | s) = n_s(a_i, s) / N$
for positive total forward passes $N = \sum_a n_s(a)$. -/
def dropoutTSPMF {A : Type*} [Fintype A] (counts : A → ℕ)
    (hN : 0 < ∑ a : A, counts a) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal ((counts a : ℝ) / (∑ b : A, counts b : ℕ))) (by
    have hpos : (0 : ℝ) < (∑ b : A, counts b : ℕ) := Nat.cast_pos.mpr hN
    have hsum : ∑ a : A, (counts a : ℝ) / (∑ b : A, counts b : ℕ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, div_self hpos.ne']
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (Nat.cast_nonneg _) hpos.le,
      hsum, ENNReal.ofReal_one])

/-- Definitional unfolding of `dropoutTSPMF`. -/
lemma dropoutTSPMF_def {A : Type*} [Fintype A] (counts : A → ℕ)
    (hN : 0 < ∑ a : A, counts a) :
    dropoutTSPMF counts hN =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal ((counts a : ℝ) / (∑ b : A, counts b : ℕ))) (by
        have hpos : (0 : ℝ) < (∑ b : A, counts b : ℕ) := Nat.cast_pos.mpr hN
        have hsum : ∑ a : A, (counts a : ℝ) / (∑ b : A, counts b : ℕ) = 1 := by
          rw [← Finset.sum_div, ← Nat.cast_sum, div_self hpos.ne']
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg (Nat.cast_nonneg _) hpos.le,
          hsum, ENNReal.ofReal_one]) :=
  (rfl)

/-- Evaluation of `(dropoutTSPMF counts hN a).toReal`. -/
@[simp]
lemma toReal_dropoutTSPMF_apply {A : Type*} [Fintype A] (counts : A → ℕ)
    (hN : 0 < ∑ a : A, counts a) (a : A) :
    (dropoutTSPMF counts hN a).toReal = (counts a : ℝ) / (∑ b : A, counts b : ℕ) :=
  ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Algorithm 2 (`FETS` discrete-domain step): evaluates `freeEnergyEval` across all models
$m \in M$ using discrete Thompson sampling policies $\pi_{TS}(\cdot|s,m)$, selects $m^* =
\arg\min_m F^*(s, m)$, and returns the optimal action distribution $\pi^*(\cdot|s, m^*)$. -/
def fetsStepDiscrete {M A : Type*} [Fintype M] [Nonempty M] [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (m_main : M) (πB : M → PMF A) (hπB : ∀ m a, πB m a ≠ 0)
    (πTS : M → PMF A) : PMF A :=
  let eval := fun m ↦ freeEnergyEval ξ α β (πB m) (hπB m) (πTS m) (πTS m_main)
  (eval (selectBestModel fun m ↦ (eval m).1)).2

/-- Definitional unfolding of `fetsStepDiscrete`. -/
lemma fetsStepDiscrete_def {M A : Type*} [Fintype M] [Nonempty M] [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (m_main : M) (πB : M → PMF A) (hπB : ∀ m a, πB m a ≠ 0)
    (πTS : M → PMF A) :
    fetsStepDiscrete ξ α β m_main πB hπB πTS =
      let eval := fun m ↦ freeEnergyEval ξ α β (πB m) (hπB m) (πTS m) (πTS m_main)
      (eval (selectBestModel fun m ↦ (eval m).1)).2 :=
  (rfl)

/-- Algorithm 2 (`FETS` continuous-domain step): forms empirical Thompson sampling distributions
from dropout forward-pass counts `counts`, evaluates `freeEnergyEval` across all models, and
returns the optimal action distribution $\pi^*(\cdot|s, m^*)$. -/
def fetsStepContinuous {M A : Type*} [Fintype M] [Nonempty M] [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (m_main : M) (πB : M → PMF A) (hπB : ∀ m a, πB m a ≠ 0)
    (counts : M → A → ℕ) (hN : ∀ m, 0 < ∑ a : A, counts m a) : PMF A :=
  fetsStepDiscrete ξ α β m_main πB hπB (fun m ↦ dropoutTSPMF (counts m) (hN m))

/-- Definitional unfolding of `fetsStepContinuous`. -/
lemma fetsStepContinuous_def {M A : Type*} [Fintype M] [Nonempty M] [Fintype A] [Nonempty A]
    (ξ α β : ℝ) (m_main : M) (πB : M → PMF A) (hπB : ∀ m a, πB m a ≠ 0)
    (counts : M → A → ℕ) (hN : ∀ m, 0 < ∑ a : A, counts m a) :
    fetsStepContinuous ξ α β m_main πB hπB counts hN =
      fetsStepDiscrete ξ α β m_main πB hπB (fun m ↦ dropoutTSPMF (counts m) (hN m)) :=
  (rfl)

end SubspaceFreeEnergy

/-! ### Benchmark Environment Reward Definitions -/

section BenchmarkRewards

/-- 2-D maze step reward combining step reward $RS$, wall-collision penalty $RW$, and goal
reward $RG$. -/
def maze2DReward (hitBarrier reachedGoal : Bool) (rw rg rs : ℝ) : ℝ :=
  rs + (if hitBarrier then rw else 0) + (if reachedGoal then rg else 0)

/-- Definitional unfolding of `maze2DReward`. -/
lemma maze2DReward_def (hitBarrier reachedGoal : Bool) (rw rg rs : ℝ) :
    maze2DReward hitBarrier reachedGoal rw rg rs =
      rs + (if hitBarrier then rw else 0) + (if reachedGoal then rg else 0) :=
  (rfl)

/-- StarCraft:Broodwar combat maneuvering step reward
$r = 10 \times \left(\sum_{i} (HP_i - HP'_i) - (HP - HP')\right) + r_a - 1$. -/
def starcraftBWReward {ι : Type*} [Fintype ι]
    (hpEnemy hpEnemy' : ι → ℝ) (hpAgent hpAgent' rAction : ℝ) : ℝ :=
  10 * ((∑ i : ι, (hpEnemy i - hpEnemy' i)) - (hpAgent - hpAgent')) + rAction - 1

/-- Definitional unfolding of `starcraftBWReward`. -/
lemma starcraftBWReward_def {ι : Type*} [Fintype ι]
    (hpEnemy hpEnemy' : ι → ℝ) (hpAgent hpAgent' rAction : ℝ) :
    starcraftBWReward hpEnemy hpEnemy' hpAgent hpAgent' rAction =
      10 * ((∑ i : ι, (hpEnemy i - hpEnemy' i)) - (hpAgent - hpAgent')) + rAction - 1 :=
  (rfl)

/-- Evaluation formula for `starcraftBWReward`. -/
@[simp]
lemma starcraftBWReward_apply {ι : Type*} [Fintype ι]
    (hpEnemy hpEnemy' : ι → ℝ) (hpAgent hpAgent' rAction : ℝ) :
    starcraftBWReward hpEnemy hpEnemy' hpAgent hpAgent' rAction =
      10 * ((∑ i : ι, (hpEnemy i - hpEnemy' i)) - (hpAgent - hpAgent')) + rAction - 1 :=
  (rfl)

/-- Digestion event in the continuous maze environment (none, food, or poison). -/
inductive DigestionOutcome where
  | none
  | food
  | poison
  deriving DecidableEq, Repr

/-- Digestion reward $R_D$: $+5$ for food, $-6$ for poison, and $0$ otherwise. -/
def digestionReward : DigestionOutcome → ℝ
  | .none => 0
  | .food => 5
  | .poison => -6

/-- Definitional unfolding of `digestionReward`. -/
lemma digestionReward_def (outcome : DigestionOutcome) :
    digestionReward outcome = match outcome with | .none => 0 | .food => 5 | .poison => -6 :=
  (rfl)

/-- Evaluation of `digestionReward` on `.none`. -/
@[simp] lemma digestionReward_none : digestionReward .none = 0 := (rfl)

/-- Evaluation of `digestionReward` on `.food`. -/
@[simp] lemma digestionReward_food : digestionReward .food = 5 := (rfl)

/-- Evaluation of `digestionReward` on `.poison`. -/
@[simp] lemma digestionReward_poison : digestionReward .poison = -6 := (rfl)

/-- Straight-forward reward $R_{SF}$ in the continuous maze: $0.1 R_P$ if taking the forward
action with $R_P > 0.75$, and $0$ otherwise. -/
def continuousMazeStraightReward (isForward : Bool) (rP : ℝ) : ℝ :=
  if isForward ∧ 0.75 < rP then 0.1 * rP else 0

/-- Definitional unfolding of `continuousMazeStraightReward`. -/
lemma continuousMazeStraightReward_def (isForward : Bool) (rP : ℝ) :
    continuousMazeStraightReward isForward rP =
      if isForward ∧ 0.75 < rP then 0.1 * rP else 0 :=
  (rfl)

/-- Continuous maze total step reward $r = R_P + R_{SF} + R_D$. -/
def continuousMazeReward (isForward : Bool) (rP : ℝ) (outcome : DigestionOutcome) : ℝ :=
  rP + continuousMazeStraightReward isForward rP + digestionReward outcome

/-- Definitional unfolding of `continuousMazeReward`. -/
lemma continuousMazeReward_def (isForward : Bool) (rP : ℝ) (outcome : DigestionOutcome) :
    continuousMazeReward isForward rP outcome =
      rP + continuousMazeStraightReward isForward rP + digestionReward outcome :=
  (rfl)

/-- Evaluation formula for `continuousMazeReward`. -/
@[simp]
lemma continuousMazeReward_apply (isForward : Bool) (rP : ℝ) (outcome : DigestionOutcome) :
    continuousMazeReward isForward rP outcome =
      rP + continuousMazeStraightReward isForward rP + digestionReward outcome :=
  (rfl)

end BenchmarkRewards

end Papers.arxiv_2012_07091

end
end
