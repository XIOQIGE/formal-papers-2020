module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonPacking
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Papers.arxiv_2011_11500.Defs

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Planted $k$-Densest Sub-Hypergraph: Laws, Estimators, Coverages, and Thresholds

This module formalizes the Gaussian observation laws, maximum-likelihood estimator, partial and
exact recovery probabilities, scale-normalized signal-to-noise ratio, asymptotic rates, overlap
shells, maximal overlap coverages, and statistical/computational threshold constants of Luca
Corinzia, Paolo Penna, Wojciech Szpankowski, and Joachim M. Buhmann, *Statistical and
computational thresholds for the planted $k$-densest sub-hypergraph problem*
(`arXiv:2011.11500v1`).

## Main declarations

* `Papers.arxiv_2011_11500.obsLaw`, `Papers.arxiv_2011_11500.noiseLaw`,
  `Papers.arxiv_2011_11500.uniformPrior`, `Papers.arxiv_2011_11500.jointPlantedLaw`:
  unfolded $\binom{p}{d}$-dimensional Gaussian observation laws $P_{\mathbf{x}}$, pure noise law,
  uniform prior $\mathbb{P}_p$, and joint planted law.
* `Papers.arxiv_2011_11500.obsLikelihoodDensity`,
  `Papers.arxiv_2011_11500.obsLikelihoodDensity_le_iff_subhypergraphScore_le`,
  `Papers.arxiv_2011_11500.IsMLEEstimator`, `Papers.arxiv_2011_11500.canonicalMLE`:
  Gaussian likelihood density, equivalence of MLE and $k$-densest sub-hypergraph maximization, and
  canonical measurable maximum-likelihood estimator.
* `Papers.arxiv_2011_11500.partialRecoveryProb`, `Papers.arxiv_2011_11500.exactRecoveryProb`,
  `Papers.arxiv_2011_11500.AchievesPartialRecovery`,
  `Papers.arxiv_2011_11500.AchievesExactRecovery`: partial and exact recovery probabilities and
  asymptotic recovery predicates.
* `Papers.arxiv_2011_11500.normalizedSNR`, `Papers.arxiv_2011_11500.biasOfSNR`,
  `Papers.arxiv_2011_11500.logRatio`, `Papers.arxiv_2011_11500.HasRate`: scale-normalized SNR
  $\gamma$, inverse bias $\beta(\gamma)$, and asymptotic logarithmic rates $\alpha_q$.
* `Papers.arxiv_2011_11500.overlapShell`, `Papers.arxiv_2011_11500.fixedOverlapShell`,
  `Papers.arxiv_2011_11500.reducedScore`, `Papers.arxiv_2011_11500.IsCoverageWithOverlap`,
  `Papers.arxiv_2011_11500.isCoverageWithOverlap_iff_isMaximalOverlapPacking`: overlap shells,
  reduced score $S^{-F}$, and equivalence between paper coverages and `PaperLib` maximal overlap
  packings.
* `Papers.arxiv_2011_11500.gammaUBPartial`, `Papers.arxiv_2011_11500.gammaUBExact`,
  `Papers.arxiv_2011_11500.gammaUBLinear`, `Papers.arxiv_2011_11500.gammaUBEpsilon`,
  `Papers.arxiv_2011_11500.gammaLBG`, `Papers.arxiv_2011_11500.gammaLBF`,
  `Papers.arxiv_2011_11500.gammaAMP`: phase-transition SNR thresholds.

## Source correspondence

* `sections/setting.tex`:
  * Eq. (2): `obsLaw`, `noiseLaw`, `uniformPrior`, `jointPlantedLaw`.
  * Definition 1: `AchievesPartialRecovery`, `AchievesExactRecovery`,
    `achievesExactRecovery_iff_partial`.
  * Definition 2, Eq. (4): `obsLikelihoodDensity`,
    `obsLikelihoodDensity_le_iff_subhypergraphScore_le`, `IsMLEEstimator`, `canonicalMLE`,
    `partialRecoveryProb`, `exactRecoveryProb`.
  * Eq. (5), Remark 1, Eq. (6): `normalizedSNR`, `biasOfSNR`,
    `totalSignal_div_totalNoise_eq_normalizedSNR`, `logRatio`, `HasRate`.
* `sections/information_theoretic_bounds.tex` & `sections/amp.tex`:
  * Definition 3: `IsCoverageWithOverlap`, `coverageFinset`,
    `isCoverageWithOverlap_iff_isMaximalOverlapPacking`.
  * Theorem 1, Lemma 2, Theorem 2,
    Theorem 3, Claim 1: `gammaUBPartial`, `gammaUBExact`,
    `gammaUBLinear`, `gammaUBEpsilon`, `gammaLBG`, `gammaLBF`, `gammaAMP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2011_11500

/-! ### 1. Gaussian Observation Laws, Likelihood, MLE, and Recovery Probabilities -/

/-- Unfolded Gaussian observation law
$P_{\mathbf{x}} = \bigotimes_{e \in \binom{[p]}{d}}
\mathcal{N}(\beta \mathbbm{1}_{e \subseteq x}, 1)$ on `ObsVec p d` (Eq. (2)). -/
def obsLaw {p k : ℕ} (d : ℕ) (β : ℝ) (x : Solution p k) : Measure (ObsVec p d) :=
  Measure.pi fun e : Hyperedge p d ↦
    ProbabilityTheory.gaussianReal (if e ∈ solutionEdges d x then β else 0) 1

theorem obsLaw_def {p k : ℕ} (d : ℕ) (β : ℝ) (x : Solution p k) :
    obsLaw d β x = Measure.pi fun e : Hyperedge p d ↦
      ProbabilityTheory.gaussianReal (if e ∈ solutionEdges d x then β else 0) 1 := by
  rfl

scoped instance instIsProbabilityMeasureObsLaw {p k : ℕ} (d : ℕ) (β : ℝ) (x : Solution p k) :
    IsProbabilityMeasure (obsLaw d β x) := by
  rw [obsLaw_def]
  infer_instance

/-- Pure standard Gaussian hyperedge noise law $\bigotimes_{e \in \binom{[p]}{d}} \mathcal{N}(0, 1)$
on `ObsVec p d`. -/
def noiseLaw (p d : ℕ) : Measure (ObsVec p d) :=
  Measure.pi fun _ : Hyperedge p d ↦ ProbabilityTheory.gaussianReal 0 1

theorem noiseLaw_def (p d : ℕ) :
    noiseLaw p d = Measure.pi fun _ : Hyperedge p d ↦ ProbabilityTheory.gaussianReal 0 1 := by
  rfl

scoped instance instIsProbabilityMeasureNoiseLaw (p d : ℕ) :
    IsProbabilityMeasure (noiseLaw p d) := by
  rw [noiseLaw_def]
  infer_instance

/-- Uniform prior measure $\mathbb{P}_p$ on $\mathcal{C}_{p,k}$ (`Solution p k`). -/
def uniformPrior (p k : ℕ) : Measure (Solution p k) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Solution p k))

theorem uniformPrior_def (p k : ℕ) :
    uniformPrior p k = Measure.uniformOfFinset (Finset.univ : Finset (Solution p k)) := by
  rfl

scoped instance instIsProbabilityMeasureUniformPrior (p k : ℕ) [Nonempty (Solution p k)] :
    IsProbabilityMeasure (uniformPrior p k) := by
  rw [uniformPrior_def]
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Joint generative measure on `Solution p k × ObsVec p d`: $\mathbf{x} \sim \mathbb{P}_p$ and
$\mathbf{Y} \mid \mathbf{x} \sim P_{\mathbf{x}}$. -/
def jointPlantedLaw (p k d : ℕ) (β : ℝ) : Measure (Solution p k × ObsVec p d) :=
  uniformPrior p k ⊗ₘ ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw d β)

theorem jointPlantedLaw_def (p k d : ℕ) (β : ℝ) :
    jointPlantedLaw p k d β =
      uniformPrior p k ⊗ₘ ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw d β) := by
  rfl

scoped instance instIsProbabilityMeasureJointPlantedLaw (p k d : ℕ) (β : ℝ)
    [Nonempty (Solution p k)] :
    IsProbabilityMeasure (jointPlantedLaw p k d β) := by
  rw [jointPlantedLaw_def]
  have _ : ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.Kernel.ofFunOfCountable (obsLaw (p := p) (k := k) d β)) :=
    ⟨fun x ↦ by change IsProbabilityMeasure (obsLaw d β x); infer_instance⟩
  infer_instance

/-- Joint Gaussian likelihood density of `Y : ObsVec p d` given candidate solution
`xHat : Solution p k` (Definition 2). -/
def obsLikelihoodDensity {p k : ℕ} (d : ℕ) (β : ℝ) (xHat : Solution p k) (Y : ObsVec p d) : ℝ :=
  ∏ e : Hyperedge p d,
    ProbabilityTheory.gaussianPDFReal (if e ∈ solutionEdges d xHat then β else 0) 1 (Y e)

theorem obsLikelihoodDensity_def {p k : ℕ} (d : ℕ) (β : ℝ) (xHat : Solution p k)
    (Y : ObsVec p d) :
    obsLikelihoodDensity d β xHat Y =
      ∏ e : Hyperedge p d,
        ProbabilityTheory.gaussianPDFReal (if e ∈ solutionEdges d xHat then β else 0) 1 (Y e) := by
  rfl

/-- Equivalence of maximum-likelihood estimation and $k$-densest sub-hypergraph maximization
(Eq. (4)): for $\beta > 0$, the Gaussian likelihood density at `x₁` is at most
that at `x₂` if and only if $S(\mathbf{x}_1) \le S(\mathbf{x}_2)$. -/
theorem obsLikelihoodDensity_le_iff_subhypergraphScore_le {p k d : ℕ} {β : ℝ} (hβ : 0 < β)
    (Y : ObsVec p d) (x₁ x₂ : Solution p k) :
    obsLikelihoodDensity d β x₁ Y ≤ obsLikelihoodDensity d β x₂ Y ↔
      subhypergraphScore d Y x₁ ≤ subhypergraphScore d Y x₂ := by
  have hpdf : ∀ (x : Solution p k),
      obsLikelihoodDensity d β x Y =
        (∏ _e : Hyperedge p d, (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-(∑ e : Hyperedge p d, Y e ^ 2) / 2 -
            (Nat.choose k d : ℝ) * β ^ 2 / 2 + β * subhypergraphScore d Y x) := by
    intro x
    rw [obsLikelihoodDensity_def]
    have hterm : ∀ e : Hyperedge p d,
        ProbabilityTheory.gaussianPDFReal (if e ∈ solutionEdges d x then β else 0) 1 (Y e) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-Y e ^ 2 / 2 - (if e ∈ solutionEdges d x then β ^ 2 / 2 else 0) +
              (if e ∈ solutionEdges d x then β * Y e else 0)) := by
      intro e
      rw [ProbabilityTheory.gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one]
      congr 2
      by_cases he : e ∈ solutionEdges d x
      · simp [he]
        ring
      · simp [he]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsq_sum : (∑ e : Hyperedge p d, -Y e ^ 2 / 2) = -(∑ e : Hyperedge p d, Y e ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
    have hcard_sum : (∑ e : Hyperedge p d, if e ∈ solutionEdges d x then β ^ 2 / 2 else 0) =
        (Nat.choose k d : ℝ) * β ^ 2 / 2 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        card_solutionEdges, nsmul_eq_mul, mul_div_assoc]
    have hscore_sum : (∑ e : Hyperedge p d, if e ∈ solutionEdges d x then β * Y e else 0) =
        β * subhypergraphScore d Y x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        subhypergraphScore_def, Finset.mul_sum]
    rw [hsq_sum, hcard_sum, hscore_sum]
  rw [hpdf x₁, hpdf x₂]
  have hconst_pos : 0 < ∏ _e : Hyperedge p d, (Real.sqrt (2 * Real.pi))⁻¹ :=
    Finset.prod_pos fun _ _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)
  rw [mul_le_mul_iff_right₀ hconst_pos, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

/-- Predicate characterizing a measurable vectorial maximum-likelihood estimator
$\mathbf{x}_{\mathrm{MLE}} : \mathbb{R}^{\binom{p}{d}} \to \mathcal{C}_{p,k}$
(Definition 2, Eq. (4)). -/
def IsMLEEstimator {p k : ℕ} (d : ℕ) (est : ObsVec p d → Solution p k) : Prop :=
  Measurable est ∧ ∀ (Y : ObsVec p d) (xHat : Solution p k),
    subhypergraphScore d Y xHat ≤ subhypergraphScore d Y (est Y)

theorem isMLEEstimator_def {p k : ℕ} (d : ℕ) (est : ObsVec p d → Solution p k) :
    IsMLEEstimator d est ↔
      Measurable est ∧ ∀ (Y : ObsVec p d) (xHat : Solution p k),
        subhypergraphScore d Y xHat ≤ subhypergraphScore d Y (est Y) := by
  rfl

/-- `subhypergraphScore d · xHat` is measurable on `ObsVec p d`. -/
theorem measurable_subhypergraphScore {p k : ℕ} (d : ℕ) (xHat : Solution p k) :
    Measurable (fun Y : ObsVec p d ↦ subhypergraphScore d Y xHat) := by
  rw [funext fun Y ↦ subhypergraphScore_def d Y xHat]
  exact Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply e

private def canonicalMLEList {p k : ℕ} (d : ℕ) (defaultSol : Solution p k) :
    List (Solution p k) → ObsVec p d → Solution p k
  | [], _ => defaultSol
  | x :: xs, Y =>
    let best := canonicalMLEList d defaultSol xs Y
    if subhypergraphScore d Y best < subhypergraphScore d Y x then x else best

private lemma canonicalMLEList_spec {p k : ℕ} (d : ℕ) (defaultSol : Solution p k) :
    ∀ l : List (Solution p k),
      Measurable (canonicalMLEList d defaultSol l) ∧
        (∀ Y : ObsVec p d,
          subhypergraphScore d Y defaultSol ≤
            subhypergraphScore d Y (canonicalMLEList d defaultSol l Y)) ∧
        ∀ x ∈ l, ∀ Y : ObsVec p d,
          subhypergraphScore d Y x ≤ subhypergraphScore d Y (canonicalMLEList d defaultSol l Y)
  | [] => ⟨measurable_const, fun _ ↦ le_rfl, by simp⟩
  | x :: xs => by
    obtain ⟨hm, hdef, hmem⟩ := canonicalMLEList_spec d defaultSol xs
    let prev := canonicalMLEList d defaultSol xs
    have hscore_prev : Measurable (fun Y : ObsVec p d ↦ subhypergraphScore d Y (prev Y)) := by
      have heq : (fun Y : ObsVec p d ↦ subhypergraphScore d Y (prev Y)) =
          fun Y ↦ ∑ s : Solution p k,
            (if prev Y = s then (1 : ℝ) else 0) * subhypergraphScore d Y s := by
        funext Y
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heq]
      refine Finset.measurable_sum _ fun s _ ↦ Measurable.mul ?_ (measurable_subhypergraphScore d s)
      exact Measurable.ite (hm (measurableSet_singleton s)) measurable_const measurable_const
    have hlt : MeasurableSet {Y : ObsVec p d |
        subhypergraphScore d Y (prev Y) < subhypergraphScore d Y x} :=
      measurableSet_lt hscore_prev (measurable_subhypergraphScore d x)
    refine ⟨Measurable.ite hlt measurable_const hm, fun Y ↦ ?_, fun z hz Y ↦ ?_⟩
    · change subhypergraphScore d Y defaultSol ≤
        subhypergraphScore d Y
          (if subhypergraphScore d Y (prev Y) < subhypergraphScore d Y x then x else prev Y)
      split_ifs with h
      · exact (hdef Y).trans h.le
      · exact hdef Y
    · change subhypergraphScore d Y z ≤
        subhypergraphScore d Y
          (if subhypergraphScore d Y (prev Y) < subhypergraphScore d Y x then x else prev Y)
      rcases List.mem_cons.mp hz with rfl | hzs
      · split_ifs with h
        · exact le_rfl
        · exact le_of_not_gt h
      · split_ifs with h
        · exact (hmem z hzs Y).trans h.le
        · exact hmem z hzs Y

/-- Canonical measurable maximum-likelihood estimator maximizing `subhypergraphScore d Y`. -/
def canonicalMLE (p k d : ℕ) [Nonempty (Solution p k)] : ObsVec p d → Solution p k :=
  canonicalMLEList d Classical.ofNonempty (Finset.univ : Finset (Solution p k)).toList

/-- `canonicalMLE p k d` is a valid measurable maximum-likelihood estimator (`IsMLEEstimator`). -/
theorem isMLEEstimator_canonicalMLE (p k d : ℕ) [Nonempty (Solution p k)] :
    IsMLEEstimator d (canonicalMLE p k d) := by
  obtain ⟨hm, _, hmem⟩ :=
    canonicalMLEList_spec d (Classical.ofNonempty : Solution p k)
      (Finset.univ : Finset (Solution p k)).toList
  exact ⟨hm, fun Y xHat ↦ hmem xHat (Finset.mem_toList.mpr (Finset.mem_univ xHat)) Y⟩

/-- $k'$-partial recovery probability $P_r^{(k')} = \mathbb{P}(\langle \hat{\mathbf{x}}, \mathbf{x}
\rangle \ge k')$ under `jointPlantedLaw` (Definition 2). -/
def partialRecoveryProb {p k : ℕ} (d : ℕ) (β : ℝ) (k' : ℕ)
    (est : ObsVec p d → Solution p k) : ℝ :=
  (jointPlantedLaw p k d β).real {ω | k' ≤ solutionOverlap (est ω.2) ω.1}

theorem partialRecoveryProb_def {p k : ℕ} (d : ℕ) (β : ℝ) (k' : ℕ)
    (est : ObsVec p d → Solution p k) :
    partialRecoveryProb d β k' est =
      (jointPlantedLaw p k d β).real {ω | k' ≤ solutionOverlap (est ω.2) ω.1} := by
  rfl

/-- Exact recovery probability $P_r = \mathbb{P}(\hat{\mathbf{x}} = \mathbf{x})$ under
`jointPlantedLaw` (Definition 1, Definition 2). -/
def exactRecoveryProb {p k : ℕ} (d : ℕ) (β : ℝ) (est : ObsVec p d → Solution p k) : ℝ :=
  (jointPlantedLaw p k d β).real {ω | est ω.2 = ω.1}

theorem exactRecoveryProb_def {p k : ℕ} (d : ℕ) (β : ℝ) (est : ObsVec p d → Solution p k) :
    exactRecoveryProb d β est = (jointPlantedLaw p k d β).real {ω | est ω.2 = ω.1} := by
  rfl

/-- Exact recovery probability equals $k$-partial recovery probability $P_r^{(k)}$
(Definition 1). -/
@[simp, grind =]
theorem partialRecoveryProb_self_eq_exactRecoveryProb {p k : ℕ} (d : ℕ) (β : ℝ)
    (est : ObsVec p d → Solution p k) :
    partialRecoveryProb d β k est = exactRecoveryProb d β est := by
  rw [partialRecoveryProb_def, exactRecoveryProb_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hle
    exact (solutionOverlap_eq_self_iff (est ω.2) ω.1).mp
      (le_antisymm (solutionOverlap_le (est ω.2) ω.1) hle)
  · intro heq
    rw [heq, solutionOverlap_self]

/-- Asymptotic $k'$-partial recovery along parameter sequences (Definition 1). -/
def AchievesPartialRecovery (k d k' : ℕ → ℕ) (β : ℕ → ℝ)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p)) : Prop :=
  Tendsto (fun p ↦ partialRecoveryProb (d p) (β p) (k' p) (est p)) atTop (𝓝 1)

theorem achievesPartialRecovery_def (k d k' : ℕ → ℕ) (β : ℕ → ℝ)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p)) :
    AchievesPartialRecovery k d k' β est ↔
      Tendsto (fun p ↦ partialRecoveryProb (d p) (β p) (k' p) (est p)) atTop (𝓝 1) := by
  rfl

/-- Asymptotic exact recovery along parameter sequences (Definition 1). -/
def AchievesExactRecovery (k d : ℕ → ℕ) (β : ℕ → ℝ)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p)) : Prop :=
  Tendsto (fun p ↦ exactRecoveryProb (d p) (β p) (est p)) atTop (𝓝 1)

theorem achievesExactRecovery_def (k d : ℕ → ℕ) (β : ℕ → ℝ)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p)) :
    AchievesExactRecovery k d β est ↔
      Tendsto (fun p ↦ exactRecoveryProb (d p) (β p) (est p)) atTop (𝓝 1) := by
  rfl

/-- Exact recovery is equivalent to $k_p$-partial recovery (Definition 1). -/
theorem achievesExactRecovery_iff_partial (k d : ℕ → ℕ) (β : ℕ → ℝ)
    (est : ∀ p, ObsVec p (d p) → Solution p (k p)) :
    AchievesExactRecovery k d β est ↔ AchievesPartialRecovery k d k β est := by
  simp [achievesExactRecovery_def, achievesPartialRecovery_def]

/-! ### 2. Scale-Normalized SNR, Rates, Overlap Shells, Coverages, and Thresholds -/

/-- Scale-normalized signal-to-noise ratio
$\gamma = \beta \sqrt{\frac{\binom{k}{d}}{k} \cdot \frac{1}{2 \log p}}$ (Eq. (5)). -/
def normalizedSNR (p k d : ℕ) (β : ℝ) : ℝ :=
  β * Real.sqrt ((Nat.choose k d : ℝ) / (k : ℝ) * (1 / (2 * Real.log p)))

theorem normalizedSNR_def (p k d : ℕ) (β : ℝ) :
    normalizedSNR p k d β =
      β * Real.sqrt ((Nat.choose k d : ℝ) / (k : ℝ) * (1 / (2 * Real.log p))) := by
  rfl

/-- Bias parameter $\beta = \gamma \sqrt{\frac{2 k \log p}{\binom{k}{d}}}$ corresponding to a
fixed normalized SNR $\gamma$ (Eq. (5)). -/
def biasOfSNR (p k d : ℕ) (γ : ℝ) : ℝ :=
  γ * Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ))

theorem biasOfSNR_def (p k d : ℕ) (γ : ℝ) :
    biasOfSNR p k d γ = γ * Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ)) := by
  rfl

/-- Round-trip identity `normalizedSNR p k d (biasOfSNR p k d γ) = γ` on `1 ≤ d ≤ k` and `2 ≤ p`. -/
@[simp, grind =]
theorem normalizedSNR_biasOfSNR {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (γ : ℝ) :
    normalizedSNR p k d (biasOfSNR p k d γ) = γ := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hdk)
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := by exact_mod_cast Nat.choose_pos hdk
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rw [normalizedSNR_def, biasOfSNR_def, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hcancel : (2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ) *
      ((Nat.choose k d : ℝ) / (k : ℝ) * (1 / (2 * Real.log p))) = 1 := by
    field_simp
  rw [hcancel, Real.sqrt_one, mul_one]

/-- Effective total-signal-to-total-noise interpretation of $\gamma$ (Remark 1):
$\frac{\beta \binom{k}{d}}{\sqrt{\binom{k}{d}} \sqrt{2 k \log p}} = \gamma$. -/
theorem totalSignal_div_totalNoise_eq_normalizedSNR {p k d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hdk : d ≤ k) (β : ℝ) :
    (β * (Nat.choose k d : ℝ)) /
        (Real.sqrt (Nat.choose k d) * Real.sqrt (2 * (k : ℝ) * Real.log p)) =
      normalizedSNR p k d β := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < d) hdk)
  have hchoose_pos : (0 : ℝ) < Nat.choose k d := by exact_mod_cast Nat.choose_pos hdk
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rw [normalizedSNR_def, div_eq_iff (by positivity)]
  have hsq : (Nat.choose k d : ℝ) = Real.sqrt (Nat.choose k d) * Real.sqrt (Nat.choose k d) :=
    (Real.mul_self_sqrt hchoose_pos.le).symm
  have hrad : Real.sqrt ((Nat.choose k d : ℝ) / (k : ℝ) * (1 / (2 * Real.log p))) *
      Real.sqrt (2 * (k : ℝ) * Real.log p) = Real.sqrt (Nat.choose k d) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  calc
    β * (Nat.choose k d : ℝ)
        = β * (Real.sqrt (Nat.choose k d) * Real.sqrt (Nat.choose k d)) := by rw [← hsq]
    _ = β * Real.sqrt ((Nat.choose k d : ℝ) / (k : ℝ) * (1 / (2 * Real.log p))) *
          (Real.sqrt (Nat.choose k d) * Real.sqrt (2 * (k : ℝ) * Real.log p)) := by
        rw [← hrad]
        ring

/-- Finite-$p$ logarithmic scale ratio $\frac{\log q}{\log p}$ (Eq. (6) and
`postponed_proofs_reloaded.tex`, line 250). -/
def logRatio (p : ℕ) (q : ℝ) : ℝ :=
  Real.log q / Real.log p

theorem logRatio_def (p : ℕ) (q : ℝ) : logRatio p q = Real.log q / Real.log p := by
  rfl

/-- Asymptotic rate predicate $\alpha_q = \lim_{p \to \infty} \frac{\log q_p}{\log p}$
(Eq. (6)). -/
def HasRate (q : ℕ → ℕ) (α : ℝ) : Prop :=
  Tendsto (fun p ↦ logRatio p (q p : ℝ)) atTop (𝓝 α)

theorem hasRate_def (q : ℕ → ℕ) (α : ℝ) :
    HasRate q α ↔ Tendsto (fun p ↦ logRatio p (q p : ℝ)) atTop (𝓝 α) := by
  rfl

/-- Overlap shell $\mathcal{S}_m(\mathbf{x}) = \{\hat{\mathbf{x}} \in \mathcal{C}_{p,k} :
\langle \mathbf{x}, \hat{\mathbf{x}} \rangle = m\}$ (Lemma 1). -/
def overlapShell {p k : ℕ} (x : Solution p k) (m : ℕ) : Finset (Solution p k) :=
  Finset.univ.filter fun xHat : Solution p k ↦ solutionOverlap x xHat = m

@[simp, grind =]
theorem mem_overlapShell_iff {p k : ℕ} {x xHat : Solution p k} {m : ℕ} :
    xHat ∈ overlapShell x m ↔ solutionOverlap x xHat = m := by
  simp [overlapShell]

/-- Fixed-intersection overlap shell $\mathcal{S}_{k'}^F(\mathbf{x}) = \{\hat{\mathbf{x}} \in
\mathcal{C}_{p,k} : \mathbf{x} \cap \hat{\mathbf{x}} = F\}$
(`postponed_proofs_reloaded.tex`, line 42). -/
def fixedOverlapShell {p k : ℕ} (x : Solution p k) (F : Finset (Fin p)) : Finset (Solution p k) :=
  Finset.univ.filter fun xHat : Solution p k ↦ x.nodes ∩ xHat.nodes = F

@[simp, grind =]
theorem mem_fixedOverlapShell_iff {p k : ℕ} {x xHat : Solution p k} {F : Finset (Fin p)} :
    xHat ∈ fixedOverlapShell x F ↔ x.nodes ∩ xHat.nodes = F := by
  simp [fixedOverlapShell]

/-- Reduced score $S^{-F}(\hat{\mathbf{x}}) = \sum_{e \subseteq \hat{\mathbf{x}}, e \not\subseteq F}
Y_e$ excluding hyperedges inside $F$ (`postponed_proofs_reloaded.tex`, line 43). -/
def reducedScore {p k : ℕ} (d : ℕ) (F : Finset (Fin p)) (Y : ObsVec p d)
    (xHat : Solution p k) : ℝ :=
  ∑ e ∈ (solutionEdges d xHat).filter (fun e ↦ ¬ e.verts ⊆ F), Y e

theorem reducedScore_def {p k : ℕ} (d : ℕ) (F : Finset (Fin p)) (Y : ObsVec p d)
    (xHat : Solution p k) :
    reducedScore d F Y xHat = ∑ e ∈ (solutionEdges d xHat).filter (fun e ↦ ¬ e.verts ⊆ F), Y e := by
  rfl

/-- Combinatorial shell size $Q(k') = \binom{p - k}{k - k'}$ for a fixed $k'$-subset
$F \subseteq x$ (`postponed_proofs_reloaded.tex`, line 12). -/
def shellCountFixed (p k k' : ℕ) : ℕ :=
  Nat.choose (p - k) (k - k')

theorem shellCountFixed_def (p k k' : ℕ) :
    shellCountFixed p k k' = Nat.choose (p - k) (k - k') := by
  rfl

/-- Total overlap-shell cardinality $M(k') = \binom{k}{k'} \binom{p - k}{k - k'}$
(`postponed_proofs_reloaded.tex`, line 13). -/
def shellCountTotal (p k k' : ℕ) : ℕ :=
  Nat.choose k k' * Nat.choose (p - k) (k - k')

theorem shellCountTotal_def (p k k' : ℕ) :
    shellCountTotal p k k' = Nat.choose k k' * Nat.choose (p - k) (k - k') := by
  rfl

/-- Hyperedge difference count $D(k') = \binom{k}{d} - \binom{k'}{d}$
(`postponed_proofs_reloaded.tex`, line 14). -/
def edgeDiffCount (k d k' : ℕ) : ℕ :=
  Nat.choose k d - Nat.choose k' d

theorem edgeDiffCount_def (k d k' : ℕ) :
    edgeDiffCount k d k' = Nat.choose k d - Nat.choose k' d := by
  rfl

/-- Underlying `Finset (Finset (Fin p))` image of a subset `C : Finset (Solution p k)`. -/
def coverageFinset {p k : ℕ} (C : Finset (Solution p k)) : Finset (Finset (Fin p)) :=
  C.map ⟨Solution.nodes, fun _ _ h ↦ Solution.ext h⟩

@[simp, grind =]
theorem mem_coverageFinset_iff {p k : ℕ} {C : Finset (Solution p k)} {s : Finset (Fin p)} :
    s ∈ coverageFinset C ↔ ∃ x ∈ C, x.nodes = s := by
  simp only [coverageFinset, Finset.mem_map]
  rfl

@[simp, grind =]
theorem card_coverageFinset {p k : ℕ} (C : Finset (Solution p k)) :
    (coverageFinset C).card = C.card :=
  Finset.card_map _

/-- Coverage $\mathcal{C}(r) \subseteq \mathcal{C}_{p,k}$ with overlap parameter $r$
(Definition 3): pairwise overlap $< r$ within $\mathcal{C}(r)$, and every outside solution
has overlap $\ge r$ with some member of $\mathcal{C}(r)$. -/
def IsCoverageWithOverlap {p k : ℕ} (r : ℕ) (C : Finset (Solution p k)) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → solutionOverlap x y < r) ∧
    (∀ x' : Solution p k, x' ∉ C → ∃ x'' ∈ C, r ≤ solutionOverlap x' x'')

theorem isCoverageWithOverlap_def {p k : ℕ} (r : ℕ) (C : Finset (Solution p k)) :
    IsCoverageWithOverlap r C ↔
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → solutionOverlap x y < r) ∧
        (∀ x' : Solution p k, x' ∉ C → ∃ x'' ∈ C, r ≤ solutionOverlap x' x'') := by
  rfl

/-- Equivalence between `IsCoverageWithOverlap r C` on `Solution p k` and canonical
`Finset.IsMaximalOverlapPacking k r (coverageFinset C)` from `PaperLib`. -/
theorem isCoverageWithOverlap_iff_isMaximalOverlapPacking {p k : ℕ} (r : ℕ)
    (C : Finset (Solution p k)) :
    IsCoverageWithOverlap r C ↔ Finset.IsMaximalOverlapPacking k r (coverageFinset C) := by
  rw [isCoverageWithOverlap_def, Finset.isMaximalOverlapPacking_iff, Finset.isOverlapPacking_iff]
  constructor
  · rintro ⟨hpack, hmax⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      rcases mem_coverageFinset_iff.mp hs with ⟨x, _, rfl⟩
      exact x.card_nodes
    · intro s hs t ht hne
      rcases mem_coverageFinset_iff.mp hs with ⟨x, hx, rfl⟩
      rcases mem_coverageFinset_iff.mp ht with ⟨y, hy, rfl⟩
      rw [← solutionOverlap_def]
      exact hpack x hx y hy (fun hxy ↦ hne (congrArg Solution.nodes hxy))
    · intro s hs hsC
      let x' : Solution p k := ⟨s, hs⟩
      have hx'C : x' ∉ C := fun hx' ↦ hsC (mem_coverageFinset_iff.mpr ⟨x', hx', rfl⟩)
      obtain ⟨x'', hx''C, hle⟩ := hmax x' hx'C
      exact ⟨x''.nodes, mem_coverageFinset_iff.mpr ⟨x'', hx''C, rfl⟩,
        by simpa [solutionOverlap_def] using hle⟩
  · rintro ⟨⟨_, hpack⟩, hmax⟩
    refine ⟨fun x hx y hy hne ↦ ?_, fun x' hx'C ↦ ?_⟩
    · rw [solutionOverlap_def]
      exact hpack x.nodes (mem_coverageFinset_iff.mpr ⟨x, hx, rfl⟩)
        y.nodes (mem_coverageFinset_iff.mpr ⟨y, hy, rfl⟩) (fun h ↦ hne (Solution.ext h))
    · have hs_notMem : x'.nodes ∉ coverageFinset C := by
        intro hmem
        rcases mem_coverageFinset_iff.mp hmem with ⟨y, hyC, hy_eq⟩
        exact hx'C (Solution.ext hy_eq ▸ hyC)
      obtain ⟨t, htC, hle⟩ := hmax x'.nodes x'.mem_powersetCard hs_notMem
      rcases mem_coverageFinset_iff.mp htC with ⟨x'', hx''C, rfl⟩
      rw [← solutionOverlap_def] at hle
      exact ⟨x'', hx''C, hle⟩

/-- Critical upper-bound SNR threshold $\gamma^{(k')}_{\mathrm{UB}}$ for $k'$-partial recovery
(Theorem 1). -/
def gammaUBPartial (αk αkSub αk' : ℝ) : ℝ :=
  Real.sqrt (1 + αk - 2 * αkSub + αk') + Real.sqrt (αk - αkSub + αk')

theorem gammaUBPartial_def (αk αkSub αk' : ℝ) :
  gammaUBPartial αk αkSub αk' =
    Real.sqrt (1 + αk - 2 * αkSub + αk') + Real.sqrt (αk - αkSub + αk') := by
  rfl

/-- Critical upper-bound SNR threshold $\gamma_{\mathrm{UB}} = \sqrt{1 + 2\alpha_k} +
\sqrt{2\alpha_k}$ for exact recovery (Lemma 2). -/
def gammaUBExact (αk : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * αk) + Real.sqrt (2 * αk)

theorem gammaUBExact_def (αk : ℝ) :
    gammaUBExact αk = Real.sqrt (1 + 2 * αk) + Real.sqrt (2 * αk) := by
  rfl

/-- Critical upper-bound SNR threshold $\gamma^{(\lambda k)}_{\mathrm{UB}} = 1 + \sqrt{\alpha_k}$
for linear-fraction recovery (Lemma 2). -/
def gammaUBLinear (αk : ℝ) : ℝ :=
  1 + Real.sqrt αk

theorem gammaUBLinear_def (αk : ℝ) : gammaUBLinear αk = 1 + Real.sqrt αk := by
  rfl

/-- Auxiliary finite-$p$ upper-bound expression $\mathrm{UB}_\epsilon(k')$
(Eq. (16)). -/
def ubEpsilonTerm (p k k' : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (logRatio p (shellCountTotal p k k') + ε) +
    Real.sqrt (logRatio p (Nat.choose k k') + ε)

theorem ubEpsilonTerm_def (p k k' : ℕ) (ε : ℝ) :
    ubEpsilonTerm p k k' ε =
      Real.sqrt (logRatio p (shellCountTotal p k k') + ε) +
        Real.sqrt (logRatio p (Nat.choose k k') + ε) := by
  rfl

/-- Finite-$p$ critical SNR $\gamma^{(k')}_{\mathrm{UB}_\epsilon}$ (Lemma 3). -/
def gammaUBEpsilon (p k d k' : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) *
    ubEpsilonTerm p k k' ε

theorem gammaUBEpsilon_def (p k d k' : ℕ) (ε : ℝ) :
    gammaUBEpsilon p k d k' ε =
      Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) *
        ubEpsilonTerm p k k' ε := by
  rfl

/-- Gaussian-maximum lower-bound SNR threshold $\gamma_{\mathrm{LB},\mathrm{G}}$
(Theorem 2, Eq. (9)): $\sqrt{1 - \alpha_k}$ when
$d \in o(\sqrt{k})$ (`subSqrtRegime = true`), and $\sqrt{1 - \alpha_k}/\sqrt{e}$ otherwise. -/
def gammaLBG (subSqrtRegime : Bool) (αk : ℝ) : ℝ :=
  if subSqrtRegime then Real.sqrt (1 - αk) else Real.sqrt (1 - αk) / Real.sqrt (Real.exp 1)

theorem gammaLBG_def (subSqrtRegime : Bool) (αk : ℝ) :
    gammaLBG subSqrtRegime αk =
      if subSqrtRegime then Real.sqrt (1 - αk)
      else Real.sqrt (1 - αk) / Real.sqrt (Real.exp 1) := by
  rfl

/-- Fano information-theoretic lower-bound SNR threshold
$\gamma_{\mathrm{LB},\mathrm{F}} = \sqrt{(1 - \alpha_k)/2}$ (Theorem 3). -/
def gammaLBF (αk : ℝ) : ℝ :=
  Real.sqrt ((1 - αk) / 2)

theorem gammaLBF_def (αk : ℝ) : gammaLBF αk = Real.sqrt ((1 - αk) / 2) := by
  rfl

/-- Approximate Message Passing analytical recovery threshold
$\gamma_{\mathrm{AMP}} = \sqrt{\frac{1}{2 e} (p/k)^{d-1} \frac{1}{d(d-1)\log p}}$
(Claim 1). -/
def gammaAMP (p k d : ℕ) : ℝ :=
  Real.sqrt ((1 / (2 * Real.exp 1)) * ((p : ℝ) / (k : ℝ)) ^ (d - 1) *
    (1 / ((d : ℝ) * ((d : ℝ) - 1) * Real.log p)))

theorem gammaAMP_def (p k d : ℕ) :
    gammaAMP p k d =
      Real.sqrt ((1 / (2 * Real.exp 1)) * ((p : ℝ) / (k : ℝ)) ^ (d - 1) *
        (1 / ((d : ℝ) * ((d : ℝ) - 1) * Real.log p))) := by
  rfl

end Papers.arxiv_2011_11500

end
