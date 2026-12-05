module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yu Hang Jiang, Tong Liu, Zhiya Lou,
Jeffrey S. Rosenthal, Shanshan Shangguan, Fei Wang, and Zixuan Wu,
"MCMC Confidence Intervals and Biases", arXiv:2012.02816 (v2),
https://arxiv.org/abs/2012.02816. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.DoeblinMinorization
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# MCMC Confidence Intervals and Biases: Core Definitions

Core definitions and foundational lemmas on arbitrary measurable spaces for the formalization of
Yu Hang Jiang, Tong Liu, Zhiya Lou, Jeffrey S. Rosenthal, Shanshan Shangguan, Fei Wang, and
Zixuan Wu, *MCMC Confidence Intervals and Biases* (`arXiv:2012.02816v2`,
`confbias.tex`).

## Main declarations

- **MCMC sample-average estimator**:
  `Papers.arxiv_2012_02816.mcmcEstimator`, `Papers.arxiv_2012_02816.mcmcEstimator_def`,
  `Papers.arxiv_2012_02816.mcmcEstimator_apply`, `Papers.arxiv_2012_02816.mcmcEstimator_zero`,
  `Papers.arxiv_2012_02816.mcmcEstimator_eq_sum_range`,
  `Papers.arxiv_2012_02816.mcmcEstimator_const`,
  `Papers.arxiv_2012_02816.measurable_mcmcEstimator`,
  `Papers.arxiv_2012_02816.aestronglyMeasurable_mcmcEstimator`,
  `Papers.arxiv_2012_02816.integrable_eval_markovChainLaw`,
  `Papers.arxiv_2012_02816.integral_eval_markovChainLaw`,
  `Papers.arxiv_2012_02816.integrable_eval_markovChainLaw_dirac`,
  `Papers.arxiv_2012_02816.integral_eval_markovChainLaw_dirac`,
  `Papers.arxiv_2012_02816.integrable_mcmcEstimator_of_integrable_eval`,
  `Papers.arxiv_2012_02816.integral_mcmcEstimator_eq`,
  `Papers.arxiv_2012_02816.integrable_mcmcEstimator_of_bounded`,
  `Papers.arxiv_2012_02816.memLp_mcmcEstimator_of_bounded`,
  `Papers.arxiv_2012_02816.integrable_mcmcEstimator_stationary`,
  `Papers.arxiv_2012_02816.integral_mcmcEstimator_stationary`,
  `Papers.arxiv_2012_02816.memLp_mcmcEstimator_stationary`.
- **Post-burn-in sample-average estimator**:
  `Papers.arxiv_2012_02816.mcmcBurnInEstimator`,
  `Papers.arxiv_2012_02816.mcmcBurnInEstimator_def`,
  `Papers.arxiv_2012_02816.mcmcBurnInEstimator_zero`,
  `Papers.arxiv_2012_02816.mcmcBurnInEstimator_apply`,
  `Papers.arxiv_2012_02816.measurable_mcmcBurnInEstimator`,
  `Papers.arxiv_2012_02816.hasLaw_mcmcBurnInEstimator_markovChainLaw`.
- **MCMC estimator bias**:
  `Papers.arxiv_2012_02816.mcmcBias`, `Papers.arxiv_2012_02816.mcmcBias_def`,
  `Papers.arxiv_2012_02816.mcmcBias_stationary`, `Papers.arxiv_2012_02816.mcmcBias_dirac_eq`.
- **Extended-variance / $L^2$-variance guard**:
  `Papers.arxiv_2012_02816.mul_evariance_le_ofReal_sq_iff`.
- **Ergodicity, polynomial ergodicity, and path-law total-variation contraction**:
  `Papers.arxiv_2012_02816.IsErgodicMarkovChain`,
  `Papers.arxiv_2012_02816.isErgodicMarkovChain_def`,
  `Papers.arxiv_2012_02816.isErgodicMarkovChain_iff`,
  `Papers.arxiv_2012_02816.IsErgodicMarkovChain.isProbabilityMeasure`,
  `Papers.arxiv_2012_02816.IsErgodicMarkovChain.invariant`,
  `Papers.arxiv_2012_02816.IsErgodicMarkovChain.ae_tendsto_probTvDist`,
  `Papers.arxiv_2012_02816.IsErgodicMarkovChain.ae_tendsto_tvDist`,
  `Papers.arxiv_2012_02816.IsPolynomiallyErgodic`,
  `Papers.arxiv_2012_02816.isPolynomiallyErgodic_def`,
  `Papers.arxiv_2012_02816.isPolynomiallyErgodic_iff`,
  `Papers.arxiv_2012_02816.IsPolynomiallyErgodic.pos`,
  `Papers.arxiv_2012_02816.IsPolynomiallyErgodic.isProbabilityMeasure`,
  `Papers.arxiv_2012_02816.IsPolynomiallyErgodic.invariant`,
  `Papers.arxiv_2012_02816.IsPolynomiallyErgodic.mono`,
  `Papers.arxiv_2012_02816.IsPolynomiallyErgodic.isErgodicMarkovChain`,
  `Papers.arxiv_2012_02816.probTvDist_markovChainLaw_le`.

## Source correspondence

In `confbias.tex` (`arXiv:2012.02816v2`):
- Section 2 (line 165): `Papers.arxiv_2012_02816.IsErgodicMarkovChain` and
  `Papers.arxiv_2012_02816.mcmcEstimator`.
- Section 4: `Papers.arxiv_2012_02816.mcmcBias`.
- Section 4 (lines 483–489): `Papers.arxiv_2012_02816.IsPolynomiallyErgodic`.
- Section 5 (lines 560–661): `Papers.arxiv_2012_02816.mcmcBurnInEstimator`,
  `Papers.arxiv_2012_02816.IsErgodicMarkovChain.ae_tendsto_probTvDist`, and
  `Papers.arxiv_2012_02816.probTvDist_markovChainLaw_le`.

## Formalization Notes

None.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2012_02816

/-! ### 1. MCMC Sample-Average Estimator -/

section EstimatorPure

variable {X : Type*}

/-- The $n$-step MCMC sample-average estimator
$e_n(\omega) = \frac{1}{n} \sum_{i=1}^n h(\omega_i)$ (taking the value $0$ when $n = 0$). -/
@[expose] public noncomputable def mcmcEstimator (h : X → ℝ) (n : ℕ) (ω : ℕ → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (ω i)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.mcmcEstimator`. -/
public theorem mcmcEstimator_def (h : X → ℝ) (n : ℕ) :
    mcmcEstimator h n = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (ω i) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2012_02816.mcmcEstimator`. -/
@[simp, grind =]
public theorem mcmcEstimator_apply (h : X → ℝ) (n : ℕ) (ω : ℕ → X) :
    mcmcEstimator h n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (ω i) := rfl

/-- At horizon $n = 0$, the MCMC sample-average estimator vanishes. -/
@[simp, grind =]
public theorem mcmcEstimator_zero (h : X → ℝ) : mcmcEstimator h 0 = 0 := by
  ext ω
  simp

/-- Reindexed `Finset.range` expression $e_n(\omega) = \frac{1}{n} \sum_{i=0}^{n-1} h(\omega_{i+1})$
for `Papers.arxiv_2012_02816.mcmcEstimator`. -/
public theorem mcmcEstimator_eq_sum_range (h : X → ℝ) (n : ℕ) (ω : ℕ → X) :
    mcmcEstimator h n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (ω (i + 1)) := by
  rw [mcmcEstimator_apply, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- For $0 < n$, the MCMC sample-average estimator of a constant function $c$ equals $c$. -/
public theorem mcmcEstimator_const (c : ℝ) {n : ℕ} (hn : 0 < n) (ω : ℕ → X) :
    mcmcEstimator (fun _ ↦ c) n ω = c := by
  rw [mcmcEstimator_eq_sum_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

private lemma abs_mcmcEstimator_le_of_bounded {h : X → ℝ} {D : ℝ} (hD : ∀ x, |h x| ≤ D)
    (n : ℕ) (ω : ℕ → X) : |mcmcEstimator h n ω| ≤ D := by
  have hD_nonneg : 0 ≤ D := (abs_nonneg (h (ω 0))).trans (hD (ω 0))
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hD_nonneg
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [mcmcEstimator_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : |∑ i ∈ Finset.Icc 1 n, h (ω i)| ≤ (n : ℝ) * D := by
      calc |∑ i ∈ Finset.Icc 1 n, h (ω i)|
          ≤ ∑ i ∈ Finset.Icc 1 n, |h (ω i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc 1 n, D := Finset.sum_le_sum fun i _ ↦ hD (ω i)
        _ = (n : ℝ) * D := by simp [Nat.card_Icc]
    calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.Icc 1 n, h (ω i)|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = D := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn_pos.ne') D

end EstimatorPure

section EstimatorMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Measurability of `Papers.arxiv_2012_02816.mcmcEstimator` for measurable observables $h$. -/
@[fun_prop]
public theorem measurable_mcmcEstimator {h : X → ℝ} {n : ℕ} (hh : Measurable h) :
    Measurable (mcmcEstimator h n) := by
  simp_rw [mcmcEstimator_def]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ hh.comp (measurable_pi_apply i))

/-- Almost everywhere strong measurability of `Papers.arxiv_2012_02816.mcmcEstimator` for measurable
observables $h$. -/
public theorem aestronglyMeasurable_mcmcEstimator {h : X → ℝ} {n : ℕ} {P : Measure (ℕ → X)}
    (hh : Measurable h) : AEStronglyMeasurable (mcmcEstimator h n) P :=
  (measurable_mcmcEstimator hh).aestronglyMeasurable

/-- Integrability of the time-$i$ evaluation $\omega \mapsto h(\omega_i)$ under
`markovChainLaw ν κ` from integrability of $h$ under $(\kappa^i) \circ_m \nu$. -/
public theorem integrable_eval_markovChainLaw {ν : Measure X} {κ : Kernel X X} [IsMarkovKernel κ]
    {h : X → ℝ} {i : ℕ} (hh : Integrable h ((κ ^ i : Kernel X X) ∘ₘ ν)) :
    Integrable (fun ω : ℕ → X ↦ h (ω i)) (markovChainLaw ν κ) :=
  HasLaw.integrable_fun_comp
    ⟨(measurable_pi_apply i).aemeasurable, Measure.markovChainLaw_map_eval ν κ i⟩ hh

/-- Expectation identity $\int h(\omega_i)\,d(\mathrm{markovChainLaw}\ \nu\ \kappa) =
\int h\,d((\kappa^i) \circ_m \nu)$ for $(\kappa^i \circ_m \nu)$-integrable $h$. -/
public theorem integral_eval_markovChainLaw {ν : Measure X} {κ : Kernel X X} [IsMarkovKernel κ]
    {h : X → ℝ} {i : ℕ} (hh : Integrable h ((κ ^ i : Kernel X X) ∘ₘ ν)) :
    ∫ ω, h (ω i) ∂(markovChainLaw ν κ) = ∫ x, h x ∂((κ ^ i : Kernel X X) ∘ₘ ν) := by
  have hmap := Measure.markovChainLaw_map_eval ν κ i
  have hsm : AEStronglyMeasurable h ((markovChainLaw ν κ).map fun ω : ℕ → X ↦ ω i) := by
    rw [hmap]
    exact hh.aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply i).aemeasurable hsm, hmap]

/-- Integrability of the time-$i$ evaluation $\omega \mapsto h(\omega_i)$ under
`markovChainLaw (Measure.dirac x) κ` from integrability of $h$ under $(\kappa^i)(x)$. -/
public theorem integrable_eval_markovChainLaw_dirac {κ : Kernel X X} [IsMarkovKernel κ] {x : X}
    {h : X → ℝ} {i : ℕ} (hh : Integrable h ((κ ^ i) x)) :
    Integrable (fun ω : ℕ → X ↦ h (ω i)) (markovChainLaw (Measure.dirac x) κ) := by
  refine integrable_eval_markovChainLaw ?_
  rwa [Measure.dirac_bind (κ ^ i).measurable]

/-- Point-start expectation identity $\int h(\omega_i)\,d(\mathrm{markovChainLaw}\ \delta_x\ \kappa)
= \int h\,d((\kappa^i)(x))$ for $(\kappa^i)(x)$-integrable $h$. -/
public theorem integral_eval_markovChainLaw_dirac {κ : Kernel X X} [IsMarkovKernel κ] {x : X}
    {h : X → ℝ} {i : ℕ} (hh : Integrable h ((κ ^ i) x)) :
    ∫ ω, h (ω i) ∂(markovChainLaw (Measure.dirac x) κ) = ∫ y, h y ∂((κ ^ i) x) := by
  have hbind : (κ ^ i : Kernel X X) ∘ₘ Measure.dirac x = (κ ^ i) x :=
    Measure.dirac_bind (κ ^ i).measurable x
  rw [integral_eval_markovChainLaw (by rwa [hbind]), hbind]

/-- Integrability of `Papers.arxiv_2012_02816.mcmcEstimator h n` when each evaluation
$\omega \mapsto h(\omega_i)$ ($1 \le i \le n$) is integrable. -/
public theorem integrable_mcmcEstimator_of_integrable_eval {h : X → ℝ} {n : ℕ} {P : Measure (ℕ → X)}
    (hh : ∀ i ∈ Finset.Icc 1 n, Integrable (fun ω ↦ h (ω i)) P) :
    Integrable (mcmcEstimator h n) P := by
  rw [mcmcEstimator_def]
  exact (integrable_finsetSum (Finset.Icc 1 n) hh).const_mul (n : ℝ)⁻¹

/-- Linearity of expectation for `Papers.arxiv_2012_02816.mcmcEstimator` when each evaluation
$\omega \mapsto h(\omega_i)$ ($1 \le i \le n$) is integrable. -/
public theorem integral_mcmcEstimator_eq {h : X → ℝ} {n : ℕ} {P : Measure (ℕ → X)}
    (hh : ∀ i ∈ Finset.Icc 1 n, Integrable (fun ω ↦ h (ω i)) P) :
    ∫ ω, mcmcEstimator h n ω ∂P = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∫ ω, h (ω i) ∂P := by
  simp_rw [mcmcEstimator_apply]
  rw [integral_const_mul, integral_finsetSum _ hh]

/-- Under any finite measure, `mcmcEstimator h n` belongs to $L^2$ whenever $h$
is measurable and uniformly bounded. -/
public theorem memLp_mcmcEstimator_of_bounded {h : X → ℝ} {n : ℕ} {D : ℝ} {P : Measure (ℕ → X)}
    [IsFiniteMeasure P] (hh : Measurable h) (hD : ∀ x, |h x| ≤ D) :
    MemLp (mcmcEstimator h n) 2 P :=
  MemLp.of_bound (aestronglyMeasurable_mcmcEstimator hh) D
    (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_mcmcEstimator_le_of_bounded hD n ω)

/-- Under any finite measure, `mcmcEstimator h n` is integrable whenever $h$ is
measurable and uniformly bounded. -/
public theorem integrable_mcmcEstimator_of_bounded {h : X → ℝ} {n : ℕ} {D : ℝ} {P : Measure (ℕ → X)}
    [IsFiniteMeasure P] (hh : Measurable h) (hD : ∀ x, |h x| ≤ D) :
    Integrable (mcmcEstimator h n) P :=
  (memLp_mcmcEstimator_of_bounded hh hD).integrable one_le_two

/-- Under stationarity $\kappa.\mathrm{Invariant}\ \pi$, `mcmcEstimator h n` is
integrable whenever $h$ is $\pi$-integrable. -/
public theorem integrable_mcmcEstimator_stationary {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} (hinv : κ.Invariant π) {h : X → ℝ} (hh : Integrable h π) {n : ℕ} :
    Integrable (mcmcEstimator h n) (markovChainLaw π κ) :=
  integrable_mcmcEstimator_of_integrable_eval fun i _ ↦
    integrable_eval_markovChainLaw (by rw [hinv.pow_comp]; exact hh)

/-- Under stationarity $\kappa.\mathrm{Invariant}\ \pi$, for $0 < n$ and $\pi$-integrable $h$,
the expectation of `Papers.arxiv_2012_02816.mcmcEstimator h n` equals $\int h\,d\pi$. -/
public theorem integral_mcmcEstimator_stationary {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X}
    (hinv : κ.Invariant π) {h : X → ℝ} (hh : Integrable h π) {n : ℕ} (hn : 0 < n) :
    ∫ ω, mcmcEstimator h n ω ∂(markovChainLaw π κ) = ∫ x, h x ∂π := by
  rw [integral_mcmcEstimator_eq fun i _ ↦
    integrable_eval_markovChainLaw (by rw [hinv.pow_comp]; exact hh)]
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      ∫ ω, h (ω i) ∂(markovChainLaw π κ) = ∫ x, h x ∂π := fun i _ ↦ by
    have hhi : Integrable h ((κ ^ i : Kernel X X) ∘ₘ π) := by rw [hinv.pow_comp]; exact hh
    rw [integral_eval_markovChainLaw hhi, hinv.pow_comp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Under stationarity $\kappa.\mathrm{Invariant}\ \pi$, `Papers.arxiv_2012_02816.mcmcEstimator h n`
belongs to $L^2$ whenever $h \in L^2(\pi)$. -/
public theorem memLp_mcmcEstimator_stationary {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X}
    (hinv : κ.Invariant π) {h : X → ℝ} (hh : MemLp h 2 π) {n : ℕ} :
    MemLp (mcmcEstimator h n) 2 (markovChainLaw π κ) := by
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      MemLp (fun ω : ℕ → X ↦ h (ω i)) 2 (markovChainLaw π κ) := fun i _ ↦
    HasLaw.memLp_fun_comp
      ⟨(measurable_pi_apply i).aemeasurable,
        by rw [Measure.markovChainLaw_map_eval, hinv.pow_comp]⟩ hh
  rw [mcmcEstimator_def]
  exact (memLp_finsetSum (Finset.Icc 1 n) hterm).const_mul (n : ℝ)⁻¹

end EstimatorMeasure

/-! ### 2. Post-Burn-In Sample-Average Estimator -/

section BurnInPure

variable {X : Type*}

/-- Post-burn-in MCMC sample-average estimator with burn-in $m$ and sample count $n$:
$\frac{1}{n} \sum_{i=1}^n h(\omega_{i + m})$. -/
@[expose] public noncomputable def mcmcBurnInEstimator (h : X → ℝ) (m n : ℕ) (ω : ℕ → X) : ℝ :=
  mcmcEstimator h n ((TauCeti.Probability.shift X)^[m] ω)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.mcmcBurnInEstimator`. -/
public theorem mcmcBurnInEstimator_def (h : X → ℝ) (m n : ℕ) :
    mcmcBurnInEstimator h m n = fun ω ↦ mcmcEstimator h n ((TauCeti.Probability.shift X)^[m] ω) :=
  rfl

/-- At burn-in $m = 0$, `Papers.arxiv_2012_02816.mcmcBurnInEstimator` reduces to
`Papers.arxiv_2012_02816.mcmcEstimator`. -/
@[simp, grind =]
public theorem mcmcBurnInEstimator_zero (h : X → ℝ) (n : ℕ) :
    mcmcBurnInEstimator h 0 n = mcmcEstimator h n := by
  ext ω
  simp [mcmcBurnInEstimator_def]

/-- Pointwise evaluation formula for `Papers.arxiv_2012_02816.mcmcBurnInEstimator`. -/
public theorem mcmcBurnInEstimator_apply (h : X → ℝ) (m n : ℕ) (ω : ℕ → X) :
    mcmcBurnInEstimator h m n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, h (ω (i + m)) := by
  simp [mcmcBurnInEstimator_def]

end BurnInPure

section BurnInMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Measurability of `mcmcBurnInEstimator` for measurable observables $h$. -/
@[fun_prop]
public theorem measurable_mcmcBurnInEstimator {h : X → ℝ} {m n : ℕ} (hh : Measurable h) :
    Measurable (mcmcBurnInEstimator h m n) := by
  simp_rw [mcmcBurnInEstimator_def]
  exact (measurable_mcmcEstimator hh).comp (measurable_shift_iterate m)

/-- Under `markovChainLaw ν κ` with finite initial measure $\nu$, the post-burn-in estimator
`mcmcBurnInEstimator h m n` has the same law as `mcmcEstimator h n` under
`markovChainLaw ((κ ^ m) ∘ₘ ν) κ`. -/
public theorem hasLaw_mcmcBurnInEstimator_markovChainLaw (ν : Measure X) [IsFiniteMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] {h : X → ℝ} (hh : Measurable h) (m n : ℕ) :
    HasLaw (mcmcBurnInEstimator h m n)
      ((markovChainLaw ((κ ^ m : Kernel X X) ∘ₘ ν) κ).map (mcmcEstimator h n))
      (markovChainLaw ν κ) where
  aemeasurable := (measurable_mcmcBurnInEstimator hh).aemeasurable
  map_eq := by
    have hcomp : mcmcBurnInEstimator h m n =
        mcmcEstimator h n ∘ (TauCeti.Probability.shift X)^[m] :=
      funext fun _ ↦ rfl
    rw [hcomp, ← Measure.map_map (measurable_mcmcEstimator hh) (measurable_shift_iterate m),
      Measure.markovChainLaw_map_shift_iterate ν κ m]

end BurnInMeasure

/-! ### 3. MCMC Estimator Bias -/

section Bias

variable {X : Type*} [MeasurableSpace X]

/-- The $n$-step bias $\mathrm{Bias}(e_n) := \mathbb{E}[e_n] - \pi(f)$ of the sample-average
estimator $e_n$ for observable $f$, initial distribution $\nu$, transition kernel $\kappa$, and
target distribution $\pi$. -/
@[expose] public noncomputable def mcmcBias (κ : Kernel X X) [IsMarkovKernel κ] (π ν : Measure X)
    (f : X → ℝ) (n : ℕ) : ℝ :=
  (∫ ω, mcmcEstimator f n ω ∂(markovChainLaw ν κ)) - ∫ x, f x ∂π

/-- Definitional unfolding of `Papers.arxiv_2012_02816.mcmcBias`. -/
public theorem mcmcBias_def (κ : Kernel X X) [IsMarkovKernel κ] (π ν : Measure X)
    (f : X → ℝ) (n : ℕ) :
    mcmcBias κ π ν f n = (∫ ω, mcmcEstimator f n ω ∂(markovChainLaw ν κ)) - ∫ x, f x ∂π := rfl

/-- When the chain starts from a $\kappa$-invariant measure $\pi$, the bias vanishes for any
$0 < n$ and $\pi$-integrable observable $f$. -/
public theorem mcmcBias_stationary {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X}
    (hinv : κ.Invariant π) {f : X → ℝ} (hf : Integrable f π) {n : ℕ}
    (hn : 0 < n) : mcmcBias κ π π f n = 0 := by
  rw [mcmcBias_def, integral_mcmcEstimator_stationary hinv hf hn, sub_self]

/-- Point-start bias expansion for `Papers.arxiv_2012_02816.mcmcBias` started from $\delta_x$:
$\mathrm{Bias}(e_n) = \frac{1}{n} \sum_{i=1}^n (\int f\,d((\kappa^i)(x)) - \int f\,d\pi)$. -/
public theorem mcmcBias_dirac_eq {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} {x : X}
    {f : X → ℝ} {n : ℕ} (hf : ∀ i ∈ Finset.Icc 1 n, Integrable f ((κ ^ i) x)) (hn : 0 < n) :
    mcmcBias κ π (Measure.dirac x) f n =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ((∫ y, f y ∂((κ ^ i) x)) - ∫ y, f y ∂π) := by
  have heval : ∀ i ∈ Finset.Icc 1 n,
      Integrable (fun ω : ℕ → X ↦ f (ω i)) (markovChainLaw (Measure.dirac x) κ) :=
    fun i hi ↦ integrable_eval_markovChainLaw_dirac (hf i hi)
  rw [mcmcBias_def, integral_mcmcEstimator_eq heval]
  have hsum_eval : ∑ i ∈ Finset.Icc 1 n,
        ∫ ω, f (ω i) ∂(markovChainLaw (Measure.dirac x) κ) =
      ∑ i ∈ Finset.Icc 1 n, ∫ y, f y ∂((κ ^ i) x) :=
    Finset.sum_congr rfl fun i hi ↦ integral_eval_markovChainLaw_dirac (hf i hi)
  rw [hsum_eval, Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

end Bias

/-! ### 4. Extended-Variance and $L^2$-Variance Guard Equivalence -/

section VarianceGuard

/-- Guard equivalence translating an extended-variance bound $(n : \mathbb{R}_{\ge 0}^\infty) \cdot
\mathrm{eVar}[Y; P] \le \mathrm{ofReal}(B^2)$ into simultaneous $L^2(P)$-membership and real
variance bound $n \cdot \mathrm{Var}[Y; P] \le B^2$ when $0 < n$ and $Y$ is a.e. strongly
measurable. -/
public theorem mul_evariance_le_ofReal_sq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) {n : ℕ} (hn : 0 < n)
    {B : ℝ} :
    (n : ℝ≥0∞) * eVar[Y; P] ≤ ENNReal.ofReal (B ^ 2) ↔
      MemLp Y 2 P ∧ (n : ℝ) * Var[Y; P] ≤ B ^ 2 := by
  constructor
  · intro h
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hevar_lt : eVar[Y; P] < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hmul_top : (n : ℝ≥0∞) * eVar[Y; P] = ∞ := by rw [htop, ENNReal.mul_top hn_ne]
      exact (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne hmul_top
    have hLp : MemLp Y 2 P := (evariance_lt_top_iff_memLp hY).mp hevar_lt
    refine ⟨hLp, ?_⟩
    rw [← ENNReal.ofReal_natCast n, ← ofReal_variance hLp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)] at h
    exact h
  · rintro ⟨hLp, hle⟩
    rw [← ENNReal.ofReal_natCast n, ← ofReal_variance hLp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal hle

end VarianceGuard

/-! ### 5. Ergodicity, Polynomial Ergodicity, and Path-Law TV Contraction -/

section Ergodic

variable {X : Type*} [MeasurableSpace X]

/-- An ergodic Markov chain transition kernel $\kappa$ with stationary probability distribution
$\pi$: $\pi$ is a $\kappa$-invariant probability measure and the normalized total-variation
distance $d_{\mathrm{TV}}(\kappa^n(x, \cdot), \pi)$ converges to $0$ as $n \to \infty$ for
$\pi$-almost every $x$. -/
@[expose] public def IsErgodicMarkovChain (κ : Kernel X X) (π : Measure X) : Prop :=
  IsProbabilityMeasure π ∧ κ.Invariant π ∧
    ∀ᵐ x ∂π, Filter.Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) x) π) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.IsErgodicMarkovChain`. -/
public theorem isErgodicMarkovChain_def (κ : Kernel X X) (π : Measure X) :
    IsErgodicMarkovChain κ π =
      (IsProbabilityMeasure π ∧ κ.Invariant π ∧
        ∀ᵐ x ∂π, Filter.Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) x) π) Filter.atTop (nhds 0)) :=
  rfl

/-- Characterization of `Papers.arxiv_2012_02816.IsErgodicMarkovChain`. -/
@[simp, grind =]
public theorem isErgodicMarkovChain_iff {κ : Kernel X X} {π : Measure X} :
    IsErgodicMarkovChain κ π ↔
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
        ∀ᵐ x ∂π, Filter.Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) x) π) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Under `IsErgodicMarkovChain κ π`, the stationary measure $\pi$ is a probability measure. -/
public theorem IsErgodicMarkovChain.isProbabilityMeasure {κ : Kernel X X}
    {π : Measure X} (h : IsErgodicMarkovChain κ π) : IsProbabilityMeasure π :=
  h.1

/-- Under `IsErgodicMarkovChain κ π`, the measure $\pi$ is $\kappa$-invariant. -/
public theorem IsErgodicMarkovChain.invariant {κ : Kernel X X} {π : Measure X}
    (h : IsErgodicMarkovChain κ π) : κ.Invariant π :=
  h.2.1

/-- Under `IsErgodicMarkovChain κ π`, normalized total-variation distance converges to $0$ for
$\pi$-almost every starting state. -/
public theorem IsErgodicMarkovChain.ae_tendsto_probTvDist {κ : Kernel X X}
    {π : Measure X} (h : IsErgodicMarkovChain κ π) :
    ∀ᵐ x ∂π, Filter.Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) x) π) Filter.atTop (nhds 0) :=
  h.2.2

/-- Under `IsErgodicMarkovChain κ π`, `MeasureTheory.tvDist` converges to $0$ for $\pi$-almost
every starting state. -/
public theorem IsErgodicMarkovChain.ae_tendsto_tvDist {κ : Kernel X X}
    {π : Measure X} (h : IsErgodicMarkovChain κ π) :
    ∀ᵐ x ∂π, Filter.Tendsto (fun n : ℕ ↦ MeasureTheory.tvDist ((κ ^ n) x) π)
      Filter.atTop (nhds 0) := by
  filter_upwards [h.ae_tendsto_probTvDist] with x hx
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * probTvDist ((κ ^ n) x) π)
      Filter.atTop (nhds ((2 : ℝ) * 0)) := hx.const_mul 2
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [probTvDist_def]
  ring

/-- Polynomial ergodicity of order $m > 0$ for a Markov kernel $\kappa$ with stationary
probability distribution $\pi$: there exists $M : X \to [0, \infty)$ such that
$d_{\mathrm{TV}}(\kappa^n(x, \cdot), \pi) \le M(x) n^{-m}$ for all $x \in X$ and $n \ge 1$. -/
@[expose] public def IsPolynomiallyErgodic (κ : Kernel X X) (π : Measure X) (m : ℝ) : Prop :=
  0 < m ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧
    ∃ M : X → ℝ, (∀ x, 0 ≤ M x) ∧
      ∀ (x : X) (n : ℕ), 1 ≤ n → probTvDist ((κ ^ n) x) π ≤ M x * (n : ℝ) ^ (-m)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.IsPolynomiallyErgodic`. -/
public theorem isPolynomiallyErgodic_def (κ : Kernel X X) (π : Measure X)
    (m : ℝ) :
    IsPolynomiallyErgodic κ π m =
      (0 < m ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧
        ∃ M : X → ℝ, (∀ x, 0 ≤ M x) ∧
          ∀ (x : X) (n : ℕ), 1 ≤ n → probTvDist ((κ ^ n) x) π ≤ M x * (n : ℝ) ^ (-m)) :=
  rfl

/-- Characterization of `Papers.arxiv_2012_02816.IsPolynomiallyErgodic`. -/
@[simp, grind =]
public theorem isPolynomiallyErgodic_iff {κ : Kernel X X} {π : Measure X}
    {m : ℝ} :
    IsPolynomiallyErgodic κ π m ↔
      0 < m ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧
        ∃ M : X → ℝ, (∀ x, 0 ≤ M x) ∧
          ∀ (x : X) (n : ℕ), 1 ≤ n → probTvDist ((κ ^ n) x) π ≤ M x * (n : ℝ) ^ (-m) :=
  Iff.rfl

/-- The polynomial ergodicity order $m$ is strictly positive. -/
public theorem IsPolynomiallyErgodic.pos {κ : Kernel X X} {π : Measure X} {m : ℝ}
    (h : IsPolynomiallyErgodic κ π m) : 0 < m :=
  h.1

/-- Under `IsPolynomiallyErgodic κ π m`, $\pi$ is a probability measure. -/
public theorem IsPolynomiallyErgodic.isProbabilityMeasure {κ : Kernel X X}
    {π : Measure X} {m : ℝ} (h : IsPolynomiallyErgodic κ π m) : IsProbabilityMeasure π :=
  h.2.1

/-- Under `IsPolynomiallyErgodic κ π m`, $\pi$ is $\kappa$-invariant. -/
public theorem IsPolynomiallyErgodic.invariant {κ : Kernel X X} {π : Measure X}
    {m : ℝ} (h : IsPolynomiallyErgodic κ π m) : κ.Invariant π :=
  h.2.2.1

/-- Monotonicity of polynomial ergodicity in the order: if $0 < m' \le m$, then
$m$-polynomial ergodicity implies $m'$-polynomial ergodicity. -/
public theorem IsPolynomiallyErgodic.mono {κ : Kernel X X} {π : Measure X}
    {m m' : ℝ} (h : IsPolynomiallyErgodic κ π m) (hm' : 0 < m') (hm : m' ≤ m) :
    IsPolynomiallyErgodic κ π m' := by
  obtain ⟨_, hprob, hinv, M, hM_nonneg, hM_le⟩ := isPolynomiallyErgodic_iff.mp h
  refine isPolynomiallyErgodic_iff.mpr ⟨hm', hprob, hinv, M, hM_nonneg, fun x n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hrpow : (n : ℝ) ^ (-m) ≤ (n : ℝ) ^ (-m') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hm)
  exact (hM_le x n hn).trans (mul_le_mul_of_nonneg_left hrpow (hM_nonneg x))

/-- Every polynomially ergodic Markov kernel is ergodic in the sense of
`Papers.arxiv_2012_02816.IsErgodicMarkovChain`. -/
public theorem IsPolynomiallyErgodic.isErgodicMarkovChain {κ : Kernel X X}
    {π : Measure X} {m : ℝ} (h : IsPolynomiallyErgodic κ π m) :
    IsErgodicMarkovChain κ π := by
  obtain ⟨hm_pos, hprob, hinv, M, _, hM_le⟩ := isPolynomiallyErgodic_iff.mp h
  refine isErgodicMarkovChain_iff.mpr ⟨hprob, hinv, Eventually.of_forall fun x ↦ ?_⟩
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-m)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hm_pos).comp tendsto_natCast_atTop_atTop
  have hbound : Filter.Tendsto (fun n : ℕ ↦ M x * (n : ℝ) ^ (-m)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hrpow.const_mul (M x)
  exact squeeze_zero' (Eventually.of_forall fun n ↦ probTvDist_nonneg _ _)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ hM_le x n hn⟩) hbound

end Ergodic

section PathTvDist

variable {X : Type*} [MeasurableSpace X]

/-- Total-variation contraction of the Markov chain path law with respect to initial measures:
$d_{\mathrm{TV}}(\mathrm{markovChainLaw}\ \mu\ \kappa,\ \mathrm{markovChainLaw}\ \nu\ \kappa)
\le d_{\mathrm{TV}}(\mu, \nu)$. -/
public theorem probTvDist_markovChainLaw_le (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ] :
    probTvDist (markovChainLaw μ κ) (markovChainLaw ν κ) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def, Measure.markovChainLaw_eq_comp,
    Measure.markovChainLaw_eq_comp]
  exact mul_le_mul_of_nonneg_left
    (tvDist_comp_le κ.markovChainKernel (by simp)) (by norm_num)

end PathTvDist

end Papers.arxiv_2012_02816
