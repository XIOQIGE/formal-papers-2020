module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.StimulationRestraint
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Classification of Equilibriums of the Stochastic Model SE via Stochastic Approximation

Formalization of the discrete Markov diffusion (DMD) stochastic approximation scheme, conditional
first and second moment identities, equilibrium classifiers, discrete generator Lyapunov identities,
Nevelson–Hasminskii convergence theorems, and basin classification of equilibria from Section 5 of
D. Koroliouk and V. S. Koroliuk, "Differential diffusion model with two equilibrium states"
(`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Step-size schedule: `saStepSize`, `saStepSize_pos`, `saStepSize_nonneg`, `saStepSize_le`,
  `isRobbinsMonroStepSize_saStepSize`, `tsum_saStepSize_sq`, `tsum_saStepSize_sq_two`.
- DMD and projection: `dmdIter`, `dmdIter_eq_robbinsMonroIter`, `projInterval`,
  `projInterval_mem_Icc`, `projInterval_eq_self`, `abs_projInterval_sub_le`,
  `abs_projInterval_sub_sq_le`, `abs_sub_projInterval_le`, `continuous_projInterval`, `projDmdIter`,
  `projDmdIter_mem_Icc`, `projDmdIter_eq_dmdIter_of_forall_mem`.
- Conditional moments: `condExp_dmdIncrement_eq`, `condExp_dmdIncrement_sq_eq`,
  `condExp_dmdIter_increment_eq`, `condExp_dmdIter_increment_sq_eq`, `remark5_1_secondMoment_ne`.
- Classifiers and generator: `attrClassifier`, `repClassifier`, `repClassifier_neg_of_mem_Ioo`,
  `attrClassifier_pos_of_mem_Ioo`, `attrClassifier_neg_of_mem_Ioo`, `sub_pi_mul_binaryDrift_eq`,
  `sub_pi_mul_binaryDrift_pos`, `add_pi_mul_binaryDrift_eq`, `add_one_mul_binaryDrift_pos`,
  `dmdGenerator`, `dmdGenerator_sq_sub`, `dmdGenerator_sq_sub_pi`, `dmdGenerator_sq_add_pi`.
- Nevelson–Hasminskii SA convergence: `projRobbinsMonroIter`, `projRobbinsMonroIter_mem_Icc`,
  `thm3_1_nevelson_hasminskii_projected`, `thm3_1_nevelson_hasminskii_event`.

## Source correspondence
- Section 5, Eqs. (5.1)–(5.3): `saStepSize`, `tsum_saStepSize_sq`, `dmdIter`, `projInterval`,
  `projDmdIter`, `condExp_dmdIncrement_eq`, `condExp_dmdIncrement_sq_eq`.
- Section 5, Eqs. (5.4)–(5.7): `attrClassifier`, `repClassifier`, `repClassifier_neg_of_mem_Ioo`,
  `attrClassifier_pos_of_mem_Ioo`, `attrClassifier_neg_of_mem_Ioo`,
  `thm3_1_nevelson_hasminskii_projected`, `thm3_1_nevelson_hasminskii_event`.
- Section 5, Eqs. (5.10)–(5.11): `dmdGenerator`, `dmdGenerator_sq_sub`, `dmdGenerator_sq_sub_pi`,
  `dmdGenerator_sq_add_pi`.

## Formalization Notes
- Eq. (5.1) writes `a (π^2 / 6)` with unsquared `a`; exact sum is `a^2 (π^2 / 6)`
  (`tsum_saStepSize_sq`, `tsum_saStepSize_sq_two`).
- Remark 5.1, Eq. (5.3) swaps drift and diffusion second moments (`a_k^2 [σ^2(c) + V₀^2(c) / N]`);
  exact second moment is `a_k^2 [V₀^2(c) + σ^4(c) / N]` (`condExp_dmdIncrement_sq_eq`,
  `remark5_1_secondMoment_ne`).
- Eq. (5.5) misstates the signs of `Λ±(c)`: `Λ₋(c) < 0` holds on `(-π, 1)`, whereas `Λ₊(c) > 0`
  on `(-1, π)` and `Λ₊(c) < 0` on `(π, 1)`; in Eq. (5.11), the drift term of `L_α φ∓(c)` is
  `a_k Λ∓(c) (c ∓ π)^2` (`repClassifier_neg_of_mem_Ioo`, `attrClassifier_pos_of_mem_Ioo`,
  `attrClassifier_neg_of_mem_Ioo`, `dmdGenerator_sq_sub_pi`, `dmdGenerator_sq_add_pi`).
- Theorem 3.1 on `[u, v]` requires `[u, v]`-projection (`thm3_1_nevelson_hasminskii_projected`) or
  conditioning on remaining in `[u, v]` (`thm3_1_nevelson_hasminskii_event`).
- Theorem 3.2, Part II, Eq. (5.9) prints limit `0` for `-1 < α_N(0) < -π`; since
  `V₀(0) = -(V / 8) π^2 < 0`, trajectories on `[-1, -π)` converge to `-1`
  (`thm3_2_repulsive_projected`, `thm3_2_repulsive_in_measure`, `thm3_2_repulsive_event`,
  `thm3_2_repulsive_not_tendsto_zero`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

section Helpers

private lemma integrable_sq_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ f ω ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by norm_num)

private lemma memLp_two_bdd_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ ω, |f ω| ≤ C)
    (hg : MemLp g 2 μ) : MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  refine (hg.const_mul C).mono (hf_meas.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hf_bdd ω) (abs_nonneg _)

private lemma condExp_fun_mul_of_stronglyMeasurable_left {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω * g ω | m] =ᵐ[μ] fun ω ↦ f ω * μ[g | m] ω := by
  have hpi : (fun ω ↦ f ω * g ω) =ᵐ[μ] f * g := .of_forall fun ω ↦ (Pi.mul_apply f g ω).symm
  exact (condExp_congr_ae hpi).trans ((condExp_mul_of_stronglyMeasurable_left hf
    (hfg.congr hpi) hg).trans (.of_forall fun ω ↦ Pi.mul_apply f (μ[g | m]) ω))

end Helpers

section StepSizeSchedule

/-- Harmonic stochastic-approximation step-size schedule `a_k = a / (k + 1)`. -/
noncomputable def saStepSize (a : ℝ) (k : ℕ) : ℝ := a / ((k : ℝ) + 1)

/-- Definitional unfolding of `saStepSize`. -/
theorem saStepSize_def (a : ℝ) (k : ℕ) : saStepSize a k = a / ((k : ℝ) + 1) := rfl

/-- Simplification rule for `saStepSize`. -/
@[simp, grind =]
theorem saStepSize_apply (a : ℝ) (k : ℕ) : saStepSize a k = a / ((k : ℝ) + 1) := rfl

/-- For `0 < a`, every step size `saStepSize a k` is strictly positive. -/
theorem saStepSize_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < saStepSize a k := div_pos ha
  (by positivity)

/-- For `0 ≤ a`, every step size `saStepSize a k` is nonnegative. -/
theorem saStepSize_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ saStepSize a k := div_nonneg ha
  (by positivity)

/-- Upper bound `saStepSize a k ≤ a` for `0 ≤ a`. -/
theorem saStepSize_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : saStepSize a k ≤ a := div_le_self ha
  (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- For `0 < a`, `saStepSize a` is a Robbins–Monro step-size schedule. -/
theorem isRobbinsMonroStepSize_saStepSize {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.IsRobbinsMonroStepSize (saStepSize a) := by
  rw [show saStepSize a = fun k : ℕ ↦ a * (1 / ((k : ℝ) + 1)) from
    funext fun k ↦ by rw [saStepSize_apply, mul_one_div]]
  exact ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.const_mul ha

/-- Exact sum of squared harmonic step sizes: `∑' k, (a / (k + 1))^2 = a^2 * (π^2 / 6)`. -/
theorem tsum_saStepSize_sq (a : ℝ) :
    (∑' k : ℕ, saStepSize a k ^ 2) = a ^ 2 * (Real.pi ^ 2 / 6) := by
  have hz1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    exact h.congr_fun fun k ↦ by push_cast; rfl
  exact ((hz1.mul_left (a ^ 2)).congr_fun fun k ↦ by rw [saStepSize_apply]; field_simp).tsum_eq

/-- Counterexample witnessing that Eq. (5.1) omits the square on `a`. -/
theorem tsum_saStepSize_sq_two :
    (∑' k : ℕ, saStepSize 2 k ^ 2) = 2 * Real.pi ^ 2 / 3 ∧
      (∑' k : ℕ, saStepSize 2 k ^ 2) ≠ 2 * (Real.pi ^ 2 / 6) := by
  rw [tsum_saStepSize_sq 2]; have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact ⟨by ring, by linarith⟩

end StepSizeSchedule

section DiscreteMarkovDiffusion

/-- Unprojected discrete Markov diffusion (DMD) recursion starting from `c₀`. -/
noncomputable def dmdIter (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => let c := dmdIter πPlus πMinus V a Δμ c₀ k
    c + saStepSize a k * (-binaryDrift πPlus πMinus V c + binaryDiffCoeff πPlus πMinus V c * Δμ k)

/-- Structural pattern-matching characterization of `dmdIter`. -/
theorem dmdIter_def (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    dmdIter πPlus πMinus V a Δμ c₀ k = match k with
      | 0 => c₀
      | m + 1 => let c := dmdIter πPlus πMinus V a Δμ c₀ m
        c + saStepSize a m *
          (-binaryDrift πPlus πMinus V c + binaryDiffCoeff πPlus πMinus V c * Δμ m) := by
  cases k <;> rfl

/-- Initial value of `dmdIter` at `k = 0`. -/
@[simp, grind =]
theorem dmdIter_zero (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) :
    dmdIter πPlus πMinus V a Δμ c₀ 0 = c₀ := rfl

/-- One-step recurrence of `dmdIter` at `k + 1`. -/
@[simp, grind =]
theorem dmdIter_succ (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    dmdIter πPlus πMinus V a Δμ c₀ (k + 1) = dmdIter πPlus πMinus V a Δμ c₀ k + saStepSize a k *
      (-binaryDrift πPlus πMinus V (dmdIter πPlus πMinus V a Δμ c₀ k) +
        binaryDiffCoeff πPlus πMinus V (dmdIter πPlus πMinus V a Δμ c₀ k) * Δμ k) := rfl

/-- Identification of `dmdIter` with `ProbabilityTheory.robbinsMonroIter`. -/
theorem dmdIter_eq_robbinsMonroIter (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) :
    dmdIter πPlus πMinus V a Δμ c₀ = ProbabilityTheory.robbinsMonroIter (binaryDrift πPlus πMinus V)
      (saStepSize a) (fun k ↦ -binaryDiffCoeff πPlus πMinus V
        (dmdIter πPlus πMinus V a Δμ c₀ k) * Δμ k) c₀ := by
  ext k; induction k with
  | zero => simp
  | succ m ih => rw [dmdIter_succ, ProbabilityTheory.robbinsMonroIter_succ, ← ih, smul_eq_mul]; ring

/-- Metric projection `Π_{[u, v]}(y) = max u (min v y)` onto `[u, v]`. -/
def projInterval (u v y : ℝ) : ℝ := max u (min v y)

/-- Definitional unfolding of `projInterval`. -/
theorem projInterval_def (u v y : ℝ) : projInterval u v y = max u (min v y) := rfl

/-- Simplification rule for `projInterval`. -/
@[simp, grind =]
theorem projInterval_apply (u v y : ℝ) : projInterval u v y = max u (min v y) := rfl

/-- For `u ≤ v`, `projInterval u v y` lies in `Set.Icc u v`. -/
theorem projInterval_mem_Icc {u v : ℝ} (huv : u ≤ v) (y : ℝ) :
    projInterval u v y ∈ Set.Icc u v := ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩

/-- `projInterval u v` acts as the identity on `Set.Icc u v`. -/
theorem projInterval_eq_self {u v y : ℝ} (hy : y ∈ Set.Icc u v) : projInterval u v y = y := by
  rw [projInterval_apply, min_eq_right hy.2, max_eq_right hy.1]

/-- Non-expansiveness of `projInterval u v` around `cStar ∈ Set.Icc u v`. -/
theorem abs_projInterval_sub_le {u v cStar : ℝ} (hcStar : cStar ∈ Set.Icc u v) (y : ℝ) :
    |projInterval u v y - cStar| ≤ |y - cStar| := by
  have huc := hcStar.1; have hcv := hcStar.2; rw [projInterval_apply, abs_le]
  rcases le_total y v with hyv | hvy
  · rw [min_eq_right hyv]; rcases le_total u y with huy | hyu
    · rw [max_eq_right huy]; exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_left hyu, abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left hvy, max_eq_right (huc.trans hcv), abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- Squared non-expansiveness of `projInterval u v` around `cStar ∈ Set.Icc u v`. -/
theorem abs_projInterval_sub_sq_le {u v cStar : ℝ} (hcStar : cStar ∈ Set.Icc u v) (y : ℝ) :
    (projInterval u v y - cStar) ^ 2 ≤ (y - cStar) ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_projInterval_sub_le hcStar y) 2

/-- Distance bound `|y - projInterval u v y| ≤ |y - cStar|` for `cStar ∈ Set.Icc u v`. -/
theorem abs_sub_projInterval_le {u v cStar : ℝ} (hcStar : cStar ∈ Set.Icc u v) (y : ℝ) :
    |y - projInterval u v y| ≤ |y - cStar| := by
  have huc := hcStar.1; have hcv := hcStar.2; rw [projInterval_apply, abs_le]
  rcases le_total y v with hyv | hvy
  · rw [min_eq_right hyv]; rcases le_total u y with huy | hyu
    · rw [max_eq_right huy, sub_self]; exact ⟨by linarith [abs_nonneg (y - cStar)], abs_nonneg _⟩
    · rw [max_eq_left hyu, abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_left hvy, max_eq_right (huc.trans hcv), abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- Continuity of `projInterval u v`. -/
@[fun_prop]
theorem continuous_projInterval (u v : ℝ) : Continuous (projInterval u v) := by
  change Continuous (fun y ↦ max u (min v y)); fun_prop

/-- Interval-projected discrete Markov diffusion (DMD) recursion on `[u, v]`. -/
noncomputable def projDmdIter (πPlus πMinus V a u v : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => projInterval u v c₀
  | k + 1 => let c := projDmdIter πPlus πMinus V a u v Δμ c₀ k
    projInterval u v
    (c + saStepSize a k *
      (-binaryDrift πPlus πMinus V c + binaryDiffCoeff πPlus πMinus V c * Δμ k))

/-- Structural pattern-matching characterization of `projDmdIter`. -/
theorem projDmdIter_def (πPlus πMinus V a u v : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    projDmdIter πPlus πMinus V a u v Δμ c₀ k = match k with
      | 0 => projInterval u v c₀
      | m + 1 => let c := projDmdIter πPlus πMinus V a u v Δμ c₀ m
        projInterval u v
        (c + saStepSize a m *
          (-binaryDrift πPlus πMinus V c + binaryDiffCoeff πPlus πMinus V c * Δμ m)) := by
  cases k <;> rfl

/-- Initial value of `projDmdIter` at `k = 0`. -/
@[simp, grind =]
theorem projDmdIter_zero (πPlus πMinus V a u v : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) :
    projDmdIter πPlus πMinus V a u v Δμ c₀ 0 = projInterval u v c₀ := rfl

/-- Initial value of `projDmdIter` at `k = 0` when `c₀ ∈ Set.Icc u v`. -/
theorem projDmdIter_zero_of_mem {u v c₀ : ℝ} (hc₀ : c₀ ∈ Set.Icc u v) (πPlus πMinus V a : ℝ)
    (Δμ : ℕ → ℝ) : projDmdIter πPlus πMinus V a u v Δμ c₀ 0 = c₀ := projInterval_eq_self hc₀

/-- One-step recurrence of `projDmdIter` at `k + 1`. -/
@[simp, grind =]
theorem projDmdIter_succ (πPlus πMinus V a u v : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    projDmdIter πPlus πMinus V a u v Δμ c₀ (k + 1) = projInterval u v
      (projDmdIter πPlus πMinus V a u v Δμ c₀ k + saStepSize a k * (-binaryDrift πPlus πMinus V
        (projDmdIter πPlus πMinus V a u v Δμ c₀ k) + binaryDiffCoeff πPlus πMinus V
          (projDmdIter πPlus πMinus V a u v Δμ c₀ k) * Δμ k)) := rfl

/-- Every iterate of `projDmdIter` lies in `Set.Icc u v` whenever `u ≤ v`. -/
theorem projDmdIter_mem_Icc {u v : ℝ} (huv : u ≤ v) (πPlus πMinus V a : ℝ) (Δμ : ℕ → ℝ) (c₀ : ℝ)
    (k : ℕ) : projDmdIter πPlus πMinus V a u v Δμ c₀ k ∈ Set.Icc u v := by
  cases k <;> exact projInterval_mem_Icc huv _

/-- Coincidence of `projDmdIter` with `dmdIter` along trajectories staying in `Set.Icc u v`. -/
theorem projDmdIter_eq_dmdIter_of_forall_mem {πPlus πMinus V a u v : ℝ} {Δμ : ℕ → ℝ} {c₀ : ℝ}
    (hmem : ∀ k, dmdIter πPlus πMinus V a Δμ c₀ k ∈ Set.Icc u v) (k : ℕ) :
    projDmdIter πPlus πMinus V a u v Δμ c₀ k = dmdIter πPlus πMinus V a Δμ c₀ k := by
  induction k with
  | zero => exact projInterval_eq_self (hmem 0)
  | succ m ih =>
    rw [projDmdIter_succ, ih, ← dmdIter_succ]; exact projInterval_eq_self (hmem (m + 1))

end DiscreteMarkovDiffusion

section ConditionalMoments

private lemma abs_binaryDiffCoeff_le_one (πPlus πMinus V c : ℝ) :
    |binaryDiffCoeff πPlus πMinus V c| ≤ 1 := by
  rw [binaryDiffCoeff_apply, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by rw [binaryDiffCoeffSq_apply]; linarith [sq_nonneg (binaryCondMean
    πPlus πMinus V c)])

/-- Conditional first moment of `α(k + 1) - α(k)` given `ℱ k`: `-a_k V₀(α(k))` a.s. -/
theorem condExp_dmdIncrement_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a : ℝ} {Δμ : ℕ → Ω → ℝ}
    {α : ℕ → Ω → ℝ} {k : ℕ} (hα_meas : StronglyMeasurable[ℱ k] (α k)) (hα_drift_int : Integrable
    (fun ω ↦ binaryDrift πPlus πMinus V (α k ω)) μ) (hΔμ_int : Integrable (Δμ k) μ)
    (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0) (hstep : ∀ ω, α (k + 1) ω - α k ω = saStepSize a k *
      (-binaryDrift πPlus πMinus V (α k ω) + binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω)) :
    μ[fun ω ↦ α (k + 1) ω - α k ω | ℱ k] =ᵐ[μ]
      fun ω ↦ -saStepSize a k * binaryDrift πPlus πMinus V (α k ω) := by
  let D : Ω → ℝ := fun ω ↦ binaryDrift πPlus πMinus V (α k ω)
  let S : Ω → ℝ := fun ω ↦ binaryDiffCoeff πPlus πMinus V (α k ω)
  have hS_meas : StronglyMeasurable[ℱ k] S :=
    continuous_binaryDiffCoeff.comp_stronglyMeasurable hα_meas
  have hSΔ_int : Integrable (fun ω ↦ S ω * Δμ k ω) μ := hΔμ_int.bdd_mul
    (hS_meas.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_binaryDiffCoeff_le_one πPlus πMinus V (α k ω))
  have hD_ce := condExp_of_stronglyMeasurable (ℱ.le k)
    (continuous_binaryDrift.comp_stronglyMeasurable hα_meas) hα_drift_int
  rw [show (fun ω ↦ α (k + 1) ω - α k ω) = (saStepSize a k) • ((-D) + fun ω ↦ S ω * Δμ k ω)
    from funext fun ω ↦ by simp [D, S, hstep ω]]
  filter_upwards [condExp_smul (saStepSize a k) ((-D) + fun ω ↦ S ω * Δμ k ω) (ℱ k),
    condExp_add hα_drift_int.neg hSΔ_int (ℱ k), condExp_neg D (ℱ k),
    condExp_fun_mul_of_stronglyMeasurable_left hS_meas hSΔ_int hΔμ_int, hΔμ_ce]
    with ω hsm hadd hneg hm hz
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at hsm hadd hneg
  rw [hsm, hadd, hneg, show μ[D | ℱ k] ω = D ω from congrFun hD_ce ω, hm,
    show μ[Δμ k | ℱ k] ω = 0 from hz, mul_zero, add_zero]; dsimp [D]; ring

/-- Conditional second moment of `(α(k + 1) - α(k))^2` given `ℱ k`:
`a_k^2 [V₀(α(k))^2 + σ^4(α(k)) / N]` a.s. -/
theorem condExp_dmdIncrement_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {Δμ : ℕ → Ω → ℝ} {α : ℕ → Ω → ℝ} {k : ℕ} (hα_meas : StronglyMeasurable[ℱ k] (α k))
    (hα_drift_L2 : MemLp (fun ω ↦ binaryDrift πPlus πMinus V (α k ω)) 2 μ) (hΔμ_L2 : MemLp
    (Δμ k) 2 μ) (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0) (hΔμ_sq : μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (α k ω) / (N : ℝ)) (hstep : ∀ ω, α
    (k + 1) ω - α k ω = saStepSize a k * (-binaryDrift πPlus πMinus V
      (α k ω) + binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω)) : μ[fun ω ↦ (α
    (k + 1) ω - α k ω) ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ saStepSize a k ^ 2 * (binaryDrift πPlus πMinus V
      (α k ω) ^ 2 + binaryDiffCoeffSq πPlus πMinus V (α k ω) ^ 2 / (N : ℝ)) := by
  let D : Ω → ℝ := fun ω ↦ binaryDrift πPlus πMinus V (α k ω)
  let S : Ω → ℝ := fun ω ↦ binaryDiffCoeff πPlus πMinus V (α k ω)
  have hD_meas : StronglyMeasurable[ℱ k] D := continuous_binaryDrift.comp_stronglyMeasurable hα_meas
  have hS_meas : StronglyMeasurable[ℱ k] S :=
    continuous_binaryDiffCoeff.comp_stronglyMeasurable hα_meas
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) μ := integrable_sq_of_memLp hα_drift_L2
  have hΔ2_int : Integrable (fun ω ↦ Δμ k ω ^ 2) μ := integrable_sq_of_memLp hΔμ_L2
  have hcross_int : Integrable (fun ω ↦ (-2 * (S ω * D ω)) * Δμ k ω) μ :=
    ((memLp_two_bdd_mul (hS_meas.mono (ℱ.le k)).aestronglyMeasurable zero_le_one
      (fun ω ↦ abs_binaryDiffCoeff_le_one πPlus πMinus V (α k ω)) hα_drift_L2).const_mul
      (-2)).integrable_mul hΔμ_L2
  have hS2Δ2_int : Integrable (fun ω ↦ S ω ^ 2 * Δμ k ω ^ 2) μ := hΔ2_int.bdd_mul
    ((hS_meas.pow 2).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_binaryDiffCoeff_le_one πPlus πMinus V (α k ω)))
  have hD2_ce := condExp_of_stronglyMeasurable (ℱ.le k) (hD_meas.pow 2) hD2_int
  have hcross_ce : μ[fun ω ↦ (-2 * (S ω * D ω)) * Δμ k ω | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_fun_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.mul (hS_meas.mul hD_meas)) hcross_int
      (hΔμ_L2.integrable one_le_two), hΔμ_ce] with ω hm hz
    simp only [Pi.zero_apply, Pi.mul_apply] at hm hz ⊢; rw [hm, hz, mul_zero]
  have hS2Δ2_ce : μ[fun ω ↦ S ω ^ 2 * Δμ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (α k ω) ^ 2 / (N : ℝ) := by
    have hcond_nn := condExp_nonneg (m := ℱ k) (ae_of_all μ fun ω ↦ sq_nonneg (Δμ k ω))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    filter_upwards [condExp_fun_mul_of_stronglyMeasurable_left (hS_meas.pow 2) hS2Δ2_int hΔ2_int,
      hΔμ_sq, hcond_nn] with ω hm hsq hnn
    simp only [Pi.zero_apply] at hnn; simp only [Pi.pow_apply] at hm
    have hσ_nn : 0 ≤ binaryDiffCoeffSq πPlus πMinus V (α k ω) := by
      have h := mul_nonneg (hsq ▸ hnn) hN_pos.le; rwa [div_mul_cancel₀ _ hN_pos.ne'] at h
    have hS_sq : S ω ^ 2 = binaryDiffCoeffSq πPlus πMinus V (α k ω) := Real.sq_sqrt hσ_nn
    rw [hm, hsq, hS_sq]; ring
  rw [show (fun ω ↦ (α (k + 1) ω - α k ω) ^ 2) = (saStepSize a k ^ 2) •
    ((fun ω ↦ D ω ^ 2) + (fun ω ↦ (-2 * (S ω * D ω)) * Δμ k ω) +
      (fun ω ↦ S ω ^ 2 * Δμ k ω ^ 2)) from funext fun ω ↦ by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, D, S]; rw [hstep ω]; ring]
  filter_upwards [condExp_smul (saStepSize a k ^ 2) ((fun ω ↦ D ω ^ 2) +
      (fun ω ↦ (-2 * (S ω * D ω)) * Δμ k ω) + (fun ω ↦ S ω ^ 2 * Δμ k ω ^ 2)) (ℱ k),
    condExp_add (hD2_int.add hcross_int) hS2Δ2_int (ℱ k),
    condExp_add hD2_int hcross_int (ℱ k), hcross_ce, hS2Δ2_ce] with ω hsm hadd1 hadd2 hcr hS2
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hsm hadd1 hadd2 hcr hS2 ⊢
  rw [hsm, hadd1, hadd2, show μ[fun ω' ↦ D ω' ^ 2 | ℱ k] ω = D ω ^ 2 from congrFun hD2_ce ω,
    hcr, hS2, add_zero]

/-- Conditional first moment specialized to `dmdIter`. -/
theorem condExp_dmdIter_increment_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a c₀ : ℝ} {Δμ : ℕ → Ω → ℝ} {k : ℕ}
    (hα_meas : StronglyMeasurable[ℱ k] (fun ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k))
    (hα_drift_int : Integrable (fun ω ↦ binaryDrift πPlus πMinus V (dmdIter πPlus πMinus V a
      (fun j ↦ Δμ j ω) c₀ k)) μ) (hΔμ_int : Integrable (Δμ k) μ)
    (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0) : μ[fun ω ↦ dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀
    (k + 1) - dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k | ℱ k] =ᵐ[μ]
      fun ω ↦ -saStepSize a k * binaryDrift πPlus πMinus V (dmdIter πPlus πMinus V a
        (fun j ↦ Δμ j ω) c₀ k) := @condExp_dmdIncrement_eq Ω mΩ μ _ ℱ πPlus πMinus V a Δμ
    (fun j ω ↦ dmdIter πPlus πMinus V a (fun i ↦ Δμ i ω) c₀ j) k
    hα_meas hα_drift_int hΔμ_int hΔμ_ce fun ω ↦ by rw [dmdIter_succ, add_sub_cancel_left]

/-- Conditional second moment specialized to `dmdIter`. -/
theorem condExp_dmdIter_increment_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a c₀ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {Δμ : ℕ → Ω → ℝ} {k : ℕ} (hα_meas : StronglyMeasurable[ℱ k] (fun ω ↦ dmdIter πPlus πMinus V a
    (fun j ↦ Δμ j ω) c₀ k)) (hα_drift_L2 : MemLp (fun ω ↦ binaryDrift πPlus πMinus V
      (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k)) 2 μ) (hΔμ_L2 : MemLp (Δμ k) 2 μ)
    (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0)
    (hΔμ_sq : μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) / (N : ℝ)) : μ[fun ω ↦
    (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ (k + 1) - dmdIter πPlus πMinus V a
        (fun j ↦ Δμ j ω) c₀ k) ^ 2 | ℱ k] =ᵐ[μ] fun ω ↦ saStepSize a k ^ 2 *
        (binaryDrift πPlus πMinus V (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) ^ 2 +
          binaryDiffCoeffSq πPlus πMinus V (dmdIter πPlus πMinus V a (fun j ↦ Δμ j ω) c₀ k) ^ 2 /
            (N : ℝ)) := @condExp_dmdIncrement_sq_eq Ω mΩ μ _ ℱ πPlus πMinus V a N hN Δμ
    (fun j ω ↦ dmdIter πPlus πMinus V a (fun i ↦ Δμ i ω) c₀ j) k
    hα_meas hα_drift_L2 hΔμ_L2 hΔμ_ce hΔμ_sq fun ω ↦ by rw [dmdIter_succ, add_sub_cancel_left]

/-- Counterexample witnessing that Remark 5.1's printed formula `a_k^2 [σ^2(c) + V₀^2(c) / N]`
differs from the exact conditional second moment `a_k^2 [V₀^2(c) + σ^4(c) / N]`. -/
theorem remark5_1_secondMoment_ne :
    let πPlus : ℝ := 3 / 4; let πMinus : ℝ := 1 / 4; let V : ℝ := 2
    let a : ℝ := 1; let N : ℕ := 2; let c : ℝ := 1 / 2
    saStepSize a 0 ^ 2 *
        (binaryDrift πPlus πMinus V c ^ 2 + binaryDiffCoeffSq πPlus πMinus V c ^ 2 / (N : ℝ)) =
      9 / 32 ∧
    saStepSize a 0 ^ 2 *
        (binaryDrift πPlus πMinus V c ^ 2 + binaryDiffCoeffSq πPlus πMinus V c ^ 2 / (N : ℝ)) ≠
      saStepSize a 0 ^ 2 *
        (binaryDiffCoeffSq πPlus πMinus V c + binaryDrift πPlus πMinus V c ^ 2 / (N : ℝ)) := by
  simp only [saStepSize_apply, binaryDiffCoeffSq_apply, binaryCondMean_apply, binaryDrift_apply,
    freqDriftPlus_apply, freqDriftMinus_apply]; norm_num

end ConditionalMoments

section ClassifiersAndGenerator

/-- Attractive equilibrium classifier `Λ₊(c) = -(V / 4) (1 - c^2) (c - (π₊ - π₋))` (Eq. 5.4). -/
noncomputable def attrClassifier (πPlus πMinus V c : ℝ) : ℝ := -(V / 4) * (1 - c ^ 2) * (c -
  (πPlus - πMinus))

/-- Definitional unfolding of `attrClassifier`. -/
theorem attrClassifier_def (πPlus πMinus V c : ℝ) : attrClassifier πPlus πMinus V c = -(V / 4) *
    (1 - c ^ 2) * (c - (πPlus - πMinus)) := rfl

/-- Simplification rule for `attrClassifier`. -/
@[simp, grind =]
theorem attrClassifier_apply (πPlus πMinus V c : ℝ) : attrClassifier πPlus πMinus V c = -(V / 4) *
    (1 - c ^ 2) * (c - (πPlus - πMinus)) := rfl

/-- Repulsive equilibrium classifier `Λ₋(c) = -(V / 4) (1 - c^2) (c + (π₊ - π₋))` (Eq. 5.4). -/
noncomputable def repClassifier (πPlus πMinus V c : ℝ) : ℝ := -(V / 4) * (1 - c ^ 2) * (c +
  (πPlus - πMinus))

/-- Definitional unfolding of `repClassifier`. -/
theorem repClassifier_def (πPlus πMinus V c : ℝ) : repClassifier πPlus πMinus V c = -(V / 4) *
    (1 - c ^ 2) * (c + (πPlus - πMinus)) := rfl

/-- Simplification rule for `repClassifier`. -/
@[simp, grind =]
theorem repClassifier_apply (πPlus πMinus V c : ℝ) : repClassifier πPlus πMinus V c = -(V / 4) *
    (1 - c ^ 2) * (c + (πPlus - πMinus)) := rfl

private lemma one_sub_sq_pos {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1) : 0 < 1 - c ^ 2 := by
  rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]; exact mul_pos (sub_pos.mpr hc2) (by linarith)

/-- On `(-(π₊ - π₋), 1)`, `repClassifier` (`Λ₋(c)`) is strictly negative. -/
theorem repClassifier_neg_of_mem_Ioo {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) (hV : 0 < V)
    (hπMinus : 0 < πMinus) (hc : c ∈ Set.Ioo (-(πPlus - πMinus)) 1) :
    repClassifier πPlus πMinus V c < 0 := by
  rw [repClassifier_apply]
  have hpos := mul_pos (mul_pos (by linarith) (one_sub_sq_pos (by linarith [hc.1]) hc.2))
    (by linarith [hc.1] : 0 < c + (πPlus - πMinus))
  linarith

/-- On `(-1, π₊ - π₋)`, `attrClassifier` (`Λ₊(c)`) is strictly positive. -/
theorem attrClassifier_pos_of_mem_Ioo {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) (hV : 0 < V)
    (hπMinus : 0 < πMinus) (hc : c ∈ Set.Ioo (-1) (πPlus - πMinus)) :
    0 < attrClassifier πPlus πMinus V c := by
  rw [attrClassifier_apply]
  have hpos := mul_pos (mul_pos (by linarith) (one_sub_sq_pos hc.1 (by linarith [hc.2])))
    (sub_pos.mpr hc.2)
  linarith

/-- On `(π₊ - π₋, 1)`, `attrClassifier` (`Λ₊(c)`) is strictly negative. -/
theorem attrClassifier_neg_of_mem_Ioo {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) (hV : 0 < V)
    (hπPlus : 0 < πPlus) (hc : c ∈ Set.Ioo (πPlus - πMinus) 1) :
    attrClassifier πPlus πMinus V c < 0 := by
  rw [attrClassifier_apply]
  have hpos := mul_pos (mul_pos (by linarith) (one_sub_sq_pos (by linarith [hc.1]) hc.2))
    (sub_pos.mpr hc.1)
  linarith

/-- Algebraic factorization `(c - π) * V₀(c) = -(1 / 2) * Λ₋(c) * (c - π)^2`. -/
theorem sub_pi_mul_binaryDrift_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) : (c -
    (πPlus - πMinus)) * binaryDrift πPlus πMinus V c = -(1 / 2) * repClassifier πPlus πMinus V c *
      (c - (πPlus - πMinus)) ^ 2 := by rw [binaryDrift_eq hπ, repClassifier_apply]; ring

/-- Coercivity of `binaryDrift` toward `π = π₊ - π₋` on `(-π, 1) \ {π}`. -/
theorem sub_pi_mul_binaryDrift_pos {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) (hV : 0 < V)
    (hπMinus : 0 < πMinus) (hc : c ∈ Set.Ioo (-(πPlus - πMinus)) 1) (hne : c ≠ πPlus - πMinus) :
    0 < (c - (πPlus - πMinus)) * binaryDrift πPlus πMinus V c := by
  rw [sub_pi_mul_binaryDrift_eq hπ]
  have hrep := repClassifier_neg_of_mem_Ioo hπ hV hπMinus hc
  have hsq : 0 < (c - (πPlus - πMinus)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); nlinarith

/-- Algebraic factorization `(c + π) * V₀(c) = -(1 / 2) * Λ₊(c) * (c + π)^2`. -/
theorem add_pi_mul_binaryDrift_eq {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) : (c +
    (πPlus - πMinus)) * binaryDrift πPlus πMinus V c =
      -(1 / 2) * attrClassifier πPlus πMinus V c * (c + (πPlus - πMinus)) ^ 2 := by
  rw [binaryDrift_eq hπ, attrClassifier_apply]; ring

/-- Coercivity of `binaryDrift` toward `-1` on `(-1, -(π₊ - π₋))`. -/
theorem add_one_mul_binaryDrift_pos {πPlus πMinus V c : ℝ} (hπ : πPlus + πMinus = 1) (hV : 0 < V)
    (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Ioo (-1) (-(πPlus - πMinus))) : 0 <
    (c + 1) * binaryDrift πPlus πMinus V c := mul_pos (by linarith [hc.1])
  (binaryDrift_pos_of_lt_neg_pi hπ hV hπ_lt hc.1 hc.2)

/-- Discrete Markov diffusion generator `(L_α φ)(k) = E[φ(α(k + 1)) - φ(α(k)) | ℱ k]`. -/
noncomputable def dmdGenerator {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (α : ℕ → Ω → ℝ) (φ : ℝ → ℝ) (k : ℕ) : Ω → ℝ := μ[fun ω ↦ φ (α
  (k + 1) ω) - φ (α k ω) | ℱ k]

/-- Definitional unfolding of `dmdGenerator`. -/
theorem dmdGenerator_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (α : ℕ → Ω → ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    dmdGenerator μ ℱ α φ k = μ[fun ω ↦ φ (α (k + 1) ω) - φ (α k ω) | ℱ k] := rfl

/-- Simplification rule for `dmdGenerator`. -/
@[simp, grind =]
theorem dmdGenerator_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (α : ℕ → Ω → ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    dmdGenerator μ ℱ α φ k = μ[fun ω ↦ φ (α (k + 1) ω) - φ (α k ω) | ℱ k] := rfl

/-- Quadratic generator expansion (Eq. 5.10) for `φ(c) = (c - r)^2`. -/
theorem dmdGenerator_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {α : ℕ → Ω → ℝ} {k : ℕ} (r : ℝ)
    (hα_meas : StronglyMeasurable[ℱ k] (α k)) (hα_L2 : MemLp (α k) 2 μ) (hinc_L2 : MemLp
    (fun ω ↦ α (k + 1) ω - α k ω) 2 μ) : dmdGenerator μ ℱ α (fun c ↦ (c - r) ^ 2) k =ᵐ[μ]
      fun ω ↦ 2 * (α k ω - r) * μ[fun ω' ↦ α (k + 1) ω' - α k ω' | ℱ k] ω + μ[fun ω' ↦ (α
        (k + 1) ω' - α k ω') ^ 2 | ℱ k] ω := by
  let Δα : Ω → ℝ := fun ω ↦ α (k + 1) ω - α k ω; let L : Ω → ℝ := fun ω ↦ 2 * (α k ω - r)
  have hLΔ_int : Integrable (fun ω ↦ L ω * Δα ω) μ :=
    ((hα_L2.sub (memLp_const r)).const_mul 2).integrable_mul hinc_L2
  rw [dmdGenerator_apply, show (fun ω ↦ (α (k + 1) ω - r) ^ 2 - (α k ω - r) ^ 2) =
    (fun ω ↦ L ω * Δα ω) + fun ω ↦ Δα ω ^ 2 from funext fun ω ↦ by dsimp [L, Δα]; ring]
  filter_upwards [condExp_add hLΔ_int (integrable_sq_of_memLp hinc_L2) (ℱ k),
    condExp_fun_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.mul (hα_meas.sub stronglyMeasurable_const))
      hLΔ_int (hinc_L2.integrable one_le_two)] with ω hadd hmul
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hadd hmul ⊢; rw [hadd, hmul]

private lemma dmdGenerator_sq_factor {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {Δμ : ℕ → Ω → ℝ} {α : ℕ → Ω → ℝ} {k : ℕ} (r : ℝ) (Λ : ℝ → ℝ) (hfac : ∀ c,
    (c - r) * binaryDrift πPlus πMinus V c = -(1 / 2) * Λ c * (c - r) ^ 2)
    (hα_meas : StronglyMeasurable[ℱ k] (α k)) (hα_L2 : MemLp (α k) 2 μ) (hα_drift_L2 : MemLp
    (fun ω ↦ binaryDrift πPlus πMinus V (α k ω)) 2 μ) (hΔμ_L2 : MemLp (Δμ k) 2 μ)
    (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0) (hΔμ_sq : μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (α k ω) / (N : ℝ)) (hstep : ∀ ω, α
    (k + 1) ω - α k ω = saStepSize a k * (-binaryDrift πPlus πMinus V
      (α k ω) + binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω)) : dmdGenerator μ ℱ α (fun c ↦
    (c - r) ^ 2) k =ᵐ[μ] fun ω ↦ saStepSize a k * Λ (α k ω) * (α k ω - r) ^ 2 +
        saStepSize a k ^ 2 * (binaryDrift πPlus πMinus V (α k ω) ^ 2 +
          binaryDiffCoeffSq πPlus πMinus V (α k ω) ^ 2 / (N : ℝ)) := by
  have hS_meas : StronglyMeasurable[ℱ k] (fun ω ↦ binaryDiffCoeff πPlus πMinus V (α k ω)) :=
    continuous_binaryDiffCoeff.comp_stronglyMeasurable hα_meas
  have hSΔ_L2 := memLp_two_bdd_mul (hS_meas.mono (ℱ.le k)).aestronglyMeasurable zero_le_one
    (fun ω ↦ abs_binaryDiffCoeff_le_one πPlus πMinus V (α k ω)) hΔμ_L2
  have hinc_L2 : MemLp (fun ω ↦ α (k + 1) ω - α k ω) 2 μ := by
    rw [show (fun ω ↦ α (k + 1) ω - α k ω) = fun ω ↦ saStepSize a k *
      (-binaryDrift πPlus πMinus V (α k ω) + binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω)
      from funext hstep]
    exact (hα_drift_L2.neg.add hSΔ_L2).const_mul (saStepSize a k)
  filter_upwards [dmdGenerator_sq_sub r hα_meas hα_L2 hinc_L2,
    condExp_dmdIncrement_eq hα_meas (hα_drift_L2.integrable one_le_two)
      (hΔμ_L2.integrable one_le_two) hΔμ_ce hstep,
    condExp_dmdIncrement_sq_eq hN hα_meas hα_drift_L2 hΔμ_L2 hΔμ_ce hΔμ_sq hstep]
    with ω hg h1 h2
  rw [hg, h1, h2, show 2 * (α k ω - r) * (-saStepSize a k * binaryDrift πPlus πMinus V (α k ω)) =
    -2 * saStepSize a k * ((α k ω - r) * binaryDrift πPlus πMinus V (α k ω)) by ring, hfac]
  ring

/-- DMD generator identity on `φ₋(c) = (c - π)^2` (Eq. 5.11). -/
theorem dmdGenerator_sq_sub_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a : ℝ} (hπ : πPlus + πMinus = 1)
    {N : ℕ} (hN : 1 ≤ N) {Δμ : ℕ → Ω → ℝ} {α : ℕ → Ω → ℝ} {k : ℕ}
    (hα_meas : StronglyMeasurable[ℱ k] (α k)) (hα_L2 : MemLp (α k) 2 μ) (hα_drift_L2 : MemLp
    (fun ω ↦ binaryDrift πPlus πMinus V (α k ω)) 2 μ) (hΔμ_L2 : MemLp (Δμ k) 2 μ)
    (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0) (hΔμ_sq : μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (α k ω) / (N : ℝ)) (hstep : ∀ ω, α
    (k + 1) ω - α k ω = saStepSize a k * (-binaryDrift πPlus πMinus V
      (α k ω) + binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω)) : dmdGenerator μ ℱ α (fun c ↦
    (c - (πPlus - πMinus)) ^ 2) k =ᵐ[μ] fun ω ↦ saStepSize a k * repClassifier πPlus πMinus V
      (α k ω) * (α k ω - (πPlus - πMinus)) ^ 2 + saStepSize a k ^ 2 * (binaryDrift πPlus πMinus V
        (α k ω) ^ 2 + binaryDiffCoeffSq πPlus πMinus V (α k ω) ^ 2 / (N : ℝ)) :=
  dmdGenerator_sq_factor hN (πPlus - πMinus) (repClassifier πPlus πMinus V)
    (fun _ ↦ sub_pi_mul_binaryDrift_eq hπ) hα_meas hα_L2 hα_drift_L2 hΔμ_L2 hΔμ_ce hΔμ_sq hstep

/-- DMD generator identity on `φ₊(c) = (c + π)^2` (Eq. 5.11). -/
theorem dmdGenerator_sq_add_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {πPlus πMinus V a : ℝ} (hπ : πPlus + πMinus = 1)
    {N : ℕ} (hN : 1 ≤ N) {Δμ : ℕ → Ω → ℝ} {α : ℕ → Ω → ℝ} {k : ℕ}
    (hα_meas : StronglyMeasurable[ℱ k] (α k)) (hα_L2 : MemLp (α k) 2 μ) (hα_drift_L2 : MemLp
    (fun ω ↦ binaryDrift πPlus πMinus V (α k ω)) 2 μ) (hΔμ_L2 : MemLp (Δμ k) 2 μ)
    (hΔμ_ce : μ[Δμ k | ℱ k] =ᵐ[μ] 0) (hΔμ_sq : μ[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (α k ω) / (N : ℝ)) (hstep : ∀ ω, α
    (k + 1) ω - α k ω = saStepSize a k * (-binaryDrift πPlus πMinus V
      (α k ω) + binaryDiffCoeff πPlus πMinus V (α k ω) * Δμ k ω)) : dmdGenerator μ ℱ α (fun c ↦
    (c + (πPlus - πMinus)) ^ 2) k =ᵐ[μ] fun ω ↦ saStepSize a k * attrClassifier πPlus πMinus V
      (α k ω) * (α k ω + (πPlus - πMinus)) ^ 2 + saStepSize a k ^ 2 * (binaryDrift πPlus πMinus V
        (α k ω) ^ 2 + binaryDiffCoeffSq πPlus πMinus V (α k ω) ^ 2 / (N : ℝ)) := by
  have h := dmdGenerator_sq_factor hN (-(πPlus - πMinus)) (attrClassifier πPlus πMinus V)
    (fun c ↦ by simpa only [sub_neg_eq_add] using add_pi_mul_binaryDrift_eq (V := V) (c := c) hπ)
    hα_meas hα_L2 hα_drift_L2 hΔμ_L2 hΔμ_ce hΔμ_sq hstep
  simpa only [sub_neg_eq_add] using h

end ClassifiersAndGenerator

section NevelsonHasminskii

/-- `[u, v]`-projected Robbins–Monro iteration. -/
noncomputable def projRobbinsMonroIter (b : ℝ → ℝ) (a : ℕ → ℝ) (ξ : ℕ → ℝ) (u v x₀ : ℝ) : ℕ → ℝ
  | 0 => projInterval u v x₀
  | k + 1 => let x := projRobbinsMonroIter b a ξ u v x₀ k; projInterval u v (x - a k * (b x + ξ k))

/-- Structural pattern-matching characterization of `projRobbinsMonroIter`. -/
theorem projRobbinsMonroIter_def (b : ℝ → ℝ) (a : ℕ → ℝ) (ξ : ℕ → ℝ) (u v x₀ : ℝ) (k : ℕ) :
    projRobbinsMonroIter b a ξ u v x₀ k = match k with
      | 0 => projInterval u v x₀
      | m + 1 => let x := projRobbinsMonroIter b a ξ u v x₀ m
        projInterval u v (x - a m * (b x + ξ m)) := by cases k <;> rfl

/-- Initial value of `projRobbinsMonroIter` at `k = 0`. -/
@[simp, grind =]
theorem projRobbinsMonroIter_zero (b : ℝ → ℝ) (a : ℕ → ℝ) (ξ : ℕ → ℝ) (u v x₀ : ℝ) :
    projRobbinsMonroIter b a ξ u v x₀ 0 = projInterval u v x₀ := rfl

/-- One-step recurrence of `projRobbinsMonroIter` at `k + 1`. -/
@[simp, grind =]
theorem projRobbinsMonroIter_succ (b : ℝ → ℝ) (a : ℕ → ℝ) (ξ : ℕ → ℝ) (u v x₀ : ℝ) (k : ℕ) :
    projRobbinsMonroIter b a ξ u v x₀ (k + 1) = projInterval u v
      (projRobbinsMonroIter b a ξ u v x₀ k -
        a k * (b (projRobbinsMonroIter b a ξ u v x₀ k) + ξ k)) := rfl

/-- Every iterate of `projRobbinsMonroIter` lies in `Set.Icc u v` whenever `u ≤ v`. -/
theorem projRobbinsMonroIter_mem_Icc {u v : ℝ} (huv : u ≤ v) (b : ℝ → ℝ) (a : ℕ → ℝ)
    (ξ : ℕ → ℝ) (x₀ : ℝ) (k : ℕ) : projRobbinsMonroIter b a ξ u v x₀ k ∈ Set.Icc u v := by
  cases k <;> exact projInterval_mem_Icc huv _

private lemma exists_pos_coercive_on_Icc {b : ℝ → ℝ} (hb_cont : Continuous b) {u v cStar : ℝ}
    (hb_pos : ∀ c ∈ Set.Icc u v, c ≠ cStar → 0 < (c - cStar) * b c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c ∈ Set.Icc u v, ε ≤ |c - cStar| → δ ≤ (c - cStar) * b c := by
  let K : Set ℝ := Set.Icc u v ∩ {c : ℝ | ε ≤ |c - cStar|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  by_cases hne : K.Nonempty
  · obtain ⟨c₀, hc₀, hmin⟩ := hK.exists_isMinOn hne
      ((continuous_id.sub continuous_const).mul hb_cont).continuousOn
    have hne0 : c₀ ≠ cStar := fun h ↦ by
      have hle : ε ≤ |c₀ - cStar| := hc₀.2; rw [h, sub_self, abs_zero] at hle; linarith
    exact ⟨(c₀ - cStar) * b c₀, hb_pos c₀ hc₀.1 hne0, fun c hc hεc ↦ hmin ⟨hc, hεc⟩⟩
  · exact ⟨1, zero_lt_one, fun c hc hεc ↦ False.elim (hne ⟨c, hc, hεc⟩)⟩

private lemma exists_bound_on_Icc {b : ℝ → ℝ} (hb_cont : Continuous b) (u v : ℝ) :
    ∃ M ≥ 0, ∀ c ∈ Set.Icc u v, |b c| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun c hc ↦ (Real.norm_eq_abs (b c) ▸ hM c hc).trans
    (le_max_left _ _)⟩

private lemma stronglyAdapted_projRobbinsMonroIter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {b : ℝ → ℝ} (hb_cont : Continuous b) (a : ℕ → ℝ)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (u v : ℝ) :
    StronglyAdapted ℱ (fun k ω ↦ projRobbinsMonroIter b a (fun j ↦ ξ j ω) u v (X₀ ω) k) := by
  intro k; induction k with
  | zero => exact (continuous_projInterval u v).comp_stronglyMeasurable hX₀_meas
  | succ m ih =>
    have hXm := ih.mono (ℱ.mono (Nat.le_succ m))
    exact (continuous_projInterval u v).comp_stronglyMeasurable
      (hXm.sub (((hb_cont.comp_stronglyMeasurable hXm).add (hξ_meas m)).const_mul (a m)))

private lemma memLp_two_of_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {u v : ℝ}
    (hmem : ∀ ω, f ω ∈ Set.Icc u v) : MemLp f 2 μ :=
  MemLp.of_bound hf (max |u| |v|) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le u, le_max_left |u| |v|, (hmem ω).1],
      by linarith [le_abs_self v, le_max_right |u| |v|, (hmem ω).2]⟩)

/-- **Theorem 3.1 (Nevelson–Hasminskii SA convergence, projected form)**:
almost sure and `TendstoInMeasure` convergence of `[u, v]`-projected Robbins–Monro iterates. -/
theorem thm3_1_nevelson_hasminskii_projected {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {b : ℝ → ℝ} (hb_cont : Continuous b)
    {u v cStar : ℝ} (hcStar : cStar ∈ Set.Icc u v)
    (hb_pos : ∀ c ∈ Set.Icc u v, c ≠ cStar → 0 < (c - cStar) * b c)
    {a : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    {ξ : ℕ → Ω → ℝ} (hξ : MeasureTheory.IsMartingaleDifference ξ ℱ μ)
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hξ_growth : ∀ k, μ[fun ω ↦ ξ k ω ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 + (projRobbinsMonroIter b a (fun j ↦ ξ j ω) u v (X₀ ω) k - cStar) ^ 2)) :
    let X : ℕ → Ω → ℝ := fun k ω ↦ projRobbinsMonroIter b a (fun j ↦ ξ j ω) u v (X₀ ω) k
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 cStar)) ∧
      MeasureTheory.TendstoInMeasure μ X atTop (fun _ ↦ cStar) := by
  intro X; have huv : u ≤ v := hcStar.1.trans hcStar.2
  have hX_mem : ∀ k ω, X k ω ∈ Set.Icc u v :=
    fun k ω ↦ projRobbinsMonroIter_mem_Icc huv b a (fun j ↦ ξ j ω) (X₀ ω) k
  obtain ⟨M, _, hM⟩ := exists_bound_on_Icc hb_cont u v
  have hX_adp :=
    stronglyAdapted_projRobbinsMonroIter hb_cont a hξ.stronglyMeasurable_succ hX₀_meas u v
  have hX_L2 : ∀ k, MemLp (X k) 2 μ :=
    fun k ↦ memLp_two_of_mem_Icc ((hX_adp k).mono (ℱ.le k)).aestronglyMeasurable (hX_mem k)
  let C : ℝ := 2 * (M ^ 2 + C₂); have hC_nn : 0 ≤ C := (by positivity)
  let V : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - cStar) ^ 2
  let β : ℕ → Ω → ℝ := fun k _ ↦ C * a k ^ 2
  let D : ℕ → Ω → ℝ := fun k ω ↦ 2 * a k * ((X k ω - cStar) * b (X k ω))
  have hΔ_meas : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ X k ω - cStar) :=
    fun k ↦ (hX_adp k).sub stronglyMeasurable_const
  have hΔ_L2 : ∀ k, MemLp (fun ω ↦ X k ω - cStar) 2 μ := fun k ↦ (hX_L2 k).sub (memLp_const cStar)
  have hbX_meas : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ b (X k ω)) :=
    fun k ↦ hb_cont.comp_stronglyMeasurable (hX_adp k)
  have hbX_L2 : ∀ k, MemLp (fun ω ↦ b (X k ω)) 2 μ := fun k ↦ MemLp.of_bound
    ((hbX_meas k).mono (ℱ.le k)).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hM (X k ω) (hX_mem k ω))
  have hV_adp : StronglyAdapted ℱ V := fun k ↦ (hΔ_meas k).pow 2
  have hV_int : ∀ k, Integrable (V k) μ := fun k ↦ integrable_sq_of_memLp (hΔ_L2 k)
  have hD_adp : StronglyAdapted ℱ D :=
    fun k ↦ stronglyMeasurable_const.mul ((hΔ_meas k).mul (hbX_meas k))
  have hRS : MeasureTheory.IsAlmostSupermartingale V β D β ℱ μ := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨hV_adp, fun _ ↦ stronglyMeasurable_const, hD_adp, fun _ ↦ stronglyMeasurable_const,
      hV_int, fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
      fun k ↦ ae_of_all _ fun _ ↦ mul_nonneg hC_nn (sq_nonneg (a k)),
      fun k ↦ ae_of_all _ fun ω ↦ mul_nonneg (mul_nonneg zero_le_two (ha.nonneg k)) (by
        by_cases hne : X k ω = cStar <;>
          [rw [hne, sub_self, zero_mul]; exact (hb_pos (X k ω) (hX_mem k ω) hne).le]),
      fun k ↦ ae_of_all _ fun _ ↦ mul_nonneg hC_nn (sq_nonneg (a k)), fun k ↦ ?_⟩
    have hbX_sq_int := integrable_sq_of_memLp (hbX_L2 k)
    have hξ_sq_int := integrable_sq_of_memLp (hξ_L2 k)
    have hsum_sq_int : Integrable (fun ω ↦ (b (X k ω) + ξ k ω) ^ 2) μ :=
      integrable_sq_of_memLp ((hbX_L2 k).add (hξ_L2 k))
    have hD_int : Integrable (D k) μ := ((hΔ_L2 k).integrable_mul (hbX_L2 k)).const_mul (2 * a k)
    have hcross_int : Integrable (fun ω ↦ 2 * a k * (ξ k ω * (X k ω - cStar))) μ := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        (hξ.integrable_inner_right (hξ_L2 k) (hΔ_L2 k)).const_mul (2 * a k)
    have hcond_mono := condExp_mono (m := ℱ k) (hV_int (k + 1))
      (((hV_int k).sub hD_int).sub hcross_int |>.add (hsum_sq_int.const_mul (a k ^ 2)))
      (ae_of_all _ fun ω ↦ (abs_projInterval_sub_sq_le hcStar
        (X k ω - a k * (b (X k ω) + ξ k ω))).trans_eq (by dsimp [V, D]; ring))
    have hcond_VD :=
      condExp_of_stronglyMeasurable (ℱ.le k) ((hV_adp k).sub (hD_adp k)) ((hV_int k).sub hD_int)
    have hcond_cross : μ[fun ω ↦ 2 * a k * (ξ k ω * (X k ω - cStar)) | ℱ k] =ᵐ[μ] 0 := by
      rw [show (fun ω ↦ 2 * a k * (ξ k ω * (X k ω - cStar))) =
        (2 * a k) • fun ω ↦ inner ℝ (ξ k ω) (X k ω - cStar) from
          funext fun _ ↦ by simp [smul_eq_mul, RCLike.inner_apply, mul_comm]]
      filter_upwards [condExp_smul (2 * a k) (fun ω ↦ inner ℝ (ξ k ω) (X k ω - cStar)) (ℱ k),
        hξ.condExp_inner_right_ae_eq_zero (hΔ_meas k) (hξ_L2 k) (hΔ_L2 k)] with ω hsm hz
      simp only [Pi.smul_apply, Pi.zero_apply] at hsm hz ⊢; rw [hsm, hz, smul_zero]
    have hcond_sum_sq :
        μ[fun ω ↦ (b (X k ω) + ξ k ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ C * (1 + V k ω) := by
      have hm := condExp_mono (m := ℱ k) hsum_sq_int
        ((hbX_sq_int.const_mul 2).add (hξ_sq_int.const_mul 2))
        (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; nlinarith [sq_nonneg (b (X k ω) - ξ k ω)])
      have hb_cond := condExp_of_stronglyMeasurable (ℱ.le k)
        (stronglyMeasurable_const.mul ((hbX_meas k).pow 2)) (hbX_sq_int.const_mul 2)
      filter_upwards [hm, condExp_add (hbX_sq_int.const_mul 2) (hξ_sq_int.const_mul 2) (ℱ k),
        condExp_smul (2 : ℝ) (fun ω ↦ ξ k ω ^ 2) (ℱ k), hξ_growth k] with ω hmo had hsm hg
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at had hsm
      rw [show μ[fun x ↦ 2 * b (X k x) ^ 2 | ℱ k] ω = 2 * b (X k ω) ^ 2 from
        congrFun hb_cond ω] at had
      change μ[fun ω' ↦ 2 * ξ k ω' ^ 2 | ℱ k] ω = 2 * μ[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω at hsm
      have hb_sq : b (X k ω) ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM (X k ω) (hX_mem k ω)) 2
      have hbg : b (X k ω) ^ 2 ≤ M ^ 2 * (1 + V k ω) :=
        (by nlinarith [sq_nonneg (X k ω - cStar), sq_nonneg M])
      have hξg : μ[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω ≤ C₂ * (1 + V k ω) := hg; dsimp [C]; linarith
    have hcond_split := (condExp_add (((hV_int k).sub hD_int).sub hcross_int)
      (hsum_sq_int.const_mul (a k ^ 2)) (ℱ k)).trans
      ((condExp_sub ((hV_int k).sub hD_int) hcross_int (ℱ k)).add EventuallyEq.rfl)
    filter_upwards [hcond_mono, hcond_split, hcond_cross,
      condExp_smul (a k ^ 2) (fun ω ↦ (b (X k ω) + ξ k ω) ^ 2) (ℱ k), hcond_sum_sq]
      with ω hmo hsp hcr hsm hle
    rw [show μ[V k - D k | ℱ k] = V k - D k from hcond_VD] at hsp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hmo hsp hcr
    change μ[fun ω' ↦ a k ^ 2 * (b (X k ω') + ξ k ω') ^ 2 | ℱ k] ω =
      a k ^ 2 * μ[fun ω' ↦ (b (X k ω') + ξ k ω') ^ 2 | ℱ k] ω at hsm
    have ha2 : μ[fun ω' ↦ a k ^ 2 * (b (X k ω') + ξ k ω') ^ 2 | ℱ k] ω ≤
        C * a k ^ 2 * (1 + V k ω) := by rw [hsm]; nlinarith [sq_nonneg (a k)]
    dsimp [β]; linarith
  obtain ⟨hD_sum_ae, hV_conv_ae⟩ := hRS.ae_summable_and_exists_tendsto
    (ae_of_all _ fun _ ↦ ha.summable_sq.mul_left C) (ae_of_all _ fun _ ↦ ha.summable_sq.mul_left C)
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 cStar) := by
    filter_upwards [hD_sum_ae, hV_conv_ae] with ω hDω ⟨r, hr_nn, hr_lim⟩
    have hnorm_lim : Tendsto (fun k ↦ |X k ω - cStar|) atTop (𝓝 √r) :=
      ((Real.continuous_sqrt.tendsto r).comp hr_lim).congr fun _ ↦ Real.sqrt_sq_eq_abs _
    have hr_eq : r = 0 := by
      by_contra hr_ne; have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
      obtain ⟨δ, hδ_pos, hδ_coercive⟩ :=
        exists_pos_coercive_on_Icc hb_cont hb_pos (div_pos (Real.sqrt_pos.mpr hr_pos) two_pos)
      obtain ⟨N, hN⟩ := (hnorm_lim.eventually (lt_mem_nhds
        (by linarith [Real.sqrt_pos.mpr hr_pos] : √r / 2 < √r))).exists_forall_of_atTop
      have ha_shift_sum : Summable (fun k ↦ (2 * δ) * a (k + N)) := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (mul_nonneg zero_le_two hδ_pos.le) (ha.nonneg (k + N)))
          (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hDω)
        dsimp [D]; rw [show 2 * δ * a (k + N) = 2 * a (k + N) * δ by ring]
        exact mul_le_mul_of_nonneg_left
          (hδ_coercive (X (k + N) ω) (hX_mem (k + N) ω) (hN (k + N) (Nat.le_add_left N k)).le)
          (mul_nonneg zero_le_two (ha.nonneg (k + N)))
      exact ha.not_summable ((summable_nat_add_iff N).mp
        ((summable_mul_left_iff (by positivity : (0 : ℝ) < 2 * δ).ne').mp ha_shift_sum))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs, hr_eq, Real.sqrt_zero] using hnorm_lim)
  exact ⟨hae, tendstoInMeasure_of_tendsto_ae
    (fun k ↦ ((hX_adp k).mono (ℱ.le k)).aestronglyMeasurable) hae⟩

private lemma stronglyAdapted_robbinsMonroIter_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {b : ℝ → ℝ} (hb_cont : Continuous b) (a : ℕ → ℝ)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) :
    StronglyAdapted ℱ
      (fun k ω ↦ ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) k) := by
  intro k; induction k with
  | zero =>
    change StronglyMeasurable[ℱ 0]
      (fun ω ↦ ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) 0)
    simp_rw [ProbabilityTheory.robbinsMonroIter_zero]; exact hX₀_meas
  | succ m ih =>
    have hXm := ih.mono (ℱ.mono (Nat.le_succ m))
    change StronglyMeasurable[ℱ (m + 1)]
      (fun ω ↦ ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) (m + 1))
    simp_rw [ProbabilityTheory.robbinsMonroIter_succ]
    exact hXm.sub (((hb_cont.comp_stronglyMeasurable hXm).add (hξ_meas m)).const_smul (a m))

private noncomputable def truncDrift (b : ℝ → ℝ) (u v c : ℝ) : ℝ :=
  b (projInterval u v c) + (c - projInterval u v c)

private lemma truncDrift_coercive {b : ℝ → ℝ} (hb_cont : Continuous b) {u v cStar : ℝ}
    (hcStar : cStar ∈ Set.Icc u v) (hb_root : b cStar = 0)
    (hb_pos : ∀ c ∈ Set.Icc u v, c ≠ cStar → 0 < (c - cStar) * b c) :
    (∀ c : ℝ, 0 ≤ inner ℝ (truncDrift b u v c) (c - cStar)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ c : ℝ, ε ≤ ‖c - cStar‖ →
        δ ≤ inner ℝ (truncDrift b u v c) (c - cStar)) := by
  have huv : u ≤ v := hcStar.1.trans hcStar.2
  have hu_mem : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩; have hv_mem : v ∈ Set.Icc u v := ⟨huv, le_rfl⟩
  have hbu_le : b u ≤ 0 := by
    by_cases heq : u = cStar <;> [rw [heq, hb_root]; nlinarith [hb_pos u hu_mem heq,
      (sub_neg.mpr (lt_of_le_of_ne hcStar.1 heq) : u - cStar < 0)]]
  have hbv_ge : 0 ≤ b v := by
    by_cases heq : v = cStar <;> [rw [heq, hb_root]; nlinarith [hb_pos v hv_mem heq,
      (sub_pos.mpr (lt_of_le_of_ne hcStar.2 (Ne.symm heq)) : 0 < v - cStar)]]
  have heq_in : ∀ c ∈ Set.Icc u v, truncDrift b u v c = b c := fun c hc ↦ by
    change b (projInterval u v c) + (c - projInterval u v c) = b c
    rw [projInterval_eq_self hc, sub_self, add_zero]
  have hlt : ∀ c < u, truncDrift b u v c = b u + (c - u) := fun c hcu ↦ by
    change b (projInterval u v c) + (c - projInterval u v c) = b u + (c - u)
    rw [projInterval_apply, min_eq_right (hcu.le.trans huv), max_eq_left hcu.le]
  have hgt : ∀ c, v < c → truncDrift b u v c = b v + (c - v) := fun c hvc ↦ by
    change b (projInterval u v c) + (c - projInterval u v c) = b v + (c - v)
    rw [projInterval_apply, min_eq_left hvc.le, max_eq_right huv]
  refine ⟨fun c ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [RCLike.inner_apply, conj_trivial]; rcases lt_or_ge c u with hcu | huc
    · rw [hlt c hcu]; nlinarith [hcStar.1]
    · rcases le_or_gt c v with hcv | hvc
      · rw [heq_in c ⟨huc, hcv⟩]; by_cases heq : c = cStar <;>
          [rw [heq, sub_self, zero_mul]; exact (hb_pos c ⟨huc, hcv⟩ heq).le]
      · rw [hgt c hvc]; nlinarith [hcStar.2]
  · obtain ⟨δ₁, hδ₁, hcoerc₁⟩ := exists_pos_coercive_on_Icc hb_cont hb_pos hε
    let δ₂ : ℝ := if u = cStar then ε ^ 2 else (u - cStar) * b u
    let δ₃ : ℝ := if v = cStar then ε ^ 2 else (v - cStar) * b v
    have hδ₂ : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with heq <;> [exact sq_pos_of_pos hε; exact hb_pos u hu_mem heq]
    have hδ₃ : 0 < δ₃ := by
      dsimp [δ₃]; split_ifs with heq <;> [exact sq_pos_of_pos hε; exact hb_pos v hv_mem heq]
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun c hc_eps ↦ ?_⟩
    rw [Real.norm_eq_abs] at hc_eps; rw [RCLike.inner_apply, conj_trivial]
    rcases lt_or_ge c u with hcu | huc
    · rw [hlt c hcu]; refine (min_le_right _ _ |>.trans (min_le_left _ _)).trans ?_
      dsimp [δ₂]; split_ifs with heq
      · subst heq; nlinarith [show ε ^ 2 ≤ (c - u) ^ 2 by
          simpa only [sq_abs] using pow_le_pow_left₀ hε.le hc_eps 2]
      · nlinarith [show u < cStar from lt_of_le_of_ne hcStar.1 heq]
    · rcases le_or_gt c v with hcv | hvc
      · rw [heq_in c ⟨huc, hcv⟩]; exact (min_le_left _ _).trans (hcoerc₁ c ⟨huc, hcv⟩ hc_eps)
      · rw [hgt c hvc]; refine (min_le_right _ _ |>.trans (min_le_right _ _)).trans ?_
        dsimp [δ₃]; split_ifs with heq
        · subst heq; nlinarith [show ε ^ 2 ≤ (c - v) ^ 2 by
            simpa only [sq_abs] using pow_le_pow_left₀ hε.le hc_eps 2]
        · nlinarith [show cStar < v from lt_of_le_of_ne hcStar.2 (Ne.symm heq)]

/-- **Theorem 3.1 (Nevelson–Hasminskii SA convergence, unprojected event form)**:
almost sure convergence to `cStar` on the event `{ω | ∀ k, X k ω ∈ Set.Icc u v}`. -/
theorem thm3_1_nevelson_hasminskii_event {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {b : ℝ → ℝ} (hb_cont : Continuous b)
    {u v cStar : ℝ} (hcStar : cStar ∈ Set.Icc u v) (hb_root : b cStar = 0)
    (hb_pos : ∀ c ∈ Set.Icc u v, c ≠ cStar → 0 < (c - cStar) * b c)
    {a : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    {X₀ : Ω → ℝ} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    {ξ : ℕ → Ω → ℝ} (hξ : MeasureTheory.IsMartingaleDifference ξ ℱ μ)
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hξ_growth : ∀ k, μ[fun ω ↦ ξ k ω ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ C₂ * (1 +
      (ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) k - cStar) ^ 2)) :
    let X : ℕ → Ω → ℝ :=
      fun k ω ↦ ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) k
    ∀ᵐ ω ∂μ, (∀ k, X k ω ∈ Set.Icc u v) → Tendsto (fun k ↦ X k ω) atTop (𝓝 cStar) := by
  intro X; have huv : u ≤ v := hcStar.1.trans hcStar.2
  have hbTilde_cont : Continuous (truncDrift b u v) :=
    (hb_cont.comp (continuous_projInterval u v)).add
      (continuous_id.sub (continuous_projInterval u v))
  obtain ⟨M, _, hM⟩ := exists_bound_on_Icc hb_cont u v
  have hbTilde_growth : ∀ c : ℝ, ‖truncDrift b u v c‖ ^ 2 ≤
      (2 * (M ^ 2 + 1)) * (1 + ‖c - cStar‖ ^ 2) := fun c ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have habs : |truncDrift b u v c| ≤ M + |c - cStar| := (abs_add_le _ _).trans
      (add_le_add (hM _ (projInterval_mem_Icc huv c)) (abs_sub_projInterval_le hcStar c))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (M - |c - cStar|), sq_nonneg M, sq_nonneg (c - cStar)]
  have hcoerc := truncDrift_coercive hb_cont hcStar hb_root hb_pos
  have hX_adp := stronglyAdapted_robbinsMonroIter_real hb_cont a hξ.stronglyMeasurable_succ hX₀_meas
  let B : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, X j ω ∈ Set.Icc u v}
  have hB_meas : ∀ k, MeasurableSet[ℱ k] (B k) := fun k ↦ by
    rw [show B k = ⋂ j ∈ Finset.range (k + 1), {ω | X j ω ∈ Set.Icc u v} by
      ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]]
    exact Finset.measurableSet_biInter (Finset.range (k + 1)) fun j hj ↦
      ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
        (measurableSet_Icc.preimage (hX_adp j).measurable)
  let Xtilde₀ : Ω → ℝ := fun ω ↦ projInterval u v (X₀ ω)
  let ξtilde : ℕ → Ω → ℝ := fun k ω ↦ (B k).indicator (ξ k) ω
  let Xtilde : ℕ → Ω → ℝ := fun k ω ↦
    ProbabilityTheory.robbinsMonroIter (truncDrift b u v) a (fun j ↦ ξtilde j ω) (Xtilde₀ ω) k
  have hXtilde₀_meas := (continuous_projInterval u v).comp_stronglyMeasurable hX₀_meas
  have hXtilde₀_L2 : MemLp Xtilde₀ 2 μ := memLp_two_of_mem_Icc
    (hXtilde₀_meas.mono (ℱ.le 0)).aestronglyMeasurable fun ω ↦ projInterval_mem_Icc huv (X₀ ω)
  have hξtilde : MeasureTheory.IsMartingaleDifference ξtilde ℱ μ := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hξ.stronglyMeasurable_succ k).indicator (ℱ.mono k.le_succ _ (hB_meas k)),
      fun k ↦ (hξ.integrable k).indicator (ℱ.le k _ (hB_meas k)), fun k ↦ ?_⟩
    filter_upwards [condExp_indicator (hξ.integrable k) (hB_meas k),
      hξ.condExp_ae_eq_zero k] with ω hind hz
    simp only [Pi.zero_apply] at hind hz ⊢; rw [hind]; by_cases hω : ω ∈ B k <;> simp [hω, hz]
  have hξtilde_L2 : ∀ k, MemLp (ξtilde k) 2 μ :=
    fun k ↦ (hξ_L2 k).indicator (ℱ.le k _ (hB_meas k)).nullMeasurableSet
  have hXtilde_adp := stronglyAdapted_robbinsMonroIter_real hbTilde_cont a
    hξtilde.stronglyMeasurable_succ hXtilde₀_meas
  have hXtilde_eq : ∀ k ω, ω ∈ B k → Xtilde k ω = X k ω := by
    intro k ω hω; induction k with
    | zero =>
      have h0 := hω 0 le_rfl; dsimp only [X] at h0
      rw [ProbabilityTheory.robbinsMonroIter_zero] at h0; dsimp only [Xtilde, X]
      rw [ProbabilityTheory.robbinsMonroIter_zero, ProbabilityTheory.robbinsMonroIter_zero]
      exact projInterval_eq_self h0
    | succ m ih =>
      have hω_m : ω ∈ B m := fun j hj ↦ hω j (hj.trans m.le_succ)
      have hm := hω m m.le_succ; dsimp only [X] at hm; dsimp only [Xtilde, X]
      rw [ProbabilityTheory.robbinsMonroIter_succ, ProbabilityTheory.robbinsMonroIter_succ]
      have ih' : ProbabilityTheory.robbinsMonroIter (truncDrift b u v) a (fun j ↦ ξtilde j ω)
          (Xtilde₀ ω) m = ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) m :=
        ih hω_m
      have htd : truncDrift b u v
          (ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) m) =
          b (ProbabilityTheory.robbinsMonroIter b a (fun j ↦ ξ j ω) (X₀ ω) m) := by
        change b (projInterval u v _) + (_ - projInterval u v _) = _
        rw [projInterval_eq_self hm, sub_self, add_zero]
      rw [ih', htd]; simp [ξtilde, hω_m]
  have hξtilde_growth : ∀ k, μ[fun ω ↦ ‖ξtilde k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 + ‖Xtilde k ω - cStar‖ ^ 2) := fun k ↦ by
    rw [show (fun ω ↦ ‖ξtilde k ω‖ ^ 2) = (B k).indicator (fun ω ↦ ξ k ω ^ 2) from funext fun ω ↦ by
      rw [Real.norm_eq_abs, sq_abs]; by_cases hω : ω ∈ B k <;> simp [ξtilde, hω]]
    filter_upwards [condExp_indicator (integrable_sq_of_memLp (hξ_L2 k)) (hB_meas k),
      hξ_growth k] with ω hind hg
    rw [hind, Real.norm_eq_abs, sq_abs]
    by_cases hω : ω ∈ B k
    · rw [Set.indicator_of_mem hω, hXtilde_eq k ω hω]; exact hg
    · rw [Set.indicator_of_notMem hω]; exact mul_nonneg hC₂ (by positivity)
  obtain ⟨_, _, _, hlim⟩ := ProbabilityTheory.gladyshev_robbinsMonro_ae_tendsto ha hXtilde₀_meas
    hXtilde₀_L2 hξtilde hξtilde_L2 (fun k ↦ hbTilde_cont.comp_stronglyMeasurable (hXtilde_adp k))
    (by positivity) hC₂ hbTilde_growth hξtilde_growth hcoerc.1 hcoerc.2
  filter_upwards [hlim] with ω hω hall; exact hω.congr fun k ↦ hXtilde_eq k ω fun j _ ↦ hall j

end NevelsonHasminskii

end Papers.arxiv_2008_03571
