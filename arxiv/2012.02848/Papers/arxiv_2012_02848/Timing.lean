module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, Shahriar Ferdous, Laszlo
   Kish, "Deterministic Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise
   Secure Key Exchange Protocol", arXiv:2012.02848, https://arxiv.org/abs/2012.02848, DOI:
   https://doi.org/10.1142/S0219477521500462. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Collision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2012_02848.Defs

import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Waiting and Verification Time Analysis (Geometric Distribution & Exponential Decay)

This module formalizes Section II.C (Timing) of Chamon, Ferdous, and Kish
(`arXiv:2012.02848`, `main.tex:168-197`), Equations (7)–(10):

* Eq. (7): Single-step collision probability $p_0 = 1 / 2^\Delta$ for two
  independent $\Delta$-bit uniform RNG outputs, proved on `Cslib.Probability.PMF.uniformOfFintype`
  and `Cslib.Probability.PMF.collisionProbability`.
* Eq. (8): Probability $p = p_0^n$ that two independent noises run identically for
  $n$ subsequent steps, proved both directly for $n$-step independent uniform trajectories and as
  the exact survival probability `Set.Ici n` of `Mathlib`'s `ProbabilityTheory.geometricMeasure`.
* Eq. (9): Nyquist autocorrelation time $\tau = 1 / (2 \Delta f_{\mathrm{B}})$.
* Eq. (10): Continuous-time exponential decay
  $p = p_0^{t/\tau} = (1 / 2^\Delta)^{t/\tau} \to 0$ as $t \to \infty$, together with an explicit
  waiting-time threshold bound and concrete witness on `fig4Circuit`.

## Main definitions

* `Papers.arxiv_2012_02848.singleStepMatchProb`: $p_0(\Delta) = 1 / 2^\Delta$ (Eq. (7)).
* `Papers.arxiv_2012_02848.distinguishProb`: Single-step distinguishing probability
  $1 - 1 / 2^\Delta \in [0, 1]$ parametrizing `ProbabilityTheory.geometricMeasure`.
* `Papers.arxiv_2012_02848.nyquistAutocorrTime`: $\tau = 1 / (2 \Delta f_{\mathrm{B}})$
  (Eq. (9)).
* `Papers.arxiv_2012_02848.continuousMatchProb`: $p_0(\Delta)^{t/\tau}$ (Eq. (10)).

## Main results

* `Papers.arxiv_2012_02848.uniformBitstring_independent_eq_prob`: exact single-step collision
  probability Eq. (7).
* `Papers.arxiv_2012_02848.uniformBitstring_target_hit_le`: upper bound $1 / 2^\Delta$ on hitting
  an accidental ratio target (`main.tex:170`).
* `Papers.arxiv_2012_02848.uniformBitstring_multiStep_eq_prob` and
  `Papers.arxiv_2012_02848.geometricWaiting_tail_eq_pow`: exact $n$-step survival probability
  Eq. (8).
* `Papers.arxiv_2012_02848.geometricWaiting_expectation`: expected matching steps
  $1 / (2^\Delta - 1)$ before first distinction.
* `Papers.arxiv_2012_02848.tendsto_continuousMatchProb_zero` and
  `Papers.arxiv_2012_02848.continuousMatchProb_le_eps`: exponential decay Eq. (10) and waiting
  time guarantee.
-/

public section

namespace Papers.arxiv_2012_02848

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Equation (7): Single-Step Match Probability $p_0 = 1 / 2^\Delta$ (`main.tex:170-176`) -/

/-- Single-step matching probability $p_0 = 1 / 2^\Delta$ for $\Delta$ resolution bits
(Eq. (7), , `main.tex:172-176`). -/
noncomputable def singleStepMatchProb (Δ : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ Δ

/-- Explicit formula for `singleStepMatchProb`. -/
theorem singleStepMatchProb_eq (Δ : ℕ) :
    singleStepMatchProb Δ = 1 / (2 : ℝ) ^ Δ := by
  rfl

/-- For every bit resolution $\Delta$, $0 < p_0(\Delta)$. -/
theorem singleStepMatchProb_pos (Δ : ℕ) : 0 < singleStepMatchProb Δ := by
  rw [singleStepMatchProb_eq]
  positivity

/-- For every bit resolution $\Delta$, $p_0(\Delta) \le 1$. -/
theorem singleStepMatchProb_le_one (Δ : ℕ) : singleStepMatchProb Δ ≤ 1 := by
  rw [singleStepMatchProb_eq, div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- For $\Delta \ge 1$ resolution bits, $p_0(\Delta) \le 1/2$. -/
theorem singleStepMatchProb_le_half {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    singleStepMatchProb Δ ≤ 1 / 2 := by
  rw [singleStepMatchProb_eq]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ Δ := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- For $\Delta \ge 1$ resolution bits, $p_0(\Delta) < 1$. -/
theorem singleStepMatchProb_lt_one {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    singleStepMatchProb Δ < 1 :=
  lt_of_le_of_lt (singleStepMatchProb_le_half hΔ) (by norm_num)

/-- **Equation (7) via `CslibFrontier.Probability.Collision`** (, `main.tex:172-176`):
the collision probability of a uniform $\Delta$-bit RNG on `Fin Δ → Bool` equals $1 / 2^\Delta$. -/
theorem uniformBitstring_collisionProbability (Δ : ℕ) :
    Cslib.Probability.PMF.collisionProbability
      (Cslib.Probability.PMF.uniformOfFintype (Fin Δ → Bool)) = singleStepMatchProb Δ := by
  rw [Cslib.Probability.PMF.collisionProbability_uniform, singleStepMatchProb_eq,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_div]
  norm_cast

/-- **Equation (7) as an Independent-Sample Experiment** (, `main.tex:172-176`):
the probability that two independent uniform $\Delta$-bit RNG outputs are equal at a given step
equals $p_0 = 1 / 2^\Delta$. -/
theorem uniformBitstring_independent_eq_prob (Δ : ℕ) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin Δ → Bool)).bind (fun x ↦
      (Cslib.Probability.PMF.uniformOfFintype (Fin Δ → Bool)).map
        (fun y ↦ decide (x = y)))) true).toReal = singleStepMatchProb Δ := by
  rw [← Cslib.Probability.PMF.collisionProbability_eq_probability,
    uniformBitstring_collisionProbability]

/-- **Lower Bound on Collision Probability for Arbitrary $\Delta$-Bit Distributions**:
for any discrete distribution `μ` on `Fin Δ → Bool`, the probability of two independent draws
agreeing is at least $1 / 2^\Delta$ (attained by the uniform distribution). -/
theorem singleStepMatchProb_le_collisionProbability (Δ : ℕ) (μ : PMF (Fin Δ → Bool)) :
    singleStepMatchProb Δ ≤ Cslib.Probability.PMF.collisionProbability μ := by
  rw [Cslib.Probability.PMF.collisionProbability_eq_sum, singleStepMatchProb_eq]
  set p0 : ℝ := 1 / (2 : ℝ) ^ Δ
  have hsum : ∑ x : Fin Δ → Bool, (μ x).toReal = 1 := by
    simpa [tsum_fintype] using Cslib.Probability.PMF.tsum_toReal μ
  have hcard : (Fintype.card (Fin Δ → Bool) : ℝ) = (2 : ℝ) ^ Δ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  have hsq : 0 ≤ ∑ x : Fin Δ → Bool, ((μ x).toReal - p0) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      ∑ x : Fin Δ → Bool, ((μ x).toReal - p0) ^ 2 =
        (∑ x : Fin Δ → Bool, (μ x).toReal ^ 2) - 2 * p0 * (∑ x : Fin Δ → Bool, (μ x).toReal) +
          (Fintype.card (Fin Δ → Bool) : ℝ) * p0 ^ 2 := by
    calc ∑ x : Fin Δ → Bool, ((μ x).toReal - p0) ^ 2
        = ∑ x : Fin Δ → Bool, ((μ x).toReal ^ 2 - 2 * p0 * (μ x).toReal + p0 ^ 2) := by
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x : Fin Δ → Bool, (μ x).toReal ^ 2) -
            (∑ x : Fin Δ → Bool, 2 * p0 * (μ x).toReal) +
            ∑ _x : Fin Δ → Bool, p0 ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x : Fin Δ → Bool, (μ x).toReal ^ 2) -
            2 * p0 * (∑ x : Fin Δ → Bool, (μ x).toReal) +
            (Fintype.card (Fin Δ → Bool) : ℝ) * p0 ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexpand, hsum, hcard] at hsq
  have h2ne : (2 : ℝ) ^ Δ ≠ 0 := by positivity
  have hcancel : (2 : ℝ) ^ Δ * p0 ^ 2 = p0 := by
    dsimp only [p0]
    field_simp [h2ne]
  linarith

/-- **Accidental Ratio Target Bound** (`main.tex:170`):
for any injective $\Delta$-bit quantization map `q : (Fin Δ → Bool) → ℝ` and any target voltage
`target : ℝ` (in particular the unique coincidence value
$U_{b,\mathrm{B}}(t) - I_{\mathrm{w}}(t)(R_{\bar{b}} - R_b)$), the probability that an
independent uniform $\Delta$-bit RNG hits `target` is at most $1 / 2^\Delta$. -/
theorem uniformBitstring_target_hit_le (Δ : ℕ) {q : (Fin Δ → Bool) → ℝ}
    (hq : Function.Injective q) (target : ℝ) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin Δ → Bool)).map q) target).toReal ≤
      singleStepMatchProb Δ := by
  rw [PMF.map_apply, singleStepMatchProb_eq]
  by_cases h : ∃ x : Fin Δ → Bool, target = q x
  · obtain ⟨x, rfl⟩ := h
    rw [tsum_eq_single x]
    · simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
      norm_cast
    · intro y hy
      rw [ite_eq_right]
      exact fun heq ↦ hy (hq heq.symm)
  · push Not at h
    have hzero : (∑' a : Fin Δ → Bool,
        if target = q a then
          Cslib.Probability.PMF.uniformOfFintype (Fin Δ → Bool) a
        else 0) = 0 := by
      simp [h]
    rw [hzero, ENNReal.toReal_zero]
    positivity

/-! ### Equation (8): $n$-Step Matching & Geometric Distribution (`main.tex:178-183`) -/

/-- **Equation (8) via Multi-Step Uniform Trajectories** (, `main.tex:180-182`):
the collision probability of two independent sequences of `n` uniform $\Delta$-bit outputs equals
$p = p_0^n = (1 / 2^\Delta)^n$. -/
theorem uniformBitstring_multiStep_collisionProbability (Δ n : ℕ) :
    Cslib.Probability.PMF.collisionProbability
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin Δ → Bool)) =
      singleStepMatchProb Δ ^ n := by
  rw [Cslib.Probability.PMF.collisionProbability_uniform, singleStepMatchProb_eq,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    one_div, inv_pow]
  norm_cast

/-- **Equation (8) as an $n$-Step Experiment** (, `main.tex:180-182`):
the probability that two independent sequences of `n` uniform $\Delta$-bit RNG outputs agree at
all `n` steps equals $p_0^n = (1 / 2^\Delta)^n$. -/
theorem uniformBitstring_multiStep_eq_prob (Δ n : ℕ) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin Δ → Bool)).bind (fun x ↦
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin Δ → Bool)).map
        (fun y ↦ decide (x = y)))) true).toReal = singleStepMatchProb Δ ^ n := by
  rw [← Cslib.Probability.PMF.collisionProbability_eq_probability,
    uniformBitstring_multiStep_collisionProbability]

/-- Single-step distinguishing probability $q(\Delta) = 1 - p_0(\Delta) = 1 - 1 / 2^\Delta$
packaged as a `unitInterval` parameter for `ProbabilityTheory.geometricMeasure`. -/
noncomputable def distinguishProb (Δ : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - singleStepMatchProb Δ,
    sub_nonneg.mpr (singleStepMatchProb_le_one Δ),
    sub_le_self 1 (le_of_lt (singleStepMatchProb_pos Δ))⟩

/-- Coercion of `distinguishProb Δ` to `ℝ`. -/
@[simp]
theorem coe_distinguishProb (Δ : ℕ) :
    (distinguishProb Δ : ℝ) = 1 - singleStepMatchProb Δ := by
  rfl

/-- For $\Delta \ge 1$ resolution bits, the distinguishing probability $1 - 1/2^\Delta$ is
strictly positive (hence nonzero in `unitInterval`). -/
theorem distinguishProb_ne_zero {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    distinguishProb Δ ≠ 0 := by
  intro h
  have hval : (distinguishProb Δ : ℝ) = 0 := congrArg Subtype.val h
  rw [coe_distinguishProb] at hval
  linarith [singleStepMatchProb_lt_one hΔ]

/-- Point mass of the geometric waiting-time distribution: the probability of exactly `k`
identical steps followed by first distinction at step `k` is $p_0^k (1 - p_0)$. -/
theorem geometricWaiting_singleton_prob {Δ : ℕ} (hΔ : 1 ≤ Δ) (k : ℕ) :
    (geometricMeasure (distinguishProb Δ)).real {k} =
      singleStepMatchProb Δ ^ k * (1 - singleStepMatchProb Δ) := by
  rw [geometricMeasure_real_singleton (distinguishProb_ne_zero hΔ), coe_distinguishProb]
  ring

/-- **Equation (8) on `ProbabilityTheory.geometricMeasure`** (, `main.tex:178-182`):
under the geometric waiting-time distribution with distinguishing probability $1 - 1/2^\Delta$,
the survival probability that the two noises run identically for at least `n` subsequent steps
equals $p_0^n = (1 / 2^\Delta)^n$. -/
theorem geometricWaiting_tail_eq_pow {Δ : ℕ} (hΔ : 1 ≤ Δ) (n : ℕ) :
    (geometricMeasure (distinguishProb Δ)).real (Set.Ici n) =
      singleStepMatchProb Δ ^ n := by
  have hcompl : (Set.Ici n : Set ℕ) = (Set.Iio n)ᶜ := by
    ext k
    simp [Set.mem_Ici]
  have hIio_eq : (Set.Iio n : Set ℕ) = ⋃ k ∈ Finset.range n, ({k} : Set ℕ) := by
    ext k
    simp [Set.mem_Iio, Finset.mem_range]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun k ↦ ({k} : Set ℕ)) := by
    intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  have hIio_meas :
      (geometricMeasure (distinguishProb Δ)).real (Set.Iio n) =
        ∑ k ∈ Finset.range n, singleStepMatchProb Δ ^ k * (1 - singleStepMatchProb Δ) := by
    rw [hIio_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact geometricWaiting_singleton_prob hΔ k
  have hgeom_sum :
      ∑ k ∈ Finset.range n, singleStepMatchProb Δ ^ k * (1 - singleStepMatchProb Δ) =
        1 - singleStepMatchProb Δ ^ n := by
    have hne : singleStepMatchProb Δ ≠ 1 := ne_of_lt (singleStepMatchProb_lt_one hΔ)
    rw [← Finset.sum_mul, geom_sum_eq hne]
    have hsub : 1 - singleStepMatchProb Δ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsub' : singleStepMatchProb Δ - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub, hsub']
    ring
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iio, hIio_meas, hgeom_sum]
  ring

/-- **Expected Number of Waiting Steps Before First Distinction**:
under the geometric waiting-time law with $\Delta \ge 1$ resolution bits, the expected number of
matching steps before Eve first distinguishes the two noises is $1 / (2^\Delta - 1)$
(which is strictly smaller than $1$ whenever $\Delta \ge 2$). -/
theorem geometricWaiting_expectation {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∫ k : ℕ, (k : ℝ) ∂geometricMeasure (distinguishProb Δ) =
      1 / ((2 : ℝ) ^ Δ - 1) := by
  have hq : distinguishProb Δ ≠ 0 := distinguishProb_ne_zero hΔ
  rw [integral_geometricMeasure hq]
  have h1q : (1 - (distinguishProb Δ : ℝ)) = singleStepMatchProb Δ := by
    rw [coe_distinguishProb]
    ring
  have hp0_pos : 0 < singleStepMatchProb Δ := singleStepMatchProb_pos Δ
  have hp0_lt : singleStepMatchProb Δ < 1 := singleStepMatchProb_lt_one hΔ
  have hnorm : ‖singleStepMatchProb Δ‖ < 1 := by
    rw [Real.norm_of_nonneg (le_of_lt hp0_pos)]
    exact hp0_lt
  have hgeom :
      HasSum (fun k : ℕ ↦ (k : ℝ) * singleStepMatchProb Δ ^ k)
        (singleStepMatchProb Δ / (1 - singleStepMatchProb Δ) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hterm :
      (fun k : ℕ ↦ ((1 - (distinguishProb Δ : ℝ)) ^ k * (distinguishProb Δ : ℝ)) • (k : ℝ)) =
      fun k : ℕ ↦ (distinguishProb Δ : ℝ) * ((k : ℝ) * singleStepMatchProb Δ ^ k) := by
    ext k
    rw [smul_eq_mul, h1q]
    ring
  rw [hterm, tsum_mul_left, hgeom.tsum_eq, coe_distinguishProb]
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ Δ := by
    calc (1 : ℝ) < 2 := by norm_num
      _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ
  have hne1 : (2 : ℝ) ^ Δ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h2pow)
  have hne2 : (2 : ℝ) ^ Δ ≠ 0 := by positivity
  have hsub : 1 - singleStepMatchProb Δ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp0_lt)
  rw [singleStepMatchProb_eq] at hsub ⊢
  field_simp [hne1, hne2, hsub]

/-- **Discrete Exponential Decay** (`main.tex:192`):
for $\Delta \ge 1$ resolution bits, $p_0(\Delta)^n \to 0$ as $n \to \infty$. -/
theorem tendsto_multiStepMatchProb_zero {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Tendsto (fun n : ℕ ↦ singleStepMatchProb Δ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (singleStepMatchProb_pos Δ))
    (singleStepMatchProb_lt_one hΔ)

/-! ### Equations (9) and (10): Nyquist Autocorrelation Time & Continuous-Time Decay -/

/-- Nyquist autocorrelation time $\tau = \frac{1}{2 \Delta f_{\mathrm{B}}}$
(Eq. (9), , `main.tex:186-188`). -/
noncomputable def nyquistAutocorrTime (bandwidth : ℝ) : ℝ :=
  1 / (2 * bandwidth)

/-- Explicit formula for `nyquistAutocorrTime`. -/
theorem nyquistAutocorrTime_eq (bandwidth : ℝ) :
    nyquistAutocorrTime bandwidth = 1 / (2 * bandwidth) := by
  rfl

/-- For positive bandwidth $\Delta f_{\mathrm{B}} > 0$, the Nyquist autocorrelation time
$\tau = 1 / (2 \Delta f_{\mathrm{B}})$ is strictly positive. -/
theorem nyquistAutocorrTime_pos {bandwidth : ℝ} (hb : 0 < bandwidth) :
    0 < nyquistAutocorrTime bandwidth := by
  rw [nyquistAutocorrTime_eq]
  positivity

/-- Effective number of independent steps $n = t / \tau = 2 \Delta f_{\mathrm{B}} t$
under Nyquist sampling (`main.tex:184-188`). -/
theorem div_nyquistAutocorrTime {bandwidth : ℝ} (hb : bandwidth ≠ 0) (t : ℝ) :
    t / nyquistAutocorrTime bandwidth = 2 * bandwidth * t := by
  rw [nyquistAutocorrTime_eq]
  field_simp [hb]

/-- Continuous-time matching probability $p = p_0^{t/\tau} = (1 / 2^\Delta)^{t/\tau}$
(Eq. (10), , `main.tex:194-196`). -/
noncomputable def continuousMatchProb (Δ : ℕ) (t τ : ℝ) : ℝ :=
  singleStepMatchProb Δ ^ (t / τ)

/-- Explicit Eq. (10) form: `continuousMatchProb Δ t τ = (1 / 2^Δ)^(t/τ)`. -/
theorem continuousMatchProb_eq_rpow (Δ : ℕ) (t τ : ℝ) :
    continuousMatchProb Δ t τ = (1 / (2 : ℝ) ^ Δ) ^ (t / τ) := by
  rfl

/-- Exponential base-2 form of Eq. (10):
$(1 / 2^\Delta)^{t/\tau} = 2^{-\Delta (t/\tau)}$. -/
theorem continuousMatchProb_eq_two_rpow (Δ : ℕ) (t τ : ℝ) :
    continuousMatchProb Δ t τ = (2 : ℝ) ^ (-(Δ : ℝ) * (t / τ)) := by
  rw [continuousMatchProb_eq_rpow, one_div, ← Real.rpow_natCast (2 : ℝ) Δ,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Substituting Eq. (9) ($\tau = 1 / (2 \Delta f_{\mathrm{B}})$) into Eq. (10) gives
$p = (1 / 2^\Delta)^{2 \Delta f_{\mathrm{B}} t}$. -/
theorem continuousMatchProb_nyquist (Δ : ℕ) {bandwidth : ℝ} (hb : bandwidth ≠ 0) (t : ℝ) :
    continuousMatchProb Δ t (nyquistAutocorrTime bandwidth) =
      (1 / (2 : ℝ) ^ Δ) ^ (2 * bandwidth * t) := by
  rw [continuousMatchProb_eq_rpow, div_nyquistAutocorrTime hb]

/-- Consistency between Eq. (8) and Eq. (10): at integer multiples $t = n \tau$ ($\tau \ne 0$),
the continuous-time formula equals the discrete $n$-step probability $p_0(\Delta)^n$. -/
theorem continuousMatchProb_nat_mul (Δ n : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    continuousMatchProb Δ ((n : ℝ) * τ) τ = singleStepMatchProb Δ ^ n := by
  rw [continuousMatchProb, mul_div_cancel_right₀ _ hτ, Real.rpow_natCast]

/-- For $\Delta \ge 1$ and $\tau > 0$, `continuousMatchProb Δ t τ` is strictly decreasing in
time `t`. -/
theorem continuousMatchProb_strictAnti_time {Δ : ℕ} (hΔ : 1 ≤ Δ) {τ : ℝ} (hτ : 0 < τ) :
    StrictAnti (fun t : ℝ ↦ continuousMatchProb Δ t τ) := by
  intro t₁ t₂ hlt
  have hp0_pos : 0 < singleStepMatchProb Δ := singleStepMatchProb_pos Δ
  have hp0_lt : singleStepMatchProb Δ < 1 := singleStepMatchProb_lt_one hΔ
  exact Real.rpow_lt_rpow_of_exponent_gt hp0_pos hp0_lt (div_lt_div_of_pos_right hlt hτ)

/-- **Continuous-Time Exponential Decay** (Eq. (10), `main.tex:192-196`):
for $\Delta \ge 1$ resolution bits and $\tau > 0$, $(1 / 2^\Delta)^{t/\tau} \to 0$ as
$t \to \infty$. -/
theorem tendsto_continuousMatchProb_zero {Δ : ℕ} (hΔ : 1 ≤ Δ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t : ℝ ↦ continuousMatchProb Δ t τ) atTop (𝓝 0) := by
  have hrewrite :
      (fun t : ℝ ↦ continuousMatchProb Δ t τ) =
      fun t : ℝ ↦ Real.exp (-(((Δ : ℝ) * Real.log 2) / τ) * t) := by
    ext t
    rw [continuousMatchProb_eq_two_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hrewrite]
  have hc : 0 < ((Δ : ℝ) * Real.log 2) / τ := by
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_pos (mul_pos hΔpos hlog2) hτ
  have hneg : Tendsto (fun t : ℝ ↦ -(((Δ : ℝ) * Real.log 2) / τ) * t) atTop atBot := by
    have := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa [Function.comp_def] using this
  exact Real.tendsto_exp_atBot.comp hneg

/-- **Explicit Waiting-Time Guarantee**:
for $\Delta \ge 1$, $\tau > 0$, and any target residual matching probability $\varepsilon > 0$,
once the observation time satisfies $t \ge \tau \frac{\ln(1/\varepsilon)}{\Delta \ln 2}$,
we have $(1 / 2^\Delta)^{t/\tau} \le \varepsilon$. -/
theorem continuousMatchProb_le_eps {Δ : ℕ} (hΔ : 1 ≤ Δ) {τ ε t : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε)
    (ht : τ * Real.log (1 / ε) / ((Δ : ℝ) * Real.log 2) ≤ t) :
    continuousMatchProb Δ t τ ≤ ε := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenom : 0 < (Δ : ℝ) * Real.log 2 := mul_pos hΔpos hlog2
  rw [continuousMatchProb_eq_two_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_log hε, Real.exp_le_exp]
  have h1 : τ * Real.log (1 / ε) ≤ t * ((Δ : ℝ) * Real.log 2) :=
    (div_le_iff₀ hdenom).mp ht
  have h2 : Real.log (1 / ε) ≤ (t / τ) * ((Δ : ℝ) * Real.log 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    linarith
  rw [one_div, Real.log_inv] at h2
  linarith

/-- **Concrete Fig. 4 Timing Witness** (`main.tex:154,186-196`):
for the Fig. 4 bandwidth $\Delta f_{\mathrm{B}} = 500\text{ Hz}$, the Nyquist autocorrelation time
is $\tau = 1\text{ ms}$, and with $\Delta = 16$ resolution bits over $t = 10\text{ ms}$
($n = 10$ steps), the identical-match probability is $2^{-160}$. -/
theorem fig4_timing_witness :
    nyquistAutocorrTime fig4Circuit.bandwidth = 1 / 1000 ∧
    continuousMatchProb 16 (10 / 1000) (nyquistAutocorrTime fig4Circuit.bandwidth) =
      (1 / (2 : ℝ) ^ 16) ^ 10 := by
  have hτ : nyquistAutocorrTime fig4Circuit.bandwidth = 1 / 1000 := by
    rw [nyquistAutocorrTime_eq, fig4Circuit_bandwidth]
    norm_num
  refine ⟨hτ, ?_⟩
  rw [hτ]
  have hmul : (10 : ℝ) / 1000 = (10 : ℕ) * (1 / 1000 : ℝ) := by norm_num
  rw [hmul, continuousMatchProb_nat_mul 16 10 (by norm_num), singleStepMatchProb_eq]

end Papers.arxiv_2012_02848
