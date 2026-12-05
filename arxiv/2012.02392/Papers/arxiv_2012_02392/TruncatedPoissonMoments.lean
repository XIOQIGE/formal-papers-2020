module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Wei, Sıla Çetinkaya, Daren B. H. Cline,
   "Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation
   Policies: An Analytical Model and Comparison", arXiv:2012.02392,
   https://arxiv.org/abs/2012.02392. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2012_02392.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Truncated Poisson Moments (`arXiv:2012.02392`, Section 4.2 & Appendix A.2)

Formalizes the closed-form and incomplete-gamma representations of truncated Poisson falling
factorial moments together with Lemma 3 (`lem:key`), Lemma 4 (`lem:useful1`), and Remark 12
(`rem: variance`) of Wei, Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `truncPoissonFallingMoment_eq_sum_add_tail`, `truncPoissonFallingMoment_eq_regularizedGamma`:
  closed-form and incomplete-gamma decompositions of `𝔼[X_q^{(k)}]` for `k ≤ q`.
* `lem_key_gamma`, `lem_key_hasDerivAt`, `lem_key_deriv`: Gamma representation
  `𝔼[X_q^{(k)}] = 𝔼[min(V_{q-k+1}^k, μ^k)]` and derivative `d/dμ 𝔼[X_q^{(k)}]`.
* `lem_useful1_strictMono`, `lem_useful1_lt`, `truncPoissonVar_lt_mean`: strict monotonicity of
  `𝔼[X_q]^2 / 𝔼[X_q^{(2)}]`, `𝔼[X_q^{(2)}] < 𝔼[X_q]^2`, and `Var(X_q) < 𝔼[X_q]`.

## Source correspondence

* Lemma 3 (`lem:key`, `main.tex:696–706, 938–958`): `lem_key_gamma`, `lem_key_hasDerivAt`,
  `lem_key_deriv`.
* Lemma 4 (`lem:useful1`, `main.tex:710–714, 963–990`, Eqs. (39)–(41) `eq:main1`, `eq:cross1`,
  `eq:cross2`): `lem_useful1_strictMono`, `lem_useful1_lt`, `truncPoissonSecondFalling_eq`,
  `truncPoissonMean_eq`.
* Remark 12 (`rem: variance`, `main.tex:793–800`): `truncPoissonVar_lt_mean`.
* Repaired Eq. (43) (`eq:cross3`, `main.tex:1013`): `truncPoissonThirdFalling_eq`.

## Formalization Notes

* Eq. (43) (`eq:cross3`, `main.tex:1013`) prints `(q^2 - 1)` instead of `q(q^2 - 1)` in the tail
  term of `𝔼[X_{q+1}^{(3)}]`. `truncPoissonThirdFalling_eq` proves the sharp repaired formula; the
  refutation of the literal printed expression is proved in `ComparativeAnalysis.lean`.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

public section

/-! ### Closed-Form and Incomplete-Gamma Representations -/

private lemma integrable_descFactorial_min (μ : ℝ≥0) (q k : ℕ) :
    Integrable (fun x : ℕ ↦ (Nat.descFactorial (min x q) k : ℝ)) (poissonMeasure μ) := by
  refine Integrable.of_bound (by fun_prop) ((q ^ k : ℕ) : ℝ) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Nat.descFactorial_le_pow (min x q) k).trans
    (Nat.pow_le_pow_left (Nat.min_le_right x q) k)

private lemma poissonMeasure_real_singleton_eq (μ : ℝ≥0) (x : ℕ) :
    (poissonMeasure μ).real {x} = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
  rw [poissonMeasure_real_singleton]

private lemma summable_poissonMeasure_real_singleton (μ : ℝ≥0) :
    Summable (fun x : ℕ ↦ (poissonMeasure μ).real {x}) := by
  have heq : (fun x : ℕ ↦ (poissonMeasure μ).real {x}) =
      fun x : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
    ext x
    exact poissonMeasure_real_singleton_eq μ x
  rw [heq]
  exact (hasSum_one_poissonMeasure μ).summable

private lemma tsum_poissonMeasure_real_singleton (μ : ℝ≥0) :
    ∑' x : ℕ, (poissonMeasure μ).real {x} = 1 := by
  have heq : (fun x : ℕ ↦ (poissonMeasure μ).real {x}) =
      fun x : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
    ext x
    exact poissonMeasure_real_singleton_eq μ x
  rw [heq]
  exact (hasSum_one_poissonMeasure μ).tsum_eq

private lemma poissonMeasure_real_Ici_eq_one_sub (μ : ℝ≥0) (q : ℕ) :
    (poissonMeasure μ).real {x | q + 1 ≤ x} =
      1 - ∑ x ∈ Finset.range (q + 1), (poissonMeasure μ).real {x} := by
  have hcompl : {x : ℕ | q + 1 ≤ x} = (Set.Iic q)ᶜ := by
    ext x
    simp
  rw [hcompl, probReal_compl_eq_one_sub .of_discrete,
    TauCeti.Probability.poissonMeasure_real_Iic,
    TauCeti.Probability.sum_range_poissonMeasure_real_singleton]

/-- Closed-form decomposition of `𝔼[X_q^{(k)}]` for `X ~ Poisson(μ)` and `k ≤ q`:
`𝔼[X_q^{(k)}] = μ^k P(X ≤ q - k) + q^{(k)} P(X ≥ q + 1)`. -/
theorem truncPoissonFallingMoment_eq_sum_add_tail (μ : ℝ≥0) {q k : ℕ} (hkq : k ≤ q) :
    truncPoissonFallingMoment μ q k =
      (μ : ℝ) ^ k * (poissonMeasure μ).real {x | x ≤ q - k} +
        (Nat.descFactorial q k : ℝ) * (poissonMeasure μ).real {x | q + 1 ≤ x} := by
  rw [truncPoissonFallingMoment_def, integral_poissonMeasure]
  simp only [smul_eq_mul]
  have hrew : (fun x : ℕ ↦
      (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ)) *
        (Nat.descFactorial (min x q) k : ℝ)) =
      fun x : ℕ ↦ (poissonMeasure μ).real {x} * (Nat.descFactorial (min x q) k : ℝ) := by
    ext x
    rw [poissonMeasure_real_singleton_eq]
  have hsum : Summable (fun x : ℕ ↦
      (poissonMeasure μ).real {x} * (Nat.descFactorial (min x q) k : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
      ((summable_poissonMeasure_real_singleton μ).mul_right ((q ^ k : ℕ) : ℝ))
    exact_mod_cast (Nat.descFactorial_le_pow (min x q) k).trans
      (Nat.pow_le_pow_left (Nat.min_le_right x q) k)
  rw [hrew, ← hsum.sum_add_tsum_nat_add (q + 1)]
  congr 1
  · have hrange : ∑ x ∈ Finset.range (q + 1),
        (poissonMeasure μ).real {x} * (Nat.descFactorial (min x q) k : ℝ) =
        ∑ x ∈ Finset.range (q + 1),
          (if x < k then 0 else (μ : ℝ) ^ k * (poissonMeasure μ).real {x - k}) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxq : x ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [Nat.min_eq_left hxq]
      split_ifs with hxk
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hxk]
      · push Not at hxk
        have hfac : (Nat.factorial x : ℝ) =
            (Nat.factorial (x - k) : ℝ) * (Nat.descFactorial x k : ℝ) := by
          exact_mod_cast (Nat.factorial_mul_descFactorial hxk).symm
        have hdesc_ne : (Nat.descFactorial x k : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hxk))
        have hfac_sub_ne : (Nat.factorial (x - k) : ℝ) ≠ 0 := by positivity
        have hpow : (μ : ℝ) ^ x = (μ : ℝ) ^ k * (μ : ℝ) ^ (x - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hxk]
        rw [poissonMeasure_real_singleton_eq, poissonMeasure_real_singleton_eq, hfac, hpow]
        field_simp
    rw [hrange]
    have hsplit : ∑ x ∈ Finset.range (q + 1),
        (if x < k then 0 else (μ : ℝ) ^ k * (poissonMeasure μ).real {x - k}) =
        ∑ j ∈ Finset.range (q - k + 1), (μ : ℝ) ^ k * (poissonMeasure μ).real {j} := by
      have hsub : q + 1 = k + (q - k + 1) := by omega
      rw [hsub, Finset.sum_range_add]
      have h0 : ∑ x ∈ Finset.range k,
          (if x < k then 0 else (μ : ℝ) ^ k * (poissonMeasure μ).real {x - k}) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [Finset.mem_range.mp hx]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), Nat.add_sub_cancel_left]
    rw [hsplit, ← Finset.mul_sum, TauCeti.Probability.sum_range_poissonMeasure_real_singleton,
      ← TauCeti.Probability.poissonMeasure_real_Iic]
    rfl
  · have htail : ∑' n : ℕ,
        (poissonMeasure μ).real {n + (q + 1)} *
          (Nat.descFactorial (min (n + (q + 1)) q) k : ℝ) =
        (Nat.descFactorial q k : ℝ) * ∑' n : ℕ, (poissonMeasure μ).real {n + (q + 1)} := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [Nat.min_eq_right (by omega), mul_comm]
    rw [htail]
    congr 1
    have h1 := tsum_poissonMeasure_real_singleton μ
    rw [← (summable_poissonMeasure_real_singleton μ).sum_add_tsum_nat_add (q + 1)] at h1
    rw [poissonMeasure_real_Ici_eq_one_sub]
    linarith

/-- Incomplete-gamma representation of `𝔼[X_q^{(k)}]` for `X ~ Poisson(μ)` and `k ≤ q`. -/
theorem truncPoissonFallingMoment_eq_regularizedGamma (μ : ℝ≥0) {q k : ℕ} (hkq : k ≤ q) :
    truncPoissonFallingMoment μ q k =
      (μ : ℝ) ^ k * (1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ) +
        (Nat.descFactorial q k : ℝ) * TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ := by
  rw [truncPoissonFallingMoment_eq_sum_add_tail μ hkq]
  have h1 : ({x : ℕ | x ≤ q - k} : Set ℕ) = Set.Iic (q - k) := rfl
  have h2 : ({x : ℕ | q + 1 ≤ x} : Set ℕ) = {x : ℕ | q < x} := by
    ext x
    simp only [mem_ofPred_eq]
    omega
  rw [h1, h2, TauCeti.Probability.poissonMeasure_real_Iic,
    TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  push_cast
  rfl

/-- Closed form for the truncated Poisson mean `𝔼[X_q]` where `X ~ Poisson(μ)` and `1 ≤ q`. -/
theorem truncPoissonMean_eq (μ : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) :
    truncPoissonMean μ q =
      (q : ℝ) * (poissonMeasure μ).real {x | q + 1 ≤ x} +
        (μ : ℝ) * (poissonMeasure μ).real {x | x ≤ q - 1} := by
  rw [truncPoissonMean_def, truncPoissonFallingMoment_eq_sum_add_tail μ hq]
  simp only [pow_one, Nat.descFactorial_one]
  ring

/-- Closed form for the second falling factorial moment `𝔼[X_q^{(2)}]` where `X ~ Poisson(μ)`
and `2 ≤ q`. -/
theorem truncPoissonSecondFalling_eq (μ : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    truncPoissonSecondFalling μ q =
      (q : ℝ) * ((q : ℝ) - 1) * (poissonMeasure μ).real {x | q + 1 ≤ x} +
        (μ : ℝ) ^ 2 * (poissonMeasure μ).real {x | x ≤ q - 2} := by
  rw [truncPoissonSecondFalling_def, truncPoissonFallingMoment_eq_sum_add_tail μ hq]
  have hdesc : (Nat.descFactorial q 2 : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hdesc]
  ring

/-- Closed form for the third falling factorial moment `𝔼[X_{q+1}^{(3)}]` where `X ~ Poisson(μ)`
and `2 ≤ q`, with leading coefficient `q(q^2 - 1) = (q + 1)^{(3)}`. -/
theorem truncPoissonThirdFalling_eq (μ : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    truncPoissonThirdFalling μ (q + 1) =
      (q : ℝ) * ((q : ℝ) ^ 2 - 1) * (poissonMeasure μ).real {x | q + 2 ≤ x} +
        (μ : ℝ) ^ 3 * (poissonMeasure μ).real {x | x ≤ q - 2} := by
  rw [truncPoissonThirdFalling_def,
    truncPoissonFallingMoment_eq_sum_add_tail μ (by omega)]
  have hsub1 : q + 1 - 3 = q - 2 := by omega
  have hsub2 : q + 1 + 1 = q + 2 := by omega
  have hdesc : (Nat.descFactorial (q + 1) 3 : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have hq1 : q + 1 - 1 = q := by omega
    have hq2 : q + 1 - 2 = q - 1 := by omega
    rw [hq1, hq2, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub1, hsub2, hdesc]
  ring

/-- Strict positivity of `𝔼[X_q^{(k)}]` for `k ≤ q` and `μ > 0`. -/
theorem truncPoissonFallingMoment_pos {μ : ℝ≥0} (hμ : 0 < μ) {q k : ℕ} (hkq : k ≤ q) :
    0 < truncPoissonFallingMoment μ q k := by
  rw [truncPoissonFallingMoment_eq_regularizedGamma μ hkq]
  have hμr : (0 : ℝ) < μ := hμ
  have h1 : 0 < (μ : ℝ) ^ k := pow_pos hμr k
  have h2 : 0 < 1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ :=
    sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)
  have h3 : 0 ≤ (Nat.descFactorial q k : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ :=
    TauCeti.regularizedGamma_nonneg _ _
  exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (mul_nonneg h3 h4)

/-- Strict positivity of `𝔼[X_q]` for `1 ≤ q` and `μ > 0`. -/
theorem truncPoissonMean_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) :
    0 < truncPoissonMean μ q :=
  truncPoissonFallingMoment_pos hμ hq

/-- Strict positivity of `𝔼[X_q^{(2)}]` for `2 ≤ q` and `μ > 0`. -/
theorem truncPoissonSecondFalling_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    0 < truncPoissonSecondFalling μ q :=
  truncPoissonFallingMoment_pos hμ hq

/-- Strict positivity of `𝔼[X_{q+1}^{(3)}]` for `2 ≤ q` and `μ > 0`. -/
theorem truncPoissonThirdFalling_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    0 < truncPoissonThirdFalling μ (q + 1) :=
  truncPoissonFallingMoment_pos hμ (by omega)

/-- Variance identity `Var(X_q) = 𝔼[X_q^{(2)}] + 𝔼[X_q] - 𝔼[X_q]^2` for `X_q = min(X, q)`. -/
theorem truncPoissonVar_eq_secondFalling (μ : ℝ≥0) (q : ℕ) :
    truncPoissonVar μ q =
      truncPoissonSecondFalling μ q + truncPoissonMean μ q - (truncPoissonMean μ q) ^ 2 := by
  have hint1 : Integrable (fun x : ℕ ↦ (min x q : ℝ)) (poissonMeasure μ) := by
    simpa [Nat.descFactorial_one] using integrable_descFactorial_min μ q 1
  have hint2 : Integrable (fun x : ℕ ↦ (Nat.descFactorial (min x q) 2 : ℝ)) (poissonMeasure μ) :=
    integrable_descFactorial_min μ q 2
  have hint_c : Integrable (fun _ : ℕ ↦ (truncPoissonMean μ q) ^ 2) (poissonMeasure μ) :=
    integrable_const _
  have hsq_term : ∀ x : ℕ,
      ((min x q : ℝ) - truncPoissonMean μ q) ^ 2 =
        ((Nat.descFactorial (min x q) 2 : ℝ) + (min x q : ℝ)) -
          2 * truncPoissonMean μ q * (min x q : ℝ) + (truncPoissonMean μ q) ^ 2 := by
    intro x
    have hdesc : (Nat.descFactorial (min x q) 2 : ℝ) + (min x q : ℝ) = (min x q : ℝ) ^ 2 := by
      rw [← Nat.cast_min, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul]
      cases h : min x q with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel]
        push_cast
        ring
    calc ((min x q : ℝ) - truncPoissonMean μ q) ^ 2
        = (min x q : ℝ) ^ 2 - 2 * truncPoissonMean μ q * (min x q : ℝ) +
            (truncPoissonMean μ q) ^ 2 := by ring
      _ = ((Nat.descFactorial (min x q) 2 : ℝ) + (min x q : ℝ)) -
            2 * truncPoissonMean μ q * (min x q : ℝ) + (truncPoissonMean μ q) ^ 2 := by
          rw [hdesc]
  rw [truncPoissonVar_def]
  simp_rw [hsq_term]
  rw [integral_add _ hint_c,
    integral_sub _ (hint1.const_mul _),
    integral_add hint2 hint1,
    integral_const_mul, integral_const]
  · have hmean : ∫ x : ℕ, (min x q : ℝ) ∂poissonMeasure μ = truncPoissonMean μ q := by
      rw [truncPoissonMean_def, truncPoissonFallingMoment_def]
      simp
    simp only [probReal_univ, one_smul, truncPoissonSecondFalling_def, truncPoissonMean_def,
      truncPoissonFallingMoment_def] at hmean ⊢
    rw [hmean]
    ring
  · exact hint2.add hint1
  · exact (hint2.add hint1).sub (hint1.const_mul _)

/-- Small-rate limit `lim_{μ → 0⁺} 𝔼[X_q^{(k)}] / μ^k = 1` for `k ≤ q` and `X ~ Poisson(μ)`. -/
theorem tendsto_truncPoissonFallingMoment_div_pow_nhdsGT_zero {q k : ℕ} (hkq : k ≤ q) :
    Tendsto (fun μ : ℝ ↦ truncPoissonFallingMoment μ.toNNReal q k / μ ^ k) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun μ : ℝ ↦ 1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ)
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun μ : ℝ ↦ 1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ) :=
      continuous_const.sub (TauCeti.continuous_regularizedGamma _)
    have h0 : 1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) 0 = 1 := by
      rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero]
    convert (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact h0.symm
  have h2 : Tendsto
      (fun μ : ℝ ↦ (Nat.descFactorial q k : ℝ) *
        (TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ / μ ^ k))
      (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun μ : ℝ ↦ μ ^ (q + 1 - k) / Real.Gamma ((q + 1 : ℕ) : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun μ : ℝ ↦ μ ^ (q + 1 - k)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (by omega : q + 1 - k ≠ 0)] using
          ((continuous_pow (q + 1 - k)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hpow.div_const (Real.Gamma ((q + 1 : ℕ) : ℝ))
    have hdiv : Tendsto (fun μ : ℝ ↦ TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ / μ ^ k)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        exact div_nonneg (TauCeti.regularizedGamma_nonneg _ _) (pow_nonneg hμ.out.le k)
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        have hμ0 : 0 < μ := hμ.out
        have hGamma : 0 < Real.Gamma ((q + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
        rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hμ0.le]
        have hint_le : ∫ t in (0 : ℝ)..μ, t ^ (((q + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) ≤
            ∫ _ in (0 : ℝ)..μ, μ ^ q := by
          refine intervalIntegral.integral_mono_on hμ0.le
            (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by push_cast; linarith) 0 μ)
            intervalIntegrable_const fun t ht ↦ ?_
          have hsub : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
          rw [hsub, Real.rpow_natCast]
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          calc t ^ q * Real.exp (-t) ≤ t ^ q * 1 :=
                mul_le_mul_of_nonneg_left hexp (pow_nonneg ht.1 q)
            _ = t ^ q := mul_one _
            _ ≤ μ ^ q := pow_le_pow_left₀ ht.1 ht.2 q
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
        have hpow_eq : μ ^ (q + 1 - k) = μ * μ ^ q / μ ^ k := by
          rw [← pow_succ', div_eq_mul_inv, pow_sub₀ _ hμ0.ne' (by omega : k ≤ q + 1)]
        rw [hpow_eq, div_div, div_le_div_iff₀ (mul_pos hGamma (pow_pos hμ0 k)) hGamma]
        calc (∫ t in (0 : ℝ)..μ, t ^ (((q + 1 : ℕ) : ℝ) - 1) * Real.exp (-t)) * Real.Gamma _
            ≤ (μ * μ ^ q) * Real.Gamma _ := mul_le_mul_of_nonneg_right hint_le hGamma.le
          _ ≤ μ * μ ^ q / μ ^ k * (Real.Gamma _ * μ ^ k) := by field_simp [hμ0.ne']; rfl
    simpa only [mul_zero] using hdiv.const_mul (Nat.descFactorial q k : ℝ)
  have hsum : Tendsto
      (fun μ : ℝ ↦ (1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ) +
        (Nat.descFactorial q k : ℝ) *
          (TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ / μ ^ k))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hμ0 : 0 < μ := hμ.out
  rw [truncPoissonFallingMoment_eq_regularizedGamma μ.toNNReal hkq, Real.coe_toNNReal _ hμ0.le]
  field_simp [hμ0.ne']

private lemma tendsto_finset_sum_zero {s : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 0)) :
    Tendsto (fun μ : ℝ ↦ ∑ j ∈ s, f j μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Large-rate limit `lim_{μ → ∞} 𝔼[X_q^{(k)}] = q^{(k)}` for `k ≤ q` and `X ~ Poisson(μ)`. -/
theorem tendsto_truncPoissonFallingMoment_atTop {q k : ℕ} (hkq : k ≤ q) :
    Tendsto (fun μ : ℝ ↦ truncPoissonFallingMoment μ.toNNReal q k) atTop
      (𝓝 (Nat.descFactorial q k : ℝ)) := by
  have hs2 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have h1 : Tendsto (fun μ : ℝ ↦ μ ^ k * (1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ))
      atTop (𝓝 0) := by
    have hpoly : Tendsto (fun μ : ℝ ↦
        μ ^ k * (Real.exp (-μ) *
          ∑ j ∈ Finset.range (q - k + 1), μ ^ j / (Nat.factorial j : ℝ))) atTop (𝓝 0) := by
      have hsum : Tendsto (fun μ : ℝ ↦
          ∑ j ∈ Finset.range (q - k + 1),
            (μ ^ (k + j) * Real.exp (-μ)) / (Nat.factorial j : ℝ)) atTop (𝓝 0) :=
        tendsto_finset_sum_zero fun j _ ↦ by
          simpa only [zero_div] using
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + j)).div_const (Nat.factorial j : ℝ)
      refine hsum.congr fun μ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    refine hpoly.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ hμ
    rw [TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero _) hμ]
    ring
  have h2 : Tendsto
      (fun μ : ℝ ↦ (Nat.descFactorial q k : ℝ) * TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ)
      atTop (𝓝 (Nat.descFactorial q k : ℝ)) := by
    simpa using (TauCeti.tendsto_regularizedGamma_atTop hs2).const_mul (Nat.descFactorial q k : ℝ)
  have htot : Tendsto
      (fun μ : ℝ ↦ μ ^ k * (1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ) +
        (Nat.descFactorial q k : ℝ) * TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ)
      atTop (𝓝 (Nat.descFactorial q k : ℝ)) := by
    simpa using h1.add h2
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ hμ
  rw [truncPoissonFallingMoment_eq_regularizedGamma μ.toNNReal hkq, Real.coe_toNNReal _ hμ]

/-! ### Lemma 3 (`lem:key`): Gamma Representation and Derivative -/

private lemma measureReal_gammaMeasure_eq_setIntegral (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (gammaMeasure a r).real s = ∫ v in s, gammaPDFReal a r v := by
  rw [measureReal_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal a r,
    withDensity_apply _ hs]
  symm
  refine integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v ↦ ?_) ?_
  · exact ProbabilityTheory.gammaPDFReal_nonneg ha hr v
  · exact (ProbabilityTheory.stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable

/-- Gamma representation of truncated Poisson falling moments: for `X ~ Poisson(μ)` and
`V_{q-k+1} ~ Gamma(q - k + 1, 1)` with `1 ≤ k ≤ q`,
`𝔼[X_q^{(k)}] = 𝔼[min(V_{q-k+1}^k, μ^k)]`. -/
theorem lem_key_gamma (μ : ℝ≥0) {q k : ℕ} (hk : 1 ≤ k) (hkq : k ≤ q) :
    truncPoissonFallingMoment μ q k =
      ∫ v : ℝ, min (v ^ k) ((μ : ℝ) ^ k) ∂gammaMeasure ((q - k + 1 : ℕ) : ℝ) 1 := by
  have ha : (0 : ℝ) < ((q - k + 1 : ℕ) : ℝ) := by positivity
  have ha' : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hpdf_int : Integrable (gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1) := by
    have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha zero_lt_one
    have h1 := (TauCeti.Probability.integrable_gammaMeasure_iff ha zero_lt_one).mp
      (integrable_const (1 : ℝ))
    simpa only [smul_eq_mul, mul_one] using h1
  have hf_int : IntegrableOn
      (fun v : ℝ ↦ gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k))
      (Set.Ioi 0) := by
    refine (hpdf_int.integrableOn.bdd_mul (c := (μ : ℝ) ^ k)
      ((continuous_pow k).min continuous_const).aestronglyMeasurable ?_).congr
      (Eventually.of_forall fun v ↦ mul_comm _ _)
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun v (hv : 0 < v) ↦ ?_
    rw [Real.norm_of_nonneg (le_min (pow_nonneg hv.le k) (pow_nonneg μ.coe_nonneg k))]
    exact min_le_right _ _
  rw [TauCeti.Probability.integral_gammaMeasure_eq ha zero_lt_one]
  simp only [smul_eq_mul]
  have huniv : ∫ v : ℝ, gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k) =
      ∫ v in Set.Ioi 0,
        gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
    · have h0 : ∫ v in Set.Iic (0 : ℝ),
          gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun v (hv : v ≤ 0) ↦ ?_
        rcases lt_or_eq_of_le hv with hv0 | rfl
        · have h1 : gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v = 0 := by
            simp [gammaPDFReal, not_le.mpr hv0]
          rw [h1, zero_mul]
        · rw [zero_pow (by omega : k ≠ 0), min_eq_left (pow_nonneg μ.coe_nonneg k), mul_zero]
      rw [h0, zero_add]
    · refine IntegrableOn.congr_fun (f := fun _ : ℝ ↦ (0 : ℝ)) integrableOn_zero
        (fun v (hv : v ≤ 0) ↦ ?_) measurableSet_Iic
      rcases lt_or_eq_of_le hv with hv0 | rfl
      · have h1 : gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v = 0 := by
          simp [gammaPDFReal, not_le.mpr hv0]
        rw [h1, zero_mul]
      · simp [zero_pow (by omega : k ≠ 0)]
    · exact hf_int
  rw [huniv, ← Set.Ioc_union_Ioi_eq_Ioi μ.coe_nonneg,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi μ.coe_nonneg))]
  have hleft : ∫ v in Set.Ioc 0 (μ : ℝ),
      gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k) =
      (Nat.descFactorial q k : ℝ) * TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) μ := by
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k))
        (fun v : ℝ ↦ (Nat.descFactorial q k : ℝ) * gammaPDFReal ((q + 1 : ℕ) : ℝ) 1 v)
        (Set.Ioc 0 (μ : ℝ)) := by
      intro v hv
      dsimp only
      have hmin : min (v ^ k) ((μ : ℝ) ^ k) = v ^ k :=
        min_eq_left (pow_le_pow_left₀ hv.1.le hv.2 k)
      rw [hmin,
        TauCeti.Probability.gammaPDFReal_of_nonneg hv.1.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hv.1.le]
      have hsub1 : ((q - k + 1 : ℕ) : ℝ) - 1 = ((q - k : ℕ) : ℝ) := by push_cast; ring
      have hsub2 : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
      rw [hsub1, hsub2, Real.rpow_natCast, Real.rpow_natCast]
      have hG1 : Real.Gamma ((q - k + 1 : ℕ) : ℝ) = (Nat.factorial (q - k) : ℝ) := by
        push_cast
        exact Real.Gamma_nat_eq_factorial (q - k)
      have hG2 : Real.Gamma ((q + 1 : ℕ) : ℝ) = (Nat.factorial q : ℝ) := by
        push_cast
        exact Real.Gamma_nat_eq_factorial q
      rw [hG1, hG2]
      have hfac : (Nat.factorial q : ℝ) =
          (Nat.factorial (q - k) : ℝ) * (Nat.descFactorial q k : ℝ) := by
        exact_mod_cast (Nat.factorial_mul_descFactorial hkq).symm
      have hdesc_ne : (Nat.descFactorial q k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hkq))
      have hfac_ne : (Nat.factorial (q - k) : ℝ) ≠ 0 := by positivity
      have hpow : v ^ q = v ^ (q - k) * v ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkq]
      rw [Real.rpow_natCast, Real.rpow_natCast, hfac, hpow]
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      ← measureReal_gammaMeasure_eq_setIntegral _ _ ha' zero_lt_one measurableSet_Ioc,
      TauCeti.Probability.measureReal_Ioc_gammaMeasure ha' zero_lt_one μ.coe_nonneg]
    simp [TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
  have hright : ∫ v in Set.Ioi (μ : ℝ),
      gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k) =
      (μ : ℝ) ^ k * (1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) μ) := by
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v * min (v ^ k) ((μ : ℝ) ^ k))
        (fun v : ℝ ↦ (μ : ℝ) ^ k * gammaPDFReal ((q - k + 1 : ℕ) : ℝ) 1 v)
        (Set.Ioi (μ : ℝ)) := by
      intro v hv
      dsimp only
      have hmin : min (v ^ k) ((μ : ℝ) ^ k) = (μ : ℝ) ^ k :=
        min_eq_right (pow_le_pow_left₀ μ.coe_nonneg (le_of_lt hv) k)
      rw [hmin, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      ← measureReal_gammaMeasure_eq_setIntegral _ _ ha zero_lt_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure ha zero_lt_one (μ : ℝ), one_mul]
  rw [hleft, hright, add_comm, truncPoissonFallingMoment_eq_regularizedGamma μ hkq]

/-- Derivative formula for truncated Poisson falling moments: for `μ > 0` and `k ≤ q`,
`d/dμ 𝔼[X_q^{(k)}] = k μ^{k-1} P(X ≤ q - k)` where `X ~ Poisson(μ)`. -/
theorem lem_key_hasDerivAt {μ : ℝ} (hμ : 0 < μ) {q k : ℕ} (hkq : k ≤ q) :
    HasDerivAt (fun x : ℝ ↦ truncPoissonFallingMoment x.toNNReal q k)
      ((k : ℝ) * μ ^ (k - 1) * (poissonMeasure μ.toNNReal).real {x | x ≤ q - k}) μ := by
  have hs1 : (0 : ℝ) < ((q - k + 1 : ℕ) : ℝ) := by positivity
  have hs2 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * μ ^ (k - 1)) μ :=
    hasDerivAt_pow k μ
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) x)
      (-(μ ^ (((q - k + 1 : ℕ) : ℝ) - 1) * Real.exp (-μ) /
        Real.Gamma ((q - k + 1 : ℕ) : ℝ))) μ :=
    (TauCeti.hasDerivAt_regularizedGamma hs1 hμ).const_sub 1
  have hd3 : HasDerivAt
      (fun x : ℝ ↦ (Nat.descFactorial q k : ℝ) * TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) x)
      ((Nat.descFactorial q k : ℝ) *
        (μ ^ (((q + 1 : ℕ) : ℝ) - 1) * Real.exp (-μ) / Real.Gamma ((q + 1 : ℕ) : ℝ))) μ :=
    (TauCeti.hasDerivAt_regularizedGamma hs2 hμ).const_mul (Nat.descFactorial q k : ℝ)
  have hprod := hd1.mul hd2
  have htot := hprod.add hd3
  have heq : (fun x : ℝ ↦ truncPoissonFallingMoment x.toNNReal q k) =ᶠ[𝓝 μ]
      fun x : ℝ ↦ x ^ k * (1 - TauCeti.regularizedGamma ((q - k + 1 : ℕ) : ℝ) x) +
        (Nat.descFactorial q k : ℝ) * TauCeti.regularizedGamma ((q + 1 : ℕ) : ℝ) x := by
    filter_upwards [Ioi_mem_nhds hμ] with x hx
    rw [truncPoissonFallingMoment_eq_regularizedGamma x.toNNReal hkq, Real.coe_toNNReal _ hx.le]
  refine (htot.congr_of_eventuallyEq heq).congr_deriv ?_
  have hsub1 : ((q - k + 1 : ℕ) : ℝ) - 1 = ((q - k : ℕ) : ℝ) := by push_cast; ring
  have hsub2 : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
  rw [hsub1, hsub2, Real.rpow_natCast, Real.rpow_natCast]
  have hG1 : Real.Gamma ((q - k + 1 : ℕ) : ℝ) = (Nat.factorial (q - k) : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial (q - k)
  have hG2 : Real.Gamma ((q + 1 : ℕ) : ℝ) = (Nat.factorial q : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial q
  rw [hG1, hG2]
  have hfac : (Nat.factorial q : ℝ) =
      (Nat.factorial (q - k) : ℝ) * (Nat.descFactorial q k : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hkq).symm
  have hdesc_ne : (Nat.descFactorial q k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hkq))
  have hfac_ne : (Nat.factorial (q - k) : ℝ) ≠ 0 := by positivity
  have hpow : μ ^ q = μ ^ k * μ ^ (q - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkq]
  have hIic : ({x : ℕ | x ≤ q - k} : Set ℕ) = Set.Iic (q - k) := rfl
  rw [hIic, TauCeti.Probability.poissonMeasure_real_Iic, Real.coe_toNNReal _ hμ.le]
  push_cast
  rw [hfac, hpow]
  field_simp
  ring

/-- Derivative of `μ ↦ 𝔼[X_q^{(k)}]` at `μ > 0` for `k ≤ q` and `X ~ Poisson(μ)`. -/
theorem lem_key_deriv {μ : ℝ} (hμ : 0 < μ) {q k : ℕ} (hkq : k ≤ q) :
    deriv (fun x : ℝ ↦ truncPoissonFallingMoment x.toNNReal q k) μ =
      (k : ℝ) * μ ^ (k - 1) * (poissonMeasure μ.toNNReal).real {x | x ≤ q - k} :=
  (lem_key_hasDerivAt hμ hkq).deriv

/-! ### Lemma 4 (`lem:useful1`) and Remark 12 (`rem: variance`) -/

private lemma poisson_rec_step (μ : ℝ≥0) (n : ℕ) :
    (μ : ℝ) * (poissonMeasure μ).real {n} = (n + 1 : ℝ) * (poissonMeasure μ).real {n + 1} := by
  rw [poissonMeasure_real_singleton_eq, poissonMeasure_real_singleton_eq, Nat.factorial_succ]
  push_cast
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

private lemma poisson_Iic_sub_mul_Iic_pred_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    0 < ((q : ℝ) - 1) * (poissonMeasure μ).real {x | x ≤ q - 1} -
      (μ : ℝ) * (poissonMeasure μ).real {x | x ≤ q - 2} := by
  have h1 : (poissonMeasure μ).real {x | x ≤ q - 1} =
      ∑ n ∈ Finset.range q, (poissonMeasure μ).real {n} := by
    have hIic : ({x : ℕ | x ≤ q - 1} : Set ℕ) = Set.Iic (q - 1) := rfl
    have hsub : q - 1 + 1 = q := by omega
    rw [hIic, TauCeti.Probability.poissonMeasure_real_Iic,
      ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton, hsub]
  have h2 : (μ : ℝ) * (poissonMeasure μ).real {x | x ≤ q - 2} =
      ∑ n ∈ Finset.range q, (n : ℝ) * (poissonMeasure μ).real {n} := by
    have hIic : ({x : ℕ | x ≤ q - 2} : Set ℕ) = Set.Iic (q - 2) := rfl
    have hsub : q - 2 + 1 = q - 1 := by omega
    rw [hIic, TauCeti.Probability.poissonMeasure_real_Iic,
      ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton, hsub, Finset.mul_sum]
    have hshift : ∑ n ∈ Finset.range (q - 1), (μ : ℝ) * (poissonMeasure μ).real {n} =
        ∑ n ∈ Finset.range (q - 1), ((n + 1 : ℝ) * (poissonMeasure μ).real {n + 1}) :=
      Finset.sum_congr rfl fun n _ ↦ poisson_rec_step μ n
    rw [hshift]
    have hq_eq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [hq_eq, Finset.sum_range_succ']
    simp
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hq_eq : q = (q - 1) + 1 := by omega
  conv_rhs => rw [hq_eq, Finset.sum_range_succ']
  rw [← hq_eq]
  have h0 : 0 < ((q : ℝ) - 1) * (poissonMeasure μ).real {0} -
      (0 : ℝ) * (poissonMeasure μ).real {0} := by
    rw [zero_mul, sub_zero, poissonMeasure_real_singleton_eq]
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    positivity
  have hrest : 0 ≤ ∑ x ∈ Finset.range (q - 1),
      (((q : ℝ) - 1) * (poissonMeasure μ).real {x + 1} -
        ((x + 1 : ℕ) : ℝ) * (poissonMeasure μ).real {x + 1}) := by
    refine Finset.sum_nonneg fun x hx ↦ ?_
    have hxq : x < q - 1 := Finset.mem_range.mp hx
    have hle : ((x + 1 : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
      have : x + 1 ≤ q - 1 := by omega
      have hcast : ((x + 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at hcast
      push_cast at hcast ⊢
      linarith
    nlinarith [measureReal_nonneg (μ := poissonMeasure μ) (s := {x + 1})]
  simp only [Nat.cast_zero]
  linarith

private lemma hasDerivAt_useful1_ratio {μ : ℝ} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    HasDerivAt
      (fun x : ℝ ↦
        (truncPoissonMean x.toNNReal q) ^ 2 / truncPoissonSecondFalling x.toNNReal q)
      (2 * (q : ℝ) * truncPoissonMean μ.toNNReal q *
        (poissonMeasure μ.toNNReal).real {x | q + 1 ≤ x} *
        (((q : ℝ) - 1) * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 1} -
          μ * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 2}) /
        (truncPoissonSecondFalling μ.toNNReal q) ^ 2) μ := by
  have hμ₀ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
  have hE2_ne : truncPoissonSecondFalling μ.toNNReal q ≠ 0 :=
    (truncPoissonSecondFalling_pos hμ₀ hq).ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ (truncPoissonMean x.toNNReal q) ^ 2)
      (2 * truncPoissonMean μ.toNNReal q *
        ((poissonMeasure μ.toNNReal).real {x | x ≤ q - 1})) μ := by
    have h := (lem_key_hasDerivAt hμ (q := q) (k := 1) (by omega)).fun_pow 2
    simp only [← truncPoissonMean_def] at h
    refine h.congr_deriv ?_
    norm_num
  have hd2 : HasDerivAt (fun x : ℝ ↦ truncPoissonSecondFalling x.toNNReal q)
      (2 * μ * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 2}) μ := by
    have h := lem_key_hasDerivAt hμ (q := q) (k := 2) hq
    simp only [← truncPoissonSecondFalling_def] at h
    refine h.congr_deriv ?_
    norm_num
  refine (hd1.div hd2 hE2_ne).congr_deriv ?_
  have hE1 : truncPoissonMean μ.toNNReal q =
      (q : ℝ) * (poissonMeasure μ.toNNReal).real {x | q + 1 ≤ x} +
        μ * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 1} := by
    rw [truncPoissonMean_eq μ.toNNReal (by omega), Real.coe_toNNReal _ hμ.le]
  have hE2 : truncPoissonSecondFalling μ.toNNReal q =
      (q : ℝ) * ((q : ℝ) - 1) * (poissonMeasure μ.toNNReal).real {x | q + 1 ≤ x} +
        μ ^ 2 * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 2} := by
    rw [truncPoissonSecondFalling_eq μ.toNNReal hq, Real.coe_toNNReal _ hμ.le]
  congr 1
  rw [hE1, hE2]
  ring

/-- Strict monotonicity of the second-moment ratio: for `2 ≤ q`, the function
`μ ↦ 𝔼[X_q]^2 / 𝔼[X_q^{(2)}]` is strictly increasing on `(0, ∞)`. -/
theorem lem_useful1_strictMono {q : ℕ} (hq : 2 ≤ q) :
    StrictMonoOn
      (fun μ : ℝ ↦
        (truncPoissonMean μ.toNNReal q) ^ 2 / truncPoissonSecondFalling μ.toNNReal q)
      (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_)
  · exact (hasDerivAt_useful1_ratio hμ hq).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hμ
    rw [(hasDerivAt_useful1_ratio hμ hq).deriv]
    have hμ₀ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    have hE1 : 0 < truncPoissonMean μ.toNNReal q := truncPoissonMean_pos hμ₀ (by omega)
    have hE2 : 0 < truncPoissonSecondFalling μ.toNNReal q := truncPoissonSecondFalling_pos hμ₀ hq
    have hPT : 0 < (poissonMeasure μ.toNNReal).real {x | q + 1 ≤ x} := by
      have hset : ({x : ℕ | q + 1 ≤ x} : Set ℕ) = {x : ℕ | q < x} := by
        ext x
        simp only [mem_ofPred_eq]
        omega
      rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma,
        Real.coe_toNNReal _ hμ.le]
      exact TauCeti.regularizedGamma_pos (by positivity) hμ
    have hdiff := poisson_Iic_sub_mul_Iic_pred_pos hμ₀ hq
    rw [Real.coe_toNNReal _ hμ.le] at hdiff
    positivity

/-- Strict second-moment inequality `𝔼[X_q^{(2)}] < 𝔼[X_q]^2` for `1 ≤ q` and `μ > 0`. -/
theorem lem_useful1_lt {q : ℕ} (hq : 1 ≤ q) {μ : ℝ≥0} (hμ : 0 < μ) :
    truncPoissonSecondFalling μ q < (truncPoissonMean μ q) ^ 2 := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hzero : truncPoissonSecondFalling μ 1 = 0 := by
      rw [truncPoissonSecondFalling_def, truncPoissonFallingMoment_def]
      simp
    rw [hzero]
    exact pow_pos (truncPoissonMean_pos hμ le_rfl) 2
  · have hq2' : 2 ≤ q := hq2
    let f : ℝ → ℝ := fun x ↦
      (truncPoissonMean x.toNNReal q) ^ 2 / truncPoissonSecondFalling x.toNNReal q
    have hlim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun x : ℝ ↦ (truncPoissonMean x.toNNReal q / x) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        simpa only [truncPoissonMean_def, pow_one, one_pow] using
          (tendsto_truncPoissonFallingMoment_div_pow_nhdsGT_zero (q := q) (k := 1) hq).pow 2
      have hden : Tendsto (fun x : ℝ ↦ truncPoissonSecondFalling x.toNNReal q / x ^ 2)
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [truncPoissonSecondFalling_def] using
          tendsto_truncPoissonFallingMoment_div_pow_nhdsGT_zero (q := q) (k := 2) hq2'
      have hdiv : Tendsto
          ((fun x : ℝ ↦ (truncPoissonMean x.toNNReal q / x) ^ 2) /
            (fun x : ℝ ↦ truncPoissonSecondFalling x.toNNReal q / x ^ 2))
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [one_div, inv_one] using hnum.div hden one_ne_zero
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx.out.ne'
      dsimp only [f, Pi.div_apply]
      field_simp [hx0]
    have hmono := lem_useful1_strictMono hq2'
    have hμr : (0 : ℝ) < μ := hμ
    have hhalf_pos : 0 < (μ : ℝ) / 2 := half_pos hμr
    have h1_le : 1 ≤ f ((μ : ℝ) / 2) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with x hx
      exact (hmono hx.1 hhalf_pos hx.2).le
    have h1_lt : 1 < f (μ : ℝ) :=
      lt_of_le_of_lt h1_le (hmono hhalf_pos hμr (half_lt_self hμr))
    dsimp only [f] at h1_lt
    rw [Real.toNNReal_coe, one_lt_div (truncPoissonSecondFalling_pos hμ hq2')] at h1_lt
    exact h1_lt

/-- Sub-Poissonian variance: for `1 ≤ q` and `μ > 0`, the variance of the truncated Poisson
variable `X_q = min(X, q)` satisfies `Var(X_q) < 𝔼[X_q]`. -/
theorem truncPoissonVar_lt_mean {q : ℕ} (hq : 1 ≤ q) {μ : ℝ≥0} (hμ : 0 < μ) :
    truncPoissonVar μ q < truncPoissonMean μ q := by
  rw [truncPoissonVar_eq_secondFalling]
  linarith [lem_useful1_lt hq hμ]

end

end Papers.arxiv_2012_02392
