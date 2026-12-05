module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudheesh Kattumannil, "A new goodness of
   fit test for normal distribution based on Stein's characterization", arXiv:2001.07932 (v4),
   https://arxiv.org/abs/2001.07932 (source Skk_22_November_2023.tex). Original paper copyright
   (c) 2020-2023 Sudheesh Kattumannil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2001_07932.Defs
public import Papers.arxiv_2001_07932.Characterization
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.Gaussian.Basic

import PaperLib.Statistics.Asymptotic.UStatisticWLLN
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Theory for `arXiv:2001.07932v4` (Theorem 2 and Corollaries 1–2)

Formalizes the asymptotic theory of Section 2 (Theorem 2, Corollaries 1–2, and Equations (6)–(10))
of Sudheesh K. Kattumannil, *A new goodness of fit test for normal distribution based on Stein's
characterization* (`arXiv:2001.07932v4`, `Skk_22_November_2023.tex`), inside
`namespace Papers.arxiv_2001_07932` and under standard Lean axioms. The file name
`AsymptoticsAndJel.lean` is retained for package-layout compatibility with earlier revisions;
jackknife empirical likelihood was removed by the author in v4 of the manuscript.

## Main results

* `steinUStatOne_tendstoInProbability`, `unbiasedSampleVariance_tendstoInProbability`,
  `steinDeltaHat_tendstoInProbability`: weak consistency of $\widehat{\Delta}_1$, $S^2$, and the
  scale-invariant test statistic $\widehat{\Delta}$ under atomless $L^2(\mu)$ laws with
  $\sigma^2 > 0$.
* `eq_8_cond_exp_min_sq`, `eq_9_cond_exp_mul`, `eq_9_cond_exp_mul_of_mean_zero`,
  `refute_eq_9_nonzero_mean`, `uStatProj1_steinKernel_eq`, `steinSigmaOneSq_eq_variance_formula`,
  `steinSigmaOneSq_eq_steinVarFormula_of_mean_zero`, `theorem_2_general`, `theorem_2`:
  conditional projection identities (Equations (6)–(9)), formal counterexample showing Equation (9)
  requires $\mathbb{E}[X] = 0$, and asymptotic normality of
  $\sqrt{n}(\widehat{\Delta}_1 - \Delta_1)$ (Theorem 2) under explicit $L^4$ regularity.
* `uStatMean_steinEffectiveKernel_eq_zero`, `steinDeltaHat_sub_steinDeparture_eq`,
  `corollary_1_repaired`, `corollary_2_repaired`: exact repaired asymptotic normality of
  $\sqrt{n}(\widehat{\Delta} - \Delta(F))$ via the combined degree-$2$ U-statistic kernel
  `steinEffectiveKernel μ`, with non-degenerate positive limit variance `steinTrueAsympVar` under
  every $N(0, \sigma^2)$ ($\sigma^2 > 0$).
* `steinClaimedNullVar_eq_steinTrueAsympVar_add_half`,
  `steinClaimedAsympVar_eq_steinTrueAsympVar_add_half`, `refute_corollary_2`,
  `refute_corollary_1`: exact variance discrepancy $+1/2$ and formal refutations of the asymptotic
  variances $\sigma_1^2 / \sigma^4$ and $\sigma_0^2$ claimed in Corollaries 1 and 2 (Equation (10))
  for every $N(0, \sigma^2)$ with $\sigma^2 > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2001_07932

/-! ### 1. Weak Consistency of `steinUStatOne`, `unbiasedSampleVariance`, and `steinDeltaHat` -/

section Consistency

/-- Weak consistency of the degree-$2$ U-statistic `steinUStatOne` for `steinDeltaOne μ` under
product measures `μ^{\otimes n}` whenever `μ` is atomless and square-integrable. -/
theorem steinUStatOne_tendstoInProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ≤ |steinUStatOne x - steinDeltaOne μ|})
      atTop (𝓝 0) := by
  have hint := integrable_steinKernel_of_memLp_two h2
  simpa only [steinUStatOne_apply, steinDeltaOne_def] using
    ProbabilityTheory.tendsto_measureReal_abs_orderedUStatistic_sub_ge
      μ isSymmetricKernel_steinKernel hint hε

/-- Weak consistency of the Bessel-corrected sample variance `unbiasedSampleVariance` for
`Var[id; μ]` under product measures `μ^{\otimes n}` whenever `μ` is atomless and `L^2`. -/
theorem unbiasedSampleVariance_tendstoInProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ≤ |ProbabilityTheory.unbiasedSampleVariance x - Var[id; μ]|})
      atTop (𝓝 0) := by
  have hint := integrable_varianceKernel_of_memLp_two h2
  have hlim := ProbabilityTheory.tendsto_measureReal_abs_orderedUStatistic_sub_ge
    μ isSymmetricKernel_varianceKernel hint hε
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, uStatMean_varianceKernel_eq_variance h2,
    unbiasedSampleVariance_eq_orderedUStatistic (by simpa using hn) x]

/-- Weak consistency of the scale-invariant Stein test statistic `steinDeltaHat` for
`steinDeparture μ` under atomless square-integrable laws with `0 < Var[id; μ]`. -/
theorem steinDeltaHat_tendstoInProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hv : 0 < Var[id; μ])
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ≤ |steinDeltaHat x - steinDeparture μ|})
      atTop (𝓝 0) := by
  set v : ℝ := Var[id; μ]
  set Δ₁ : ℝ := steinDeltaOne μ
  let δU : ℝ := ε * v / 2
  let δS : ℝ := min (v / 2) (ε * v ^ 2 / (2 * (|Δ₁| + 1)))
  have hδU : 0 < δU := by positivity
  have hδS : 0 < δS := lt_min (half_pos hv) (by positivity)
  have hU := steinUStatOne_tendstoInProbability μ h2 hδU
  have hS := unbiasedSampleVariance_tendstoInProbability μ h2 hδS
  have hsum : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ μ).real {x : Fin n → ℝ | δU ≤ |steinUStatOne x - Δ₁|} +
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | δS ≤ |ProbabilityTheory.unbiasedSampleVariance x - v|})
      atTop (𝓝 0) := by
    simpa only [add_zero] using hU.add hS
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {x : Fin n → ℝ | ε ≤ |steinDeltaHat x - steinDeparture μ|} ⊆
      {x : Fin n → ℝ | δU ≤ |steinUStatOne x - Δ₁|} ∪
      {x : Fin n → ℝ | δS ≤ |ProbabilityTheory.unbiasedSampleVariance x - v|} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hx
    obtain ⟨hUx, hSx⟩ := hnot
    set U := steinUStatOne x
    set S := ProbabilityTheory.unbiasedSampleVariance x
    have hSv2 : |S - v| < v / 2 := lt_of_lt_of_le hSx (min_le_left _ _)
    have hSpos : v / 2 < S := by linarith [(abs_lt.mp hSv2).1]
    have hS0 : 0 < S := lt_trans (half_pos hv) hSpos
    have hdiff : steinDeltaHat x - steinDeparture μ =
        (v * (U - Δ₁) - Δ₁ * (S - v)) / (2 * S * v) := by
      have hS_ne : ProbabilityTheory.unbiasedSampleVariance x ≠ 0 := hS0.ne'
      have hv_ne : Var[id; μ] ≠ 0 := hv.ne'
      dsimp only [U, S, v, Δ₁]
      rw [steinDeltaHat_apply, steinDeparture_def]
      field_simp [hS_ne, hv_ne]
      ring
    have hnum : |v * (U - Δ₁) - Δ₁ * (S - v)| ≤ v * |U - Δ₁| + |Δ₁| * |S - v| := by
      calc |v * (U - Δ₁) - Δ₁ * (S - v)|
          ≤ |v * (U - Δ₁)| + |Δ₁ * (S - v)| := abs_sub _ _
        _ = v * |U - Δ₁| + |Δ₁| * |S - v| := by
            rw [abs_mul, abs_mul, abs_of_pos hv]
    have hden_ge : v ^ 2 < 2 * S * v := by nlinarith
    have hden_pos : 0 < 2 * S * v := by positivity
    have h1 : v * |U - Δ₁| < ε * v ^ 2 / 2 := by
      have : v * |U - Δ₁| < v * δU := mul_lt_mul_of_pos_left hUx hv
      dsimp only [δU] at this
      linarith
    have h2' : |Δ₁| * |S - v| < ε * v ^ 2 / 2 := by
      have hSbound : |S - v| < ε * v ^ 2 / (2 * (|Δ₁| + 1)) :=
        lt_of_lt_of_le hSx (min_le_right _ _)
      have hle : |Δ₁| * |S - v| ≤ (|Δ₁| + 1) * |S - v| := by
        nlinarith [abs_nonneg (S - v)]
      have hlt : (|Δ₁| + 1) * |S - v| < (|Δ₁| + 1) * (ε * v ^ 2 / (2 * (|Δ₁| + 1))) :=
        mul_lt_mul_of_pos_left hSbound (by positivity)
      have hsimp : (|Δ₁| + 1) * (ε * v ^ 2 / (2 * (|Δ₁| + 1))) = ε * v ^ 2 / 2 := by
        have hne : |Δ₁| + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have habs_lt : |steinDeltaHat x - steinDeparture μ| < ε := by
      rw [hdiff, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end Consistency

/-! ### 2. Theorem 2 and Equations (6)–(9): Asymptotic Normality of `steinUStatOne` -/

section Theorem2

private lemma integrable_min_sq_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ min x y ^ 2) μ := by
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  refine ((integrable_const (x ^ 2)).add hsq).mono'
    ((continuous_const.min continuous_id).pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  rcases le_total x y with h | h
  · rw [min_eq_left h]; linarith [sq_nonneg y]
  · rw [min_eq_right h]; linarith [sq_nonneg x]

/-- **Equation (8)**: conditional second-moment identity for the minimum
`∫ y, min x y ^ 2 ∂μ = x ^ 2 * (1 - cdf μ x) + ∫ y in Set.Iic x, y ^ 2 ∂μ`
(Section 2, line 161). -/
theorem eq_8_cond_exp_min_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (x : ℝ) :
    ∫ y : ℝ, min x y ^ 2 ∂μ =
      x ^ 2 * (1 - ProbabilityTheory.cdf μ x) + ∫ y in Set.Iic x, y ^ 2 ∂μ := by
  have hint : Integrable (fun y : ℝ ↦ min x y ^ 2) μ := integrable_min_sq_const_mul h2 x
  have hsplit := (integral_add_compl (s := Set.Iic x) measurableSet_Iic hint).symm
  have hIic : ∫ y in Set.Iic x, min x y ^ 2 ∂μ = ∫ y in Set.Iic x, y ^ 2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
    rw [min_eq_right hy]
  have hIic_c : ∫ y in (Set.Iic x)ᶜ, min x y ^ 2 ∂μ =
      x ^ 2 * (1 - ProbabilityTheory.cdf μ x) := by
    have hcon : ∫ y in (Set.Iic x)ᶜ, min x y ^ 2 ∂μ = ∫ _y in (Set.Iic x)ᶜ, x ^ 2 ∂μ := by
      refine setIntegral_congr_fun measurableSet_Iic.compl fun y hy ↦ ?_
      rw [min_eq_left (lt_of_not_ge hy).le]
    rw [hcon, setIntegral_const, smul_eq_mul, measureReal_compl measurableSet_Iic,
      probReal_univ, cdf_eq_real, mul_comm]
  rw [hsplit, hIic, hIic_c, add_comm]

/-- Conditional cross-product expectation identity `∫ y, x * y ∂μ = x * ∫ y, y ∂μ`. -/
theorem eq_9_cond_exp_mul (μ : Measure ℝ) (x : ℝ) :
    ∫ y : ℝ, x * y ∂μ = x * ∫ y : ℝ, y ∂μ :=
  integral_const_mul x fun y : ℝ ↦ y

/-- **Equation (9)** (repaired with explicit zero-mean hypothesis `∫ y, y ∂μ = 0`):
`∫ y, x * y ∂μ = 0` (Section 2, line 165). -/
theorem eq_9_cond_exp_mul_of_mean_zero {μ : Measure ℝ} (hm : ∫ y : ℝ, y ∂μ = 0) (x : ℝ) :
    ∫ y : ℝ, x * y ∂μ = 0 := by
  rw [eq_9_cond_exp_mul, hm, mul_zero]

/-- Formal counterexample to the unconditioned form of **Equation (9)** (`E[X₁ X₂ | X₁ = x] = 0`):
for `μ = gaussianReal 1 1` and `x = 2`, `∫ y, x * y ∂μ = 2 ≠ 0`. -/
theorem refute_eq_9_nonzero_mean :
    (∫ y : ℝ, y ∂gaussianReal 1 1) = 1 ∧
      Var[id; gaussianReal 1 1] = 1 ∧
      (∫ y : ℝ, (2 : ℝ) * y ∂gaussianReal 1 1) = 2 ∧
      (∫ y : ℝ, (2 : ℝ) * y ∂gaussianReal 1 1) ≠ 0 := by
  have hm : (∫ y : ℝ, y ∂gaussianReal 1 1) = 1 := by simp
  have hv : Var[id; gaussianReal 1 1] = 1 := by simp
  have hev : (∫ y : ℝ, (2 : ℝ) * y ∂gaussianReal 1 1) = 2 := by
    rw [eq_9_cond_exp_mul, hm]; norm_num
  exact ⟨hm, hv, hev, by rw [hev]; norm_num⟩

/-- Exact formula for the first-order Hoeffding projection `uStatProj1 μ steinKernel x`
for any square-integrable probability measure `μ`. -/
theorem uStatProj1_steinKernel_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (x : ℝ) :
    ProbabilityTheory.uStatProj1 μ steinKernel x =
      x ^ 2 * (1 - ProbabilityTheory.cdf μ x) + ∫ y in Set.Iic x, y ^ 2 ∂μ -
        (∫ y : ℝ, y ∂μ) * x - steinDeltaOne μ := by
  rw [ProbabilityTheory.uStatProj1_eq_integral_finCons, ← steinDeltaOne_def]
  have hcons : (fun u : Fin 1 → ℝ ↦ steinKernel (Fin.cons x u)) =
      fun u : Fin 1 → ℝ ↦ min x (u 0) ^ 2 - x * u 0 := by
    ext u; simp [steinKernel_apply]
  have hmp : MeasurePreserving (fun u : Fin 1 → ℝ ↦ u 0) (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0
  have hint_fn : AEStronglyMeasurable (fun y : ℝ ↦ min x y ^ 2 - x * y) μ :=
    (((continuous_const.min continuous_id).pow 2).sub
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hpull : (∫ u : Fin 1 → ℝ, (min x (u 0) ^ 2 - x * u 0)
        ∂(Measure.pi fun _ : Fin 1 ↦ μ)) =
      ∫ y : ℝ, (min x y ^ 2 - x * y) ∂μ := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hint_fn)).symm
  have hmin_int := integrable_min_sq_const_mul h2 x
  have hmul_int : Integrable (fun y : ℝ ↦ x * y) μ := (h2.integrable one_le_two).const_mul x
  rw [hcons, hpull, integral_sub hmin_int hmul_int,
    eq_8_cond_exp_min_sq h2 x, eq_9_cond_exp_mul μ x]
  ring

/-- General-mean formula connecting **Equations (6) and (7)**:
`steinSigmaOneSq μ = Var[x ↦ x^2 (1 - F(x)) + ∫_{Iic x} y^2 dμ - (∫ y dμ) x; μ]`. -/
theorem steinSigmaOneSq_eq_variance_formula {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    steinSigmaOneSq μ =
      Var[fun x : ℝ ↦ x ^ 2 * (1 - ProbabilityTheory.cdf μ x) +
        ∫ y in Set.Iic x, y ^ 2 ∂μ - (∫ y : ℝ, y ∂μ) * x; μ] := by
  let f : ℝ → ℝ := fun x ↦
    x ^ 2 * (1 - ProbabilityTheory.cdf μ x) + ∫ y in Set.Iic x, y ^ 2 ∂μ - (∫ y : ℝ, y ∂μ) * x
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have hmono : Monotone (fun x : ℝ ↦ ∫ y in Set.Iic x, y ^ 2 ∂μ) := fun x₁ x₂ hle ↦
    setIntegral_mono_set hsq.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Iic_subset_Iic.mpr hle))
  have hf_meas : Measurable f := by
    refine (((measurable_id.pow_const 2).mul
      (measurable_const.sub (ProbabilityTheory.cdf μ).mono.measurable)).add
      hmono.measurable).sub (measurable_const.mul measurable_id)
  have hproj : ProbabilityTheory.uStatProj1 μ steinKernel =
      fun x : ℝ ↦ f x - steinDeltaOne μ := funext fun x ↦ uStatProj1_steinKernel_eq h2 x
  rw [steinSigmaOneSq_def, hproj,
    variance_sub_const hf_meas.aestronglyMeasurable (steinDeltaOne μ)]

/-- **Equations (6) and (7)** coincide under zero mean (`∫ y, y ∂μ = 0`):
`steinSigmaOneSq μ = steinVarFormula μ`. -/
theorem steinSigmaOneSq_eq_steinVarFormula_of_mean_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ y : ℝ, y ∂μ = 0) :
    steinSigmaOneSq μ = steinVarFormula μ := by
  rw [steinSigmaOneSq_eq_variance_formula h2, steinVarFormula_def]
  simp [hm]

/-- **Theorem 2** (general-mean $L^4$ form): for any atomless probability measure `μ` with
`MemLp id 4 μ`, `√n * (steinUStatOne x - steinDeltaOne μ)` converges in distribution to
`gaussianReal 0 ⟨steinDeltaOneVar μ, _⟩` (`4 * σ₁²`). -/
theorem theorem_2_general (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h4 : MemLp (id : ℝ → ℝ) 4 μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * (steinUStatOne x - steinDeltaOne μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (steinDeltaOneVar μ) (steinDeltaOneVar_nonneg μ))) := by
  have hk2 : MemLp steinKernel 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_steinKernel_of_memLp_four h4
  have hclt := ProbabilityTheory.tendstoInDistribution_orderedUStatistic (r := 1) μ
    isSymmetricKernel_steinKernel hk2
  have hvar :
      NNReal.mk ((((1 : ℕ) : ℝ) + 1) ^ 2 * Var[ProbabilityTheory.uStatProj1 μ steinKernel; μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
      NNReal.mk (steinDeltaOneVar μ) (steinDeltaOneVar_nonneg μ) := NNReal.coe_injective <| by
    simp only [NNReal.coe_mk, steinDeltaOneVar_def, steinSigmaOneSq_def]
    norm_num
  simpa only [steinUStatOne_apply, steinDeltaOne_def, hvar] using hclt

/-- **Theorem 2** (repaired with explicit `MemLp id 4 μ` and zero-mean `∫ y, y ∂μ = 0` matching
Equations (6)–(9)): `√n * (steinUStatOne x - steinDeltaOne μ)` converges in distribution to
`gaussianReal 0 ⟨4 * steinVarFormula μ, _⟩`. -/
theorem theorem_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h4 : MemLp (id : ℝ → ℝ) 4 μ) (hm : ∫ y : ℝ, y ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * (steinUStatOne x - steinDeltaOne μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (4 * steinVarFormula μ)
        (mul_nonneg (by norm_num) (steinVarFormula_nonneg μ)))) := by
  have h2 : MemLp (id : ℝ → ℝ) 2 μ := h4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hnn : NNReal.mk (steinDeltaOneVar μ) (steinDeltaOneVar_nonneg μ) =
      NNReal.mk (4 * steinVarFormula μ) (mul_nonneg (by norm_num) (steinVarFormula_nonneg μ)) :=
    NNReal.coe_injective <| by
      simp only [NNReal.coe_mk, steinDeltaOneVar_def,
        steinSigmaOneSq_eq_steinVarFormula_of_mean_zero h2 hm]
  exact hnn ▸ theorem_2_general μ h4

end Theorem2

/-! ### 3. Exact Repaired CLT and Formal Refutation of Corollaries 1–2 (Equation (10)) -/

section Corollaries1And2

/-- Population mean of the combined kernel `steinEffectiveKernel μ` is `0` whenever `id ∈ L^2(μ)`
and `Var[id; μ] ≠ 0`. -/
theorem uStatMean_steinEffectiveKernel_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hv : Var[id; μ] ≠ 0) :
    ProbabilityTheory.uStatMean μ (steinEffectiveKernel μ) = 0 := by
  rw [ProbabilityTheory.uStatMean_def, steinEffectiveKernel_def,
    integral_sub (integrable_steinKernel_of_memLp_two h2)
      ((integrable_varianceKernel_of_memLp_two h2).const_mul _),
    integral_const_mul, ← ProbabilityTheory.uStatMean_def, ← ProbabilityTheory.uStatMean_def,
    ← steinDeltaOne_def, uStatMean_varianceKernel_eq_variance h2]
  field_simp [hv]
  ring

/-- Exact decomposition of `orderedUStatistic (steinEffectiveKernel μ) x` for `2 ≤ n`. -/
theorem orderedUStatistic_steinEffectiveKernel_eq {n : ℕ} (hn : 2 ≤ n) (μ : Measure ℝ)
    (x : Fin n → ℝ) :
    ProbabilityTheory.orderedUStatistic (steinEffectiveKernel μ) x =
      steinUStatOne x -
        (steinDeltaOne μ / Var[id; μ]) * ProbabilityTheory.unbiasedSampleVariance x := by
  have hfun : steinEffectiveKernel μ = fun y ↦
      steinKernel y + (-(steinDeltaOne μ / Var[id; μ])) • varianceKernel y := by
    ext y; simp [steinEffectiveKernel_apply, smul_eq_mul]; ring
  rw [hfun, orderedUStatistic_add, orderedUStatistic_smul, smul_eq_mul, ← steinUStatOne_apply,
    unbiasedSampleVariance_eq_orderedUStatistic (by simpa using hn) x]
  ring

/-- Exact ratio identity for `steinDeltaHat x - steinDeparture μ` whenever `2 ≤ n`,
`Var[id; μ] ≠ 0`, and `unbiasedSampleVariance x ≠ 0`. -/
theorem steinDeltaHat_sub_steinDeparture_eq {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    (hv : Var[id; μ] ≠ 0) {x : Fin n → ℝ} (hS : ProbabilityTheory.unbiasedSampleVariance x ≠ 0) :
    steinDeltaHat x - steinDeparture μ =
      ProbabilityTheory.orderedUStatistic (steinEffectiveKernel μ) x /
        (2 * ProbabilityTheory.unbiasedSampleVariance x) := by
  rw [orderedUStatistic_steinEffectiveKernel_eq hn μ x, steinDeltaHat_apply, steinDeparture_def]
  field_simp [hv, hS]
  ring

private lemma measurable_orderedUStatistic_of_measurable {n : ℕ} {h : (Fin 2 → ℝ) → ℝ}
    (hh : Measurable h) :
    Measurable (ProbabilityTheory.orderedUStatistic h : (Fin n → ℝ) → ℝ) := by
  have hfun : (ProbabilityTheory.orderedUStatistic h : (Fin n → ℝ) → ℝ) =
      fun x ↦ ((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ e : Fin 2 ↪ Fin n, h (x ∘ e) := funext fun x ↦ by
    simp [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    hh.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)))

/-- Borel measurability of `steinDeltaHat : (Fin n → ℝ) → ℝ`. -/
theorem measurable_steinDeltaHat {n : ℕ} :
    Measurable (steinDeltaHat : (Fin n → ℝ) → ℝ) := by
  rw [steinDeltaHat_def, steinUStatOne_def]
  exact ((measurable_orderedUStatistic_of_measurable measurable_steinKernel).div
    (measurable_const.mul ProbabilityTheory.measurable_unbiasedSampleVariance)).sub
    measurable_const

/-- **Repaired Corollary 1**: exact asymptotic normality of
`√n * (steinDeltaHat x - steinDeparture μ)` under any atomless $L^4(\mu)$ probability law `μ` with
`0 < Var[id; μ]`. Accounting for the random denominator `2 * S²`, the true asymptotic variance is
`steinTrueAsympVar μ = Var[uStatProj1 μ (steinEffectiveKernel μ); μ] / Var[id; μ] ^ 2`. -/
theorem corollary_1_repaired (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h4 : MemLp (id : ℝ → ℝ) 4 μ) (hv : 0 < Var[id; μ]) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * (steinDeltaHat x - steinDeparture μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (steinTrueAsympVar μ) (steinTrueAsympVar_nonneg μ))) := by
  have h2 : MemLp (id : ℝ → ℝ) 2 μ := h4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hk2 : MemLp (steinEffectiveKernel μ) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_steinEffectiveKernel_of_memLp_four h4
  have hclt := ProbabilityTheory.tendstoInDistribution_orderedUStatistic (r := 1) μ
    (isSymmetricKernel_steinEffectiveKernel μ) hk2
  rw [uStatMean_steinEffectiveKernel_eq_zero h2 hv.ne'] at hclt
  simp only [sub_zero] at hclt
  let vEff : ℝ≥0 := NNReal.mk
    ((((1 : ℕ) : ℝ) + 1) ^ 2 * Var[ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ); μ])
    (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
  have hc : 2 * Var[id; μ] ≠ 0 := mul_ne_zero two_ne_zero hv.ne'
  have hs_meas : ∀ n : ℕ,
      AEMeasurable (fun x : Fin n → ℝ ↦ 2 * ProbabilityTheory.unbiasedSampleVariance x)
        (Measure.pi fun _ : Fin n ↦ μ) :=
    fun _ ↦ (measurable_const.mul ProbabilityTheory.measurable_unbiasedSampleVariance).aemeasurable
  have hs_lim : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → ℝ | ε ≤ |2 * ProbabilityTheory.unbiasedSampleVariance x - 2 * Var[id; μ]|})
        atTop (𝓝 0) := by
    intro ε hε
    have hS := unbiasedSampleVariance_tendstoInProbability μ h2 (half_pos hε)
    refine hS.congr fun n ↦ ?_
    congr 1; ext x; simp only [Set.mem_ofPred_eq]
    have hmul : 2 * ProbabilityTheory.unbiasedSampleVariance x - 2 * Var[id; μ] =
        2 * (ProbabilityTheory.unbiasedSampleVariance x - Var[id; μ]) := by ring
    rw [hmul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  have hdiv := hclt.div_of_tendsto_measure_abs_sub_ge hc hs_meas hs_lim
  have hlaw_div : (gaussianReal 0 vEff).map (fun z : ℝ ↦ z / (2 * Var[id; μ])) =
      gaussianReal 0 (NNReal.mk (steinTrueAsympVar μ) (steinTrueAsympVar_nonneg μ)) := by
    have hmap : (fun z : ℝ ↦ z / (2 * Var[id; μ])) = fun z : ℝ ↦ (2 * Var[id; μ])⁻¹ * z := by
      ext z; rw [div_eq_inv_mul]
    rw [hmap, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, steinTrueAsympVar_def, vEff]
    have hvne : Var[id; μ] ≠ 0 := hv.ne'
    field_simp [hvne]
    ring
  have hdiv_std : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦
        (√(n : ℝ) * ProbabilityTheory.orderedUStatistic (steinEffectiveKernel μ) x) /
          (2 * ProbabilityTheory.unbiasedSampleVariance x))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (steinTrueAsympVar μ) (steinTrueAsympVar_nonneg μ))) := by
    refine ⟨hdiv.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_eq : (⟨(gaussianReal 0 vEff).map (fun z : ℝ ↦ z / (2 * Var[id; μ])),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 (NNReal.mk (steinTrueAsympVar μ) (steinTrueAsympVar_nonneg μ))).map id,
          inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change (gaussianReal 0 vEff).map (fun z : ℝ ↦ z / (2 * Var[id; μ])) =
        (gaussianReal 0 (NNReal.mk (steinTrueAsympVar μ) (steinTrueAsympVar_nonneg μ))).map id
      rw [Measure.map_id, hlaw_div]
    exact hlim_eq ▸ hdiv.tendsto
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv_std
    (fun _ ↦ (measurable_const.mul (measurable_steinDeltaHat.sub measurable_const)).aemeasurable) ?_
  intro ε hε
  have hS := unbiasedSampleVariance_tendstoInProbability μ h2 (half_pos hv)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hS
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine measureReal_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra! hlt
  have hSpos : Var[id; μ] / 2 < ProbabilityTheory.unbiasedSampleVariance x := by
    linarith [(abs_lt.mp hlt).1]
  have hSne : ProbabilityTheory.unbiasedSampleVariance x ≠ 0 :=
    (lt_trans (half_pos hv) hSpos).ne'
  rw [steinDeltaHat_sub_steinDeparture_eq hn hv.ne' hSne, mul_div_assoc', dist_self] at hx
  linarith

/-- First-order Hoeffding projection of `varianceKernel` for any centered $L^2$ measure `μ`:
`uStatProj1 μ varianceKernel x = (x ^ 2 - Var[id; μ]) / 2`. -/
theorem uStatProj1_varianceKernel_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ y : ℝ, y ∂μ = 0) (x : ℝ) :
    ProbabilityTheory.uStatProj1 μ varianceKernel x = (x ^ 2 - Var[id; μ]) / 2 := by
  rw [ProbabilityTheory.uStatProj1_eq_integral_finCons, uStatMean_varianceKernel_eq_variance h2]
  have hcons : (fun u : Fin 1 → ℝ ↦ varianceKernel (Fin.cons x u)) =
      fun u : Fin 1 → ℝ ↦ (x - u 0) ^ 2 / 2 := by
    ext u; simp [varianceKernel_apply]
  have hmp : MeasurePreserving (fun u : Fin 1 → ℝ ↦ u 0) (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0
  have hint_fn : AEStronglyMeasurable (fun y : ℝ ↦ (x - y) ^ 2 / 2) μ :=
    (((continuous_const.sub continuous_id).pow 2).div_const 2).aestronglyMeasurable
  have hpull : (∫ u : Fin 1 → ℝ, (x - u 0) ^ 2 / 2 ∂(Measure.pi fun _ : Fin 1 ↦ μ)) =
      ∫ y : ℝ, (x - y) ^ 2 / 2 ∂μ := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hint_fn)).symm
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have hlin : Integrable (fun y : ℝ ↦ 2 * x * y) μ := (h2.integrable one_le_two).const_mul _
  have hsub : Integrable (fun y : ℝ ↦ x ^ 2 - 2 * x * y) μ := (integrable_const (x ^ 2)).sub hlin
  have hexp : (fun y : ℝ ↦ (x - y) ^ 2 / 2) =
      fun y : ℝ ↦ (1 / 2 : ℝ) * (x ^ 2 - 2 * x * y + y ^ 2) := by ext y; ring
  rw [hcons, hpull, hexp, integral_const_mul, integral_add hsub hsq,
    integral_sub (integrable_const (x ^ 2)) hlin, integral_const, probReal_univ, one_smul,
    integral_const_mul, hm, mul_zero, variance_id_eq_integral_sq_of_mean_zero h2 hm]
  ring

/-- For any symmetric centered $L^2$ probability measure with `Var[id; μ] ≠ 0`,
`steinEffectiveKernel μ` is odd under simultaneous sign reversal `y ↦ -y`. -/
theorem steinEffectiveKernel_neg_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hsym : μ.map Neg.neg = μ) (hm : ∫ y : ℝ, y ∂μ = 0)
    (hv : Var[id; μ] ≠ 0) (y : Fin 2 → ℝ) :
    steinEffectiveKernel μ (fun i ↦ -y i) = -steinEffectiveKernel μ y := by
  have hratio : steinDeltaOne μ / Var[id; μ] = 1 := by
    rw [steinDeltaOne_eq_variance_of_symmetric h2 hsym hm, div_self hv]
  have hadd := steinKernel_add_neg (y 0) (y 1)
  have hneg_k : steinKernel (fun i ↦ -y i) = steinKernel ![-y 0, -y 1] := by
    congr 1; ext i; fin_cases i <;> rfl
  have hpos_k : steinKernel y = steinKernel ![y 0, y 1] := by
    congr 1; ext i; fin_cases i <;> rfl
  rw [steinEffectiveKernel_apply, steinEffectiveKernel_apply, hratio, one_mul, one_mul,
    hneg_k, hpos_k, varianceKernel_apply, varianceKernel_apply]
  linarith

/-- Oddness of the first-order projection `uStatProj1 μ (steinEffectiveKernel μ)` for any
symmetric centered $L^2$ probability measure with `Var[id; μ] ≠ 0`. -/
theorem uStatProj1_steinEffectiveKernel_odd_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hsym : μ.map Neg.neg = μ) (hm : ∫ y : ℝ, y ∂μ = 0)
    (hv : Var[id; μ] ≠ 0) (x : ℝ) :
    ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ) (-x) =
      -ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ) x := by
  rw [ProbabilityTheory.uStatProj1_eq_integral_finCons,
    ProbabilityTheory.uStatProj1_eq_integral_finCons,
    uStatMean_steinEffectiveKernel_eq_zero h2 hv, sub_zero, sub_zero]
  have hmp_eval : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0
  have hpull (a : ℝ) :
      (∫ u : Fin 1 → ℝ, steinEffectiveKernel μ (Fin.cons a u)
          ∂(Measure.pi fun _ : Fin 1 ↦ μ)) =
        ∫ y : ℝ, steinEffectiveKernel μ ![a, y] ∂μ := by
    have hcons : (fun u : Fin 1 → ℝ ↦ steinEffectiveKernel μ (Fin.cons a u)) =
        fun u : Fin 1 → ℝ ↦ steinEffectiveKernel μ ![a, (MeasurableEquiv.funUnique (Fin 1) ℝ) u] :=
      funext fun u ↦ by congr 1; ext i; fin_cases i <;> rfl
    rw [hcons]
    exact hmp_eval.integral_comp' (g := fun y : ℝ ↦ steinEffectiveKernel μ ![a, y])
  rw [hpull (-x), hpull x]
  have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) μ μ := ⟨measurable_neg, hsym⟩
  rw [← hneg_mp.integral_comp' (fun y : ℝ ↦ steinEffectiveKernel μ ![-x, y]), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hvec : ![-x, -y] = (fun i : Fin 2 ↦ -(![x, y] i)) := by
    ext i; fin_cases i <;> rfl
  change steinEffectiveKernel μ ![-x, -y] = -steinEffectiveKernel μ ![x, y]
  rw [hvec, steinEffectiveKernel_neg_of_symmetric h2 hsym hm hv ![x, y]]

private lemma uStatProj1_steinEffectiveKernel_eq_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hv : Var[id; μ] ≠ 0) (x : ℝ) :
    ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ) x =
      ProbabilityTheory.uStatProj1 μ steinKernel x -
        (steinDeltaOne μ / Var[id; μ]) * ProbabilityTheory.uStatProj1 μ varianceKernel x := by
  have hmp : MeasurePreserving (fun u : Fin 1 → ℝ ↦ u 0) (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
    measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have h1_int : Integrable (fun y : ℝ ↦ min x y ^ 2 - x * y) μ :=
    (integrable_min_sq_const_mul h2 x).sub ((h2.integrable one_le_two).const_mul x)
  have h2_int : Integrable (fun y : ℝ ↦ (x - y) ^ 2 / 2) μ := by
    have hexp : (fun y : ℝ ↦ (x - y) ^ 2 / 2) =
        fun y : ℝ ↦ (1 / 2 : ℝ) * (x ^ 2 - 2 * x * y + y ^ 2) := by ext y; ring
    rw [hexp]
    exact (((integrable_const (x ^ 2)).sub ((h2.integrable one_le_two).const_mul (2 * x))).add
      hsq).const_mul _
  have hpull {f : ℝ → ℝ} (hf : Integrable f μ) :
      (∫ u : Fin 1 → ℝ, f (u 0) ∂(Measure.pi fun _ : Fin 1 ↦ μ)) = ∫ y : ℝ, f y ∂μ := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)).symm
  have hk_cons : (fun u : Fin 1 → ℝ ↦ steinKernel (Fin.cons x u)) =
      fun u : Fin 1 → ℝ ↦ min x (u 0) ^ 2 - x * u 0 := by
    ext u; simp [steinKernel_apply]
  have hv_cons : (fun u : Fin 1 → ℝ ↦ varianceKernel (Fin.cons x u)) =
      fun u : Fin 1 → ℝ ↦ (x - u 0) ^ 2 / 2 := by
    ext u; simp [varianceKernel_apply]
  have heff_cons : (fun u : Fin 1 → ℝ ↦ steinEffectiveKernel μ (Fin.cons x u)) =
      fun u : Fin 1 → ℝ ↦ (min x (u 0) ^ 2 - x * u 0) -
        (steinDeltaOne μ / Var[id; μ]) * ((x - u 0) ^ 2 / 2) := by
    ext u; simp [steinEffectiveKernel_apply]
  have heff_int : Integrable (fun y : ℝ ↦ (min x y ^ 2 - x * y) -
      (steinDeltaOne μ / Var[id; μ]) * ((x - y) ^ 2 / 2)) μ :=
    h1_int.sub (h2_int.const_mul _)
  rw [ProbabilityTheory.uStatProj1_eq_integral_finCons,
    ProbabilityTheory.uStatProj1_eq_integral_finCons,
    ProbabilityTheory.uStatProj1_eq_integral_finCons,
    uStatMean_steinEffectiveKernel_eq_zero h2 hv, ← steinDeltaOne_def,
    uStatMean_varianceKernel_eq_variance h2, hk_cons, hv_cons, heff_cons,
    hpull heff_int, hpull h1_int, hpull h2_int,
    integral_sub h1_int (h2_int.const_mul _), integral_const_mul]
  field_simp [hv]
  ring

/-- Orthogonality of the odd projection `uStatProj1 μ (steinEffectiveKernel μ)` and the even
projection `uStatProj1 μ varianceKernel` under any symmetric centered $L^4$ probability law with
`Var[id; μ] ≠ 0`, yielding the exact Pythagorean decomposition of `steinSigmaOneSq μ`. -/
theorem steinSigmaOneSq_eq_var_effective_add_var_variance_of_symmetric {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : MemLp (id : ℝ → ℝ) 4 μ) (hsym : μ.map Neg.neg = μ)
    (hm : ∫ y : ℝ, y ∂μ = 0) (hv : Var[id; μ] ≠ 0) :
    steinSigmaOneSq μ =
      Var[ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ); μ] +
        Var[ProbabilityTheory.uStatProj1 μ varianceKernel; μ] := by
  have h2 : MemLp (id : ℝ → ℝ) 2 μ := h4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hratio : steinDeltaOne μ / Var[id; μ] = 1 := by
    rw [steinDeltaOne_eq_variance_of_symmetric h2 hsym hm, div_self hv]
  have hmem_k := memLp_steinKernel_of_memLp_four h4
  have hmem_eff := memLp_steinEffectiveKernel_of_memLp_four h4
  have hmem_var := memLp_varianceKernel_of_memLp_four h4
  set g := ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ)
  set h := ProbabilityTheory.uStatProj1 μ varianceKernel
  have hg2 : MemLp g 2 μ := ProbabilityTheory.memLp_two_uStatProj1 μ hmem_eff
  have hh2 : MemLp h 2 μ := ProbabilityTheory.memLp_two_uStatProj1 μ hmem_var
  have hsum_proj : ProbabilityTheory.uStatProj1 μ steinKernel = fun x ↦ g x + h x := by
    ext x
    have hx := uStatProj1_steinEffectiveKernel_eq_sub h2 hv x
    rw [hratio, one_mul] at hx
    dsimp only [g, h]
    linarith
  rw [steinSigmaOneSq_def,
    ProbabilityTheory.variance_uStatProj1_eq_integral_sq μ hmem_k,
    ProbabilityTheory.variance_uStatProj1_eq_integral_sq μ hmem_eff,
    ProbabilityTheory.variance_uStatProj1_eq_integral_sq μ hmem_var, hsum_proj]
  have hgh_int : Integrable (fun x ↦ g x * h x) μ := hg2.integrable_mul hh2
  have hg_sq : Integrable (fun x ↦ g x ^ 2) μ := by simpa [sq_abs] using hg2.integrable_sq
  have hh_sq : Integrable (fun x ↦ h x ^ 2) μ := by simpa [sq_abs] using hh2.integrable_sq
  have hodd_prod : ∫ x, g x * h x ∂μ = 0 := by
    have hneg_mp : MeasurePreserving Neg.neg μ μ := ⟨measurable_neg, hsym⟩
    have hcomp : ∫ x, g (-x) * h (-x) ∂μ = ∫ x, g x * h x ∂μ := by
      conv_rhs => rw [← hneg_mp.map_eq]
      exact (integral_map hneg_mp.measurable.aemeasurable
        (by rw [hneg_mp.map_eq]; exact hgh_int.aestronglyMeasurable)).symm
    have hneg_pt : (fun x ↦ g (-x) * h (-x)) = fun x ↦ -(g x * h x) := by
      ext x
      dsimp only [g, h]
      rw [uStatProj1_steinEffectiveKernel_odd_of_symmetric h2 hsym hm hv x,
        uStatProj1_varianceKernel_eq h2 hm (-x), uStatProj1_varianceKernel_eq h2 hm x]
      ring
    rw [hneg_pt, integral_neg] at hcomp
    linarith
  have hexp : (fun x ↦ (g x + h x) ^ 2) = fun x ↦ g x ^ 2 + (2 * (g x * h x) + h x ^ 2) := by
    ext x; ring
  have h2gh : Integrable (fun x ↦ 2 * (g x * h x)) μ := hgh_int.const_mul 2
  have h2gh_add : Integrable (fun x ↦ 2 * (g x * h x) + h x ^ 2) μ := h2gh.add hh_sq
  rw [hexp, integral_add hg_sq h2gh_add, integral_add h2gh hh_sq, integral_const_mul, hodd_prod]
  dsimp only [g, h]
  ring

private lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v

/-- Variance of the sample-variance projection `uStatProj1 (gaussianReal 0 v) varianceKernel`
equals `v ^ 2 / 2`. -/
theorem variance_uStatProj1_varianceKernel_gaussianReal_zero (v : ℝ≥0) :
    Var[ProbabilityTheory.uStatProj1 (gaussianReal 0 v) varianceKernel; gaussianReal 0 v] =
      (v : ℝ) ^ 2 / 2 := by
  let γ := gaussianReal 0 v
  have h4 : MemLp (id : ℝ → ℝ) 4 γ := memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have h2 : MemLp (id : ℝ → ℝ) 2 γ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hmem_var := memLp_varianceKernel_of_memLp_four h4
  rw [ProbabilityTheory.variance_uStatProj1_eq_integral_sq γ hmem_var]
  have hproj : ProbabilityTheory.uStatProj1 γ varianceKernel =
      fun x : ℝ ↦ (x ^ 2 - (v : ℝ)) / 2 := funext fun x ↦ by
    rw [uStatProj1_varianceKernel_eq h2 (by simp [γ]), variance_id_gaussianReal']
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) γ := by simpa [sq_abs] using h2.integrable_sq
  have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) γ := by
    have hi := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    have he : |(x : ℝ)| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    simpa [Real.norm_eq_abs, id_eq] using he
  have hsub_int : Integrable (fun x : ℝ ↦ x ^ 4 - 2 * (v : ℝ) * x ^ 2) γ :=
    h4_int.sub (hsq_int.const_mul (2 * (v : ℝ)))
  have hexp : (fun x : ℝ ↦ ((x ^ 2 - (v : ℝ)) / 2) ^ 2) =
      fun x : ℝ ↦ (1 / 4 : ℝ) * (x ^ 4 - 2 * (v : ℝ) * x ^ 2 + (v : ℝ) ^ 2) := by
    ext x; ring
  rw [hproj, hexp, integral_const_mul, integral_add hsub_int (integrable_const _),
    integral_sub h4_int (hsq_int.const_mul (2 * (v : ℝ))),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_pow_four_gaussianReal_zero v]
  have hsq_val : ∫ x : ℝ, x ^ 2 ∂γ = (v : ℝ) := by
    simpa [γ] using TauCeti.Probability.integral_sq_gaussianReal 0 v
  rw [hsq_val]
  ring

/-- Exact variance discrepancy between Corollary 1's claimed variance `steinClaimedAsympVar` and
the true asymptotic variance `steinTrueAsympVar` under every null law `gaussianReal 0 v`
(`v ≠ 0`): the claimed variance exceeds the true variance by exactly `1 / 2`. -/
theorem steinClaimedAsympVar_eq_steinTrueAsympVar_add_half {v : ℝ≥0} (hv : v ≠ 0) :
    steinClaimedAsympVar (gaussianReal 0 v) =
      steinTrueAsympVar (gaussianReal 0 v) + 1 / 2 := by
  let γ := gaussianReal 0 v
  have h4 : MemLp (id : ℝ → ℝ) 4 γ := memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hsym : γ.map Neg.neg = γ := by
    simpa [γ] using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v 0 (-1)
  have hv_real : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hv_var : Var[id; γ] ≠ 0 := by rw [variance_id_gaussianReal']; exact hv_real
  have hdecomp := steinSigmaOneSq_eq_var_effective_add_var_variance_of_symmetric
    h4 hsym (by simp [γ]) hv_var
  rw [steinClaimedAsympVar_def, steinTrueAsympVar_def, hdecomp,
    variance_uStatProj1_varianceKernel_gaussianReal_zero v, variance_id_gaussianReal']
  dsimp only [γ]
  field_simp [hv_real]

/-- Exact variance discrepancy between Corollary 2's claimed null variance `steinClaimedNullVar`
(Equation (10)) and the true asymptotic variance `steinTrueAsympVar` under every null law
`gaussianReal 0 v` (`v ≠ 0`): the claimed variance exceeds the true variance by exactly `1 / 2`. -/
theorem steinClaimedNullVar_eq_steinTrueAsympVar_add_half {v : ℝ≥0} (hv : v ≠ 0) :
    steinClaimedNullVar (gaussianReal 0 v) =
      steinTrueAsympVar (gaussianReal 0 v) + 1 / 2 := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hEq : steinClaimedNullVar (gaussianReal 0 v) = steinClaimedAsympVar (gaussianReal 0 v) := by
    rw [steinClaimedNullVar_def, steinClaimedAsympVar_def,
      steinSigmaOneSq_eq_steinVarFormula_of_mean_zero h2 (by simp)]
  rw [hEq, steinClaimedAsympVar_eq_steinTrueAsympVar_add_half hv]

/-- Exact closed form of the effective first-order projection under `gaussianReal 0 1`:
`uStatProj1 (gaussianReal 0 1) (steinEffectiveKernel (gaussianReal 0 1)) x =
  (1 - x ^ 2) * (cdf (gaussianReal 0 1) x - 1 / 2) + x * ∫ y in Set.Iic x, y ∂gaussianReal 0 1`. -/
theorem uStatProj1_steinEffectiveKernel_gaussianReal_zero_one_eq (x : ℝ) :
    ProbabilityTheory.uStatProj1 (gaussianReal 0 1)
        (steinEffectiveKernel (gaussianReal 0 1)) x =
      (1 - x ^ 2) * (ProbabilityTheory.cdf (gaussianReal 0 1) x - 1 / 2) +
        x * ∫ y in Set.Iic x, y ∂gaussianReal 0 1 := by
  let γ := gaussianReal 0 1
  have h2 : MemLp (id : ℝ → ℝ) 2 γ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hratio : steinDeltaOne γ / Var[id; γ] = 1 := by
    rw [steinDeltaOne_gaussianReal_zero 1, variance_id_gaussianReal']; norm_num
  have h1 := uStatProj1_steinKernel_eq h2 x
  have h2' := uStatProj1_varianceKernel_eq h2 (by simp [γ]) x
  have hv_ne : Var[id; γ] ≠ 0 := by rw [variance_id_gaussianReal']; norm_num
  have hsub : ProbabilityTheory.uStatProj1 γ (steinEffectiveKernel γ) x =
      ProbabilityTheory.uStatProj1 γ steinKernel x -
        ProbabilityTheory.uStatProj1 γ varianceKernel x := by
    rw [uStatProj1_steinEffectiveKernel_eq_sub h2 hv_ne x, hratio, one_mul]
  have hcdf : ProbabilityTheory.cdf γ x =
      ∫ y in Set.Iic x, y ^ 2 ∂γ - x * ∫ y in Set.Iic x, y ∂γ := by
    have hzb := ProbabilityTheory.cdf_gaussianReal_zero_one_eq_integral_Iic x
    have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2) γ := by simpa [sq_abs] using h2.integrable_sq
    have hlin_int : Integrable (fun y : ℝ ↦ x * y) γ := (h2.integrable one_le_two).const_mul x
    have hpt : (fun y : ℝ ↦ y * (y - x)) = fun y : ℝ ↦ y ^ 2 - x * y := by ext y; ring
    rw [hzb, hpt, integral_sub hsq_int.integrableOn hlin_int.integrableOn, integral_const_mul]
  rw [hsub, h1, h2', steinDeltaOne_gaussianReal_zero 1, variance_id_gaussianReal']
  have hm : ∫ y : ℝ, y ∂γ = 0 := by simp [γ]
  rw [hm, zero_mul, sub_zero]
  simp only [NNReal.coe_one]
  linarith

/-- Non-degeneracy of the true null asymptotic variance at `gaussianReal 0 1`:
`0 < steinTrueAsympVar (gaussianReal 0 1)`. -/
theorem steinTrueAsympVar_gaussianReal_zero_one_pos :
    0 < steinTrueAsympVar (gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  have h4 : MemLp (id : ℝ → ℝ) 4 γ := memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have h2 : MemLp (id : ℝ → ℝ) 2 γ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hmem := memLp_steinEffectiveKernel_of_memLp_four h4
  set ψ := ProbabilityTheory.uStatProj1 γ (steinEffectiveKernel γ)
  rw [steinTrueAsympVar_def, variance_id_gaussianReal']
  simp only [NNReal.coe_one, one_pow, div_one]
  rw [ProbabilityTheory.variance_uStatProj1_eq_integral_sq γ hmem]
  have hψ2 : MemLp ψ 2 γ := ProbabilityTheory.memLp_two_uStatProj1 γ hmem
  have hψ2_int : Integrable (fun x : ℝ ↦ ψ x ^ 2) γ := by simpa [sq_abs] using hψ2.integrable_sq
  have htail_pos : 0 < γ.real (Set.Icc (3 : ℝ) 4) := by
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((3 : ℝ) : EReal)) (r := ((4 : ℝ) : EReal)) ?_ ?_
    · exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    · intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hx
      exact ⟨hx.1.le, hx.2.le⟩
  have hIcc12_pos : 0 < γ.real (Set.Icc (1 : ℝ) 2) := by
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((1 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal)) ?_ ?_
    · exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    · intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hx
      exact ⟨hx.1.le, hx.2.le⟩
  let c : ℝ := 3 * γ.real (Set.Icc (3 : ℝ) 4)
  have hc_pos : 0 < c := by positivity
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) : c ^ 2 ≤ ψ x ^ 2 := by
    have hψx := uStatProj1_steinEffectiveKernel_gaussianReal_zero_one_eq x
    have hcdf_ge : (1 / 2 : ℝ) ≤ ProbabilityTheory.cdf γ x := by
      have h0 : ProbabilityTheory.cdf γ 0 = 1 / 2 := by
        simp [γ]
      rw [← h0]
      exact ProbabilityTheory.monotone_cdf γ (by linarith [hx.1])
    have hterm1 : (1 - x ^ 2) * (ProbabilityTheory.cdf γ x - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) (by linarith)
    have hid_int : Integrable (fun y : ℝ ↦ y) γ := h2.integrable one_le_two
    have hsplit := integral_add_compl (s := Set.Iic x) measurableSet_Iic hid_int
    have hm : ∫ y : ℝ, y ∂γ = 0 := by simp [γ]
    have hneg_Iic : ∫ y in Set.Iic x, y ∂γ = -∫ y in (Set.Iic x)ᶜ, y ∂γ := by linarith
    have hsub : Set.Icc (3 : ℝ) 4 ⊆ (Set.Iic x)ᶜ := fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
      linarith [hy.1, hx.2]
    have hnonneg : ∀ y ∈ (Set.Iic x)ᶜ, (0 : ℝ) ≤ y := fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy
      linarith [hx.1]
    have hcompl_ge : c ≤ ∫ y in (Set.Iic x)ᶜ, y ∂γ := by
      calc c = ∫ _y in Set.Icc (3 : ℝ) 4, (3 : ℝ) ∂γ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Set.Icc (3 : ℝ) 4, y ∂γ :=
            setIntegral_mono_on (integrable_const 3).integrableOn hid_int.integrableOn
              measurableSet_Icc fun y hy ↦ hy.1
        _ ≤ ∫ y in (Set.Iic x)ᶜ, y ∂γ :=
            setIntegral_mono_set hid_int.integrableOn
              ((ae_restrict_mem measurableSet_Iic.compl).mono hnonneg)
              (Eventually.of_forall hsub)
    have hψ_le : ψ x ≤ -c := by
      change ProbabilityTheory.uStatProj1 γ (steinEffectiveKernel γ) x ≤ -c
      rw [hψx, hneg_Iic]
      nlinarith [hx.1, hterm1, hcompl_ge]
    nlinarith
  let s : Set ℝ := Set.Icc (1 : ℝ) 2
  have hind_le : ∀ x : ℝ, s.indicator (fun _ ↦ c ^ 2) x ≤ ψ x ^ 2 := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; exact hbound x hx
    · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
  have hmono := integral_mono ((integrable_const _).indicator measurableSet_Icc) hψ2_int hind_le
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at hmono
  exact lt_of_lt_of_le (mul_pos hIcc12_pos (sq_pos_of_pos hc_pos)) hmono

/-- **Repaired Corollary 2**: under any null law `gaussianReal 0 v` (`v ≠ 0`),
`√n * steinDeltaHat x` converges in distribution to
`gaussianReal 0 ⟨steinTrueAsympVar (gaussianReal 0 v), _⟩`. -/
theorem corollary_2_repaired {v : ℝ≥0} (hv : v ≠ 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * steinDeltaHat x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)
      (gaussianReal 0 (NNReal.mk (steinTrueAsympVar (gaussianReal 0 v))
        (steinTrueAsympVar_nonneg _))) := by
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hv_pos : 0 < Var[id; gaussianReal 0 v] := by
    rw [variance_id_gaussianReal']
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simpa only [steinDeparture_gaussianReal_zero hv, sub_zero] using
    corollary_1_repaired (gaussianReal 0 v) h4 hv_pos

/-- Formal refutation of **Corollary 2** (Equation (10)) across the entire null family
`H₀ = {N(0, v) : v ≠ 0}`: `√n * steinDeltaHat x` does NOT converge in distribution to
`N(0, steinClaimedNullVar (gaussianReal 0 v))`, because its true limit law has variance
`steinTrueAsympVar (gaussianReal 0 v) = steinClaimedNullVar (gaussianReal 0 v) - 1 / 2`. -/
theorem refute_corollary_2 {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * steinDeltaHat x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)
      (gaussianReal 0 (NNReal.mk (steinClaimedNullVar (gaussianReal 0 v))
        (steinClaimedNullVar_nonneg _))) := by
  intro hclaimed
  have htrue := corollary_2_repaired hv
  have heq_pm := tendsto_nhds_unique htrue.tendsto hclaimed.tendsto
  have heq_meas :
      gaussianReal 0 (NNReal.mk (steinTrueAsympVar (gaussianReal 0 v))
        (steinTrueAsympVar_nonneg _)) =
      gaussianReal 0 (NNReal.mk (steinClaimedNullVar (gaussianReal 0 v))
        (steinClaimedNullVar_nonneg _)) := by
    have h1 := congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) heq_pm
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using h1
  have hvar_eq : steinTrueAsympVar (gaussianReal 0 v) = steinClaimedNullVar (gaussianReal 0 v) := by
    have h1 := congrArg (fun ν : Measure ℝ ↦ Var[id; ν]) heq_meas
    simpa only [variance_id_gaussianReal', NNReal.coe_mk] using h1
  linarith [steinClaimedNullVar_eq_steinTrueAsympVar_add_half hv]

/-- Formal refutation of **Corollary 1** on every null law `gaussianReal 0 v` (`v ≠ 0`):
`√n * (steinDeltaHat x - steinDeparture (gaussianReal 0 v))` does NOT converge in distribution to
`N(0, steinClaimedAsympVar (gaussianReal 0 v))`. -/
theorem refute_corollary_1 {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦
        √(n : ℝ) * (steinDeltaHat x - steinDeparture (gaussianReal 0 v)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v)
      (gaussianReal 0 (NNReal.mk (steinClaimedAsympVar (gaussianReal 0 v))
        (steinClaimedAsympVar_nonneg _))) := by
  intro hclaimed
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hnn : NNReal.mk (steinClaimedAsympVar (gaussianReal 0 v)) (steinClaimedAsympVar_nonneg _) =
      NNReal.mk (steinClaimedNullVar (gaussianReal 0 v)) (steinClaimedNullVar_nonneg _) :=
    NNReal.coe_injective <| by
      simp only [NNReal.coe_mk, steinClaimedAsympVar_def, steinClaimedNullVar_def,
        steinSigmaOneSq_eq_steinVarFormula_of_mean_zero h2 (by simp)]
  rw [hnn] at hclaimed
  simp only [steinDeparture_gaussianReal_zero hv, sub_zero] at hclaimed
  exact refute_corollary_2 hv hclaimed

end Corollaries1And2

end Papers.arxiv_2001_07932

end
