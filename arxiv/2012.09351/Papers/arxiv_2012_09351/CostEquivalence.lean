module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2012_09351.SystemModel

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Average-Age to Average-Cost Equivalence, Range Bounds, and Closed-Form Costs

This module formalizes the Dinkelbach-type average-age to average-cost equivalence, optimal
average-age range bounds, stationary geometric distributions, and closed-form threshold average cost
formulas for Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in
Minimizing Age of Information"* (`arXiv:2012.09351v1`).

## Main declarations

- `instCost`, `contAvgAgeFrom`, `contAvgAge`, `contOptAvgAgeFrom`, `contOptAvgAge`, `avgAgeFrom`,
  `avgAge`, `optAvgAgeFrom`, `optAvgAge`, `contAvgAgeFrom_eq_avgAgeFrom`, `contAvgAge_eq_avgAge`,
  `contOptAvgAgeFrom_eq_optAvgAgeFrom`, `contOptAvgAge_eq_optAvgAge`, `avgCostFrom`, `avgCost`,
  `optAvgCostFrom`, `optAvgCost`: instantaneous cost, continuous-time total average AoI
  $\limsup_{n \to \infty} \mathbb{E}[\int_0^{D_n} \Delta(t)\,dt] / \mathbb{E}[D_n]$, discrete
  stage-ratio average AoI $\bar{\Delta}(\pi)$, their expectation-level equivalence, and
  time-average MDP cost $J(\pi, \beta)$.
- `three_halves_mul_le_avgAge`, `bddBelow_range_avgAge`, `neg_abs_mul_le_avgCostFrom`,
  `bddBelow_range_avgCost`, `optAvgAge_le_iff_optAvgCost_le_zero`,
  `optAvgAge_lt_iff_optAvgCost_lt_zero`, `lt_optAvgAge_iff_zero_lt_optAvgCost`,
  `optAvgAge_eq_iff_optAvgCost_eq_zero`, `avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost`:
  uniform lower bounds and the five `TRANS` equivalences.
- `betaMin`, `betaMax`, `geomStationaryProb`, `tsum_geomStationaryProb`,
  `tsum_mul_geomStationaryProb`, `avgCost_constLowPolicy`, `avgCost_constHighPolicy`,
  `avgAge_constLowPolicy`, `avgAge_constHighPolicy`, `optAvgAge_ge_betaMin`, `optAvgAge_le_betaMax`,
  `coeffA₁`, `coeffB₁`, `coeffC₁`, `coeffD₁`, `coeffA₂`, `coeffB₂`, `coeffC₂`, `coeffD₂`,
  `avgCostLowAfter`, `avgCostHighAfter`: optimal age range $[\beta_{\min}, \beta_{\max}]$ and
  repaired closed-form threshold cost formulas.

## Source correspondence

- `optimization_prob.tex` (Section 3 `\label{sec3}`, Lemma `TRANS`)
  and Appendix A (`appendix0.tex`): `instCost`, `contAvgAge`, `contOptAvgAge`,
  `avgAge`, `optAvgAge`, `contAvgAge_eq_avgAge`, `contOptAvgAge_eq_optAvgAge`, `avgCost`,
  `optAvgCost`, and `optAvgAge_le_iff_optAvgCost_le_zero` through
  `avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost`.
- `structure_algo.tex` (Section 4.2 `\label{alg}`, Lemma `BETA_RANGE`, Table 1
  `\label{notations}`) and Appendix F (`appendix4.tex`): `betaMin`,
  `betaMax`, `geomStationaryProb`, `avgCost_constLowPolicy`, `avgCost_constHighPolicy`,
  `avgAge_constLowPolicy`, `avgAge_constHighPolicy`, `optAvgAge_ge_betaMin`, `optAvgAge_le_betaMax`,
  `coeffA₁`–`coeffD₂`, `avgCostLowAfter`, `avgCostHighAfter`.

## Formalization Notes

- In `structure_algo.tex` Table 1, $B_1$ prints `-A_2` instead of `-A_1`
  and $C_1$ prints `(1-p_1)(0.5d_2^2-\beta d_2+\frac{1}{1-p_2})d_2^2` instead of
  `(1-p_1)(0.5d_2^2-\beta d_2+\frac{d_2^2}{1-p_2})`; `coeffB₁` and `coeffC₁` use the repaired
  expressions matching Appendix G (`appendix6.tex`).
- In Appendix F (`appendix4.tex`), the final display for $\beta_{\max}$ prints `1-p_1` in the
  second denominator instead of `1-p_2`; `betaMax` matches `structure_algo.tex` Lemma
  `BETA_RANGE`.
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open MeasureTheory Filter Topology ProbabilityTheory

section ObjectivesAndEquivalence

/-- Single-stage MDP cost $C(a, u) = (a - \beta) d_u + \frac{1}{2} d_u^2$. -/
noncomputable def instCost (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) (β : ℝ) : ℝ :=
  ((a : ℝ) - β) * delay d₁ d₂ u + 1 / 2 * (delay d₁ d₂ u) ^ 2

lemma instCost_def (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) (β : ℝ) :
    instCost d₁ d₂ a u β = ((a : ℝ) - β) * delay d₁ d₂ u + 1 / 2 * (delay d₁ d₂ u) ^ 2 := rfl

@[simp, grind =] lemma instCost_zero_param (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) :
    instCost d₁ d₂ a u 0 = (a : ℝ) * delay d₁ d₂ u + 1 / 2 * (delay d₁ d₂ u) ^ 2 := by
  simp [instCost_def]

/-- Continuous-time long-run total average Age of Information
$\limsup_{n \to \infty} \frac{\mathbb{E}[\int_0^{D_n} \Delta(t)\,dt]}{\mathbb{E}[D_n]}$ starting
from initial age state `a₀`. -/
noncomputable def contAvgAgeFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    (∫ ω, (∫ t in (0 : ℝ)..trajDeliveryTime d₁ d₂ ω n, trajAgeTrajectory d₁ d₂ a₀ ω t)
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) /
    (∫ ω, trajDeliveryTime d₁ d₂ ω n
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀))) Filter.atTop

/-- Continuous-time long-run total average Age of Information
$\limsup_{n \to \infty} \frac{\mathbb{E}[\int_0^{D_n} \Delta(t)\,dt]}{\mathbb{E}[D_n]}$ starting
from initial age `0`. -/
noncomputable def contAvgAge (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) : ℝ :=
  contAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0

/-- Optimal continuous-time total average Age of Information starting from `a₀`. -/
noncomputable def contOptAvgAgeFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (a₀ : AgeState d₁ d₂) : ℝ :=
  ⨅ π : CausalPolicy d₁ d₂, contAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀

/-- Optimal continuous-time total average Age of Information starting from initial age `0`. -/
noncomputable def contOptAvgAge (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) : ℝ :=
  contOptAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0

/-- Discrete stage-area ratio expression for time-average expected Age of Information starting
from initial age state `a₀`. -/
noncomputable def avgAgeFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    (∑ i ∈ Finset.range n,
      ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) /
    (∑ i ∈ Finset.range n,
      ∫ ω, delay d₁ d₂ (ω i).2
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀))) Filter.atTop

/-- Time-average expected Age of Information $\bar{\Delta}(\pi)$ starting from initial age `0`. -/
noncomputable def avgAge (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) : ℝ :=
  avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0

/-- Optimal time-average Age of Information starting from `a₀`. -/
noncomputable def optAvgAgeFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (a₀ : AgeState d₁ d₂) : ℝ :=
  ⨅ π : CausalPolicy d₁ d₂, avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀

/-- Optimal time-average Age of Information
$\bar{\Delta}^* = \inf_{\pi \in \Pi} \bar{\Delta}(\pi)$. -/
noncomputable def optAvgAge (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) : ℝ :=
  optAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0

/-- Expectation-level area decomposition identity: for $0 < d_2 \le d_1$, the continuous-time
total average AoI `contAvgAgeFrom` from `a₀` equals the discrete stage-area ratio
`avgAgeFrom`. -/
theorem contAvgAgeFrom_eq_avgAgeFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    contAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ =
      avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ := by
  dsimp only [contAvgAgeFrom, avgAgeFrom]
  congr 1; ext n
  rw [integral_intervalIntegral_trajAgeTrajectory hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n,
    integral_trajDeliveryTime hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n]

/-- Equivalence between continuous-time total average AoI `contAvgAge` and the discrete stage-area
ratio `avgAge` from initial age `0`. -/
theorem contAvgAge_eq_avgAge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) :
    contAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π =
      avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π :=
  contAvgAgeFrom_eq_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0

/-- Equivalence between optimal continuous-time total average AoI `contOptAvgAgeFrom` and
`optAvgAgeFrom` from initial state `a₀`. -/
theorem contOptAvgAgeFrom_eq_optAvgAgeFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (a₀ : AgeState d₁ d₂) :
    contOptAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ =
      optAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ :=
  iInf_congr fun π ↦ contAvgAgeFrom_eq_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀

/-- Equivalence between optimal continuous-time total average AoI `contOptAvgAge` and `optAvgAge`
from initial age `0`. -/
theorem contOptAvgAge_eq_optAvgAge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    contOptAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ =
      optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ :=
  contOptAvgAgeFrom_eq_optAvgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0

/-- Average cost per stage $J(\pi, \beta; a_0)$ starting from initial age state `a₀`. -/
noncomputable def avgCostFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂)
    (a₀ : AgeState d₁ d₂) (β : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) Filter.atTop

/-- Average cost per stage $J(\pi, \beta)$ starting from initial age `0`. -/
noncomputable def avgCost (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (β : ℝ) : ℝ :=
  avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 β

/-- Optimal average cost per stage starting from `a₀`. -/
noncomputable def optAvgCostFrom (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (a₀ : AgeState d₁ d₂) (β : ℝ) : ℝ :=
  ⨅ π : CausalPolicy d₁ d₂, avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β

/-- Optimal average cost per stage $p(\beta) = \inf_{\pi \in \Pi} J(\pi, \beta)$. -/
noncomputable def optAvgCost (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (β : ℝ) : ℝ :=
  optAvgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0 β

private lemma stage_delay_bounds {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (i : ℕ) :
    d₂ ≤ ∫ ω, delay d₁ d₂ (ω i).2 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ∧
    ∫ ω, delay d₁ d₂ (ω i).2 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ≤ d₁ := by
  have hi := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun p ↦ delay d₁ d₂ p.2)
  exact ⟨by simpa using integral_mono (integrable_const d₂) hi fun ω ↦ right_le_delay hd₁₂ (ω i).2,
    by simpa using integral_mono hi (integrable_const d₁) fun ω ↦ delay_le_left hd₁₂ (ω i).2⟩

private lemma sum_delay_bounds {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    (n : ℝ) * d₂ ≤ ∑ i ∈ Finset.range n,
      ∫ ω, delay d₁ d₂ (ω i).2 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ∧
    ∑ i ∈ Finset.range n,
      ∫ ω, delay d₁ d₂ (ω i).2 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ≤
      (n : ℝ) * d₁ :=
  ⟨calc (n : ℝ) * d₂ = ∑ _i ∈ Finset.range n, d₂ := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).1,
   calc _ ≤ ∑ _i ∈ Finset.range n, d₁ := Finset.sum_le_sum fun i _ ↦
      (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).2
    _ = (n : ℝ) * d₁ := by simp⟩

private lemma stage_area_bounds {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (i : ℕ) :
    0 ≤ ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ∧
    ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ≤
      ((a₀ : ℝ) + d₁ / (1 - p₂)) * d₁ + 1 / 2 * d₁ ^ 2 := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hd₁_pos := hd₂.trans_le hd₁₂
  have hi_area := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i
    (fun p ↦ (p.1 : ℝ) * delay d₁ d₂ p.2 + 1 / 2 * (delay d₁ d₂ p.2) ^ 2)
  have hi_age := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun p ↦ (p.1 : ℝ))
  refine ⟨integral_nonneg fun ω ↦ (by
    have ha_nn := AgeState.nonneg hd₁_pos.le hd₂.le (ω i).1
    have hd_nn := delay_nonneg hd₁_pos.le hd₂.le (ω i).2
    positivity), ?_⟩
  have hpt : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
      ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ≤
      ((ω i).1 : ℝ) * d₁ + 1 / 2 * d₁ ^ 2 := fun ω ↦ by
    have ha_nn := AgeState.nonneg hd₁_pos.le hd₂.le (ω i).1
    have hd_nn := delay_nonneg hd₁_pos.le hd₂.le (ω i).2
    nlinarith [delay_le_left hd₁₂ (ω i).2]
  have hmono := integral_mono hi_area ((hi_age.mul_const d₁).add (integrable_const _)) hpt
  have h1 : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, ((ω i).1 : ℝ) * d₁ ∂μ =
      (∫ ω, ((ω i).1 : ℝ) ∂μ) * d₁ :=
    integral_mul_const d₁ (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ ((ω i).1 : ℝ))
  have h2 : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, (1 / 2 * d₁ ^ 2 : ℝ) ∂μ =
      1 / 2 * d₁ ^ 2 := by simp
  have hrhs : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
      (((ω i).1 : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) ∂μ =
      (∫ ω, ((ω i).1 : ℝ) ∂μ) * d₁ + 1 / 2 * d₁ ^ 2 := by
    rw [integral_add (hi_age.mul_const d₁) (integrable_const _), h1, h2]
  change ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ ≤
    ∫ ω, (((ω i).1 : ℝ) * d₁ + 1 / 2 * d₁ ^ 2) ∂μ at hmono
  rw [hrhs] at hmono
  have hage := integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i
  have hmul := mul_le_mul_of_nonneg_right hage hd₁_pos.le
  linarith

private lemma stage_cost_eq_sub {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) (i : ℕ) :
    ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
    (∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) -
    β * (∫ ω, delay d₁ d₂ (ω i).2 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) := by
  have hi_area := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i
    (fun p ↦ (p.1 : ℝ) * delay d₁ d₂ p.2 + 1 / 2 * (delay d₁ d₂ p.2) ^ 2)
  have hi_del := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun p ↦ delay d₁ d₂ p.2)
  have hfun : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β) =
      fun ω ↦ (((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2) -
        β * delay d₁ d₂ (ω i).2 := by ext ω; simp [instCost_def]; ring
  rw [hfun, integral_sub hi_area (hi_del.const_mul β), integral_const_mul]

private lemma age_ratio_cobounded_and_bounded {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) /
      (∑ i ∈ Finset.range n,
        ∫ ω, delay d₁ d₂ (ω i).2
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀))) ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) /
      (∑ i ∈ Finset.range n,
        ∫ ω, delay d₁ d₂ (ω i).2
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀))) := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  let M : ℝ := (((a₀ : ℝ) + d₁ / (1 - p₂)) * d₁ + 1 / 2 * d₁ ^ 2) / d₂
  have ha₀ := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a₀
  have hd₁ := hd₂.trans_le hd₁₂
  have hp := sub_pos.mpr hp₂_lt
  have hM : 0 ≤ M := by positivity
  have hbound : ∀ n : ℕ, 0 ≤
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
      (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ∧
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
      (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ M := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hM]
    · have hnum_nn : 0 ≤ ∑ i ∈ Finset.range n,
          ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ :=
        Finset.sum_nonneg fun i _ ↦
          (stage_area_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i).1
      have hnum_le : ∑ i ∈ Finset.range n,
          ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ ≤
          (n : ℝ) * (((a₀ : ℝ) + d₁ / (1 - p₂)) * d₁ + 1 / 2 * d₁ ^ 2) :=
        calc _ ≤ ∑ _i ∈ Finset.range n, (((a₀ : ℝ) + d₁ / (1 - p₂)) * d₁ + 1 / 2 * d₁ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦
              (stage_area_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i).2
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hden_ge := (sum_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n).1
      have hden_pos := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hd₂) hden_ge
      refine ⟨div_nonneg hnum_nn hden_pos.le, (div_le_iff₀ hden_pos).mpr ?_⟩
      calc _ ≤ (n : ℝ) * (((a₀ : ℝ) + d₁ / (1 - p₂)) * d₁ + 1 / 2 * d₁ ^ 2) := hnum_le
        _ = M * ((n : ℝ) * d₂) := by simp [M]; field_simp
        _ ≤ M * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ :=
          mul_le_mul_of_nonneg_left hden_ge hM
  exact ⟨Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ (hbound n).1),
    Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun n ↦ (hbound n).2)⟩

private lemma cost_seq_cobounded_and_bounded {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  let L : ℝ := -|β| * d₁
  let U : ℝ := ((a₀ : ℝ) + d₁ / (1 - p₂) + |β|) * d₁ + 1 / 2 * d₁ ^ 2
  have ha₀ := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a₀
  have hd₁ := hd₂.trans_le hd₁₂
  have hp := sub_pos.mpr hp₂_lt
  have hL : L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg β)) hd₁.le
  have hU : 0 ≤ U := add_nonneg
    (mul_nonneg (add_nonneg (add_nonneg ha₀ (div_nonneg hd₁.le hp.le)) (abs_nonneg β)) hd₁.le)
    (by positivity)
  have hbound : ∀ n : ℕ, L ≤
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ∧
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤ U := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hL, hU]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hterm_lo : ∀ i : ℕ, L ≤ ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ := fun i ↦ by
        rw [stage_cost_eq_sub hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β i]
        have ha := (stage_area_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i).1
        have hd_nn := hd₂.le.trans (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).1
        have hd_le := (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).2
        have hβd : β * (∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ |β| * d₁ :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg hd_nn]; exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β))
        simp only [L]; linarith
      have hterm_hi : ∀ i : ℕ, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤ U := fun i ↦ by
        rw [stage_cost_eq_sub hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β i]
        have ha := (stage_area_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i).2
        have hd_nn := hd₂.le.trans (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).1
        have hd_le := (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).2
        have hβd : -β * (∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ |β| * d₁ :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
            exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β))
        simp only [U]; linarith
      have hsum_lo : (n : ℝ) * L ≤ ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ :=
        calc (n : ℝ) * L = ∑ _i ∈ Finset.range n, L := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm_lo i
      have hsum_hi : ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤ (n : ℝ) * U :=
        calc _ ≤ ∑ _i ∈ Finset.range n, U := Finset.sum_le_sum fun i _ ↦ hterm_hi i
          _ = (n : ℝ) * U := by simp
      refine ⟨?_, ?_⟩
      · rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]; linarith
      · rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]; linarith
  exact ⟨Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ (hbound n).1),
    Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun n ↦ (hbound n).2)⟩

/-- Lower bound $\frac{3}{2} d_2 \le \bar{\Delta}(\pi; a_0)$ for every causal policy $\pi$. -/
theorem three_halves_mul_le_avgAgeFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    3 / 2 * d₂ ≤ avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hlim := age_ratio_cobounded_and_bounded hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀
  refine (le_limsup_iff' hlim.1 hlim.2).mpr fun y hy ↦ ?_
  have hpos : 0 < 3 / 2 * d₂ - y := sub_pos.mpr hy
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 2 * d₁) / (3 / 2 * d₂ - y))
  rw [Filter.frequently_atTop]; intro n; refine ⟨max n (N + 1), le_max_left _ _, ?_⟩
  set m := max n (N + 1)
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos N) (le_max_right _ _)
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hstage_ge : ∀ i : ℕ, 1 ≤ i →
      3 / 2 * d₂ * (∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 +
          1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hae : ∀ᵐ ω ∂μ, 3 / 2 * d₂ * delay d₁ d₂ (ω (k + 1)).2 ≤
        ((ω (k + 1)).1 : ℝ) * delay d₁ d₂ (ω (k + 1)).2 +
          1 / 2 * (delay d₁ d₂ (ω (k + 1)).2) ^ 2 := by
      filter_upwards [ae_age_le hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀] with ω hω
      have ha := hω.2 k; have hd := right_le_delay hd₁₂ (ω (k + 1)).2; nlinarith
    have hi1 := (integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (k + 1)
      (fun p ↦ delay d₁ d₂ p.2)).const_mul (3 / 2 * d₂)
    have hi2 := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (k + 1)
      (fun p ↦ (p.1 : ℝ) * delay d₁ d₂ p.2 + 1 / 2 * (delay d₁ d₂ p.2) ^ 2)
    have hmono := integral_mono_ae hi1 hi2 hae
    rwa [integral_const_mul] at hmono
  have hstage0 : 3 / 2 * d₂ * (∫ ω, delay d₁ d₂ (ω 0).2 ∂μ) - 3 / 2 * d₂ * d₁ ≤
      ∫ ω, ((ω 0).1 : ℝ) * delay d₁ d₂ (ω 0).2 + 1 / 2 * (delay d₁ d₂ (ω 0).2) ^ 2 ∂μ := by
    have h0_nn := (stage_area_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ 0).1
    have hd0_le := (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ 0).2
    nlinarith
  have hsum_ge : 3 / 2 * d₂ * (∑ i ∈ Finset.range m, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) -
      3 / 2 * d₂ * d₁ ≤
      ∑ i ∈ Finset.range m,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hm', Finset.sum_range_succ', Finset.sum_range_succ']
    have htail := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m') ↦ hstage_ge (k + 1) (by omega)
    rw [← Finset.mul_sum] at htail; linarith
  have hden_ge := (sum_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ m).1
  have hden_pos := lt_of_lt_of_le (mul_pos hm_real hd₂) hden_ge
  have hm_gt : (3 / 2 * d₁) / (3 / 2 * d₂ - y) < m := hN.trans (Nat.cast_lt.mpr (by omega))
  have hd1_lt : 3 / 2 * d₁ < (3 / 2 * d₂ - y) * m :=
    ((div_lt_iff₀ hpos).mp hm_gt).trans_eq (mul_comm _ _)
  have h_err_lt : 3 / 2 * d₂ * d₁ < (3 / 2 * d₂ - y) *
      (∑ i ∈ Finset.range m, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) := by
    calc 3 / 2 * d₂ * d₁ = d₂ * (3 / 2 * d₁) := by ring
      _ < d₂ * ((3 / 2 * d₂ - y) * m) := mul_lt_mul_of_pos_left hd1_lt hd₂
      _ = (3 / 2 * d₂ - y) * ((m : ℝ) * d₂) := by ring
      _ ≤ (3 / 2 * d₂ - y) * (∑ i ∈ Finset.range m, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) :=
        mul_le_mul_of_nonneg_left hden_ge hpos.le
  change y ≤ _ / _; rw [le_div_iff₀ hden_pos]; linarith

/-- Lower bound $\frac{3}{2} d_2 \le \bar{\Delta}(\pi)$ for every causal policy $\pi$. -/
theorem three_halves_mul_le_avgAge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (π : CausalPolicy d₁ d₂) :
    3 / 2 * d₂ ≤ avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π :=
  three_halves_mul_le_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π 0

/-- The set of achievable average ages from `a₀` is bounded below. -/
theorem bddBelow_range_avgAgeFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (a₀ : AgeState d₁ d₂) :
    BddBelow (Set.range fun π ↦ avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) :=
  ⟨3 / 2 * d₂, fun _ hy ↦ by
    rcases hy with ⟨π, rfl⟩
    exact three_halves_mul_le_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀⟩

/-- The set of achievable average ages $\bar{\Delta}(\pi)$ is bounded below by $\frac{3}{2} d_2$. -/
theorem bddBelow_range_avgAge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    BddBelow (Set.range fun π ↦ avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π) :=
  bddBelow_range_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 0

/-- Lower bound $-|\beta| d_1 \le J(\pi, \beta; a_0)$ for every causal policy $\pi$. -/
theorem neg_abs_mul_le_avgCostFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    -|β| * d₁ ≤ avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hbdd :=
    (cost_seq_cobounded_and_bounded hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β).2
  refine Filter.le_limsup_of_frequently_le ?_ hbdd
  rw [Filter.frequently_atTop]; intro n; refine ⟨max n 1, le_max_left _ _, ?_⟩
  set m := max n 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
  have hsum : (m : ℝ) * (-|β| * d₁) ≤
      ∑ i ∈ Finset.range m, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ := by
    calc (m : ℝ) * (-|β| * d₁) = ∑ _i ∈ Finset.range m, (-|β| * d₁) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
        rw [stage_cost_eq_sub hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β i]
        have ha := (stage_area_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ i).1
        have hd_nn := hd₂.le.trans (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).1
        have hd_le := (stage_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i).2
        have hβd : β * (∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ |β| * d₁ :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg hd_nn]; exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β))
        linarith
  change -|β| * d₁ ≤ (1 / (m : ℝ)) * _
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos]; linarith

/-- The set of achievable average costs from `a₀` is bounded below. -/
theorem bddBelow_range_avgCostFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    BddBelow (Set.range fun π ↦ avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β) :=
  ⟨-|β| * d₁, fun _ hy ↦ by
    rcases hy with ⟨π, rfl⟩
    exact neg_abs_mul_le_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β⟩

/-- The set of achievable average costs $J(\pi, \beta)$ is bounded below. -/
theorem bddBelow_range_avgCost {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) :
    BddBelow (Set.range fun π ↦ avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π β) :=
  bddBelow_range_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 0 β

private lemma avgCostFrom_shift_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β ≤
      avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (β + ε) + ε * d₁ ∧
    avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (β + ε) ≤
      avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β - ε * d₂ := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hdiff : ∀ n : ℕ, 1 ≤ n →
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ) -
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 (β + ε) ∂μ) =
        ε * ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) := fun n _ ↦ by
    have hterm : ∀ i,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ -
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 (β + ε) ∂μ =
        ε * ∫ ω, delay d₁ d₂ (ω i).2 ∂μ := fun i ↦ by
      rw [stage_cost_eq_sub hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β i,
        stage_cost_eq_sub hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (β + ε) i]; ring
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [hterm, ← Finset.mul_sum]; ring
  have havg_del : ∀ n : ℕ, 1 ≤ n →
      d₂ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ ∧
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ ≤ d₁ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsd := sum_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
    exact ⟨by linarith, by linarith⟩
  have hc1 := cost_seq_cobounded_and_bounded hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β
  have hc2 :=
    cost_seq_cobounded_and_bounded hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ (β + ε)
  refine ⟨(Filter.limsup_le_iff' hc1.1 hc1.2).mpr (fun y hy ↦ by
    have hy' : Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 (β + ε) ∂μ) Filter.atTop < y - ε * d₁ :=
      lt_sub_iff_add_lt.mpr hy
    filter_upwards [Filter.eventually_lt_of_limsup_lt hy' hc2.2,
      Filter.eventually_ge_atTop 1] with n hn1 hn2
    have hd := hdiff n hn2; have hmul := mul_le_mul_of_nonneg_left (havg_del n hn2).2 hε; linarith),
    (Filter.limsup_le_iff' hc2.1 hc2.2).mpr (fun y hy ↦ by
    have hy' : Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ) Filter.atTop < y + ε * d₂ :=
      sub_lt_iff_lt_add.mp hy
    filter_upwards [Filter.eventually_lt_of_limsup_lt hy' hc1.2,
      Filter.eventually_ge_atTop 1] with n hn1 hn2
    have hd := hdiff n hn2; have hmul := mul_le_mul_of_nonneg_left (havg_del n hn2).1 hε; linarith)⟩

private lemma policy_avgAgeFrom_lt_iff_avgCostFrom_lt {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ < β ↔
      avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β < 0 := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hB : ∀ n : ℕ, 1 ≤ n →
      d₂ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ ∧
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ ≤ d₁ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsd := sum_delay_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
    exact ⟨by linarith, by linarith⟩
  have h_eq_ratio : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
      (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) =
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) := fun n hn ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [one_div, inv_mul_eq_div]; rw [div_div_div_cancel_right₀ hn_ne]
  have h_eq_cost : ∀ n : ℕ,
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) -
      β * ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) := fun n ↦ by
    have hterm : ∀ i : ℕ,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
        (∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) -
        β * ∫ ω, delay d₁ d₂ (ω i).2 ∂μ :=
      stage_cost_eq_sub hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hr_bdd := age_ratio_cobounded_and_bounded hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀
  have hc_bdd := cost_seq_cobounded_and_bounded hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β
  constructor
  · intro hlt
    set δ := β - avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
    have hδ : 0 < δ := sub_pos.mpr hlt
    have h1 : Filter.limsup (fun n : ℕ ↦
        (∑ i ∈ Finset.range n,
          ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
            ∂pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) /
        (∑ i ∈ Finset.range n,
          ∫ ω, delay d₁ d₂ (ω i).2
            ∂pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) Filter.atTop < β - δ / 2 := by
      change avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ < β - δ / 2
      dsimp only [δ]; linarith
    have hev : ∀ᶠ (n : ℕ) in Filter.atTop,
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
          ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤ -(δ / 2) * d₂ := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt h1 hr_bdd.2,
        Filter.eventually_ge_atTop 1] with n hn hn1
      have hBn := hB n hn1
      have hn' : (∑ i ∈ Finset.range n,
          ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
          (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) < β - δ / 2 := hn
      rw [h_eq_ratio n hn1, div_lt_iff₀ (lt_of_lt_of_le hd₂ hBn.1)] at hn'
      have h2' : -(δ / 2) * ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
          ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ -(δ / 2) * d₂ := by nlinarith
      rw [h_eq_cost n]; linarith
    have hlim_le := Filter.limsup_le_of_le hc_bdd.1 hev
    have hneg : -(δ / 2) * d₂ < 0 := by nlinarith
    exact lt_of_le_of_lt hlim_le hneg
  · intro hlt
    set δ := -avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β
    have hδ : 0 < δ := neg_pos.mpr hlt
    have h1 : Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
          ∂pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) Filter.atTop < -(δ / 2) := by
      change avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β < -(δ / 2)
      dsimp only [δ]; linarith
    have hd₁_pos := hd₂.trans_le hd₁₂
    have hev_ratio : ∀ᶠ (n : ℕ) in Filter.atTop,
        (∑ i ∈ Finset.range n,
          ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
        (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ β - δ / (2 * d₁) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt h1 hc_bdd.2,
        Filter.eventually_ge_atTop 1] with n hn hn1
      have hBn := hB n hn1
      have hn' : (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
          ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ < -(δ / 2) := hn
      rw [h_eq_ratio n hn1, div_le_iff₀ (lt_of_lt_of_le hd₂ hBn.1)]
      have hcost_n := h_eq_cost n
      have h2 : δ / (2 * d₁) * ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
          ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) ≤ δ / 2 :=
        calc δ / (2 * d₁) * ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
              ∫ ω, delay d₁ d₂ (ω i).2 ∂μ)
          _ ≤ δ / (2 * d₁) * d₁ := mul_le_mul_of_nonneg_left hBn.2 (by positivity)
          _ = δ / 2 := by field_simp
      linarith
    have hlim_le := Filter.limsup_le_of_le hr_bdd.1 hev_ratio
    exact lt_of_le_of_lt hlim_le (sub_lt_self β (by positivity))

private lemma policy_avgAgeFrom_le_iff_avgCostFrom_le {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ ≤ β ↔
      avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β ≤ 0 := by
  have hd₁_pos := hd₂.trans_le hd₁₂
  constructor
  · intro hle
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]; set ε := δ / d₁; have hε : 0 < ε := div_pos hδ hd₁_pos
    have hlt : avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ < β + ε := by linarith
    rw [policy_avgAgeFrom_lt_iff_avgCostFrom_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt] at hlt
    have hsh := (avgCostFrom_shift_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β hε.le).1
    have hεd₁ : ε * d₁ = δ := div_mul_cancel₀ δ hd₁_pos.ne'
    linarith
  · intro hle
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsh := (avgCostFrom_shift_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β hε.le).2
    have hεd₂ : 0 < ε * d₂ := mul_pos hε hd₂
    have hlt : avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (β + ε) < 0 := by linarith
    exact (policy_avgAgeFrom_lt_iff_avgCostFrom_lt
      hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ (β + ε)).mpr hlt |>.le

/-- Strict upper-bound Dinkelbach equivalence from initial state `a₀`:
$\bar{\Delta}^*(a_0) < \beta \iff p(\beta; a_0) < 0$. -/
theorem optAvgAgeFrom_lt_iff_optAvgCostFrom_lt_zero {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    optAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ < β ↔
      optAvgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β < 0 := by
  have h1 := bddBelow_range_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt a₀
  have h2 := bddBelow_range_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt a₀ β
  rw [optAvgAgeFrom, ciInf_lt_iff h1, optAvgCostFrom, ciInf_lt_iff h2]
  exact exists_congr fun π ↦
    policy_avgAgeFrom_lt_iff_avgCostFrom_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β

/-- Weak upper-bound Dinkelbach equivalence from initial state `a₀`:
$\bar{\Delta}^*(a_0) \le \beta \iff p(\beta; a_0) \le 0$. -/
theorem optAvgAgeFrom_le_iff_optAvgCostFrom_le_zero {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    optAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ ≤ β ↔
      optAvgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β ≤ 0 := by
  have h1 := bddBelow_range_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt a₀
  have h2 := bddBelow_range_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt a₀ β
  have hd₁_pos := hd₂.trans_le hd₁₂
  constructor
  · intro hle
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]; set ε := δ / d₁; have hε : 0 < ε := div_pos hδ hd₁_pos
    have hlt : optAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ < β + ε := by linarith
    have h2' := bddBelow_range_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt a₀ (β + ε)
    rw [optAvgAgeFrom_lt_iff_optAvgCostFrom_lt_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt,
      optAvgCostFrom, ciInf_lt_iff h2'] at hlt
    obtain ⟨π, hπ⟩ := hlt
    have hsh := (avgCostFrom_shift_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β hε.le).1
    have hεd₁ : ε * d₁ = δ := div_mul_cancel₀ δ hd₁_pos.ne'
    have hinf := ciInf_le h2 π
    change optAvgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β ≤ _ at hinf
    linarith
  · intro hle
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hεd₂ : 0 < ε * d₂ := mul_pos hε hd₂
    have hlt : optAvgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β < ε * d₂ := by linarith
    rw [optAvgCostFrom, ciInf_lt_iff h2] at hlt
    obtain ⟨π, hπ⟩ := hlt
    have hsh := (avgCostFrom_shift_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ β hε.le).2
    have hneg : avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (β + ε) < 0 := by linarith
    rw [← policy_avgAgeFrom_lt_iff_avgCostFrom_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt]
      at hneg
    have hinf := ciInf_le h1 π
    change optAvgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ ≤ _ at hinf
    linarith

/-- Weak upper-bound Dinkelbach equivalence: $\bar{\Delta}^* \le \beta \iff p(\beta) \le 0$. -/
theorem optAvgAge_le_iff_optAvgCost_le_zero {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) :
    optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ≤ β ↔
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β ≤ 0 :=
  optAvgAgeFrom_le_iff_optAvgCostFrom_le_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 0 β

/-- Strict upper-bound Dinkelbach equivalence: $\bar{\Delta}^* < \beta \iff p(\beta) < 0$. -/
theorem optAvgAge_lt_iff_optAvgCost_lt_zero {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) :
    optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ < β ↔
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β < 0 :=
  optAvgAgeFrom_lt_iff_optAvgCostFrom_lt_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 0 β

/-- Strict lower-bound Dinkelbach equivalence: $\beta < \bar{\Delta}^* \iff 0 < p(\beta)$. -/
theorem lt_optAvgAge_iff_zero_lt_optAvgCost {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) :
    β < optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ↔
      0 < optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  rw [← not_le, ← not_le,
    optAvgAge_le_iff_optAvgCost_le_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β]

/-- Root characterization of optimal AoI: $\bar{\Delta}^* = \beta \iff p(\beta) = 0$. -/
theorem optAvgAge_eq_iff_optAvgCost_eq_zero {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ) :
    optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ = β ↔
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff,
    optAvgAge_le_iff_optAvgCost_le_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β,
    ← not_lt (b := β), ← not_lt (b := (0 : ℝ)),
    optAvgAge_lt_iff_optAvgCost_lt_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β]

/-- Policy optimality equivalence at $p(\beta) = 0$: $\bar{\Delta}(\pi) = \bar{\Delta}^* \iff
J(\pi, \beta) = p(\beta)$. -/
theorem avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ)
    (hβ : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β = 0)
    (π : CausalPolicy d₁ d₂) :
    avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π =
      optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ↔
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π β =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  have hopt_eq :=
    (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β).mpr hβ
  have hb_age := bddBelow_range_avgAge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
  have hb_cost := bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
  have hge_age := ciInf_le hb_age π
  have hge_cost := ciInf_le hb_cost π
  have hle_iff :=
    policy_avgAgeFrom_le_iff_avgCostFrom_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π 0 β
  rw [hopt_eq, hβ]
  exact ⟨fun h ↦ le_antisymm (hle_iff.mp h.le) (hβ ▸ hge_cost),
    fun h ↦ le_antisymm (hle_iff.mpr h.le) (hopt_eq ▸ hge_age)⟩

end ObjectivesAndEquivalence

section RangeBoundsAndClosedFormCosts

/-- Lower bound $\beta_{\min} = \frac{3}{2} d_2$ on the optimal average age $\bar{\Delta}^*$. -/
noncomputable def betaMin (d₂ : ℝ) : ℝ := 3 / 2 * d₂
lemma betaMin_def (d₂ : ℝ) : betaMin d₂ = 3 / 2 * d₂ := rfl

/-- Upper bound $\beta_{\max} = \min\big\{\big(\frac{1}{1-p_1}+\frac{1}{2}\big)d_1,
\big(\frac{1}{1-p_2}+\frac{1}{2}\big)d_2\big\}$ on the optimal average age $\bar{\Delta}^*$. -/
noncomputable def betaMax (d₁ d₂ p₁ p₂ : ℝ) : ℝ :=
  min ((1 / (1 - p₁) + 1 / 2) * d₁) ((1 / (1 - p₂) + 1 / 2) * d₂)

lemma betaMax_def (d₁ d₂ p₁ p₂ : ℝ) :
    betaMax d₁ d₂ p₁ p₂ = min ((1 / (1 - p₁) + 1 / 2) * d₁) ((1 / (1 - p₂) + 1 / 2) * d₂) := rfl

/-- Stationary geometric distribution $x_l = (1 - p) p^{l - 1}$ for $l \ge 1$ ($x_0 = 0$). -/
def geomStationaryProb (p : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0 else (1 - p) * p ^ (l - 1)

@[simp, grind =] lemma geomStationaryProb_zero (p : ℝ) : geomStationaryProb p 0 = 0 := rfl
@[simp, grind =] lemma geomStationaryProb_succ (p : ℝ) (l : ℕ) :
    geomStationaryProb p (l + 1) = (1 - p) * p ^ l := rfl

lemma geomStationaryProb_balance (p : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    p * geomStationaryProb p l = geomStationaryProb p (l + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  simp [pow_succ']; ring

/-- Normalization $\sum_{l=0}^{\infty} x_l = 1$ for $0 \le p < 1$. -/
theorem tsum_geomStationaryProb {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    ∑' l : ℕ, geomStationaryProb p l = 1 := by
  have hsum : Summable (fun k : ℕ ↦ geomStationaryProb p (k + 1)) := by
    simpa only [geomStationaryProb_succ] using
      (summable_geometric_of_lt_one hp₀ hp₁).mul_left (1 - p)
  rw [(summable_nat_add_iff 1).mp hsum |>.tsum_eq_zero_add]
  simp only [geomStationaryProb_zero, geomStationaryProb_succ, zero_add, tsum_mul_left,
    tsum_geometric_of_lt_one hp₀ hp₁]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hp₁.ne')

/-- Expected stationary age $\sum_{l=0}^{\infty} l \, d \, x_l = \frac{d}{1 - p}$
for $0 \le p < 1$. -/
theorem tsum_mul_geomStationaryProb {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (d : ℝ) :
    ∑' l : ℕ, (l : ℝ) * d * geomStationaryProb p l = d / (1 - p) := by
  have hnorm : ‖p‖ < 1 := by rw [Real.norm_of_nonneg hp₀]; exact hp₁
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hs2 := summable_geometric_of_lt_one hp₀ hp₁
  have hrew : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * d * ((1 - p) * p ^ k)) =
      fun k : ℕ ↦ d * (1 - p) * ((k : ℝ) * p ^ k + p ^ k) := by ext k; push_cast; ring
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * d * geomStationaryProb p (k + 1)) := by
    simp_rw [geomStationaryProb_succ, hrew]
    exact (h1.summable.add hs2).mul_left (d * (1 - p))
  rw [(summable_nat_add_iff 1).mp hsum |>.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, geomStationaryProb_zero, mul_zero, zero_add,
    geomStationaryProb_succ, hrew, tsum_mul_left]
  rw [h1.summable.tsum_add hs2, h1.tsum_eq, tsum_geometric_of_lt_one hp₀ hp₁]
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  field_simp [hne]; ring

private lemma const_action_cesaro_age {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (u₀ : Fin 2) (hp_lt : errProb p₁ p₂ u₀ < 1) (a₀ : AgeState d₁ d₂) :
    let ζ : StationaryPolicy d₁ d₂ := fun _ ↦ u₀
    let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ)
      Filter.atTop (𝓝 (delay d₁ d₂ u₀ / (1 - errProb p₁ p₂ u₀))) := by
  intro ζ μ
  set d := delay d₁ d₂ u₀
  set p := errProb p₁ p₂ u₀
  have hp_nn := errProb_nonneg hp₁₀ hp₂₀ u₀
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp_lt.ne'
  have he_rec : ∀ i : ℕ,
      ∫ ω, ((ω i).1 : ℝ) ∂μ = p ^ i * (a₀ : ℝ) + d * (1 - p ^ i) / (1 - p) := fun i ↦ by
    induction i with
    | zero =>
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ (fun q ↦ (q.1 : ℝ))]
      fin_cases u₀ <;> simp [ζ]
    | succ i ih =>
      rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
        (fun a ↦ (a : ℝ))]
      have hae : (fun ω ↦
          (1 - errProb p₁ p₂ (ω i).2) * (AgeState.ofDelay d₁ d₂ (ω i).2 : ℝ) +
          errProb p₁ p₂ (ω i).2 * (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2 : ℝ)) =ᵐ[μ]
          fun ω ↦ d + p * ((ω i).1 : ℝ) := by
        filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀] with ω hω
        simp only [hω i, ζ, AgeState.coe_ofDelay, AgeState.coe_addDelay, d, p]; ring
      have hi := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
        (fun q ↦ (q.1 : ℝ))
      have h1 : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, (d : ℝ) ∂μ = d := by simp
      have h2 : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, p * ((ω i).1 : ℝ) ∂μ =
          p * ∫ ω, ((ω i).1 : ℝ) ∂μ :=
        integral_const_mul p (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ ((ω i).1 : ℝ))
      rw [integral_congr_ae hae, integral_add (integrable_const d) (hi.const_mul p), h1, h2, ih]
      change d + p * (p ^ i * (a₀ : ℝ) + d * (1 - p ^ i) / (1 - p)) =
        p ^ (i + 1) * (a₀ : ℝ) + d * (1 - p ^ (i + 1)) / (1 - p)
      rw [pow_succ']
      field_simp [hne]; ring
  have hrew : ∀ n : ℕ, 1 ≤ n →
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ =
        d / (1 - p) + ((a₀ : ℝ) - d / (1 - p)) * ((1 - p ^ n) / (1 - p)) / n := fun n hn ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [he_rec]
    have hsplit : (∑ i ∈ Finset.range n, (p ^ i * (a₀ : ℝ) + d * (1 - p ^ i) / (1 - p))) =
        ((a₀ : ℝ) - d / (1 - p)) * (∑ i ∈ Finset.range n, p ^ i) + n * (d / (1 - p)) := by
      have hterm : ∀ i : ℕ, p ^ i * (a₀ : ℝ) + d * (1 - p ^ i) / (1 - p) =
          ((a₀ : ℝ) - d / (1 - p)) * p ^ i + d / (1 - p) := fun i ↦ by field_simp [hne]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp_lt.ne
    have hgeom : (p ^ n - 1) / (p - 1) = (1 - p ^ n) / (1 - p) := by
      field_simp [hp1_ne, hne]; ring
    rw [hsplit, geom_sum_eq hp_lt.ne, hgeom]; field_simp [hn_ne, hne]; ring
  refine Tendsto.congr'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hrew n hn).symm) ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hp_nn hp_lt
  have hnum : Tendsto (fun n : ℕ ↦ ((a₀ : ℝ) - d / (1 - p)) * ((1 - p ^ n) / (1 - p)))
      Filter.atTop (𝓝 (((a₀ : ℝ) - d / (1 - p)) * ((1 - 0) / (1 - p)))) :=
    ((tendsto_const_nhds.sub hpow).div_const _).const_mul _
  have hdiv := hnum.div_atTop tendsto_natCast_atTop_atTop
  convert tendsto_const_nhds.add hdiv using 1
  dsimp only [d, p]; ring

private lemma const_action_avgCostFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (u₀ : Fin 2) (hp_lt : errProb p₁ p₂ u₀ < 1) (a₀ : AgeState d₁ d₂) (β : ℝ) :
    let ζ : StationaryPolicy d₁ d₂ := fun _ ↦ u₀
    avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ β =
      (delay d₁ d₂ u₀ / (1 - errProb p₁ p₂ u₀) - β + 1 / 2 * delay d₁ d₂ u₀) *
        delay d₁ d₂ u₀ := by
  intro ζ
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
  set d := delay d₁ d₂ u₀
  set p := errProb p₁ p₂ u₀
  have hcost_i : ∀ i : ℕ,
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
        ((∫ ω, ((ω i).1 : ℝ) ∂μ) - β) * d + 1 / 2 * d ^ 2 := fun i ↦ by
    rw [integral_stationary_pair_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀ i
      (fun q ↦ instCost d₁ d₂ q.1 q.2 β)]
    simp only [ζ, instCost_def, d]
    have hi := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
      (fun q ↦ (q.1 : ℝ))
    have hrew : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
        (((ω i).1 : ℝ) - β) * d + 1 / 2 * d ^ 2) =
        fun ω ↦ d * ((ω i).1 : ℝ) + (-β * d + 1 / 2 * d ^ 2) := by ext ω; ring
    rw [hrew, integral_add (hi.const_mul d) (integrable_const _), integral_const_mul,
      integral_const]
    simp; ring
  have hrew : ∀ n : ℕ, 1 ≤ n →
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
        (((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ) - β) * d +
          1 / 2 * d ^ 2 := fun n hn ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [hcost_i]
    have hsum : (∑ i ∈ Finset.range n, (((∫ ω, ((ω i).1 : ℝ) ∂μ) - β) * d + 1 / 2 * d ^ 2)) =
        (∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ) * d +
          (n : ℝ) * (-β * d + 1 / 2 * d ^ 2) := by
      have ht : ∀ i : ℕ, ((∫ ω, ((ω i).1 : ℝ) ∂μ) - β) * d + 1 / 2 * d ^ 2 =
          (∫ ω, ((ω i).1 : ℝ) ∂μ) * d + (-β * d + 1 / 2 * d ^ 2) := fun _ ↦ by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hsum]; field_simp; ring
  have htend : Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ)
      Filter.atTop (𝓝 ((d / (1 - p) - β + 1 / 2 * d) * d)) := by
    refine Tendsto.congr'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hrew n hn).symm) ?_
    have hlim := ((const_action_cesaro_age hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ u₀ hp_lt a₀).sub_const
      β).mul_const d |>.add_const (1 / 2 * d ^ 2)
    convert hlim using 1
    dsimp only [d, p]; ring
  exact htend.limsup_eq

private lemma const_action_avgAgeFrom {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (u₀ : Fin 2) (hp_lt : errProb p₁ p₂ u₀ < 1) (a₀ : AgeState d₁ d₂) :
    let ζ : StationaryPolicy d₁ d₂ := fun _ ↦ u₀
    avgAgeFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ =
      (1 / (1 - errProb p₁ p₂ u₀) + 1 / 2) * delay d₁ d₂ u₀ := by
  intro ζ
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
  set d := delay d₁ d₂ u₀
  set p := errProb p₁ p₂ u₀
  have hd_pos := delay_pos (hd₂.trans_le hd₁₂) hd₂ u₀
  have hdel_i : ∀ i : ℕ, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ = d := fun i ↦ by
    rw [integral_stationary_pair_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀ i (fun q ↦ delay d₁ d₂ q.2)]
    simp [ζ, d]
  have harea_i : ∀ i : ℕ,
      ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ =
        (∫ ω, ((ω i).1 : ℝ) ∂μ) * d + 1 / 2 * d ^ 2 := fun i ↦ by
    rw [integral_stationary_pair_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀ i
      (fun q ↦ (q.1 : ℝ) * delay d₁ d₂ q.2 + 1 / 2 * (delay d₁ d₂ q.2) ^ 2)]
    simp only [ζ, d]
    have hi := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
      (fun q ↦ (q.1 : ℝ))
    have hrew : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
        ((ω i).1 : ℝ) * d + 1 / 2 * d ^ 2) = fun ω ↦ d * ((ω i).1 : ℝ) + 1 / 2 * d ^ 2 := by
      ext ω; ring
    rw [hrew, integral_add (hi.const_mul d) (integrable_const _), integral_const_mul,
      integral_const]
    simp; ring
  have hrew : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
      (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ) =
        ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ) + 1 / 2 * d := fun n hn ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : d ≠ 0 := hd_pos.ne'
    simp_rw [harea_i, hdel_i]
    have hsum_num : (∑ i ∈ Finset.range n, ((∫ ω, ((ω i).1 : ℝ) ∂μ) * d + 1 / 2 * d ^ 2)) =
        (∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ) * d + (n : ℝ) * (1 / 2 * d ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hsum_den : (∑ _i ∈ Finset.range n, d) = (n : ℝ) * d := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_num, hsum_den]; field_simp [hd_ne, hn_ne]
  have htend : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ∂μ) /
      (∑ i ∈ Finset.range n, ∫ ω, delay d₁ d₂ (ω i).2 ∂μ))
      Filter.atTop (𝓝 ((1 / (1 - p) + 1 / 2) * d)) := by
    refine Tendsto.congr'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hrew n hn).symm) ?_
    have hlim := (const_action_cesaro_age hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ u₀ hp_lt a₀).add_const
      (1 / 2 * d)
    convert hlim using 1
    dsimp only [d, p]; ring
  exact htend.limsup_eq

/-- Exact average cost of the constant low-rate policy $\pi_1$. -/
theorem avgCost_constLowPolicy {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁_lt : p₁ < 1) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) β =
      (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ :=
  const_action_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0 (by simp [hp₁_lt]) 0 β

/-- Exact average cost of the constant high-rate policy $\pi_2$. -/
theorem avgCost_constHighPolicy {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₂_lt : p₂ < 1) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β =
      (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ :=
  const_action_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 1 (by simp [hp₂_lt]) 0 β

/-- Exact average age of the constant low-rate policy $\pi_1$. -/
theorem avgAge_constLowPolicy {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁_lt : p₁ < 1) :
    avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) =
      (1 / (1 - p₁) + 1 / 2) * d₁ :=
  const_action_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0 (by simp [hp₁_lt]) 0

/-- Exact average age of the constant high-rate policy $\pi_2$. -/
theorem avgAge_constHighPolicy {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₂_lt : p₂ < 1) :
    avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) =
      (1 / (1 - p₂) + 1 / 2) * d₂ :=
  const_action_avgAgeFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 1 (by simp [hp₂_lt]) 0

/-- Lower bound $\beta_{\min} = \frac{3}{2} d_2 \le \bar{\Delta}^*$ on optimal time-average AoI. -/
theorem optAvgAge_ge_betaMin {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    betaMin d₂ ≤ optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ := by
  rw [betaMin_def, optAvgAge, optAvgAgeFrom]
  exact le_ciInf fun π ↦ three_halves_mul_le_avgAge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π

/-- Upper bound $\bar{\Delta}^* \le \beta_{\max}$ on optimal time-average AoI from constant-rate
policies. -/
theorem optAvgAge_le_betaMax {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ≤ betaMax d₁ d₂ p₁ p₂ := by
  have hb := bddBelow_range_avgAge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  rw [betaMax_def, le_min_iff]
  refine ⟨?_, ?_⟩
  · calc optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      _ ≤ avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) :=
          ciInf_le hb (constLowPolicy d₁ d₂)
      _ = (1 / (1 - p₁) + 1 / 2) * d₁ :=
          avgAge_constLowPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁_lt
  · calc optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      _ ≤ avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) :=
          ciInf_le hb (constHighPolicy d₁ d₂)
      _ = (1 / (1 - p₂) + 1 / 2) * d₂ :=
          avgAge_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt

/-- Quadratic numerator coefficient $A_1(k_1)$ for the low-after-threshold average cost $J_1$. -/
def coeffA₁ (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) : ℝ :=
  p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * (d₂ * ((k₁ : ℝ) + 1) - d₁)

/-- Linear numerator coefficient $B_1(k_1, \beta)$ for the low-after-threshold average cost
$J_1$. -/
noncomputable def coeffB₁ (d₁ d₂ p₁ p₂ β : ℝ) (k₁ : ℕ) : ℝ :=
  -coeffA₁ d₁ d₂ p₁ p₂ k₁ +
    p₂ ^ k₁ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
    (1 - p₁) * (β * d₂ - 1 / 2 * d₂ ^ 2 - d₂ ^ 2 / (1 - p₂))

/-- Constant numerator coefficient $C_1(\beta)$ for the low-after-threshold average cost $J_1$. -/
noncomputable def coeffC₁ (d₂ p₁ p₂ β : ℝ) : ℝ :=
  (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂))

/-- Logarithmic numerator coefficient $D_1(k_1)$ for the low-after-threshold average cost $J_1$. -/
def coeffD₁ (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) : ℝ :=
  (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * d₂ * p₂ ^ k₁

/-- Quadratic numerator coefficient $A_2(k_2)$ for the high-after-threshold average cost $J_2$. -/
def coeffA₂ (d₁ d₂ p₁ p₂ : ℝ) (k₂ : ℕ) : ℝ :=
  p₁ ^ k₂ * (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * (d₁ * (1 - (k₂ : ℝ)) - d₂)

/-- Linear numerator coefficient $B_2(k_2, \beta)$ for the high-after-threshold average cost
$J_2$. -/
noncomputable def coeffB₂ (d₁ d₂ p₁ p₂ β : ℝ) (k₂ : ℕ) : ℝ :=
  -p₁ ^ k₂ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
    (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂)) -
    (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * (d₁ - d₂)

/-- Constant numerator coefficient $C_2(\beta)$ for the high-after-threshold average cost $J_2$. -/
noncomputable def coeffC₂ (d₁ p₁ p₂ β : ℝ) : ℝ :=
  (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁))

/-- Linear-geometric numerator coefficient $D_2$ for the high-after-threshold average cost $J_2$. -/
def coeffD₂ (d₁ d₂ p₁ p₂ : ℝ) : ℝ :=
  (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * d₁

/-- Closed-form average cost $J_1(y, k_1, \beta)$ under the low-after-threshold policy. -/
noncomputable def avgCostLowAfter (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) : ℝ :=
  (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ β k₁ * y + coeffC₁ d₂ p₁ p₂ β +
    coeffD₁ d₁ d₂ p₁ p₂ k₁ * y * (Real.log y / Real.log p₂)) /
  (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y)

/-- Closed-form average cost $J_2(m_2, k_2, \beta)$ under the high-after-threshold policy. -/
noncomputable def avgCostHighAfter (d₁ d₂ p₁ p₂ : ℝ) (m₂ k₂ : ℕ) (β : ℝ) : ℝ :=
  (coeffA₂ d₁ d₂ p₁ p₂ k₂ * p₁ ^ (2 * m₂) + coeffB₂ d₁ d₂ p₁ p₂ β k₂ * p₁ ^ m₂ +
    coeffC₂ d₁ p₁ p₂ β + coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂) /
  (1 - p₂ + (1 - p₁ - p₁ ^ k₂ * (1 - p₂)) * p₁ ^ m₂)

/-- At $y = 1$, $J_1(1, k_1, \beta)$ reduces to the constant low-rate average cost. -/
lemma avgCostLowAfter_one {d₁ d₂ p₁ p₂ : ℝ} (hp₁ : p₁ < 1) (hp₂ : p₂ < 1) (hp₂_pos : 0 < p₂)
    (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfter d₁ d₂ p₁ p₂ 1 k₁ β = (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ := by
  have h1 : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have h2 : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂.ne'
  have hden : p₂ ^ k₁ * (1 - p₂) ≠ 0 := mul_ne_zero (pow_ne_zero k₁ hp₂_pos.ne') h2
  simp only [avgCostLowAfter, Real.log_one, zero_div, mul_zero, add_zero, one_pow, mul_one,
    coeffA₁, coeffB₁, coeffC₁]
  have hnum_den : (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂))) = p₂ ^ k₁ * (1 - p₂) := by ring
  rw [hnum_den]; field_simp [h1, h2, hden]; ring

/-- At $m_2 = 0, k_2 = 0$, $J_2(0, 0, \beta)$ reduces to the constant high-rate average cost. -/
lemma avgCostHighAfter_zero_zero {d₁ d₂ p₁ p₂ : ℝ} (hp₁ : p₁ < 1) (hp₂ : p₂ < 1) (β : ℝ) :
    avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β = (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ := by
  have h1 : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have h2 : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂.ne'
  simp only [avgCostHighAfter, mul_zero, pow_zero, mul_one, one_mul, CharP.cast_eq_zero,
    add_zero, sub_zero, coeffA₂, coeffB₂, coeffC₂]
  have hden : 1 - p₂ + (1 - p₁ - (1 - p₂)) = 1 - p₁ := by ring
  rw [hden]; field_simp [h1, h2]; ring

end RangeBoundsAndClosedFormCosts

end Papers.arxiv_2012_09351
