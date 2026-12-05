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


public import Papers.arxiv_2012_09351.QuasiConvexity
public import Papers.arxiv_2012_09351.ThresholdAlgebra
public import Papers.arxiv_2012_09351.VanishingDiscount

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Structure of Average-Optimal Policies and Theorem 2(ii)

This module proves Theorem 1 (`THRE_PROP` (i)–(ii), in both extended-threshold and sharp
finite-threshold forms for `optAvgCost` and `optAvgAge`) and Theorem 2(ii) (`CONVEXITY` (ii)) of
Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age
of Information"* (`arXiv:2012.09351v1`).

## Main declarations

- `extLowAfterPolicy`, `extHighAfterPolicy`, `antitone_eq_extLowAfter`, `monotone_eq_extHighAfter`,
  `boundary_const_optimal_of_eq`: extended threshold policy characterizations and boundary regime
  optimality.
- `theorem1_i_ext`, `theorem1_ii_ext`, `theorem1_i_finite`, `theorem1_ii_finite`,
  `theorem1_ii_finite_of_le_betaMax`, `theorem1_i_optAvgAge`, `theorem1_ii_optAvgAge`: Theorem 1
  (`THRE_PROP` (i)–(ii)).
- `theorem2_ii_optAvgCost`, `theorem2_ii_eq_iInf_threshold`: Theorem 2 (`CONVEXITY` (ii)).

## Source correspondence

- `structure_algo.tex` (Section 4.1.1 `\label{struc}`, Theorem
  `THRE_PROP`; Section 4.2 `\label{alg}`, Theorem `CONVEXITY`
  (ii)).
- `appendix6.tex` (Appendix G `\label{convex_prop}`, Proof of
  Theorem `CONVEXITY` (ii)).

## Formalization Notes

- On the boundary $d_1(1 - p_2) = d_2(1 - p_1)$ with $d_2 < d_1$, Theorem 1(i)–(ii) require
  extended thresholds (`Option ℝ`) for general $\beta \in \mathbb{R}$, while strict inequality
  yields finite thresholds (`theorem1_i_finite`, `theorem1_ii_finite`) and $\beta \le \beta_{\max}$
  yields `constHighPolicy` (`theorem1_ii_finite_of_le_betaMax`).
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open Filter MeasureTheory ProbabilityTheory Topology

section ThresholdOptimalityAndTheorem2

/-- Extended low-after-threshold policy: `some a₁Star` selects `lowAfterThresholdPolicy d₁ d₂
a₁Star`, while `none` selects `constHighPolicy` (corresponding to threshold $a_1^* = +\infty$). -/
noncomputable def extLowAfterPolicy (d₁ d₂ : ℝ) : Option ℝ → StationaryPolicy d₁ d₂
  | some a₁Star => lowAfterThresholdPolicy d₁ d₂ a₁Star
  | none => fun _ ↦ 1

/-- Extended high-after-threshold policy: `some a₂Star` selects `highAfterThresholdPolicy d₁ d₂
a₂Star`, while `none` selects `constLowPolicy` (corresponding to threshold $a_2^* = +\infty$). -/
noncomputable def extHighAfterPolicy (d₁ d₂ : ℝ) : Option ℝ → StationaryPolicy d₁ d₂
  | some a₂Star => highAfterThresholdPolicy d₁ d₂ a₂Star
  | none => fun _ ↦ 0

/-- Evaluates `extLowAfterPolicy` at a finite threshold `some a₁Star`. -/
@[simp, grind =] lemma extLowAfterPolicy_some (d₁ d₂ a₁Star : ℝ) :
    extLowAfterPolicy d₁ d₂ (some a₁Star) = lowAfterThresholdPolicy d₁ d₂ a₁Star := rfl

/-- Evaluates `extLowAfterPolicy` at `none` ($+\infty$), yielding the constant high-rate policy. -/
@[simp, grind =] lemma extLowAfterPolicy_none (d₁ d₂ : ℝ) :
    extLowAfterPolicy d₁ d₂ none = fun _ ↦ 1 := rfl

/-- Evaluates `extHighAfterPolicy` at a finite threshold `some a₂Star`. -/
@[simp, grind =] lemma extHighAfterPolicy_some (d₁ d₂ a₂Star : ℝ) :
    extHighAfterPolicy d₁ d₂ (some a₂Star) = highAfterThresholdPolicy d₁ d₂ a₂Star := rfl

/-- Evaluates `extHighAfterPolicy` at `none` ($+\infty$), yielding the constant low-rate policy. -/
@[simp, grind =] lemma extHighAfterPolicy_none (d₁ d₂ : ℝ) :
    extHighAfterPolicy d₁ d₂ none = fun _ ↦ 0 := rfl

private lemma constHighPolicy_eq_toCausal (d₁ d₂ : ℝ) :
    StationaryPolicy.toCausalPolicy (fun _ : AgeState d₁ d₂ ↦ (1 : Fin 2)) =
      constHighPolicy d₁ d₂ := rfl

private lemma constLowPolicy_eq_toCausal (d₁ d₂ : ℝ) :
    StationaryPolicy.toCausalPolicy (fun _ : AgeState d₁ d₂ ↦ (0 : Fin 2)) =
      constLowPolicy d₁ d₂ := rfl

private lemma lowAfterThresholdPolicy_eq (d₁ d₂ a₁Star : ℝ) (a : AgeState d₁ d₂) :
    lowAfterThresholdPolicy d₁ d₂ a₁Star a = if (a : ℝ) ≤ a₁Star then 1 else 0 := rfl

private lemma highAfterThresholdPolicy_eq (d₁ d₂ a₂Star : ℝ) (a : AgeState d₁ d₂) :
    highAfterThresholdPolicy d₁ d₂ a₂Star a = if (a : ℝ) ≤ a₂Star then 0 else 1 := rfl

private lemma optAvgCost_eq (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (β : ℝ) :
    optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β =
      ⨅ π : CausalPolicy d₁ d₂, avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π β := rfl

private lemma approx_one_seq :
    let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    (∀ n : ℕ, 0 < α n ∧ α n < 1) ∧ Tendsto α Filter.atTop (𝓝 1) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith [div_pos zero_lt_one hn]⟩
  · have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

/-- Any antitone stationary deterministic policy $\pi : \mathcal{S} \to \{0, 1\}$ equals an
extended low-after-threshold policy `extLowAfterPolicy d₁ d₂ a₁Hat`. -/
theorem antitone_eq_extLowAfter {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    {π : StationaryPolicy d₁ d₂} (hanti : Antitone π) :
    ∃ a₁Hat : Option ℝ, π = extLowAfterPolicy d₁ d₂ a₁Hat := by
  classical
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  by_cases hex : ∃ a : AgeState d₁ d₂, π a = 0
  · obtain ⟨a₀, ha₀⟩ := hex
    have hfin : ({a : AgeState d₁ d₂ | π a = 0 ∧ (a : ℝ) ≤ (a₀ : ℝ)}).Finite :=
      (AgeState.finite_le hd₁ hd₂ (a₀ : ℝ)).subset fun _ h ↦ h.2
    obtain ⟨aMin, haMin_mem, haMin_le⟩ :=
      hfin.toFinset.exists_min_image id ⟨a₀, hfin.mem_toFinset.mpr ⟨ha₀, le_rfl⟩⟩
    have haMin_spec : π aMin = 0 ∧ ∀ b : AgeState d₁ d₂, π b = 0 → aMin ≤ b := by
      refine ⟨(hfin.mem_toFinset.mp haMin_mem).1, fun b hb ↦ ?_⟩
      by_cases hba : (b : ℝ) ≤ (a₀ : ℝ)
      · exact haMin_le b (hfin.mem_toFinset.mpr ⟨hb, hba⟩)
      · exact (hfin.mem_toFinset.mp haMin_mem).2.trans (le_of_not_ge hba)
    have hlt1 : ∀ b, b < aMin → π b = 1 := fun b hb ↦ by
      rcases Fin.exists_fin_two.mp ⟨π b, rfl⟩ with h0 | h1
      · exact absurd h0 fun h ↦ not_le_of_gt hb (haMin_spec.2 b h)
      · exact h1
    have hge0 : ∀ b, aMin ≤ b → π b = 0 := fun b hb ↦
      le_antisymm ((haMin_spec.1 ▸ hanti hb) : π b ≤ 0) (Fin.zero_le _)
    by_cases h0_eq : aMin = 0
    · refine ⟨some (-1), ?_⟩; ext b; rw [extLowAfterPolicy_some, lowAfterThresholdPolicy_eq]
      have hb_nn := AgeState.nonneg hd₁.le hd₂.le b
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith))),
        hge0 b (by rw [h0_eq, ← AgeState.coe_le_coe, AgeState.coe_zero]; exact hb_nn)]
    · have haMin_pos : (0 : ℝ) < (aMin : ℝ) :=
        lt_of_le_of_ne (AgeState.nonneg hd₁.le hd₂.le aMin) fun h ↦ h0_eq (AgeState.ext h.symm)
      have hP : ({b : AgeState d₁ d₂ | b < aMin}).Finite :=
        (AgeState.finite_le hd₁ hd₂ (aMin : ℝ)).subset fun _ hb ↦ hb.le
      obtain ⟨aPrev, haPrev_mem, haPrev_ge⟩ := hP.toFinset.exists_max_image id
        ⟨0, hP.mem_toFinset.mpr (AgeState.coe_lt_coe.mp (AgeState.coe_zero d₁ d₂ ▸ haMin_pos))⟩
      have haPrev_lt : (aPrev : ℝ) < (aMin : ℝ) := hP.mem_toFinset.mp haPrev_mem
      refine ⟨some (((aPrev : ℝ) + (aMin : ℝ)) / 2), ?_⟩
      ext b; rw [extLowAfterPolicy_some, lowAfterThresholdPolicy_eq]
      by_cases hb : b < aMin
      · have hle : (b : ℝ) ≤ aPrev :=
          AgeState.coe_le_coe.mpr (haPrev_ge b (hP.mem_toFinset.mpr hb))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h), hlt1 b hb]
      · have hge := le_of_not_gt hb
        have hlt' : ((aPrev : ℝ) + (aMin : ℝ)) / 2 < (b : ℝ) := by
          linarith [AgeState.coe_le_coe.mpr hge]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt')), hge0 b hge]
  · push Not at hex
    refine ⟨none, ?_⟩; ext b; rw [extLowAfterPolicy_none]
    rcases Fin.exists_fin_two.mp ⟨π b, rfl⟩ with h0 | h1
    · exact absurd h0 (hex b)
    · rw [h1]

/-- Any monotone stationary deterministic policy $\pi : \mathcal{S} \to \{0, 1\}$ equals an
extended high-after-threshold policy `extHighAfterPolicy d₁ d₂ a₂Hat`. -/
theorem monotone_eq_extHighAfter {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    {π : StationaryPolicy d₁ d₂} (hmono : Monotone π) :
    ∃ a₂Hat : Option ℝ, π = extHighAfterPolicy d₁ d₂ a₂Hat := by
  classical
  let πOpp : StationaryPolicy d₁ d₂ := fun a ↦ 1 - π a
  have hanti : Antitone πOpp := fun a b hab ↦ by
    rcases Fin.exists_fin_two.mp ⟨π a, rfl⟩ with ha | ha <;>
      rcases Fin.exists_fin_two.mp ⟨π b, rfl⟩ with hb | hb
    · simp [πOpp, ha, hb]
    · simp [πOpp, ha, hb]
    · exact absurd (ha ▸ hb ▸ hmono hab) (by decide)
    · simp [πOpp, ha, hb]
  obtain ⟨aHat, haHat⟩ := antitone_eq_extLowAfter hd₂ hd₁₂ hanti
  refine ⟨aHat, ?_⟩; ext b
  have h0 : π b = 1 - πOpp b := by
    rcases Fin.exists_fin_two.mp ⟨π b, rfl⟩ with hb | hb <;> simp [πOpp, hb]
  rw [h0, haHat]
  rcases aHat with _ | aStar
  · simp [extLowAfterPolicy_none, extHighAfterPolicy_none]
  · simp only [extLowAfterPolicy_some, extHighAfterPolicy_some, lowAfterThresholdPolicy_eq,
      highAfterThresholdPolicy_eq]; split_ifs <;> decide

/-- Boundary Poisson potential verification: when $d_1(1 - p_2) = d_2(1 - p_1)$, one of the two
constant policies `constLowPolicy` or `constHighPolicy` is average-cost optimal for every
$\beta \in \mathbb{R}$. -/
theorem boundary_const_optimal_of_eq {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (heq : d₁ * (1 - p₂) = d₂ * (1 - p₁)) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) β =
        optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β ∨
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β =
        optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  let c : ℝ := d₁ / (1 - p₁)
  have hc_eq : c = d₂ / (1 - p₂) := by
    dsimp only [c]; field_simp [h1p₁.ne', h1p₂.ne']; linarith
  let h : AgeState d₁ d₂ → ℝ := fun a ↦ c * (a : ℝ)
  let g₁ := avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) β
  let g₂ := avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β
  have hg₁ : g₁ = (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ :=
    avgCost_constLowPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁_lt β
  have hg₂ : g₂ = (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ :=
    avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt β
  have hrhs0 : ∀ a, instCost d₁ d₂ a 0 β + errProb p₁ p₂ 0 * h (AgeState.addDelay d₁ d₂ a 0) +
      (1 - errProb p₁ p₂ 0) * h (AgeState.ofDelay d₁ d₂ 0) = g₁ + h a := fun a ↦ by
    rw [instCost_def, delay_zero, errProb_zero, hg₁]
    dsimp only [h]; rw [AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_zero]
    dsimp only [c]; field_simp [h1p₁.ne']; ring
  have hrhs1 : ∀ a, instCost d₁ d₂ a 1 β + errProb p₁ p₂ 1 * h (AgeState.addDelay d₁ d₂ a 1) +
      (1 - errProb p₁ p₂ 1) * h (AgeState.ofDelay d₁ d₂ 1) = g₂ + h a := fun a ↦ by
    rw [instCost_def, delay_one, errProb_one, hg₂]
    dsimp only [h]; rw [AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_one, hc_eq]
    field_simp [h1p₂.ne']; ring
  have hlin : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀ :=
    ⟨0, c, div_nonneg hd₁ h1p₁.le, fun a ↦ by
      dsimp only [h]; rw [abs_mul, abs_of_nonneg (div_nonneg hd₁ h1p₁.le),
        abs_of_nonneg (AgeState.nonneg hd₁ hd₂.le a), add_zero]⟩
  have hb := bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
  have hopt_of_le : ∀ {π} {g : ℝ}, avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π β = g →
      g ≤ g₁ → g ≤ g₂ → avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π β =
        optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := fun {π g} hπ hle1 hle2 ↦ by
    have hpois : ∀ a u, g + h a ≤ instCost d₁ d₂ a u β +
        errProb p₁ p₂ u * h (AgeState.addDelay d₁ d₂ a u) +
        (1 - errProb p₁ p₂ u) * h (AgeState.ofDelay d₁ d₂ u) := fun a u ↦ by
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · rw [hrhs0 a]; linarith
      · rw [hrhs1 a]; linarith
    exact hπ.trans (le_antisymm (le_ciInf fun ζ ↦ le_avgCostFrom_of_poisson_ineq hd₂ hd₁₂ hp₁₀ hp₁₁
      hp₂₀ hp₂₁ hp₁₂ hp₂_lt β g h hpois hlin ζ 0) (hπ ▸ ciInf_le hb π))
  rcases le_total g₁ g₂ with h12 | h21
  · exact Or.inl (hopt_of_le rfl le_rfl h12)
  · exact Or.inr (hopt_of_le rfl h21 le_rfl)

private lemma constHigh_le_constLow_of_le_betaMax {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂)) {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ ≤ (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ := by
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr (hp₁₂.trans_lt hp₂_lt)
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have hβ₁ : β ≤ (1 / (1 - p₁) + 1 / 2) * d₁ := hβ.trans (min_le_left _ _)
  have hdiff : (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ - (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ =
      (d₁ - d₂) * ((1 / (1 - p₁) + 1 / 2) * d₁ + 1 / 2 * d₂ - β) +
        (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * d₂ / ((1 - p₁) * (1 - p₂)) := by
    field_simp [h1p₁.ne', h1p₂.ne']; ring
  rw [← sub_nonneg, hdiff]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd₁₂) (by linarith))
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hreg) hd₂.le) (mul_pos h1p₁ h1p₂).le)

/-- Extended-threshold optimality in the closed low-after-threshold regime: if
$d_1(1 - p_2) \le d_2(1 - p_1)$, then for every $\beta \in \mathbb{R}$, an extended
low-after-threshold policy `extLowAfterPolicy d₁ d₂ a₁Hat` achieves the optimal average cost. -/
theorem theorem1_i_ext {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) ≤ d₂ * (1 - p₁)) (β : ℝ) :
    ∃ a₁Hat : Option ℝ,
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (extLowAfterPolicy d₁ d₂ a₁Hat).toCausalPolicy β =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  rcases eq_or_lt_of_le hreg with heq | hlt
  · rcases boundary_const_optimal_of_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt heq β with
        hlow | hhigh
    · exact ⟨some (-1), by rw [extLowAfterPolicy_some, lowAfterThresholdPolicy_eq_zero_of_neg
        hd₂.le hd₁₂ (by norm_num : (-1 : ℝ) < 0), constLowPolicy_eq_toCausal]; exact hlow⟩
    · exact ⟨none, by rw [extLowAfterPolicy_none, constHighPolicy_eq_toCausal]; exact hhigh⟩
  · obtain ⟨hα, hα_lim⟩ := approx_one_seq
    let πSeq : ℕ → StationaryPolicy d₁ d₂ := fun n ↦
      discOptPolicyLowAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β (1 - 1 / ((n : ℝ) + 2))
    obtain ⟨φ, πStar, hφ, hlim, hopt⟩ := lemma3_candi_part1 hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      hp₁₂ hp₂_lt β _ hα hα_lim πSeq fun n a ↦ discOptPolicyLowAfter_optimal hd₂ hd₁₂ hp₁₀ hp₁₁
        hp₂₀ hp₂₁ hp₁₂ hp₂_lt β (hα n).1.le (hα n).2 a
    have hanti := lemma3_candi_part2_lowAfter hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      hp₁₂ hp₂_lt (Or.inl hlt) β _ hα hα_lim φ hφ πStar hlim
    obtain ⟨a₁Hat, rfl⟩ := antitone_eq_extLowAfter hd₂ hd₁₂ hanti
    exact ⟨a₁Hat, hopt⟩

/-- Extended-threshold optimality in the closed high-after-threshold regime: if
$d_2(1 - p_1) \le d_1(1 - p_2)$, then for every $\beta \in \mathbb{R}$, an extended
high-after-threshold policy `extHighAfterPolicy d₁ d₂ a₂Hat` achieves the optimal average cost. -/
theorem theorem1_ii_ext {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂)) (β : ℝ) :
    ∃ a₂Hat : Option ℝ,
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (extHighAfterPolicy d₁ d₂ a₂Hat).toCausalPolicy β =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  obtain ⟨hα, hα_lim⟩ := approx_one_seq
  let πSeq : ℕ → StationaryPolicy d₁ d₂ := fun n ↦
    discOptPolicyHighAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β (1 - 1 / ((n : ℝ) + 2))
  obtain ⟨φ, πStar, _, hlim, hopt⟩ := lemma3_candi_part1 hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hp₁₂ hp₂_lt β _ hα hα_lim πSeq fun n a ↦ discOptPolicyHighAfter_optimal hd₂ hd₁₂ hp₁₀ hp₁₁
      hp₂₀ hp₂₁ hp₁₂ hp₂_lt β (hα n).1.le (hα n).2 a
  have hmono := lemma3_candi_part2_highAfter hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hp₁₂ hp₂_lt hreg β _ hα φ πStar hlim
  obtain ⟨a₂Hat, rfl⟩ := monotone_eq_extHighAfter hd₂ hd₁₂ hmono
  exact ⟨a₂Hat, hopt⟩

private lemma coeffC₁_eq (d₂ p₁ p₂ β : ℝ) :
    coeffC₁ d₂ p₁ p₂ β = (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂)) := rfl

private lemma avgCostLowAfter_eq (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β =
      (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ β k₁ * y + coeffC₁ d₂ p₁ p₂ β +
        coeffD₁ d₁ d₂ p₁ p₂ k₁ * y * (Real.log y / Real.log p₂)) /
      (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y) := rfl

private lemma coeffC₂_eq (d₁ p₁ p₂ β : ℝ) :
    coeffC₂ d₁ p₁ p₂ β = (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) := rfl

private lemma avgCostHighAfter_eq (d₁ d₂ p₁ p₂ : ℝ) (m₂ k₂ : ℕ) (β : ℝ) :
    avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂ β =
      (coeffA₂ d₁ d₂ p₁ p₂ k₂ * p₁ ^ (2 * m₂) + coeffB₂ d₁ d₂ p₁ p₂ β k₂ * p₁ ^ m₂ +
        coeffC₂ d₁ p₁ p₂ β + coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂) /
      (1 - p₂ + (1 - p₁ - p₁ ^ k₂ * (1 - p₂)) * p₁ ^ m₂) := rfl

private lemma avgCostLowAfter_zero_eq {d₁ d₂ p₁ p₂ : ℝ} (hp₁ : p₁ < 1) (hp₂ : p₂ < 1)
    (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfter d₁ d₂ p₁ p₂ 0 k₁ β = (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ := by
  rw [avgCostLowAfter_eq, coeffC₁_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add, add_zero, Real.log_zero, zero_div]
  field_simp [sub_ne_zero.mpr hp₁.ne', sub_ne_zero.mpr hp₂.ne']; ring

private lemma avgCostLowAfter_strictAnti_near_zero {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) (k₁ : ℕ) (β : ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) δ,
      avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β < avgCostLowAfter d₁ d₂ p₁ p₂ 0 k₁ β := by
  have hp₂_pos : 0 < p₂ := hp₁₀.trans_lt hp₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans hp₂_lt
  have hmem := avgCostLowAfterDerivNum_tendsto_neg_atTop hd₂ hp₁₀ hp₁₂ hp₂_lt hreg k₁ β 0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨u, hu_pos, hneg⟩ := hmem
  let δ : ℝ := min u (1 / 2)
  refine ⟨δ, ⟨lt_min hu_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun y hy ↦ ?_⟩
  have hy1 : y ≤ 1 := hy.2.le.trans ((min_le_right u (1 / 2)).trans (by norm_num))
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
    (fun z ↦ avgCostLowAfter d₁ d₂ p₁ p₂ z k₁ β)
    (fun z ↦ avgCostLowAfterDeriv d₁ d₂ p₁ p₂ z k₁ β) hy.1
    ((continuousOn_avgCostLowAfter hp₁_lt hp₂_pos hp₂_lt k₁ β).mono (Set.Icc_subset_Icc_right hy1))
    fun z hz ↦ hasDerivAt_avgCostLowAfter_Ioc hp₁_lt hp₂_pos hp₂_lt k₁ β ⟨hz.1, hz.2.le.trans hy1⟩
  have hc_dist : dist c 0 < u := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact hc_mem.2.trans (hy.2.trans_le (min_le_left _ _))
  have hden_pos : 0 < (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * c) ^ 2 := sq_pos_of_pos (by
    have hc1 : c ≤ 1 := hc_mem.2.le.trans hy1
    rw [show 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * c =
        (1 - c) * (1 - p₁) + c * (p₂ ^ k₁ * (1 - p₂)) by ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hp₁_lt.le),
      mul_pos hc_mem.1 (mul_pos (pow_pos hp₂_pos k₁) (sub_pos.mpr hp₂_lt))])
  have hd_neg : avgCostLowAfterDeriv d₁ d₂ p₁ p₂ c k₁ β < 0 := by
    rw [avgCostLowAfterDeriv_def]; exact div_neg_of_neg_of_pos (hneg hc_dist hc_mem.1) hden_pos
  have hmul : avgCostLowAfterDeriv d₁ d₂ p₁ p₂ c k₁ β * (y - 0) =
      avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β - avgCostLowAfter d₁ d₂ p₁ p₂ 0 k₁ β := by
    rw [hc_eq]; exact div_mul_cancel₀ _ (sub_pos.mpr hy.1).ne'
  linarith [mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr hy.1)]

private lemma intThresM₁_eq_of {d₁ d₂ a m : ℝ} {n : ℕ} (hd₂ : 0 < d₂) (hm : m = (n : ℝ))
    (h1 : a < d₁ + m * d₂) (h2 : ∀ l < n, d₁ + (l : ℝ) * d₂ ≤ a) : intThresM₁ d₁ d₂ a = n := by
  subst hm
  rcases lt_trichotomy (intThresM₁ d₁ d₂ a) n with hlt | heq | hgt
  · exact absurd (h2 _ hlt) (not_le.mpr (lt_d₁_add_intThresM₁ d₁ hd₂ a))
  · exact heq
  · exact absurd h1 (not_lt.mpr (d₁_add_mul_le_of_lt_intThresM₁ hgt))

private lemma intThresM₂_eq_of {d₁ a : ℝ} {n : ℕ} (hd₁ : 0 < d₁)
    (h1 : a < d₁ + (n : ℝ) * d₁) (h2 : ∀ l < n, d₁ + (l : ℝ) * d₁ ≤ a) : intThresM₂ d₁ a = n := by
  rcases lt_trichotomy (intThresM₂ d₁ a) n with hlt | heq | hgt
  · exact absurd (h2 _ hlt) (not_le.mpr (lt_d₁_add_intThresM₂ hd₁ a))
  · exact heq
  · exact absurd h1 (not_lt.mpr (d₁_add_mul_le_of_lt_intThresM₂ hgt))

/-- Finite-threshold optimality in the strict low-after-threshold regime: if
$d_1(1 - p_2) < d_2(1 - p_1)$, then for every $\beta \in \mathbb{R}$, there exists a finite
threshold $a_1^* \in \mathbb{R}$ such that `lowAfterThresholdPolicy d₁ d₂ a₁Star` achieves
`optAvgCost`. -/
theorem theorem1_i_finite {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) (β : ℝ) :
    ∃ a₁Star : ℝ,
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy β =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  have hp₂_pos : 0 < p₂ := by
    by_contra hp0
    have hp2 : p₂ = 0 := le_antisymm (not_lt.mp hp0) hp₂₀
    have hp1 : p₁ = 0 := le_antisymm (hp₁₂.trans_eq hp2) hp₁₀
    simp only [hp2, hp1, sub_zero, mul_one] at hreg; linarith
  have hp₁₂_lt : p₁ < p₂ := hp₁₂.lt_of_ne fun heq ↦ by
    rw [heq] at hreg
    exact absurd (lt_of_mul_lt_mul_right hreg (sub_pos.mpr hp₂_lt).le) (not_lt.mpr hd₁₂)
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  obtain ⟨a₁Hat, hopt⟩ := theorem1_i_ext hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg.le β
  rcases a₁Hat with _ | a₁Star
  · rw [extLowAfterPolicy_none, constHighPolicy_eq_toCausal] at hopt
    let aBase : ℝ := d₁ + d₂ / 2
    let k₀ : ℕ := intThresK₁ d₁ d₂ aBase
    obtain ⟨δ, hδ, hstrict⟩ :=
      avgCostLowAfter_strictAnti_near_zero hd₂ hp₁₀ hp₁₂_lt hp₂_lt hreg k₀ β
    obtain ⟨m₁, hm₁_lt, hm₁_ge⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp₂₀ hp₂_lt).eventually
      (Iio_mem_nhds hδ.1)).and (Filter.eventually_ge_atTop 1) |>.exists
    let a₁ : ℝ := d₁ + (m₁ : ℝ) * d₂ - d₂ / 2
    have hm₁_eq : intThresM₁ d₁ d₂ a₁ = m₁ := intThresM₁_eq_of hd₂ rfl
      (by dsimp only [a₁]; linarith) fun l hl ↦ by
        have hl1 : (l : ℝ) + 1 ≤ m₁ := by exact_mod_cast Nat.succ_le_of_lt hl
        have hmul := mul_le_mul_of_nonneg_right hl1 hd₂.le
        dsimp only [a₁]; linarith
    have hM0 : intThresM₁ d₁ d₂ aBase = 1 := intThresM₁_eq_of hd₂ Nat.cast_one.symm
      (by dsimp only [aBase]; linarith) fun l hl ↦ by
        rw [Nat.lt_one_iff.mp hl]; dsimp only [aBase]; linarith
    have hm_cast : ((m₁ - 1 : ℕ) : ℝ) = (m₁ : ℝ) - 1 := by rw [Nat.cast_sub hm₁_ge, Nat.cast_one]
    have hN1 : intThresN₁ d₂ a₁ = intThresN₁ d₂ aBase + (m₁ - 1) := by
      rcases lt_trichotomy (intThresN₁ d₂ a₁) (intThresN₁ d₂ aBase + (m₁ - 1)) with hlt | heq | hgt
      · exfalso
        by_cases hlt' : intThresN₁ d₂ a₁ < m₁ - 1
        · have hle_m : (intThresN₁ d₂ a₁ : ℝ) + 1 ≤ (m₁ : ℝ) - 1 := by
            rw [← hm_cast]; exact_mod_cast Nat.succ_le_of_lt hlt'
          have hmul := mul_le_mul_of_nonneg_right hle_m hd₂.le
          have hlt_a := lt_d₂_add_intThresN₁ hd₂ a₁
          dsimp only [a₁] at hlt_a; linarith
        · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hlt')
          have hle := d₂_add_mul_le_of_lt_intThresN₁ (by omega : l < intThresN₁ d₂ aBase)
          have hlt_a := lt_d₂_add_intThresN₁ hd₂ a₁
          rw [hl, Nat.cast_add, hm_cast] at hlt_a; dsimp only [aBase, a₁] at hle hlt_a; linarith
      · exact heq
      · exfalso
        have hle := d₂_add_mul_le_of_lt_intThresN₁ (d₂ := d₂) (a₁Star := a₁) hgt
        rw [Nat.cast_add, hm_cast] at hle
        have hlt_b := lt_d₂_add_intThresN₁ hd₂ aBase
        dsimp only [aBase, a₁] at hle hlt_b; linarith
    have hk₁_eq : intThresK₁ d₁ d₂ a₁ = k₀ := by
      have hk_def : ∀ s, intThresK₁ d₁ d₂ s = intThresN₁ d₂ s - intThresM₁ d₁ d₂ s := fun _ ↦ rfl
      have := intThresM₁_le_intThresN₁ hd₂ hd₁₂ aBase
      dsimp only [k₀]; rw [hk_def, hk_def, hN1, hm₁_eq, hM0]; omega
    have hm_r : (1 : ℝ) ≤ m₁ := Nat.one_le_cast.mpr hm₁_ge
    have hcost_lt : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy d₁ d₂ a₁).toCausalPolicy β <
        avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β := by
      rw [avgCost_lowAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_pos hp₂_lt
          (by dsimp only [a₁]; nlinarith) β, hm₁_eq, hk₁_eq,
        avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt β,
        ← avgCostLowAfter_zero_eq hp₁_lt hp₂_lt k₀ β]
      exact hstrict (p₂ ^ m₁) ⟨pow_pos hp₂_pos m₁, hm₁_lt⟩
    have hb := bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
    have hle : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β ≤
        avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (lowAfterThresholdPolicy d₁ d₂ a₁).toCausalPolicy β := by
      rw [optAvgCost_eq]; exact ciInf_le hb _
    linarith
  · exact ⟨a₁Star, by rw [← hopt, extLowAfterPolicy_some]⟩

private lemma avgCost_highAfter_p1_zero {d₁ d₂ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₂_lt : p₂ < 1) (β : ℝ) :
    avgCost d₁ d₂ 0 p₂ le_rfl zero_le_one hp₂₀ hp₂₁
        (highAfterThresholdPolicy d₁ d₂ d₁).toCausalPolicy β =
      avgCost d₁ d₂ 0 p₂ le_rfl zero_le_one hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) β := by
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  have hm : intThresM₂ d₁ d₁ = 1 :=
    intThresM₂_eq_of hd₁ (by simp [hd₁]) fun l hl ↦ by rw [Nat.lt_one_iff.mp hl]; simp
  rw [avgCost_highAfterThresholdPolicy_of_ge hd₂ hd₁₂ le_rfl zero_le_one hp₂₀ hp₂₁ hp₂₀ hp₂_lt
    hd₁₂ β, hm, avgCost_constLowPolicy hd₂ hd₁₂ le_rfl zero_le_one hp₂₀ hp₂₁ zero_lt_one β]
  have h01 : ∀ k₂ : ℕ, avgCostHighAfter d₁ d₂ 0 p₂ 1 k₂ β =
      (d₁ / (1 - 0) - β + 1 / 2 * d₁) * d₁ := fun k₂ ↦ by
    rw [avgCostHighAfter_eq, coeffC₂_eq]; simp only [mul_one, pow_one, mul_zero, add_zero, sub_zero]
    field_simp [sub_ne_zero.mpr hp₂_lt.ne']; ring
  rcases intThresK₂_mem_zero_one hd₂ hd₁₂ d₁ with hk | hk <;> rw [hk, h01]

/-- Finite-threshold optimality in the strict high-after-threshold regime: if
$d_2(1 - p_1) < d_1(1 - p_2)$, then for every $\beta \in \mathbb{R}$, there exists a finite
threshold $a_2^* \in \mathbb{R}$ such that `highAfterThresholdPolicy d₁ d₂ a₂Star` achieves
`optAvgCost`. -/
theorem theorem1_ii_finite {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) < d₁ * (1 - p₂)) (β : ℝ) :
    ∃ a₂Star : ℝ,
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (highAfterThresholdPolicy d₁ d₂ a₂Star).toCausalPolicy β =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  obtain ⟨a₂Hat, hopt⟩ := theorem1_ii_ext hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg.le β
  rcases a₂Hat with _ | a₂Star
  · rw [extHighAfterPolicy_none, constLowPolicy_eq_toCausal] at hopt
    rcases eq_or_lt_of_le hp₁₀ with rfl | hp₁_pos
    · exact ⟨d₁, by rw [avgCost_highAfter_p1_zero hd₂ hd₁₂ hp₂₀ hp₂₁ hp₂_lt β, hopt]⟩
    · have hD2_neg : coeffD₂ d₁ d₂ p₁ p₂ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hreg) hd₁
      have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
      have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
      let A := coeffA₂ d₁ d₂ p₁ p₂ 0; let B := coeffB₂ d₁ d₂ p₁ p₂ β 0
      let C := coeffC₂ d₁ p₁ p₂ β; let D := coeffD₂ d₁ d₂ p₁ p₂
      have hC_eq : C / (1 - p₂) = (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ := by
        rw [show C = coeffC₂ d₁ p₁ p₂ β from rfl, coeffC₂_eq]
        field_simp [h1p₂.ne', h1p₁.ne']; ring
      let K := |A| + |B| + |(C / (1 - p₂)) * (p₂ - p₁)|
      obtain ⟨m, hm⟩ := exists_nat_gt (K / (-D))
      set m₂ := max m 1
      have hm₂_ge : 1 ≤ m₂ := le_max_right _ _
      have hm_pos : 0 < p₁ ^ m₂ := pow_pos hp₁_pos m₂
      have hp₁m_le : p₁ ^ m₂ ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
      have hDm : D * (m₂ : ℝ) < -K := by
        have := (div_lt_iff₀ (neg_pos.mpr hD2_neg)).mp
          (hm.trans_le (Nat.cast_le.mpr (le_max_left m 1)))
        linarith
      have hnum_lt : A * p₁ ^ (2 * m₂) + B * p₁ ^ m₂ + C + D * (m₂ : ℝ) * p₁ ^ m₂ <
          (C / (1 - p₂)) * (1 - p₂ + (p₂ - p₁) * p₁ ^ m₂) := by
        have hdiff : (A * p₁ ^ (2 * m₂) + B * p₁ ^ m₂ + C + D * (m₂ : ℝ) * p₁ ^ m₂) -
            (C / (1 - p₂)) * (1 - p₂ + (p₂ - p₁) * p₁ ^ m₂) =
            p₁ ^ m₂ * (A * p₁ ^ m₂ + B - (C / (1 - p₂)) * (p₂ - p₁) + D * (m₂ : ℝ)) := by
          rw [two_mul, pow_add]; field_simp [h1p₂.ne']; ring
        rw [← sub_neg, hdiff]
        refine mul_neg_of_pos_of_neg hm_pos ?_
        have h1 : A * p₁ ^ m₂ ≤ |A| := (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hp₁₀ m₂)]
          exact mul_le_of_le_one_right (abs_nonneg A) hp₁m_le)
        linarith [le_abs_self B, neg_le_abs ((C / (1 - p₂)) * (p₂ - p₁))]
      let a₂ : ℝ := (m₂ : ℝ) * d₁ + d₂ / 2
      have hm₂_eq : intThresM₂ d₁ a₂ = m₂ := intThresM₂_eq_of hd₁
        (by dsimp only [a₂]; linarith) fun l hl ↦ by
          have hl1 : (l : ℝ) + 1 ≤ m₂ := by exact_mod_cast Nat.succ_le_of_lt hl
          have hmul := mul_le_mul_of_nonneg_right hl1 hd₁.le
          dsimp only [a₂]; linarith
      have hk₂_eq : intThresK₂ d₁ d₂ a₂ = 0 := by
        have hn_le : intThresN₂ d₁ d₂ a₂ ≤ m₂ := by
          by_contra hgt
          have hle := d₂_add_mul_le_of_lt_intThresN₂ (d₁ := d₁) (d₂ := d₂) (a₂Star := a₂)
            (not_le.mp hgt)
          dsimp only [a₂] at hle; linarith
        have hm_le_n := intThresM₂_le_intThresN₂ hd₁ hd₁₂ a₂
        rw [hm₂_eq] at hm_le_n
        have hk_def : intThresK₂ d₁ d₂ a₂ = intThresN₂ d₁ d₂ a₂ - intThresM₂ d₁ a₂ := rfl
        rw [hk_def, le_antisymm hn_le hm_le_n, hm₂_eq, Nat.sub_self]
      have hden_rew : 1 - p₂ + (1 - p₁ - p₁ ^ 0 * (1 - p₂)) * p₁ ^ m₂ =
          1 - p₂ + (p₂ - p₁) * p₁ ^ m₂ := by rw [pow_zero, one_mul]; ring
      have hden_pos : 0 < 1 - p₂ + (p₂ - p₁) * p₁ ^ m₂ := by
        rw [← hden_rew, show 1 - p₂ + (1 - p₁ - p₁ ^ 0 * (1 - p₂)) * p₁ ^ m₂ =
            (1 - p₂) * (1 - p₁ ^ m₂) + (1 - p₁) * p₁ ^ m₂ by rw [pow_zero, one_mul]; ring]
        exact add_pos (mul_pos h1p₂ (sub_pos.mpr (pow_lt_one₀ hp₁₀ hp₁_lt (by omega))))
          (mul_pos h1p₁ hm_pos)
      have hm_r : (1 : ℝ) ≤ m₂ := Nat.one_le_cast.mpr hm₂_ge
      have hJ_lt : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (highAfterThresholdPolicy d₁ d₂ a₂).toCausalPolicy β <
          avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) β := by
        rw [avgCost_highAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
            (by dsimp only [a₂]; nlinarith) β, hm₂_eq, hk₂_eq,
          avgCost_constLowPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁_lt β, ← hC_eq,
          avgCostHighAfter_eq, hden_rew]
        exact (div_lt_iff₀ hden_pos).mpr hnum_lt
      have hb := bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
      have hle : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β ≤
          avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
            (highAfterThresholdPolicy d₁ d₂ a₂).toCausalPolicy β := by
        rw [optAvgCost_eq]; exact ciInf_le hb _
      linarith
  · exact ⟨a₂Star, by rw [← hopt, extHighAfterPolicy_some]⟩

/-- When $d_2(1 - p_1) \le d_1(1 - p_2)$ and $\beta \le \beta_{\max}$, the constant high-rate
policy `constHighPolicy d₁ d₂` (equivalently `highAfterThresholdPolicy d₁ d₂ (-1)`) achieves
optimal average cost. -/
theorem theorem1_ii_finite_of_le_betaMax {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β =
        optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β ∧
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (highAfterThresholdPolicy d₁ d₂ (-1)).toCausalPolicy β =
        optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  obtain ⟨a₂Hat, hopt⟩ := theorem1_ii_ext hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg β
  have hconst_le : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β ≤
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (extHighAfterPolicy d₁ d₂ a₂Hat).toCausalPolicy β := by
    rw [avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt β,
      ← avgCostHighAfter_zero_zero hp₁_lt hp₂_lt β]
    rcases a₂Hat with _ | a₂Star
    · rw [extHighAfterPolicy_none, constLowPolicy_eq_toCausal,
        avgCost_constLowPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁_lt β,
        avgCostHighAfter_zero_zero hp₁_lt hp₂_lt β]
      exact constHigh_le_constLow_of_le_betaMax hd₂ hd₁₂ hp₁₂ hp₂_lt hreg hβ
    · rw [extHighAfterPolicy_some]
      by_cases ha : a₂Star < d₂
      · rw [avgCost_highAfterThresholdPolicy_of_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt ha β,
          avgCostHighAfter_zero_zero hp₁_lt hp₂_lt β]
      · rw [avgCost_highAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
          (not_lt.mp ha) β]
        exact avgCostHighAfter_zero_zero_le hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ
          (intThresM₂ d₁ a₂Star) (intThresK₂_mem_zero_one hd₂ hd₁₂ a₂Star)
  have h1 : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := le_antisymm (hconst_le.trans hopt.le)
    (ciInf_le (bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β) _)
  have h2 : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (highAfterThresholdPolicy d₁ d₂ (-1)).toCausalPolicy β =
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β := by
    rw [highAfterThresholdPolicy_eq_one_of_neg hd₂.le hd₁₂ (by norm_num : (-1 : ℝ) < 0),
      constHighPolicy_eq_toCausal]
  exact ⟨h1, h2.trans h1⟩

/-- Original average AoI optimality in the low-after-threshold regime: when
$d_1(1 - p_2) < d_2(1 - p_1)$, there exists a finite threshold $a_1^* \in \mathbb{R}$ such that
`lowAfterThresholdPolicy d₁ d₂ a₁Star` minimizes the long-run average AoI $\bar{\Delta}(\pi)$. -/
theorem theorem1_i_optAvgAge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) :
    ∃ a₁Star : ℝ,
      avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy =
      optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ := by
  let βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have hpStar := (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    βStar).mp rfl
  obtain ⟨a₁Star, ha₁Star⟩ := theorem1_i_finite hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg βStar
  exact ⟨a₁Star, (avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hp₁₂ hp₂_lt βStar hpStar _).mpr ha₁Star⟩

/-- Original average AoI optimality in the high-after-threshold and boundary regimes: when
$d_2(1 - p_1) \le d_1(1 - p_2)$, `constHighPolicy d₁ d₂` (equivalently
`highAfterThresholdPolicy d₁ d₂ (-1)`) minimizes the long-run average AoI $\bar{\Delta}(\pi)$. -/
theorem theorem1_ii_optAvgAge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂)) :
    avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) =
        optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ∧
      avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (highAfterThresholdPolicy d₁ d₂ (-1)).toCausalPolicy =
        optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ := by
  let βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have hpStar := (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    βStar).mp rfl
  obtain ⟨h1, h2⟩ := theorem1_ii_finite_of_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    hreg (optAvgAge_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt)
  exact ⟨(avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      hp₁₂ hp₂_lt βStar hpStar _).mpr h1,
    (avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      hp₁₂ hp₂_lt βStar hpStar _).mpr h2⟩

/-- Closed-form optimal average cost in the high-after-threshold regime: when
$d_2(1 - p_1) \le d_1(1 - p_2)$ and $\beta \le \beta_{\max}$, $p(\beta)$ equals
$J_2(0, 0, \beta) = (A_2(0) + B_2(0, \beta) + C_2(\beta)) / (1 - p_1)$. -/
theorem theorem2_ii_optAvgCost {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β = avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β ∧
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β =
        (coeffA₂ d₁ d₂ p₁ p₂ 0 + coeffB₂ d₁ d₂ p₁ p₂ β 0 + coeffC₂ d₁ p₁ p₂ β) / (1 - p₁) := by
  have h1 := (theorem1_ii_finite_of_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg hβ).1
  rw [avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt β,
    ← avgCostHighAfter_zero_zero (d₁ := d₁) (hp₁₂.trans_lt hp₂_lt) hp₂_lt β] at h1
  have hJ : avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β =
      (coeffA₂ d₁ d₂ p₁ p₂ 0 + coeffB₂ d₁ d₂ p₁ p₂ β 0 + coeffC₂ d₁ p₁ p₂ β) / (1 - p₁) := by
    rw [avgCostHighAfter_eq]
    simp only [mul_zero, pow_zero, mul_one, add_zero, one_mul, CharP.cast_eq_zero]
    rw [show 1 - p₂ + (1 - p₁ - (1 - p₂)) = 1 - p₁ by ring]
  exact ⟨h1.symm, h1.symm.trans hJ⟩

/-- Integer-threshold infimum representation of $p(\beta)$ in the high-after-threshold regime:
when $d_2(1 - p_1) \le d_1(1 - p_2)$ and $\beta \le \beta_{\max}$, $p(\beta)$ equals the infimum
of $J_2(m_2, k_2, \beta)$ over $m_2 \in \mathbb{N}$ and $k_2 \in \{0, 1\}$. -/
theorem theorem2_ii_eq_iInf_threshold {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β =
      ⨅ (m₂ : ℕ) (k₂ : Fin 2), avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂.val β := by
  have hopt := (theorem2_ii_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg hβ).1
  have hmin : ∀ (m₂ : ℕ) (k₂ : Fin 2),
      avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β ≤ avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂.val β :=
    fun m₂ k₂ ↦ avgCostHighAfter_zero_zero_le hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ m₂
      (by fin_cases k₂ <;> simp)
  have hbdd_k : ∀ m₂ : ℕ, BddBelow (Set.range fun k₂ : Fin 2 ↦
      avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂.val β) :=
    fun m₂ ↦ ⟨avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β, Set.forall_mem_range.mpr fun k₂ ↦ hmin m₂ k₂⟩
  have hbdd_m : BddBelow (Set.range fun m₂ : ℕ ↦
      ⨅ k₂ : Fin 2, avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂.val β) :=
    ⟨avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β,
      Set.forall_mem_range.mpr fun m₂ ↦ le_ciInf fun k₂ ↦ hmin m₂ k₂⟩
  rw [hopt]
  exact le_antisymm (le_ciInf fun m₂ ↦ le_ciInf fun k₂ ↦ hmin m₂ k₂)
    ((ciInf_le hbdd_m 0).trans (ciInf_le (hbdd_k 0) 0))

end ThresholdOptimalityAndTheorem2

end Papers.arxiv_2012_09351
