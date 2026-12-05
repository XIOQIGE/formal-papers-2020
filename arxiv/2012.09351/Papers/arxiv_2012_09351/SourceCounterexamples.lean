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


public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Basic
public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search
public import Papers.arxiv_2012_09351.ThresholdAlgebra

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module formalizes concrete counterexamples to the boundary finite-threshold statement in
Theorem 1 (`THRE_PROP`), the printed expressions for $B_1$ and $C_1$ in Table 1, and the
floor/ceiling bracketing step in line 218 of Algorithm 1 (`alg1`), together with intended-domain
non-vacuity witnesses for both rate regimes under standard Lean axioms for Guidan Yao, Ahmed M.
Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age of Information"*
(`arXiv:2012.09351v1`).

## Main declarations

- `erratum_theorem1_i_boundary`, `erratum_theorem1_ii_boundary`: boundary counterexamples on
  $d_1(1 - p_2) = d_2(1 - p_1)$ showing no finite threshold achieves `optAvgCost`.
- `table1PrintedB₁`, `table1PrintedC₁`, `table1PrintedAvgCostLowAfter`,
  `erratum_table1_printed_B1_C1`: discrepancy witnesses for the printed Table 1 expressions for
  $B_1$ and $C_1$.
- `alg1PrintedCandPair`, `erratum_alg1_line218_floor_ceil`: discrepancy witness for the
  floor/ceiling bracket in line 218 of Algorithm 1.
- `witness_regime1_nonvacuous`, `witness_regime2_nonvacuous`: intended-domain parameter witnesses
  certifying joint satisfiability of the hypotheses in both regimes and on the regime boundary.

## Source correspondence

- `structure_algo.tex` (Theorem `THRE_PROP`, Table 1 `notations`,
  Algorithm 1 `alg1` line 218).

## Formalization Notes

- Formalizes the compiling counterexamples documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open Filter MeasureTheory ProbabilityTheory PaperLib
open scoped Topology

private lemma coeffA₁_eq (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) : coeffA₁ d₁ d₂ p₁ p₂ k₁ =
    p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * (d₂ * ((k₁ : ℝ) + 1) - d₁) := rfl

private lemma coeffB₁_eq (d₁ d₂ p₁ p₂ β : ℝ) (k₁ : ℕ) : coeffB₁ d₁ d₂ p₁ p₂ β k₁ =
    -coeffA₁ d₁ d₂ p₁ p₂ k₁ +
      p₂ ^ k₁ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
      (1 - p₁) * (β * d₂ - 1 / 2 * d₂ ^ 2 - d₂ ^ 2 / (1 - p₂)) := rfl

private lemma coeffC₁_eq (d₂ p₁ p₂ β : ℝ) :
    coeffC₁ d₂ p₁ p₂ β = (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂)) := rfl

private lemma coeffD₁_eq (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) :
    coeffD₁ d₁ d₂ p₁ p₂ k₁ = (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * d₂ * p₂ ^ k₁ := rfl

private lemma coeffA₂_eq (d₁ d₂ p₁ p₂ : ℝ) (k₂ : ℕ) : coeffA₂ d₁ d₂ p₁ p₂ k₂ =
    p₁ ^ k₂ * (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * (d₁ * (1 - (k₂ : ℝ)) - d₂) := rfl

private lemma coeffB₂_eq (d₁ d₂ p₁ p₂ β : ℝ) (k₂ : ℕ) : coeffB₂ d₁ d₂ p₁ p₂ β k₂ =
    -p₁ ^ k₂ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
      (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂)) -
      (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * (d₁ - d₂) := rfl

private lemma coeffC₂_eq (d₁ p₁ p₂ β : ℝ) :
    coeffC₂ d₁ p₁ p₂ β = (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) := rfl

private lemma coeffD₂_eq (d₁ d₂ p₁ p₂ : ℝ) :
    coeffD₂ d₁ d₂ p₁ p₂ = (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * d₁ := rfl

private lemma avgCostLowAfter_eq (d₁ d₂ p₁ p₂ y : ℝ) (k₁ : ℕ) (β : ℝ) :
    avgCostLowAfter d₁ d₂ p₁ p₂ y k₁ β =
      (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ β k₁ * y + coeffC₁ d₂ p₁ p₂ β +
        coeffD₁ d₁ d₂ p₁ p₂ k₁ * y * (Real.log y / Real.log p₂)) /
      (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y) := rfl

private lemma avgCostHighAfter_eq (d₁ d₂ p₁ p₂ : ℝ) (m₂ k₂ : ℕ) (β : ℝ) :
    avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂ β =
      (coeffA₂ d₁ d₂ p₁ p₂ k₂ * p₁ ^ (2 * m₂) + coeffB₂ d₁ d₂ p₁ p₂ β k₂ * p₁ ^ m₂ +
        coeffC₂ d₁ p₁ p₂ β + coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂) /
      (1 - p₂ + (1 - p₁ - p₁ ^ k₂ * (1 - p₂)) * p₁ ^ m₂) := rfl

private lemma intThresK₁_eq (d₁ d₂ a₁Star : ℝ) :
    intThresK₁ d₁ d₂ a₁Star = intThresN₁ d₂ a₁Star - intThresM₁ d₁ d₂ a₁Star := rfl

private lemma betaMin_eq (d₂ : ℝ) : betaMin d₂ = 3 / 2 * d₂ := rfl

private lemma betaMax_eq (d₁ d₂ p₁ p₂ : ℝ) :
    betaMax d₁ d₂ p₁ p₂ =
      min ((1 / (1 - p₁) + 1 / 2) * d₁) ((1 / (1 - p₂) + 1 / 2) * d₂) := rfl

private lemma le_limsup_cesaro_of_tele {f : ℕ → ℝ} {g B U : ℝ}
    (hlow : ∀ n : ℕ, 1 ≤ n → g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i)
    (hf : ∀ i, f i ≤ U) (hU : 0 ≤ U) :
    g ≤ Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i) Filter.atTop := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := U) (Filter.Eventually.of_forall fun n ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hU]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum := (Finset.sum_le_sum fun i _ ↦ hf i).trans_eq
        (by simp : ∑ _ ∈ Finset.range n, U = (n : ℝ) * U)
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]; linarith
  have ht : Tendsto (fun n : ℕ ↦ g - B / (n : ℝ)) Filter.atTop (𝓝 g) := by
    simpa using (tendsto_const_nhds (x := g)).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim := Filter.limsup_le_limsup (Filter.eventually_ge_atTop 1 |>.mono hlow)
    ht.isCoboundedUnder_le hbdd
  rwa [ht.limsup_eq] at hlim

private lemma hlow_of_tele {f : ℕ → ℝ} {g h0 B : ℝ} {hval : ℕ → ℝ}
    (htele : ∀ n : ℕ, (n : ℝ) * g + h0 - hval n ≤ ∑ i ∈ Finset.range n, f i)
    (hbd : ∀ n : ℕ, |hval n| ≤ B - |h0|) :
    ∀ n : ℕ, 1 ≤ n → g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i := by
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := mul_le_mul_of_nonneg_left (htele n) (div_nonneg zero_le_one hn_pos.le)
  have hbn := (abs_le.mp (hbd n)).2
  have hb0 := (abs_le.mp (le_rfl : |h0| ≤ |h0|)).1
  have heq : (1 / (n : ℝ)) * ((n : ℝ) * g + h0 - hval n) + B / (n : ℝ) =
      g + (B + h0 - hval n) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  have hdiff : g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ((n : ℝ) * g + h0 - hval n) := by
    rw [sub_le_iff_le_add, heq, le_add_iff_nonneg_right]
    exact div_nonneg (by linarith) hn_pos.le
  exact hdiff.trans h1

section Erratum1BoundaryTheorem1

private lemma le_avgCost_of_poisson_ineq {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β g : ℝ) (h : AgeState d₁ d₂ → ℝ)
    (hpois : ∀ a u, g + h a ≤ instCost d₁ d₂ a u β +
      errProb p₁ p₂ u * h (AgeState.addDelay d₁ d₂ a u) +
      (1 - errProb p₁ p₂ u) * h (AgeState.ofDelay d₁ d₂ u))
    (hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀)
    (π : CausalPolicy d₁ d₂) :
    g ≤ avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π β := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hstep : ∀ i : ℕ, ∫ ω, h (ω i).1 ∂μ ≤
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ - g + ∫ ω, h (ω (i + 1)).1 ∂μ := fun i ↦ by
    rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i h]
    have hi_h := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i (fun q ↦ h q.1)
    have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i
      (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
    have hi_n := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i
      (fun q ↦ (1 - errProb p₁ p₂ q.2) * h (AgeState.ofDelay d₁ d₂ q.2) +
        errProb p₁ p₂ q.2 * h (AgeState.addDelay d₁ d₂ q.1 q.2))
    refine (integral_mono hi_h ((hi_c.sub (integrable_const g)).add hi_n) fun ω ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [hpois (ω i).1 (ω i).2]).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hi_c.sub (integrable_const g)) hi_n]
    dsimp only [Pi.sub_apply]
    rw [integral_sub hi_c (integrable_const g), integral_const, probReal_univ, one_smul]
  have htele : ∀ n : ℕ, (n : ℝ) * g + h 0 - ∫ ω, h (ω n).1 ∂μ ≤
      ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ := by
    intro n; induction n with
    | zero =>
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 (fun q ↦ h q.1)]
      have hts := (π.initRule 0).tsum_coe; rw [tsum_fintype, Fin.sum_univ_two] at hts
      have hsum : (∑ u : Fin 2, ((π.initRule 0) u).toReal) = 1 := by
        rw [Fin.sum_univ_two, ← ENNReal.toReal_add (PMF.apply_ne_top _ 0)
          (PMF.apply_ne_top _ 1), hts, ENNReal.toReal_one]
      have heq : ∑ u : Fin 2, ((π.initRule 0) u).toReal * h (0, u).1 = h 0 := by
        simp_rw [← Finset.sum_mul, hsum, one_mul]
      simp [heq]
    | succ n ih => rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith [hstep n]
  obtain ⟨C₀, C₁, hC₁, hbd⟩ := hbound
  let B := |h 0| + (C₁ * (0 + d₁ / (1 - p₂)) + C₀)
  have hint_bound : ∀ n : ℕ, |∫ ω, h (ω n).1 ∂μ| ≤ B - |h 0| := fun n ↦ by
    have hi_h := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 n (fun q ↦ h q.1)
    have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 n (fun q ↦ (q.1 : ℝ))
    have hage := integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π 0 n
    rw [AgeState.coe_zero] at hage
    have hmono := integral_mono hi_h.norm ((hi_a.const_mul C₁).add (integrable_const C₀))
      fun ω ↦ by simpa [Real.norm_eq_abs] using hbd (ω n).1
    change ∫ ω, ‖h (ω n).1‖ ∂μ ≤ ∫ ω, (C₁ * ((ω n).1 : ℝ) + C₀) ∂μ at hmono
    rw [integral_add (hi_a.const_mul C₁) (integrable_const C₀), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hnorm : |∫ ω, h (ω n).1 ∂μ| ≤ ∫ ω, ‖h (ω n).1‖ ∂μ :=
      (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    have hmul := mul_le_mul_of_nonneg_left hage hC₁
    dsimp only [B]; linarith
  let U : ℝ := (d₁ / (1 - p₂) + |β|) * d₁ + 1 / 2 * d₁ ^ 2
  have hterm : ∀ i : ℕ, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤ U := fun i ↦ by
    have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i
      (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
    have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i (fun q ↦ (q.1 : ℝ))
    have hmono := integral_mono hi_c
      ((hi_a.mul_const d₁).add (integrable_const (|β| * d₁ + 1 / 2 * d₁ ^ 2))) fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [instCost_def]
      have ha_nn := AgeState.nonneg hd₁ hd₂.le (ω i).1
      have hd_nn := delay_nonneg hd₁ hd₂.le (ω i).2
      have hd_le := delay_le_left hd₁₂ (ω i).2
      have h2 : -β * delay d₁ d₂ (ω i).2 ≤ |β| * d₁ := (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
        exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β)
      have h3 : 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 ≤ 1 / 2 * d₁ ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hd_le) (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hd_le ha_nn]
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hi_a.mul_const d₁) (integrable_const _), integral_mul_const,
      integral_const, probReal_univ, one_smul] at hmono
    have hage := integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π 0 i
    rw [AgeState.coe_zero, zero_add] at hage
    have hmul := mul_le_mul_of_nonneg_right hage hd₁
    dsimp only [U]; linarith
  exact le_limsup_cesaro_of_tele (hlow_of_tele htele hint_bound) hterm (by positivity)

private lemma le_optAvgCost_of_linear_pot {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β g c : ℝ) (hc₀ : 0 ≤ c)
    (h0 : ∀ a : AgeState d₁ d₂, g + c * (a : ℝ) ≤ instCost d₁ d₂ a 0 β +
      p₁ * (c * (a : ℝ) + c * d₁) + (1 - p₁) * (c * d₁))
    (h1 : ∀ a : AgeState d₁ d₂, g + c * (a : ℝ) ≤ instCost d₁ d₂ a 1 β +
      p₂ * (c * (a : ℝ) + c * d₂) + (1 - p₂) * (c * d₂)) :
    g ≤ optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  refine le_ciInf fun π ↦ le_avgCost_of_poisson_ineq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    β g (fun a ↦ c * (a : ℝ)) (fun a u ↦ ?_) ⟨0, c, hc₀, fun a ↦ ?_⟩ π
  · rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
    · simp only [AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_zero, errProb_zero]
      linarith [h0 a]
    · simp only [AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_one, errProb_one]
      linarith [h1 a]
  · rw [abs_of_nonneg (mul_nonneg hc₀ (AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a)), add_zero]

/-- Boundary counterexample on $d_1(1 - p_2) = d_2(1 - p_1)$ for the low-after-threshold family:
at $(d_1, d_2, p_1, p_2) = (2, 1, 1/3, 2/3)$ and $\beta = \beta_{\max} = \bar{\Delta}^* = 7/2$,
`constHighPolicy 2 1` achieves $J = 0$ and $\bar{\Delta} = 7/2$, whereas every finite threshold
$a_1^* \in \mathbb{R}$ in `lowAfterThresholdPolicy` incurs strictly positive cost
$J(\pi_{a_1^*}, 7/2) > 0 = p(7/2)$ and strictly larger average age
$\bar{\Delta}(\pi_{a_1^*}) > 7/2 = \bar{\Delta}^*$. -/
theorem erratum_theorem1_i_boundary :
    let d₁ : ℝ := 2
    let d₂ : ℝ := 1
    let p₁ : ℝ := 1 / 3
    let p₂ : ℝ := 2 / 3
    have hp₁₀ : 0 ≤ p₁ := by norm_num
    have hp₁₁ : p₁ ≤ 1 := by norm_num
    have hp₂₀ : 0 ≤ p₂ := by norm_num
    have hp₂₁ : p₂ ≤ 1 := by norm_num
    d₁ * (1 - p₂) = d₂ * (1 - p₁) ∧
    betaMax d₁ d₂ p₁ p₂ = 7 / 2 ∧
    optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ = 7 / 2 ∧
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) (7 / 2) = 0 ∧
    optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (7 / 2) = 0 ∧
    (∀ a₁Star : ℝ, 0 < avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy (7 / 2)) ∧
    (¬ ∃ a₁Star : ℝ, avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy (7 / 2) =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (7 / 2)) ∧
    (¬ ∃ a₁Star : ℝ, avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy =
      optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁) := by
  intro d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have ⟨hd₂, hd₁₂, hp₁₂, hp₂_lt, hp₂_pos⟩ :
      0 < d₂ ∧ d₂ ≤ d₁ ∧ p₁ ≤ p₂ ∧ p₂ < 1 ∧ 0 < p₂ := by norm_num
  have hbmax : betaMax d₁ d₂ p₁ p₂ = 7 / 2 := by rw [betaMax_eq]; norm_num
  have hhigh : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) (7 / 2) = 0 := by
    rw [avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt (7 / 2)]; norm_num
  have hopt_le : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (7 / 2) ≤ 0 := by
    have hle := ciInf_le (bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt (7 / 2))
      (constHighPolicy d₁ d₂)
    change optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (7 / 2) ≤ _ at hle; linarith
  have hopt_ge : 0 ≤ optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (7 / 2) :=
    le_optAvgCost_of_linear_pot hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt (7 / 2) 0 3 (by norm_num)
      (fun a ↦ by simp only [instCost_def, delay_zero]; dsimp only [d₁, d₂, p₁]; linarith)
      (fun a ↦ by simp only [instCost_def, delay_one]; dsimp only [d₁, d₂, p₂]; linarith)
  have hopt_eq := le_antisymm hopt_le hopt_ge
  have hage_eq := (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    (7 / 2)).mpr hopt_eq
  have hpos_low : ∀ a₁Star : ℝ, 0 < avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy (7 / 2) := fun a₁Star ↦ by
    rcases lt_or_ge a₁Star d₂ with ha_lt | ha_ge
    · rw [avgCost_lowAfterThresholdPolicy_of_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
        ha_lt (7 / 2)]; norm_num
    · rw [avgCost_lowAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_pos
        hp₂_lt ha_ge (7 / 2), avgCostLowAfter_eq]
      set m := intThresM₁ d₁ d₂ a₁Star; set k := intThresK₁ d₁ d₂ a₁Star
      have hA : coeffA₁ d₁ d₂ p₁ p₂ k = 0 := by rw [coeffA₁_eq]; norm_num
      have hD : coeffD₁ d₁ d₂ p₁ p₂ k = 0 := by rw [coeffD₁_eq]; norm_num
      have hC : coeffC₁ d₂ p₁ p₂ (7 / 2) = 0 := by rw [coeffC₁_eq]; norm_num
      have hB : coeffB₁ d₁ d₂ p₁ p₂ (7 / 2) k = p₂ ^ k * (1 / 3) := by
        rw [coeffB₁_eq, hA]; norm_num
      have hnum : 0 < coeffA₁ d₁ d₂ p₁ p₂ k * (p₂ ^ m) ^ 2 + coeffB₁ d₁ d₂ p₁ p₂ (7 / 2) k *
          p₂ ^ m + coeffC₁ d₂ p₁ p₂ (7 / 2) +
          coeffD₁ d₁ d₂ p₁ p₂ k * p₂ ^ m * (Real.log (p₂ ^ m) / Real.log p₂) := by
        rw [hA, hB, hC, hD]; simp only [zero_mul, add_zero, zero_add]; positivity
      have hden : 0 < 1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m := by
        have hp₂m_le : p₂ ^ m ≤ 1 := pow_le_one₀ hp₂₀ hp₂_lt.le
        rw [show 1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m =
          (1 - p₁) * (1 - p₂ ^ m) + (1 - p₂) * p₂ ^ k * p₂ ^ m by ring]
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - p₁) (sub_nonneg.mpr hp₂m_le),
          show (0 : ℝ) < (1 - p₂) * p₂ ^ k * p₂ ^ m by positivity]
      exact div_pos hnum hden
  refine ⟨by norm_num, hbmax, hage_eq, hhigh, hopt_eq, hpos_low,
    fun ⟨a, ha⟩ ↦ by linarith [hpos_low a], fun ⟨a, ha⟩ ↦ ?_⟩
  have := (avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hp₁₂ hp₂_lt (7 / 2) hopt_eq (lowAfterThresholdPolicy d₁ d₂ a).toCausalPolicy).mp ha
  linarith [hpos_low a]

/-- Boundary counterexample on $d_1(1 - p_2) = d_2(1 - p_1)$ for the high-after-threshold family:
at $(d_1, d_2, p_1, p_2) = (2, 1, 1/3, 2/3)$ and $\beta = 100$, `constLowPolicy 2 1` achieves
$J(\pi_1, 100) = -192$, whereas every finite threshold $a_2^* \in \mathbb{R}$ in
`highAfterThresholdPolicy` has strictly larger cost $J(\pi_{a_2^*}, 100) > -192 \ge p(100)$. -/
theorem erratum_theorem1_ii_boundary :
    let d₁ : ℝ := 2
    let d₂ : ℝ := 1
    let p₁ : ℝ := 1 / 3
    let p₂ : ℝ := 2 / 3
    have hp₁₀ : 0 ≤ p₁ := by norm_num
    have hp₁₁ : p₁ ≤ 1 := by norm_num
    have hp₂₀ : 0 ≤ p₂ := by norm_num
    have hp₂₁ : p₂ ≤ 1 := by norm_num
    d₁ * (1 - p₂) = d₂ * (1 - p₁) ∧
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) 100 = -192 ∧
    optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 100 ≤ -192 ∧
    (∀ a₂Star : ℝ, -192 < avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (highAfterThresholdPolicy d₁ d₂ a₂Star).toCausalPolicy 100) ∧
    (¬ ∃ a₂Star : ℝ, avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (highAfterThresholdPolicy d₁ d₂ a₂Star).toCausalPolicy 100 =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 100) := by
  intro d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have ⟨hd₂, hd₁₂, hp₁₂, hp₂_lt, hp₁_lt⟩ :
      0 < d₂ ∧ d₂ ≤ d₁ ∧ p₁ ≤ p₂ ∧ p₂ < 1 ∧ p₁ < 1 := by norm_num
  have hlow : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constLowPolicy d₁ d₂) 100 = -192 := by
    rw [avgCost_constLowPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁_lt 100]; norm_num
  have hopt_le : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 100 ≤ -192 := by
    have hle := ciInf_le (bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 100)
      (constLowPolicy d₁ d₂)
    change optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 100 ≤ _ at hle; linarith
  have hgt_high : ∀ a₂Star : ℝ, -192 < avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (highAfterThresholdPolicy d₁ d₂ a₂Star).toCausalPolicy 100 := fun a₂Star ↦ by
    rcases lt_or_ge a₂Star d₂ with ha_lt | ha_ge
    · rw [avgCost_highAfterThresholdPolicy_of_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
        ha_lt 100]; norm_num
    · rw [avgCost_highAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
        ha_ge 100, avgCostHighAfter_eq]
      set m := intThresM₂ d₁ a₂Star; set k := intThresK₂ d₁ d₂ a₂Star
      have hA : coeffA₂ d₁ d₂ p₁ p₂ k = 0 := by rw [coeffA₂_eq]; norm_num
      have hD : coeffD₂ d₁ d₂ p₁ p₂ = 0 := by rw [coeffD₂_eq]; norm_num
      have hC : coeffC₂ d₁ p₁ p₂ 100 = -64 := by rw [coeffC₂_eq]; norm_num
      have hB : coeffB₂ d₁ d₂ p₁ p₂ 100 k = 64 * p₁ ^ k - 193 / 3 := by
        rw [coeffB₂_eq]; norm_num; ring
      have hp₁m_pos : 0 < p₁ ^ m := pow_pos (by norm_num) m
      have hden_pos : 0 < 1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m := by
        have h1 : p₁ ^ m * p₁ ^ k ≤ 1 := calc
          p₁ ^ m * p₁ ^ k ≤ 1 * p₁ ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hp₁₀ hp₁_lt.le) (pow_nonneg hp₁₀ k)
          _ = p₁ ^ k := one_mul _
          _ ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
        rw [show 1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m =
          (1 - p₂) * (1 - p₁ ^ m * p₁ ^ k) + (1 - p₁) * p₁ ^ m by ring]
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - p₂) (sub_nonneg.mpr h1),
          show (0 : ℝ) < (1 - p₁) * p₁ ^ m by positivity]
      rw [lt_div_iff₀ hden_pos, hA, hB, hC, hD]
      nlinarith [show (0 : ℝ) < (191 / 3 : ℝ) * p₁ ^ m by positivity]
  exact ⟨by norm_num, hlow, hopt_le, hgt_high, fun ⟨a, ha⟩ ↦ by linarith [hgt_high a]⟩

end Erratum1BoundaryTheorem1

section Erratum2Table1AndAlgorithm1

private lemma intThresM₁_eq_one_of {d₁ d₂ a₁Star : ℝ} (hd₂ : 0 < d₂)
    (hle : d₁ ≤ a₁Star) (hlt : a₁Star < d₁ + d₂) : intThresM₁ d₁ d₂ a₁Star = 1 := by
  have h1 := lt_d₁_add_intThresM₁ d₁ hd₂ a₁Star
  have h0 : intThresM₁ d₁ d₂ a₁Star ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1; linarith
  have h2 : intThresM₁ d₁ d₂ a₁Star ≤ 1 := by
    by_contra hgt
    have := d₁_add_mul_le_of_lt_intThresM₁ (Nat.lt_of_not_le hgt); simp at this; linarith
  omega

private lemma intThresN₁_eq_of_one {d₂ a₁Star : ℝ} (hd₂ : 0 < d₂)
    (hle : d₂ ≤ a₁Star) (hlt : a₁Star < d₂ + d₂) : intThresN₁ d₂ a₁Star = 1 := by
  have h1 := lt_d₂_add_intThresN₁ hd₂ a₁Star
  have h0 : intThresN₁ d₂ a₁Star ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1; linarith
  have h2 : intThresN₁ d₂ a₁Star ≤ 1 := by
    by_contra hgt
    have := d₂_add_mul_le_of_lt_intThresN₁ (Nat.lt_of_not_le hgt); simp at this; linarith
  omega

/-- Printed low-after-threshold linear coefficient $B_1$ with leading term $-A_2$ in place of
$-A_1$. -/
noncomputable def table1PrintedB₁ (d₁ d₂ p₁ p₂ β : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  -coeffA₂ d₁ d₂ p₁ p₂ k₂ +
    p₂ ^ k₁ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
    (1 - p₁) * (β * d₂ - 1 / 2 * d₂ ^ 2 - d₂ ^ 2 / (1 - p₂))

/-- Printed low-after-threshold constant coefficient
$(1 - p_1)(\frac{1}{2} d_2^2 - \beta d_2 + \frac{1}{1 - p_2}) d_2^2$ carrying an outer $d_2^2$
factor. -/
noncomputable def table1PrintedC₁ (d₂ p₁ p₂ β : ℝ) : ℝ :=
  (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + 1 / (1 - p₂)) * d₂ ^ 2

/-- Low-after-threshold rational expression for $J_1(y, k_1, \beta)$ evaluated with
`table1PrintedB₁` and `table1PrintedC₁`. -/
noncomputable def table1PrintedAvgCostLowAfter
    (d₁ d₂ p₁ p₂ y : ℝ) (k₁ k₂ : ℕ) (β : ℝ) : ℝ :=
  (coeffA₁ d₁ d₂ p₁ p₂ k₁ * y ^ 2 + table1PrintedB₁ d₁ d₂ p₁ p₂ β k₁ k₂ * y +
    table1PrintedC₁ d₂ p₁ p₂ β +
    coeffD₁ d₁ d₂ p₁ p₂ k₁ * y * (Real.log y / Real.log p₂)) /
  (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * y)

/-- Discrepancy witness between `avgCost` / `avgCostLowAfter` and `table1PrintedAvgCostLowAfter`:
- At $(d_1, d_2, p_1, p_2, y, k_1, \beta) = (10, 4, 1/3, 3/5, 3/5, 0, 15)$, `avgCostLowAfter`
  equals $378 / 19$ whereas `table1PrintedAvgCostLowAfter` at $k_2 = 0$ equals $-19122 / 19$.
- For `lowAfterThresholdPolicy 10 4 11` ($m_1 = 1, k_1 = 1$), `table1PrintedB₁` differs from
  `coeffB₁` for every $k_2 \in \mathbb{N}$, `table1PrintedC₁ = -528 ≠ -8 = coeffC₁`, and `avgCost`
  differs from `table1PrintedAvgCostLowAfter` for every $k_2 \in \mathbb{N}$.
- In the strict low-rate-favored regime at
  $(d_1, d_2, p_1, p_2, \beta) = (3, 2, 1/10, 3/5, 47/12)$ and $a_1^* = 7/2$ ($m_1 = 1, k_1 = 0$),
  `avgCost = 66 / 25` differs from `table1PrintedAvgCostLowAfter` for every
  $k_2 \in \mathbb{N}$. -/
theorem erratum_table1_printed_B1_C1 :
    have hp₁₀ : (0 : ℝ) ≤ 1 / 3 := by norm_num
    have hp₁₁ : (1 / 3 : ℝ) ≤ 1 := by norm_num
    have hp₂₀ : (0 : ℝ) ≤ 3 / 5 := by norm_num
    have hp₂₁ : (3 / 5 : ℝ) ≤ 1 := by norm_num
    have hq₁₀ : (0 : ℝ) ≤ 1 / 10 := by norm_num
    have hq₁₁ : (1 / 10 : ℝ) ≤ 1 := by norm_num
    avgCostLowAfter 10 4 (1 / 3) (3 / 5) (3 / 5) 0 15 = 378 / 19 ∧
    table1PrintedAvgCostLowAfter 10 4 (1 / 3) (3 / 5) (3 / 5) 0 0 15 = -19122 / 19 ∧
    (378 / 19 : ℝ) ≠ -19122 / 19 ∧
    (∀ k₂ : ℕ,
      table1PrintedB₁ 10 4 (1 / 3) (3 / 5) 15 1 k₂ ≠ coeffB₁ 10 4 (1 / 3) (3 / 5) 15 1 ∧
      table1PrintedC₁ 4 (1 / 3) (3 / 5) 15 = -528 ∧
      coeffC₁ 4 (1 / 3) (3 / 5) 15 = -8 ∧
      avgCost 10 4 (1 / 3) (3 / 5) hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy 10 4 11).toCausalPolicy 15 ≠
      table1PrintedAvgCostLowAfter 10 4 (1 / 3) (3 / 5)
        ((3 / 5) ^ intThresM₁ 10 4 11) (intThresK₁ 10 4 11) k₂ 15) ∧
    (avgCost 3 2 (1 / 10) (3 / 5) hq₁₀ hq₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy 3 2 (7 / 2)).toCausalPolicy (47 / 12) = 66 / 25 ∧
     ∀ k₂ : ℕ, avgCost 3 2 (1 / 10) (3 / 5) hq₁₀ hq₁₁ hp₂₀ hp₂₁
       (lowAfterThresholdPolicy 3 2 (7 / 2)).toCausalPolicy (47 / 12) ≠
       table1PrintedAvgCostLowAfter 3 2 (1 / 10) (3 / 5)
         ((3 / 5) ^ intThresM₁ 3 2 (7 / 2)) (intThresK₁ 3 2 (7 / 2)) k₂ (47 / 12)) := by
  intro hp₁₀ hp₁₁ hp₂₀ hp₂₁ hq₁₀ hq₁₁
  have hlog35_ne : Real.log (3 / 5) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hexact1 : avgCostLowAfter 10 4 (1 / 3) (3 / 5) (3 / 5) 0 15 = 378 / 19 := by
    rw [avgCostLowAfter_eq, coeffA₁_eq, coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq,
      div_self hlog35_ne]; norm_num
  have hexact2 :
      table1PrintedAvgCostLowAfter 10 4 (1 / 3) (3 / 5) (3 / 5) 0 0 15 = -19122 / 19 := by
    dsimp only [table1PrintedAvgCostLowAfter, table1PrintedB₁, table1PrintedC₁]
    rw [coeffA₁_eq, coeffA₂_eq, coeffD₁_eq, div_self hlog35_ne]; norm_num
  have hm11 : intThresM₁ 10 4 11 = 1 :=
    intThresM₁_eq_one_of (by norm_num) (by norm_num) (by norm_num)
  have hn11 : intThresN₁ 4 11 = 2 := by
    have hlt := lt_d₂_add_intThresN₁ (by norm_num : (0 : ℝ) < 4) 11
    have h0 : intThresN₁ 4 11 ≠ 0 := fun h ↦ by rw [h] at hlt; norm_num at hlt
    have h1 : intThresN₁ 4 11 ≠ 1 := fun h ↦ by rw [h] at hlt; norm_num at hlt
    have hle : intThresN₁ 4 11 ≤ 2 := by
      by_contra hgt
      have h2 := d₂_add_mul_le_of_lt_intThresN₁ (Nat.lt_of_not_le hgt); norm_num at h2
    omega
  have hk11 : intThresK₁ 10 4 11 = 1 := by rw [intThresK₁_eq, hn11, hm11]
  have hpart4 : ∀ k₂ : ℕ,
      table1PrintedB₁ 10 4 (1 / 3) (3 / 5) 15 1 k₂ ≠ coeffB₁ 10 4 (1 / 3) (3 / 5) 15 1 ∧
      table1PrintedC₁ 4 (1 / 3) (3 / 5) 15 = -528 ∧
      coeffC₁ 4 (1 / 3) (3 / 5) 15 = -8 ∧
      avgCost 10 4 (1 / 3) (3 / 5) hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy 10 4 11).toCausalPolicy 15 ≠
      table1PrintedAvgCostLowAfter 10 4 (1 / 3) (3 / 5)
        ((3 / 5) ^ intThresM₁ 10 4 11) (intThresK₁ 10 4 11) k₂ 15 := by
    intro k₂
    have hC_pr : table1PrintedC₁ 4 (1 / 3) (3 / 5) 15 = -528 := by
      dsimp only [table1PrintedC₁]; norm_num
    have hC_tr : coeffC₁ 4 (1 / 3) (3 / 5) 15 = -8 := by rw [coeffC₁_eq]; norm_num
    have hA2_ne : coeffA₂ 10 4 (1 / 3) (3 / 5) k₂ ≠ 8 / 5 := by
      rw [coeffA₂_eq]; rcases k₂ with _ | k₂
      · norm_num
      · nlinarith [show (0 : ℝ) < (1 / 3 : ℝ) ^ (k₂ + 1) by positivity,
          show (10 * (1 - ((k₂ + 1 : ℕ) : ℝ)) - 4 : ℝ) ≤ -4 by push_cast; linarith]
    have hB_ne : table1PrintedB₁ 10 4 (1 / 3) (3 / 5) 15 1 k₂ ≠
        coeffB₁ 10 4 (1 / 3) (3 / 5) 15 1 := fun heq ↦ by
      dsimp only [table1PrintedB₁] at heq; rw [coeffB₁_eq] at heq
      have hA1 : coeffA₁ 10 4 (1 / 3) (3 / 5) 1 = 8 / 5 := by rw [coeffA₁_eq]; norm_num
      exact hA2_ne (by linarith)
    refine ⟨hB_ne, hC_pr, hC_tr, ?_⟩
    rw [avgCost_lowAfterThresholdPolicy_of_ge (by norm_num) (by norm_num)
      hp₁₀ hp₁₁ hp₂₀ hp₂₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) 15,
      hm11, hk11, avgCostLowAfter_eq]
    dsimp only [table1PrintedAvgCostLowAfter]
    simp only [pow_one, div_self hlog35_ne]
    intro heq
    have hmul := (div_left_inj₀ (by norm_num :
      (1 - 1 / 3 + (-1 + 1 / 3 + (3 / 5 : ℝ) * (1 - 3 / 5)) * (3 / 5)) ≠ 0)).mp heq
    have hdiff : (table1PrintedB₁ 10 4 (1 / 3) (3 / 5) 15 1 k₂ -
        coeffB₁ 10 4 (1 / 3) (3 / 5) 15 1) * (3 / 5) = 520 := by linarith
    have hA2_val : coeffA₂ 10 4 (1 / 3) (3 / 5) k₂ = -12976 / 15 := by
      dsimp only [table1PrintedB₁] at hdiff; rw [coeffB₁_eq, coeffA₁_eq] at hdiff
      push_cast at hdiff; linear_combination -5 / 3 * hdiff
    rcases k₂ with _ | k₂
    · rw [coeffA₂_eq] at hA2_val; norm_num at hA2_val
    · have hmul_all : ∀ m : ℕ, (1 / 3 : ℝ) ^ (m + 1) * (m : ℝ) ≤ 1 := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ n ih =>
          have hp_n : (1 / 3 : ℝ) ^ (n + 2) ≤ 1 / 3 := by
            rw [pow_succ']
            nlinarith [pow_le_one₀ (n := n + 1) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)]
          have hstep : (1 / 3 : ℝ) ^ (n + 1 + 1) * ((n + 1 : ℕ) : ℝ) =
              (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ (n + 1) * (n : ℝ)) + (1 / 3 : ℝ) ^ (n + 2) := by
            push_cast; ring
          linarith
      rw [coeffA₂_eq] at hA2_val
      have hp_le : (1 / 3 : ℝ) ^ (k₂ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have heq_a2 : (1 / 3 : ℝ) ^ (k₂ + 1) * (10 * (1 - 3 / 5) - 4 * (1 - 1 / 3)) *
          (10 * (1 - ((k₂ + 1 : ℕ) : ℝ)) - 4) = -(16 / 3) * (1 / 3 : ℝ) ^ (k₂ + 1) -
          (40 / 3) * ((1 / 3 : ℝ) ^ (k₂ + 1) * (k₂ : ℝ)) := by push_cast; ring
      linarith [hmul_all k₂]
  have hm32 : intThresM₁ 3 2 (7 / 2) = 1 :=
    intThresM₁_eq_one_of (by norm_num) (by norm_num) (by norm_num)
  have hn32 : intThresN₁ 2 (7 / 2) = 1 :=
    intThresN₁_eq_of_one (by norm_num) (by norm_num) (by norm_num)
  have hk32 : intThresK₁ 3 2 (7 / 2) = 0 := by rw [intThresK₁_eq, hn32, hm32]
  have hreg1_val : avgCost 3 2 (1 / 10) (3 / 5) hq₁₀ hq₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy 3 2 (7 / 2)).toCausalPolicy (47 / 12) = 66 / 25 := by
    rw [avgCost_lowAfterThresholdPolicy_of_ge (by norm_num) (by norm_num)
      hq₁₀ hq₁₁ hp₂₀ hp₂₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (47 / 12),
      hm32, hk32, avgCostLowAfter_eq, coeffA₁_eq, coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq]
    simp only [pow_one, pow_zero, div_self hlog35_ne]; norm_num
  have hreg1_ne : ∀ k₂ : ℕ, avgCost 3 2 (1 / 10) (3 / 5) hq₁₀ hq₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy 3 2 (7 / 2)).toCausalPolicy (47 / 12) ≠
      table1PrintedAvgCostLowAfter 3 2 (1 / 10) (3 / 5)
        ((3 / 5) ^ intThresM₁ 3 2 (7 / 2)) (intThresK₁ 3 2 (7 / 2)) k₂ (47 / 12) := by
    intro k₂; rw [hreg1_val, hm32, hk32]
    dsimp only [table1PrintedAvgCostLowAfter, table1PrintedB₁, table1PrintedC₁]
    rw [coeffA₁_eq, coeffA₂_eq, coeffD₁_eq]
    simp only [pow_one, pow_zero, div_self hlog35_ne]
    intro heq
    rw [eq_div_iff (by norm_num :
      (1 - 1 / 10 + (-1 + 1 / 10 + 1 * (1 - 3 / 5)) * (3 / 5) : ℝ) ≠ 0)] at heq
    have hA2 : (1 / 10 : ℝ) ^ k₂ * (3 * (1 - 3 / 5) - 2 * (1 - 1 / 10)) *
        (3 * (1 - (k₂ : ℝ)) - 2) = -537 / 20 := by
      push_cast at heq; linear_combination (5 / 3) * heq
    have hp_le : (1 / 10 : ℝ) ^ k₂ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hterm_nn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ k₂ * (k₂ : ℝ) :=
      mul_nonneg (by positivity) (Nat.cast_nonneg k₂)
    have heq_a2 : (1 / 10 : ℝ) ^ k₂ * (3 * (1 - 3 / 5) - 2 * (1 - 1 / 10)) *
        (3 * (1 - (k₂ : ℝ)) - 2) = -(3 / 5) * (1 / 10 : ℝ) ^ k₂ +
        (9 / 5) * ((1 / 10 : ℝ) ^ k₂ * (k₂ : ℝ)) := by ring
    linarith
  exact ⟨hexact1, hexact2, by norm_num, hpart4, hreg1_val, hreg1_ne⟩

/-- Printed candidate integer-exponent pair
$(t_1, t_2) = (\lfloor \log_{p_2} y_0 \rfloor, \lceil \log_{p_2} y_1 \rceil)$ evaluated from a
golden-section bracket $[y_0, y_1]$. -/
noncomputable def alg1PrintedCandPair (p₂ y₀ y₁ : ℝ) : ℕ × ℕ :=
  (Nat.floor (Real.log y₀ / Real.log p₂), Nat.ceil (Real.log y₁ / Real.log p₂))

private lemma neg_log_bounds_of_pos_le_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    let t := (1 - x) / (1 + x)
    2 * t + 2 / 3 * t ^ 3 ≤ -Real.log x ∧
      -Real.log x ≤ 2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2) := by
  intro t
  have h1px_pos : 0 < 1 + x := by linarith
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx₁) h1px_pos.le
  have h1mt : 1 - t = 2 * x / (1 + x) := by dsimp only [t]; field_simp [h1px_pos.ne']; ring
  have h1pt : 1 + t = 2 / (1 + x) := by dsimp only [t]; field_simp [h1px_pos.ne']; ring
  have ht_lt : t < 1 := by linarith [show 0 < 1 - t by rw [h1mt]; positivity]
  have hlog_eq : -Real.log x = Real.log ((1 + t) / (1 - t)) := by
    rw [show (1 + t) / (1 - t) = x⁻¹ by rw [h1pt, h1mt]; field_simp [h1px_pos.ne', hx₀.ne'],
      Real.log_inv]
  let f₁ : ℝ → ℝ := fun s ↦ Real.log ((1 + s) / (1 - s)) - (2 * s + 2 / 3 * s ^ 3)
  let f₂ : ℝ → ℝ := fun s ↦ 2 * s + 2 / 3 * s ^ 3 / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s))
  have hderiv_log : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun u ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := fun s hs ↦ by
    have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
    have h1ps : 0 < 1 + s := by linarith [hs.1]
    have hquot : HasDerivAt (fun u ↦ (1 + u) / (1 - u)) (2 / (1 - s) ^ 2) s := by
      convert ((hasDerivAt_id s).const_add (1 : ℝ)).div ((hasDerivAt_id s).const_sub (1 : ℝ))
        h1ms.ne' using 1
      · ext u; simp
      · simp only [id_eq]; ring
    convert hquot.log (div_pos h1ps h1ms).ne' using 1
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; field_simp [h1ms.ne', h1ps.ne']
  have hf₁_mono : MonotoneOn f₁ (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun s : ℝ ↦ 2 / (1 - s ^ 2) - (2 + 2 * s ^ 2))
      (fun s hs ↦ ((hderiv_log s hs).continuousAt.sub (by fun_prop)).continuousWithinAt) ?_ ?_
    · intro s hs; rw [interior_Ico] at hs
      have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * u + 2 / 3 * u ^ 3) (2 + 2 * s ^ 2) s := by
        convert ((hasDerivAt_id s).const_mul 2).add
          ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ)) using 1
        · ext u; simp
        · push_cast; ring
      exact ((hderiv_log s ⟨hs.1.le, hs.2⟩).sub hd2).hasDerivWithinAt
    · intro s hs; rw [interior_Ico] at hs
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      rw [show 2 / (1 - s ^ 2) - (2 + 2 * s ^ 2) = 2 * s ^ 4 / (1 - s ^ 2) by
        field_simp [h1ms2.ne']; ring]; positivity
  have hf₂_mono : MonotoneOn f₂ (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun s : ℝ ↦ 2 + 2 / 3 * ((3 * s ^ 2 * (1 - s ^ 2) - s ^ 3 * (-2 * s)) /
        (1 - s ^ 2) ^ 2) - 2 / (1 - s ^ 2)) ?_ ?_ ?_
    · intro s hs
      have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      exact ((by fun_prop (disch := assumption) : ContinuousAt
        (fun u : ℝ ↦ 2 * u + 2 / 3 * u ^ 3 / (1 - u ^ 2)) s).sub
          (hderiv_log s hs).continuousAt).continuousWithinAt
    · intro s hs; rw [interior_Ico] at hs
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hd_poly : HasDerivAt (fun u : ℝ ↦ 2 * u + 2 / 3 * u ^ 3 / (1 - u ^ 2))
          (2 + 2 / 3 * ((3 * s ^ 2 * (1 - s ^ 2) - s ^ 3 * (-2 * s)) / (1 - s ^ 2) ^ 2)) s := by
        convert ((hasDerivAt_id s).const_mul 2).add
          (((hasDerivAt_pow 3 s).div ((hasDerivAt_pow 2 s).const_sub (1 : ℝ))
            h1ms2.ne').const_mul (2 / 3 : ℝ)) using 1
        · ext u; simp; ring
        · push_cast; ring
      exact (hd_poly.sub (hderiv_log s ⟨hs.1.le, hs.2⟩)).hasDerivWithinAt
    · intro s hs; rw [interior_Ico] at hs
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      rw [show 2 + 2 / 3 * ((3 * s ^ 2 * (1 - s ^ 2) - s ^ 3 * (-2 * s)) / (1 - s ^ 2) ^ 2) -
        2 / (1 - s ^ 2) = (4 / 3 * s ^ 4) / (1 - s ^ 2) ^ 2 by field_simp [h1ms2.ne']; ring]
      positivity
  have h1 := hf₁_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht_nn, ht_lt⟩ ht_nn
  have h2 := hf₂_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht_nn, ht_lt⟩ ht_nn
  change f₁ 0 ≤ f₁ t at h1; change f₂ 0 ≤ f₂ t at h2
  rw [show f₁ 0 = 0 by simp [f₁]] at h1; rw [show f₂ 0 = 0 by simp [f₂]] at h2
  dsimp only [f₁] at h1; dsimp only [f₂] at h2; rw [← hlog_eq] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma div_le_div_of_pos_bounds {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : 0 < d) (hdc : d ≤ c) : a / c ≤ b / d :=
  (div_le_div_of_nonneg_right hab (hd.trans_le hdc).le).trans
    (div_le_div_of_nonneg_left (ha.trans hab) hd hdc)

private lemma neg_log_interval_of_bounds {x a b : ℝ} (ha₀ : 0 < a) (hax : a ≤ x)
    (hxb : x ≤ b) (hb₁ : b ≤ 1) :
    2 * ((1 - b) / (1 + b)) + 2 / 3 * ((1 - b) / (1 + b)) ^ 3 ≤ -Real.log x ∧
      -Real.log x ≤ 2 * ((1 - a) / (1 + a)) +
        2 / 3 * ((1 - a) / (1 + a)) ^ 3 / (1 - ((1 - a) / (1 + a)) ^ 2) :=
  ⟨(neg_log_bounds_of_pos_le_one (ha₀.trans_le hax |>.trans_le hxb) hb₁).1.trans
    (neg_le_neg (Real.log_le_log (ha₀.trans_le hax) hxb)),
   (neg_le_neg (Real.log_le_log ha₀ hax)).trans
    (neg_log_bounds_of_pos_le_one ha₀ (hax.trans (hxb.trans hb₁))).2⟩

/-- Discrepancy witness for `alg1PrintedCandPair` after golden-section narrowing on $[0, 1]$:
at $(d_1, d_2, p_1, p_2, k_1) = (3, 2, 1/10, 3/5, 0)$ and midpoint
$\beta = (\beta_{\min} + \beta_{\max})/2 = 47/12$, two golden-section steps on $[0, 1]$ produce
$(y_0, y_1) = (\tau, 1)$, where the loop guard $p_2 y_1 \ge y_0$ holds at steps $0$ and $1$ and
terminates at step $2$ ($\frac{3}{5} \cdot 1 < \tau$). At exit, `alg1PrintedCandPair` evaluates to
$(t_1, t_2) = (0, 0)$ with cost $J_1(1, 0, 47/12) = 11/4$, whereas $m = 1$ achieves strictly lower
cost $J_1(3/5, 0, 47/12) = 66/25 < 11/4$. -/
theorem erratum_alg1_line218_floor_ceil :
    let J₁ : ℝ → ℝ := fun y ↦ avgCostLowAfter 3 2 (1 / 10) (3 / 5) y 0 (47 / 12)
    let b₀ := Optimization.goldenSectionIter J₁ 0 0 1
    let b₁ := Optimization.goldenSectionIter J₁ 1 0 1
    let b₂ := Optimization.goldenSectionIter J₁ 2 0 1
    (betaMin 2 + betaMax 3 2 (1 / 10) (3 / 5)) / 2 = 47 / 12 ∧
    (3 : ℝ) * (1 - 3 / 5) < 2 * (1 - 1 / 10) ∧
    (3 / 5 : ℝ) * b₀.2 ≥ b₀.1 ∧
    (3 / 5 : ℝ) * b₁.2 ≥ b₁.1 ∧
    b₂ = (Optimization.goldenTau, 1) ∧
    ¬ ((3 / 5 : ℝ) * b₂.2 ≥ b₂.1) ∧
    alg1PrintedCandPair (3 / 5) b₂.1 b₂.2 = (0, 0) ∧
    J₁ ((3 / 5 : ℝ) ^ 0) = 11 / 4 ∧
    J₁ ((3 / 5 : ℝ) ^ 1) = 66 / 25 ∧
    J₁ ((3 / 5 : ℝ) ^ 1) < J₁ ((3 / 5 : ℝ) ^ 0) := by
  intro J₁ b₀ b₁ b₂
  set τ := Optimization.goldenTau
  have hτ_def : τ = Optimization.goldenTau := rfl
  have hτ_lo : (309 / 500 : ℝ) < τ := by
    have hlt : 2 * (309 / 500 : ℝ) + 1 < Real.sqrt 5 := lt_of_pow_lt_pow_left₀ 2
      (Real.sqrt_nonneg 5) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    rw [hτ_def, Optimization.goldenTau_def, Real.goldenRatio]; linarith
  have hτ_hi : τ < (619 / 1000 : ℝ) := by
    have hlt : Real.sqrt 5 < 2 * (619 / 1000 : ℝ) + 1 := lt_of_pow_lt_pow_left₀ 2
      (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    rw [hτ_def, Optimization.goldenTau_def, Real.goldenRatio]; linarith
  have hlog35_b := neg_log_bounds_of_pos_le_one (x := 3 / 5) (by norm_num) (by norm_num)
  norm_num at hlog35_b
  have hlog35_neg : Real.log (3 / 5) < 0 := by linarith
  have hratio_eq : ∀ y : ℝ, Real.log y / Real.log (3 / 5) = (-Real.log y) / (-Real.log (3 / 5)) :=
    fun y ↦ (neg_div_neg_eq (Real.log y) (Real.log (3 / 5))).symm
  have hJ₁_eq : ∀ y : ℝ, y ≠ 9 / 5 →
      J₁ y = (-12 * y ^ 2 - 41 * y + 75 - 24 * y * (Real.log y / Real.log (3 / 5))) /
        (18 - 10 * y) := fun y hy ↦ by
    dsimp only [J₁]
    rw [avgCostLowAfter_eq, coeffA₁_eq, coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq]
    rw [show (1 - 1 / 10 + (-1 + 1 / 10 + (3 / 5 : ℝ) ^ 0 * (1 - 3 / 5)) * y) =
      (18 - 10 * y) / 20 by ring]
    field_simp [show (18 - 10 * y : ℝ) ≠ 0 from fun h ↦ hy (by linarith)]; ring
  have hJ₁_bounds : ∀ {y a b rlo rhi : ℝ}, 0 ≤ a → a ≤ y → y ≤ b → b < 9 / 5 →
      0 ≤ rlo → rlo ≤ Real.log y / Real.log (3 / 5) → Real.log y / Real.log (3 / 5) ≤ rhi →
      0 ≤ -12 * b ^ 2 - 41 * b + 75 - 24 * b * rhi →
      (-12 * b ^ 2 - 41 * b + 75 - 24 * b * rhi) / (18 - 10 * a) ≤ J₁ y ∧
      J₁ y ≤ (-12 * a ^ 2 - 41 * a + 75 - 24 * a * rlo) / (18 - 10 * b) := by
    intro y a b rlo rhi ha₀ hay hyb hb9 hrlo hrl hrh hnn
    rw [hJ₁_eq y (by linarith)]
    have hsq_lo : a ^ 2 ≤ y ^ 2 := by nlinarith
    have hsq_hi : y ^ 2 ≤ b ^ 2 := by nlinarith
    have hp_lo := mul_le_mul hay hrl hrlo (ha₀.trans hay)
    have hp_hi := mul_le_mul hyb hrh (hrlo.trans hrl) (ha₀.trans hay |>.trans hyb)
    exact ⟨div_le_div_of_pos_bounds hnn (by linarith) (by linarith) (by linarith),
      div_le_div_of_pos_bounds (by linarith) (by linarith) (by linarith) (by linarith)⟩
  have hlogτ_b := neg_log_interval_of_bounds (by norm_num) hτ_lo.le hτ_hi.le (by norm_num)
  norm_num at hlogτ_b
  have hrτ_lo := div_le_div_of_pos_bounds (by norm_num) hlogτ_b.1 (by linarith) hlog35_b.2
  have hrτ_hi := div_le_div_of_pos_bounds (by linarith [hlogτ_b.1]) hlogτ_b.2
    (by linarith) hlog35_b.1
  rw [← hratio_eq τ] at hrτ_lo hrτ_hi
  have h1mτ_log : Real.log (1 - τ) / Real.log (3 / 5) = 2 * (Real.log τ / Real.log (3 / 5)) := by
    rw [Optimization.one_sub_goldenTau_eq_sq, Real.log_pow]; ring
  have hr1mτ_lo := mul_le_mul_of_nonneg_left hrτ_lo (by norm_num : (0 : ℝ) ≤ 2)
  have hr1mτ_hi := mul_le_mul_of_nonneg_left hrτ_hi (by norm_num : (0 : ℝ) ≤ 2)
  rw [← h1mτ_log] at hr1mτ_lo hr1mτ_hi
  have hlog2_b := neg_log_interval_of_bounds (x := 2 - 2 * τ) (a := 762 / 1000) (b := 764 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hlog2_b
  have hr2_lo := div_le_div_of_pos_bounds (by norm_num) hlog2_b.1 (by linarith) hlog35_b.2
  have hr2_hi := div_le_div_of_pos_bounds (by linarith [hlog2_b.1]) hlog2_b.2
    (by linarith) hlog35_b.1
  rw [← hratio_eq (2 - 2 * τ)] at hr2_lo hr2_hi
  have hJτ_b := hJ₁_bounds (by norm_num) hτ_lo.le hτ_hi.le (by norm_num)
    (by norm_num) hrτ_lo hrτ_hi (by norm_num)
  have hJ1mτ_b := hJ₁_bounds (y := 1 - τ) (a := 381 / 1000) (b := 191 / 500)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by norm_num) hr1mτ_lo hr1mτ_hi (by norm_num)
  have hJ2_b := hJ₁_bounds (y := 2 - 2 * τ) (a := 762 / 1000) (b := 764 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by norm_num) hr2_lo hr2_hi (by norm_num)
  have hb1_eq : b₁ = (1 - τ, 1) := by
    dsimp only [b₁]
    rw [Optimization.goldenSectionIter_succ, Optimization.goldenSectionIter_zero,
      Optimization.goldenSectionStep_def]
    dsimp only
    rw [show (1 : ℝ) - τ * (1 - 0) = 1 - τ by ring, show (0 : ℝ) + τ * (1 - 0) = τ by ring]
    split_ifs with h
    · exact absurd h (not_le.mpr (by linarith [hJτ_b.2, hJ1mτ_b.1]))
    · rfl
  have hb2_eq : b₂ = (τ, 1) := by
    dsimp only [b₂]; rw [Optimization.goldenSectionIter_succ]
    change Optimization.goldenSectionStep J₁ b₁ = (τ, 1)
    rw [hb1_eq, Optimization.goldenSectionStep_def]; dsimp only
    have h1mτ_sq : τ ^ 2 = 1 - τ := Optimization.one_sub_goldenTau_eq_sq.symm
    rw [show (1 : ℝ) - τ * (1 - (1 - τ)) = τ by linear_combination -h1mτ_sq,
      show (1 - τ) + τ * (1 - (1 - τ)) = 2 - 2 * τ by linear_combination h1mτ_sq]
    split_ifs with h
    · exact absurd h (not_le.mpr (by linarith [hJ2_b.2, hJτ_b.1]))
    · rfl
  have hcand : alg1PrintedCandPair (3 / 5) b₂.1 b₂.2 = (0, 0) := by
    rw [hb2_eq, alg1PrintedCandPair]; dsimp only
    have hfloor : Nat.floor (Real.log τ / Real.log (3 / 5)) = 0 := Nat.floor_eq_zero.mpr
      ((div_lt_one_of_neg hlog35_neg).mpr (Real.log_lt_log (by norm_num) (by linarith)))
    rw [show Real.log 1 / Real.log (3 / 5) = 0 by simp, Nat.ceil_zero, hfloor]
  have hJ0 : J₁ ((3 / 5 : ℝ) ^ 0) = 11 / 4 := by
    rw [pow_zero, hJ₁_eq 1 (by norm_num)]; simp; norm_num
  have hJ1 : J₁ ((3 / 5 : ℝ) ^ 1) = 66 / 25 := by
    rw [pow_one, hJ₁_eq (3 / 5) (by norm_num), div_self hlog35_neg.ne]; norm_num
  refine ⟨by rw [betaMin_eq, betaMax_eq]; norm_num, by norm_num, ?_, ?_, hb2_eq, ?_, hcand,
    hJ0, hJ1, by linarith⟩
  · dsimp only [b₀]; rw [Optimization.goldenSectionIter_zero]; norm_num
  · rw [hb1_eq]; dsimp only; linarith
  · rw [hb2_eq]; dsimp only; linarith

end Erratum2Table1AndAlgorithm1

section NonVacuityWitnesses

/-- Non-vacuity witness for the strict low-rate-favored regime $d_1(1 - p_2) < d_2(1 - p_1)$:
at $(d_1, d_2, p_1, p_2) = (3, 2, 1/10, 3/5)$, the intended-domain hypotheses $0 < d_2 < d_1$,
$0 < p_1 < p_2 < 1$, and $d_1(1 - p_2) < d_2(1 - p_1)$ hold jointly,
$\beta_{\min} = 3 < \bar{\Delta}^* \le \beta_{\max} = 29/6$, and the policy
`lowAfterThresholdPolicy 3 2 (7/2)` at $\beta = 47/12$ has finite threshold cost $66/25$. -/
theorem witness_regime1_nonvacuous :
    let d₁ : ℝ := 3
    let d₂ : ℝ := 2
    let p₁ : ℝ := 1 / 10
    let p₂ : ℝ := 3 / 5
    have hp₁₀ : 0 ≤ p₁ := by norm_num
    have hp₁₁ : p₁ ≤ 1 := by norm_num
    have hp₂₀ : 0 ≤ p₂ := by norm_num
    have hp₂₁ : p₂ ≤ 1 := by norm_num
    0 < d₂ ∧ d₂ < d₁ ∧ 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
    d₁ * (1 - p₂) < d₂ * (1 - p₁) ∧
    betaMin d₂ = 3 ∧ betaMax d₁ d₂ p₁ p₂ = 29 / 6 ∧
    betaMin d₂ < optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ∧
    optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ≤ betaMax d₁ d₂ p₁ p₂ ∧
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy d₁ d₂ (7 / 2)).toCausalPolicy (47 / 12) = 66 / 25 := by
  intro d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have ⟨hd₂, hd₁₂, hp₁₂, hp₂_lt⟩ : 0 < d₂ ∧ d₂ ≤ d₁ ∧ p₁ ≤ p₂ ∧ p₂ < 1 := by norm_num
  have hbmin : betaMin d₂ = 3 := by rw [betaMin_eq]; norm_num
  have hbmax : betaMax d₁ d₂ p₁ p₂ = 29 / 6 := by rw [betaMax_eq]; norm_num
  have hlt_min : betaMin d₂ < optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ := by
    rw [hbmin, lt_optAvgAge_iff_zero_lt_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 3]
    have hle_c := le_optAvgCost_of_linear_pot hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt 3 (1 / 2)
      (5 / 2) (by norm_num)
      (fun a ↦ by have := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a
                  simp only [instCost_def, delay_zero]; dsimp only [d₁, d₂, p₁]; linarith)
      (fun a ↦ by have := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a
                  simp only [instCost_def, delay_one]; dsimp only [d₁, d₂, p₂]; linarith)
    linarith
  have hcost : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (lowAfterThresholdPolicy d₁ d₂ (7 / 2)).toCausalPolicy (47 / 12) = 66 / 25 := by
    rw [avgCost_lowAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂
      (by norm_num) hp₂_lt (by norm_num) (47 / 12), intThresK₁_eq,
      intThresM₁_eq_one_of (by norm_num) (by norm_num) (by norm_num),
      intThresN₁_eq_of_one (by norm_num) (by norm_num) (by norm_num),
      avgCostLowAfter_eq, coeffA₁_eq, coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq]
    simp only [Nat.sub_self, pow_one, pow_zero]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hbmin, hbmax, hlt_min, optAvgAge_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt, hcost⟩

/-- Non-vacuity witness for the high-rate-favored regime $d_2(1 - p_1) \le d_1(1 - p_2)$ (both
strict interior and boundary):
- Strict interior $(d_1, d_2, p_1, p_2) = (3, 1, 1/3, 1/2)$ satisfies $0 < d_2 < d_1$,
  $0 < p_1 < p_2 < 1$, and $d_2(1 - p_1) < d_1(1 - p_2)$, achieving
  $\beta_{\min} = 3/2 < \bar{\Delta}^* = \beta_{\max} = 5/2$.
- Boundary $(d_1, d_2, p_1, p_2) = (2, 1, 1/3, 2/3)$ satisfies $0 < d_2 < d_1$,
  $0 < p_1 < p_2 < 1$, and $d_1(1 - p_2) = d_2(1 - p_1)$, achieving
  $\beta_{\min} = 3/2 < \bar{\Delta}^* = \beta_{\max} = 7/2$. -/
theorem witness_regime2_nonvacuous :
    (let d₁ : ℝ := 3; let d₂ : ℝ := 1; let p₁ : ℝ := 1 / 3; let p₂ : ℝ := 1 / 2
     have hp₁₀ : 0 ≤ p₁ := by norm_num
     have hp₁₁ : p₁ ≤ 1 := by norm_num
     have hp₂₀ : 0 ≤ p₂ := by norm_num
     have hp₂₁ : p₂ ≤ 1 := by norm_num
     0 < d₂ ∧ d₂ < d₁ ∧ 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
     d₂ * (1 - p₁) < d₁ * (1 - p₂) ∧
     betaMin d₂ = 3 / 2 ∧ betaMax d₁ d₂ p₁ p₂ = 5 / 2 ∧
     betaMin d₂ < optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ∧
     optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ = betaMax d₁ d₂ p₁ p₂) ∧
    (let d₁ : ℝ := 2; let d₂ : ℝ := 1; let p₁ : ℝ := 1 / 3; let p₂ : ℝ := 2 / 3
     have hp₁₀ : 0 ≤ p₁ := by norm_num
     have hp₁₁ : p₁ ≤ 1 := by norm_num
     have hp₂₀ : 0 ≤ p₂ := by norm_num
     have hp₂₁ : p₂ ≤ 1 := by norm_num
     0 < d₂ ∧ d₂ < d₁ ∧ 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
     d₁ * (1 - p₂) = d₂ * (1 - p₁) ∧
     betaMin d₂ = 3 / 2 ∧ betaMax d₁ d₂ p₁ p₂ = 7 / 2 ∧
     betaMin d₂ < optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ∧
     optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ = betaMax d₁ d₂ p₁ p₂) := by
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    have ⟨hd₂, hd₁₂, hp₁₂, hp₂_lt⟩ : 0 < d₂ ∧ d₂ ≤ d₁ ∧ p₁ ≤ p₂ ∧ p₂ < 1 := by norm_num
    have hbmin : betaMin d₂ = 3 / 2 := by rw [betaMin_eq]; norm_num
    have hbmax : betaMax d₁ d₂ p₁ p₂ = 5 / 2 := by rw [betaMax_eq]; norm_num
    have hopt_le : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (5 / 2) ≤ 0 := by
      have hle := ciInf_le
        (bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt (5 / 2))
        (constHighPolicy d₁ d₂)
      have hhigh :
          avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) (5 / 2) = 0 := by
        rw [avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt (5 / 2)]; norm_num
      change optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (5 / 2) ≤ _ at hle; linarith
    have hopt_ge := le_optAvgCost_of_linear_pot hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt (5 / 2)
      0 2 (by norm_num)
      (fun a ↦ by have := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a
                  simp only [instCost_def, delay_zero]; dsimp only [d₁, d₂, p₁]; linarith)
      (fun a ↦ by have := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a
                  simp only [instCost_def, delay_one]; dsimp only [d₁, d₂, p₂]; linarith)
    have hage_eq := (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      hp₁₂ hp₂_lt (5 / 2)).mpr (le_antisymm hopt_le hopt_ge)
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hbmin, hbmax, by linarith, by linarith⟩
  · intro d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    obtain ⟨h1, h2, h3, _, _, _, _, _⟩ := erratum_theorem1_i_boundary
    have hbmin : betaMin d₂ = 3 / 2 := by rw [betaMin_eq]; norm_num
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h1, hbmin, h2,
      by linarith, by linarith⟩

end NonVacuityWitnesses

end Papers.arxiv_2012_09351
