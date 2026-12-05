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


public import Papers.arxiv_2012_09351.DiscountedMDP

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discounted Value Bounds, Cantor Diagonalization, and Vanishing-Discount Optimality

This module formalizes uniform Lipschitz and growth bounds for the $\alpha$-discounted value
function $V^\alpha(a)$, verifies Sennott's conditions A1 and A2 from Appendix E (`appendix3.tex`),
and proves the constructive vanishing-discount optimality theorem and Lemma 3 (`CANDI` (i)–(ii)) of
Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age
of Information"* (`arXiv:2012.09351v1`).

## Main declarations

- `zeroValIter_sub_le`, `abs_optDiscCost_le`, `tendsto_zeroValIter_optDiscCost`,
  `optDiscCost_sub_le`, `scaled_optDiscCost_zero_bounds`: uniform Lipschitz and linear growth
  bounds for $V^\alpha(a)$ and vanishing-discount bounds for $(1 - \alpha) V^\alpha(0)$.
- `condition_a1_constHighPolicy`, `condition_a2_optDiscCost_lower_bound`: explicit verification of
  Sennott's average-cost optimality Conditions A1 and A2 (`appendix3.tex`).
- `le_avgCostFrom_of_poisson_ineq`, `cantor_diagonal_subseq`, `exists_stationary_avgOptimal_limit`,
  `lemma3_candi_part1`, `lemma3_candi_part2_lowAfter`, `lemma3_candi_part2_highAfter`: Poisson
  optimality inequality lower bound, Cantor diagonalization, vanishing-discount average-cost
  optimality, and Lemma 3 (`CANDI` (i)–(ii)).

## Source correspondence

- `structure_algo.tex` (Section 4.1.2 `\label{proof}`, Lemma
  `CANDI`).
- `appendix0_1.tex` (Appendix D `\label{candidate_policy}`, Proof of
  Lemma `CANDI`).
- `appendix3.tex` (Appendix E `\label{app1}`, Verification of
  Conditions A1 and A2).

## Formalization Notes

- In `appendix0_1.tex` line 6, equality $d_1(1 - p_2) = d_2(1 - p_1)$ with $d_2 < d_1$ implies
  $(1 - \gamma_n p_1) d_2 < (1 - \gamma_n p_2) d_1$ for $\gamma_n < 1$ rather than
  $(1 - \gamma_n p_2) d_1 < (1 - \gamma_n p_1) d_2$, which is accounted for in
  `lemma3_candi_part2_lowAfter` and `lemma3_candi_part2_highAfter`.
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open Filter MeasureTheory ProbabilityTheory Topology

section DiscountedValueBounds

private lemma bellmanOp_lipschitz_step {d₁ d₂ p₁ p₂ β α : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₂₀ : 0 ≤ p₂)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : AgeState d₁ d₂ → ℝ}
    (hf : ∀ x y : AgeState d₁ d₂, x ≤ y →
      0 ≤ f y - f x ∧ f y - f x ≤ (d₁ / (1 - p₂)) * ((y : ℝ) - x))
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₁ ≤ a₂) :
    0 ≤ bellmanOp d₁ d₂ p₁ p₂ β α f a₂ - bellmanOp d₁ d₂ p₁ p₂ β α f a₁ ∧
      bellmanOp d₁ d₂ p₁ p₂ β α f a₂ - bellmanOp d₁ d₂ p₁ p₂ β α f a₁ ≤
        (d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁) := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have hq : ∀ u : Fin 2, 0 ≤ qVal d₁ d₂ p₁ p₂ β α f a₂ u - qVal d₁ d₂ p₁ p₂ β α f a₁ u ∧
      qVal d₁ d₂ p₁ p₂ β α f a₂ u - qVal d₁ d₂ p₁ p₂ β α f a₁ u ≤
        (d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁) := fun u ↦ by
    have hadd : AgeState.addDelay d₁ d₂ a₁ u ≤ AgeState.addDelay d₁ d₂ a₂ u := by
      rw [← AgeState.coe_le_coe, AgeState.coe_addDelay, AgeState.coe_addDelay]
      linarith [AgeState.coe_le_coe.mpr ha]
    have hfh := hf _ _ hadd
    rw [AgeState.coe_addDelay, AgeState.coe_addDelay,
      show (a₂ : ℝ) + delay d₁ d₂ u - ((a₁ : ℝ) + delay d₁ d₂ u) = (a₂ : ℝ) - a₁ by ring] at hfh
    have hdiff : qVal d₁ d₂ p₁ p₂ β α f a₂ u - qVal d₁ d₂ p₁ p₂ β α f a₁ u =
        ((a₂ : ℝ) - a₁) * delay d₁ d₂ u + α * errProb p₁ p₂ u *
          (f (AgeState.addDelay d₁ d₂ a₂ u) - f (AgeState.addDelay d₁ d₂ a₁ u)) := by
      rw [qVal_def, qVal_def, instCost_def, instCost_def]; ring
    have ha_sub : 0 ≤ (a₂ : ℝ) - a₁ := sub_nonneg.mpr (AgeState.coe_le_coe.mpr ha)
    have hp_nn := errProb_nonneg hp₁₀ hp₂₀ u
    rw [hdiff]
    refine ⟨add_nonneg (mul_nonneg ha_sub (delay_nonneg hd₁ hd₂.le u))
      (mul_nonneg (mul_nonneg hα₀ hp_nn) hfh.1), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (delay_le_left hd₁₂ u) ha_sub
    have h2 : α * errProb p₁ p₂ u *
        (f (AgeState.addDelay d₁ d₂ a₂ u) - f (AgeState.addDelay d₁ d₂ a₁ u)) ≤
        p₂ * ((d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁)) :=
      (mul_le_mul (mul_le_mul hα₁ (errProb_le_right hp₁₂ u) hp_nn zero_le_one)
        hfh.2 hfh.1 (mul_nonneg zero_le_one hp₂₀)).trans_eq (by ring)
    have hid : ((a₂ : ℝ) - a₁) * d₁ + p₂ * ((d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁)) =
        (d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁) := by field_simp [h1p₂.ne']; ring
    linarith
  rw [bellmanOp_def, bellmanOp_def]
  refine ⟨sub_nonneg.mpr (min_le_min (sub_nonneg.mp (hq 0).1) (sub_nonneg.mp (hq 1).1)), ?_⟩
  rcases le_total (qVal d₁ d₂ p₁ p₂ β α f a₁ 0) (qVal d₁ d₂ p₁ p₂ β α f a₁ 1) with h | h
  · rw [min_eq_left h]; linarith [min_le_left (qVal d₁ d₂ p₁ p₂ β α f a₂ 0)
      (qVal d₁ d₂ p₁ p₂ β α f a₂ 1), (hq 0).2]
  · rw [min_eq_right h]; linarith [min_le_right (qVal d₁ d₂ p₁ p₂ β α f a₂ 0)
      (qVal d₁ d₂ p₁ p₂ β α f a₂ 1), (hq 1).2]

/-- Uniform Lipschitz and monotonicity bounds along zero-initialized Bellman value iteration
$W_n = (T^\alpha)^n(0)$. -/
theorem zeroValIter_sub_le {d₁ d₂ p₁ p₂ β α : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₂₀ : 0 ≤ p₂)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (n : ℕ)
    {a₁ a₂ : AgeState d₁ d₂} (ha : a₁ ≤ a₂) :
    let W := (bellmanOp d₁ d₂ p₁ p₂ β α)^[n] (fun _ ↦ (0 : ℝ))
    0 ≤ W a₂ - W a₁ ∧ W a₂ - W a₁ ≤ (d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁) := by
  induction n generalizing a₁ a₂ with
  | zero =>
    simp only [Function.iterate_zero_apply, sub_self, le_rfl, true_and]
    exact mul_nonneg (div_nonneg (hd₂.le.trans hd₁₂) (sub_pos.mpr hp₂_lt).le)
      (sub_nonneg.mpr (AgeState.coe_le_coe.mpr ha))
  | succ m ih =>
    simpa only [Function.iterate_succ_apply'] using
      bellmanOp_lipschitz_step hd₂ hd₁₂ hp₁₀ hp₂₀ hp₁₂ hp₂_lt hα₀ hα₁ (fun _ _ h ↦ ih h) ha

private lemma abs_integral_instCost_le {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) (π : CausalPolicy d₁ d₂) (a : AgeState d₁ d₂) (i : ℕ) :
    |∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a)| ≤
      d₁ * (a : ℝ) + (d₁ ^ 2 / (1 - p₂) + |β| * d₁ + 1 / 2 * d₁ ^ 2) := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a
  have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a i
    (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
  have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a i (fun q ↦ (q.1 : ℝ))
  have hpt : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
      ‖instCost d₁ d₂ (ω i).1 (ω i).2 β‖ ≤ d₁ * ((ω i).1 : ℝ) + (|β| * d₁ + 1 / 2 * d₁ ^ 2) := by
    intro ω
    rw [Real.norm_eq_abs, instCost_def]
    have ha_nn := AgeState.nonneg hd₁ hd₂.le (ω i).1
    have hd_nn := delay_nonneg hd₁ hd₂.le (ω i).2
    have hd_le := delay_le_left hd₁₂ (ω i).2
    have htri : |((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + (-β * delay d₁ d₂ (ω i).2) +
        1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2| ≤
        |((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2| + |-β * delay d₁ d₂ (ω i).2| +
          |1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [show (((ω i).1 : ℝ) - β) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 =
      ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + (-β * delay d₁ d₂ (ω i).2) +
        1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2 by ring]
    have h1 : |((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2| ≤ d₁ * ((ω i).1 : ℝ) := by
      rw [abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hd_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hd_le ha_nn
    have h2 : |-β * delay d₁ d₂ (ω i).2| ≤ |β| * d₁ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
      exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β)
    have h3 : |1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2| ≤ 1 / 2 * d₁ ^ 2 := by
      rw [abs_of_nonneg (by positivity), sq, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hd_le hd_le hd_nn hd₁) (by norm_num)
    linarith
  have hmono := integral_mono hi_c.norm ((hi_a.const_mul d₁).add (integrable_const _)) hpt
  change ∫ ω, ‖instCost d₁ d₂ (ω i).1 (ω i).2 β‖ ∂μ ≤
    ∫ ω, (d₁ * ((ω i).1 : ℝ) + (|β| * d₁ + 1 / 2 * d₁ ^ 2)) ∂μ at hmono
  rw [integral_add (hi_a.const_mul d₁) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have hnorm : |∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ| ≤
      ∫ ω, ‖instCost d₁ d₂ (ω i).1 (ω i).2 β‖ ∂μ :=
    (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
  have hmul : d₁ * ∫ ω, ((ω i).1 : ℝ) ∂μ ≤ d₁ * (a : ℝ) + d₁ ^ 2 / (1 - p₂) :=
    (mul_le_mul_of_nonneg_left (integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a i)
      hd₁).trans_eq (by ring)
  linarith

/-- Linear growth bound $|V^\alpha(a)| \le C_1 a + C_0$ for the optimal $\alpha$-discounted
value function. -/
theorem abs_optDiscCost_le {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ a : AgeState d₁ d₂,
      |optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α| ≤ C₁ * (a : ℝ) + C₀ := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  set B₀ : ℝ := d₁ ^ 2 / (1 - p₂) + |β| * d₁ + 1 / 2 * d₁ ^ 2
  have hB₀ : 0 ≤ B₀ := by positivity
  refine ⟨B₀ / (1 - α), d₁ / (1 - α), div_nonneg hB₀ h1α.le, div_nonneg hd₁ h1α.le, fun a ↦ ?_⟩
  have ha_nn := AgeState.nonneg hd₁ hd₂.le a
  have hpi : ∀ π : CausalPolicy d₁ d₂,
      |discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a β α| ≤
        d₁ / (1 - α) * (a : ℝ) + B₀ / (1 - α) := fun π ↦ by
    have hf : ∀ n : ℕ, |∑ i ∈ Finset.range n, α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a)| ≤
        d₁ / (1 - α) * (a : ℝ) + B₀ / (1 - α) := fun n ↦ by
      have hda_nn : 0 ≤ d₁ * (a : ℝ) + B₀ := by positivity
      calc _ ≤ ∑ i ∈ Finset.range n, |α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
              ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n, α ^ i * (d₁ * (a : ℝ) + B₀) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hα₀ i)]
          exact mul_le_mul_of_nonneg_left
            (abs_integral_instCost_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β π a i)
            (pow_nonneg hα₀ i)
        _ = (∑ i ∈ Finset.range n, α ^ i) * (d₁ * (a : ℝ) + B₀) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (1 - α)) * (d₁ * (a : ℝ) + B₀) := by
          refine mul_le_mul_of_nonneg_right ?_ hda_nn
          rw [geom_sum_eq hα₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα₀ n)) h1α.le
        _ = d₁ / (1 - α) * (a : ℝ) + B₀ / (1 - α) := by ring
    exact abs_le.mpr ⟨Filter.le_limsup_of_frequently_le
        (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hf n)).1).frequently
        (Filter.isBoundedUnder_of_eventually_le
          (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hf n)).2)),
      Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
        (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hf n)).1))
        (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hf n)).2)⟩
  have hbdd : BddBelow (Set.range fun π : CausalPolicy d₁ d₂ ↦
      discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a β α) :=
    ⟨-(d₁ / (1 - α) * (a : ℝ) + B₀ / (1 - α)), by rintro _ ⟨π, rfl⟩; exact (abs_le.mp (hpi π)).1⟩
  exact abs_le.mpr ⟨le_ciInf fun π ↦ (abs_le.mp (hpi π)).1,
    (ciInf_le hbdd default).trans (abs_le.mp (hpi default)).2⟩

/-- Convergence of zero-initialized value iteration $(T^\alpha)^n(0)$ to $V^\alpha(a)$ for
$0 \le \alpha < 1$. -/
theorem tendsto_zeroValIter_optDiscCost {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (a : AgeState d₁ d₂) :
    Tendsto (fun n : ℕ ↦ (bellmanOp d₁ d₂ p₁ p₂ β α)^[n] (fun _ ↦ (0 : ℝ)) a)
      Filter.atTop (𝓝 (optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α)) := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  set V : AgeState d₁ d₂ → ℝ := fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α
  obtain ⟨C₀, C₁, _, hC₁, hV_le⟩ :=
    abs_optDiscCost_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁
  have hbell : ∀ x, bellmanOp d₁ d₂ p₁ p₂ β α V x = V x := fun x ↦
    (optDiscCost_bellman hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀ hα₁ x).symm
  have herr : ∀ n : ℕ, ∀ x : AgeState d₁ d₂,
      |(bellmanOp d₁ d₂ p₁ p₂ β α)^[n] (fun _ ↦ (0 : ℝ)) x - V x| ≤
        α ^ n * (C₁ * ((x : ℝ) + (n : ℝ) * d₁) + C₀) := fun n ↦ by
    induction n with
    | zero => intro x; simpa using hV_le x
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply', ← hbell x]
      set W := (bellmanOp d₁ d₂ p₁ p₂ β α)^[n] (fun _ ↦ (0 : ℝ))
      have hq : ∀ u : Fin 2, |qVal d₁ d₂ p₁ p₂ β α W x u - qVal d₁ d₂ p₁ p₂ β α V x u| ≤
          α ^ (n + 1) * (C₁ * ((x : ℝ) + ((n + 1 : ℕ) : ℝ) * d₁) + C₀) := fun u ↦ by
        have hd_le := delay_le_left hd₁₂ u
        have hp₀ := errProb_nonneg hp₁₀ hp₂₀ u
        have hp₁ := errProb_le_one hp₁₁ hp₂₁ u
        have h1 : ((AgeState.addDelay d₁ d₂ x u : AgeState d₁ d₂) : ℝ) + (n : ℝ) * d₁ ≤
            (x : ℝ) + ((n + 1 : ℕ) : ℝ) * d₁ := by
          rw [AgeState.coe_addDelay, Nat.cast_add, Nat.cast_one]; linarith
        have h2 : ((AgeState.ofDelay d₁ d₂ u : AgeState d₁ d₂) : ℝ) + (n : ℝ) * d₁ ≤
            (x : ℝ) + ((n + 1 : ℕ) : ℝ) * d₁ := by
          rw [AgeState.coe_ofDelay, Nat.cast_add, Nat.cast_one]
          linarith [AgeState.nonneg hd₁ hd₂.le x]
        have hb1 := (ih (AgeState.addDelay d₁ d₂ x u)).trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) le_rfl) (pow_nonneg hα₀ n))
        have hb2 := (ih (AgeState.ofDelay d₁ d₂ u)).trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left h2 hC₁) le_rfl) (pow_nonneg hα₀ n))
        have hdiff : qVal d₁ d₂ p₁ p₂ β α W x u - qVal d₁ d₂ p₁ p₂ β α V x u =
            α * (errProb p₁ p₂ u *
                (W (AgeState.addDelay d₁ d₂ x u) - V (AgeState.addDelay d₁ d₂ x u)) +
              (1 - errProb p₁ p₂ u) *
                (W (AgeState.ofDelay d₁ d₂ u) - V (AgeState.ofDelay d₁ d₂ u))) := by
          rw [qVal_def, qVal_def]; ring
        rw [hdiff, abs_mul, abs_of_nonneg hα₀]
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hα₀).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hp₀, abs_of_nonneg (sub_nonneg.mpr hp₁)]
        calc α * (errProb p₁ p₂ u * |W _ - V _| + (1 - errProb p₁ p₂ u) * |W _ - V _|)
          _ ≤ α * (errProb p₁ p₂ u * (α ^ n * (C₁ * ((x : ℝ) + ((n + 1 : ℕ) : ℝ) * d₁) + C₀)) +
              (1 - errProb p₁ p₂ u) * (α ^ n * (C₁ * ((x : ℝ) + ((n + 1 : ℕ) : ℝ) * d₁) + C₀))) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hb1 hp₀)
              (mul_le_mul_of_nonneg_left hb2 (sub_nonneg.mpr hp₁))) hα₀
          _ = α ^ (n + 1) * (C₁ * ((x : ℝ) + ((n + 1 : ℕ) : ℝ) * d₁) + C₀) := by
            rw [pow_succ']; ring
      rw [bellmanOp_def, bellmanOp_def]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hq 0) (hq 1))
  have hnorm : ‖α‖ < 1 := by rw [Real.norm_of_nonneg hα₀]; exact hα₁
  have ht1 : Tendsto (fun n : ℕ ↦ (C₁ * (a : ℝ) + C₀) * α ^ n) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).const_mul (C₁ * (a : ℝ) + C₀)
  have ht2 : Tendsto (fun n : ℕ ↦ (C₁ * d₁) * ((n : ℝ) * α ^ n)) Filter.atTop (𝓝 0) := by
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
    simpa using hs.tendsto_atTop_zero.const_mul (C₁ * d₁)
  have ht_zero : Tendsto (fun n : ℕ ↦ α ^ n * (C₁ * ((a : ℝ) + (n : ℝ) * d₁) + C₀))
      Filter.atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ α ^ n * (C₁ * ((a : ℝ) + (n : ℝ) * d₁) + C₀)) =
      fun (n : ℕ) ↦
        (C₁ * (a : ℝ) + C₀) * α ^ n + (C₁ * d₁) * ((n : ℝ) * α ^ n) by ext n; ring]
    simpa using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub ht_zero) (by simpa using ht_zero.const_add (V a))
    (Filter.Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (herr n a)).1])
    (Filter.Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (herr n a)).2])

/-- Uniform Lipschitz and monotonicity bounds for the optimal $\alpha$-discounted value function
$V^\alpha(a)$ when $0 \le \alpha < 1$. -/
theorem optDiscCost_sub_le {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {a₁ a₂ : AgeState d₁ d₂} (ha : a₁ ≤ a₂) :
    0 ≤ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₂ β α -
        optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₁ β α ∧
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₂ β α -
        optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₁ β α ≤
        (d₁ / (1 - p₂)) * ((a₂ : ℝ) - a₁) := by
  have hdiff := (tendsto_zeroValIter_optDiscCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    β hα₀ hα₁ a₂).sub (tendsto_zeroValIter_optDiscCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    β hα₀ hα₁ a₁)
  exact ⟨ge_of_tendsto hdiff (Filter.Eventually.of_forall fun n ↦
      (zeroValIter_sub_le hd₂ hd₁₂ hp₁₀ hp₂₀ hp₁₂ hp₂_lt hα₀ hα₁.le n ha).1),
    le_of_tendsto hdiff (Filter.Eventually.of_forall fun n ↦
      (zeroValIter_sub_le hd₂ hd₁₂ hp₁₀ hp₂₀ hp₁₂ hp₂_lt hα₀ hα₁.le n ha).2)⟩

/-- Uniform bounds on the vanishing-discount scaled value $(1 - \alpha) V^\alpha(0)$ for
$0 < \alpha < 1$. -/
theorem scaled_optDiscCost_zero_bounds {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    min (instCost d₁ d₂ 0 0 β) (instCost d₁ d₂ 0 1 β) ≤
        (1 - α) * optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0 β α ∧
      (1 - α) * optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0 β α ≤
        instCost d₁ d₂ 0 1 β + d₁ * d₂ / (1 - p₂) := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  set V : AgeState d₁ d₂ → ℝ := fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β α
  have hbell := optDiscCost_bellman hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀.le hα₁ 0
  change V 0 = bellmanOp d₁ d₂ p₁ p₂ β α V 0 at hbell
  refine ⟨?_, ?_⟩
  · have hq_ge : ∀ u : Fin 2,
        instCost d₁ d₂ 0 u β + α * V 0 ≤ qVal d₁ d₂ p₁ p₂ β α V 0 u := fun u ↦ by
      have h0_add : (0 : AgeState d₁ d₂) ≤ AgeState.addDelay d₁ d₂ 0 u := by
        rw [← AgeState.coe_le_coe, AgeState.coe_zero, AgeState.coe_addDelay,
          AgeState.coe_zero, zero_add]
        exact delay_nonneg hd₁ hd₂.le u
      have h0_of : (0 : AgeState d₁ d₂) ≤ AgeState.ofDelay d₁ d₂ u := by
        rw [← AgeState.coe_le_coe, AgeState.coe_zero, AgeState.coe_ofDelay]
        exact delay_nonneg hd₁ hd₂.le u
      have hv1 : V 0 ≤ V (AgeState.addDelay d₁ d₂ 0 u) := sub_nonneg.mp
        (optDiscCost_sub_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀.le hα₁ h0_add).1
      have hv2 : V 0 ≤ V (AgeState.ofDelay d₁ d₂ u) := sub_nonneg.mp
        (optDiscCost_sub_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀.le hα₁ h0_of).1
      have h1 := mul_le_mul_of_nonneg_left hv1 (mul_nonneg hα₀.le (errProb_nonneg hp₁₀ hp₂₀ u))
      have h2 := mul_le_mul_of_nonneg_left hv2
        (mul_nonneg hα₀.le (sub_nonneg.mpr (errProb_le_one hp₁₁ hp₂₁ u)))
      rw [qVal_def]; linarith
    have hbell' : V 0 = min (qVal d₁ d₂ p₁ p₂ β α V 0 0) (qVal d₁ d₂ p₁ p₂ β α V 0 1) := by
      rw [hbell, bellmanOp_def]
    rcases le_total (qVal d₁ d₂ p₁ p₂ β α V 0 0) (qVal d₁ d₂ p₁ p₂ β α V 0 1) with h | h <;>
      simp only [h, min_eq_left, min_eq_right] at hbell'
    · linarith [min_le_left (instCost d₁ d₂ 0 0 β) (instCost d₁ d₂ 0 1 β), hq_ge 0]
    · linarith [min_le_right (instCost d₁ d₂ 0 0 β) (instCost d₁ d₂ 0 1 β), hq_ge 1]
  · have hle_q1 : V 0 ≤ qVal d₁ d₂ p₁ p₂ β α V 0 1 := hbell ▸ bellmanOp_le_qVal _ _ _ _ _ _ _ 0 1
    have hadd_eq : AgeState.addDelay d₁ d₂ 0 1 = AgeState.ofDelay d₁ d₂ 1 := by
      ext; rw [AgeState.coe_addDelay, AgeState.coe_zero, zero_add, AgeState.coe_ofDelay]
    have h0_of : (0 : AgeState d₁ d₂) ≤ AgeState.ofDelay d₁ d₂ 1 := by
      rw [← AgeState.coe_le_coe, AgeState.coe_zero, AgeState.coe_ofDelay]; exact hd₂.le
    have hv_diff := optDiscCost_sub_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β hα₀.le hα₁ h0_of
    have hv_le : V (AgeState.ofDelay d₁ d₂ 1) - V 0 ≤ d₁ * d₂ / (1 - p₂) := by
      have h2 := hv_diff.2
      rw [AgeState.coe_ofDelay, AgeState.coe_zero, delay_one, sub_zero] at h2
      linarith [show d₁ / (1 - p₂) * d₂ = d₁ * d₂ / (1 - p₂) by ring]
    have hq1_eq :
        qVal d₁ d₂ p₁ p₂ β α V 0 1 = instCost d₁ d₂ 0 1 β + α * V (AgeState.ofDelay d₁ d₂ 1) := by
      rw [qVal_def, hadd_eq]; ring
    rw [hq1_eq] at hle_q1
    have hmul := mul_le_mul hα₁.le hv_le hv_diff.1 zero_le_one
    linarith

/-- Verification of Sennott's Condition A1 (`appendix3.tex`): under `constHighPolicy d₁ d₂`,
(a) the long-run average expected age per stage starting from `0` is bounded above by
$d_2 / (1 - p_2)$, (b) the average cost $J(\pi', \beta)$ equals the finite closed-form value
$(d_2 / (1 - p_2) - \beta + \frac{1}{2} d_2) d_2$, and (c) on the positive-recurrent class
$\{(l + 1) d_2 : l \in \mathbb{N}\}$, every state resets in $1$ step to $d_2$ with positive
probability $1 - p_2 > 0$ (including the $1$-step self-loop at $d_2$, witnessing aperiodicity) and
$d_2$ reaches $(l + 1) d_2$ in $l$ steps with positive probability $p_2^l > 0$ (witnessing
irreducibility). -/
theorem condition_a1_constHighPolicy {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) (β : ℝ) :
    (Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (constHighPolicy d₁ d₂) 0)) Filter.atTop ≤ d₂ / (1 - p₂)) ∧
    (avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) β =
      (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂) ∧
    (∀ a : AgeState d₁ d₂, (∃ k : ℕ, (a : ℝ) = ((k + 1 : ℕ) : ℝ) * d₂) →
      ∫ ω, (if (ω 1).1 = AgeState.ofDelay d₁ d₂ 1 then (1 : ℝ) else 0)
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) a) = 1 - p₂ ∧
      0 < 1 - p₂) ∧
    (∀ (b : AgeState d₁ d₂) (l : ℕ), (b : ℝ) = ((l + 1 : ℕ) : ℝ) * d₂ →
      ∫ ω, (if (ω l).1 = b then (1 : ℝ) else 0)
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (constHighPolicy d₁ d₂) (AgeState.ofDelay d₁ d₂ 1)) = p₂ ^ l ∧
      0 < p₂ ^ l) := by
  classical
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  let ζ : StationaryPolicy d₁ d₂ := fun _ ↦ 1
  have hζ : ζ.toCausalPolicy = constHighPolicy d₁ d₂ := rfl
  let T := stationaryStepOp d₁ d₂ p₁ p₂ ζ
  refine ⟨?_, avgCost_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt β, ?_, ?_⟩
  · let μ₀ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy 0
    have hstage : ∀ i : ℕ, 0 ≤ ∫ ω, ((ω i).1 : ℝ) ∂μ₀ ∧
        ∫ ω, ((ω i).1 : ℝ) ∂μ₀ ≤ d₂ / (1 - p₂) := fun i ↦ by
      induction i with
      | zero =>
        rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy 0 (fun q ↦ (q.1 : ℝ))]
        simp [ζ, AgeState.coe_zero, div_nonneg hd₂.le h1p₂.le]
      | succ i ih =>
        have hstep : ∫ ω, ((ω (i + 1)).1 : ℝ) ∂μ₀ = d₂ + p₂ * ∫ ω, ((ω i).1 : ℝ) ∂μ₀ := by
          rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy 0 i
            (fun x ↦ (x : ℝ))]
          have hae : (fun ω ↦
              (1 - errProb p₁ p₂ (ω i).2) * (AgeState.ofDelay d₁ d₂ (ω i).2 : ℝ) +
              errProb p₁ p₂ (ω i).2 * (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2 : ℝ)) =ᵐ[μ₀]
              fun ω ↦ d₂ + p₂ * ((ω i).1 : ℝ) := by
            filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ 0] with ω hω
            simp only [hω i, ζ, errProb_one, AgeState.coe_ofDelay, AgeState.coe_addDelay,
              delay_one]; ring
          have hi := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy 0 i
            (fun q ↦ (q.1 : ℝ))
          rw [integral_congr_ae hae, integral_add (integrable_const d₂) (hi.const_mul p₂),
            integral_const_mul, integral_const, probReal_univ, one_smul]
        rw [hstep]
        refine ⟨add_nonneg hd₂.le (mul_nonneg hp₂₀ ih.1), ?_⟩
        calc d₂ + p₂ * ∫ ω, ((ω i).1 : ℝ) ∂μ₀
          _ ≤ d₂ + p₂ * (d₂ / (1 - p₂)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.2 hp₂₀)
          _ = d₂ / (1 - p₂) := by field_simp [h1p₂.ne']; ring
    have havg : ∀ n : ℕ,
        0 ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ₀ ∧
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ₀ ≤ d₂ / (1 - p₂) := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [div_nonneg hd₂.le h1p₂.le]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hstage i).1), ?_⟩
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]
        calc ∑ i ∈ Finset.range n, ∫ ω, ((ω i).1 : ℝ) ∂μ₀
          _ ≤ ∑ _i ∈ Finset.range n, (d₂ / (1 - p₂)) :=
            Finset.sum_le_sum fun i _ ↦ (hstage i).2
          _ = (d₂ / (1 - p₂)) * n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    exact Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
        (Filter.Eventually.of_forall fun n ↦ (havg n).1))
      (Filter.Eventually.of_forall fun n ↦ (havg n).2)
  · intro a ⟨k, hk⟩
    refine ⟨?_, h1p₂⟩
    have hfun := integral_stationary_state_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a 1
      (fun x ↦ if x = AgeState.ofDelay d₁ d₂ 1 then (1 : ℝ) else 0)
    rw [← hζ, hfun]
    simp only [Function.iterate_one, stationaryStepOp_def, ζ, errProb_one, ↓reduceIte, mul_one]
    have hne : AgeState.addDelay d₁ d₂ a 1 ≠ AgeState.ofDelay d₁ d₂ 1 := fun heq ↦ by
      have hc := congrArg (fun x : AgeState d₁ d₂ ↦ (x : ℝ)) heq
      rw [AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_one, hk, Nat.cast_add,
        Nat.cast_one] at hc
      have : 0 ≤ (k : ℝ) * d₂ := mul_nonneg (Nat.cast_nonneg k) hd₂.le
      linarith
    simp [hne]
  · intro b l hb
    refine ⟨?_, pow_pos hp₂_pos l⟩
    let s : ℕ → AgeState d₁ d₂ := fun m ↦
      (fun x ↦ AgeState.addDelay d₁ d₂ x 1)^[m] (AgeState.ofDelay d₁ d₂ 1)
    have hs_coe : ∀ m : ℕ, (s m : ℝ) = ((m + 1 : ℕ) : ℝ) * d₂ := fun m ↦ by
      induction m with
      | zero => simp [s]
      | succ m ih =>
        dsimp only [s]; rw [Function.iterate_succ_apply', AgeState.coe_addDelay, delay_one]
        change (s m : ℝ) + d₂ = _
        rw [ih]; push_cast; ring
    have hb_eq : b = s l := AgeState.ext (hb.trans (hs_coe l).symm)
    have hfun := integral_stationary_state_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ
      (AgeState.ofDelay d₁ d₂ 1) l (fun x ↦ if x = s l then (1 : ℝ) else 0)
    rw [hb_eq, ← hζ, hfun]
    have hT_lin : ∀ (c : ℝ) (f : AgeState d₁ d₂ → ℝ),
        T (fun x ↦ c * f x) = fun x ↦ c * T f x := fun c f ↦ by
      ext x; dsimp only [T]; rw [stationaryStepOp_def, stationaryStepOp_def]; ring
    have hT_iter_mul : ∀ (n : ℕ) (c : ℝ) (f : AgeState d₁ d₂ → ℝ),
        T^[n] (fun x ↦ c * f x) = fun x ↦ c * T^[n] f x := fun n c f ↦ by
      induction n generalizing f with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, hT_lin, ih, ← Function.iterate_succ_apply]
    have hT_ind : ∀ m : ℕ,
        T (fun x ↦ if x = s (m + 1) then (1 : ℝ) else 0) =
          fun x ↦ p₂ * (if x = s m then (1 : ℝ) else 0) := fun m ↦ by
      ext x
      dsimp only [T]; rw [stationaryStepOp_def]; simp only [ζ, errProb_one]
      have h0_ne : AgeState.ofDelay d₁ d₂ 1 ≠ s (m + 1) := fun heq ↦ by
        have hc := congrArg (fun z : AgeState d₁ d₂ ↦ (z : ℝ)) heq
        rw [AgeState.coe_ofDelay, delay_one, hs_coe (m + 1)] at hc
        push_cast at hc
        have : 0 ≤ (m : ℝ) * d₂ := mul_nonneg (Nat.cast_nonneg m) hd₂.le
        linarith
      have hadd_iff : AgeState.addDelay d₁ d₂ x 1 = s (m + 1) ↔ x = s m := by
        refine ⟨fun heq ↦ ?_, fun heq ↦ by
          subst heq; dsimp only [s]; rw [Function.iterate_succ_apply']⟩
        have hc := congrArg (fun z : AgeState d₁ d₂ ↦ (z : ℝ)) heq
        rw [AgeState.coe_addDelay, delay_one, hs_coe (m + 1)] at hc
        apply AgeState.ext
        rw [hs_coe m]
        push_cast at hc ⊢; linarith
      simp [h0_ne, hadd_iff]
    have hmain : ∀ m : ℕ,
        T^[m] (fun x ↦ if x = s m then (1 : ℝ) else 0) (s 0) = p₂ ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply, hT_ind m, hT_iter_mul m p₂]
        dsimp only
        rw [ih, pow_succ']
    exact hmain l

/-- Verification of Sennott's Condition A2 (`appendix3.tex`): for any reference state
$a_0 \in \mathcal{S}$ and $0 \le \alpha < 1$, setting $L = V^\alpha(a_0) - V^\alpha(0)$, we have
$0 \le L$ and $-L \le V^\alpha(a) - V^\alpha(a_0)$ for every state $a \in \mathcal{S}$. -/
theorem condition_a2_optDiscCost_lower_bound {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (a₀ : AgeState d₁ d₂) :
    let L := optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β α -
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ 0 β α
    0 ≤ L ∧ ∀ a : AgeState d₁ d₂,
      -L ≤ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β α -
        optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β α := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have h0_le : ∀ x : AgeState d₁ d₂, (0 : AgeState d₁ d₂) ≤ x := fun x ↦
    AgeState.coe_le_coe.mp (AgeState.coe_zero d₁ d₂ ▸ AgeState.nonneg hd₁ hd₂.le x)
  have hmono0 := optDiscCost_monotone hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    β hα₀ hα₁ (h0_le a₀)
  refine ⟨sub_nonneg.mpr hmono0, fun a ↦ ?_⟩
  have hmonoa := optDiscCost_monotone hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    β hα₀ hα₁ (h0_le a)
  linarith

end DiscountedValueBounds

section VanishingDiscountAndCandi

private lemma cantor_single_step (f : ℕ → ℕ → ℝ) (lo hi : ℕ → ℝ)
    (hf : ∀ n k, f n k ∈ Set.Icc (lo k) (hi k)) (act : ℕ → ℕ → Fin 2)
    (k : ℕ) (ψ : ℕ → ℕ) :
    ∃ (σ : ℕ → ℕ) (y : ℝ) (u : Fin 2), StrictMono σ ∧
      Tendsto (fun m ↦ f (ψ (σ m)) k) Filter.atTop (𝓝 y) ∧ ∀ m, act (ψ (σ m)) k = u := by
  have hex : ∃ u : Fin 2, ({m : ℕ | act (ψ m) k = u}).Infinite := by
    by_contra! h
    have hu : (Set.univ : Set ℕ) = {m | act (ψ m) k = 0} ∪ {m | act (ψ m) k = 1} := by
      ext m; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      exact Fin.exists_fin_two.mp ⟨act (ψ m) k, rfl⟩
    exact Set.infinite_univ (by rw [hu]; exact (h 0).union (h 1))
  obtain ⟨u, hu_inf⟩ := hex
  have hunb : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ act (ψ m) k = u := fun N ↦ by
    by_contra! h
    exact hu_inf ((Finset.range N).finite_toSet.subset fun m hm ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra! hle; exact h m hle hm)))
  let τ : ℕ → ℕ := Nat.rec (hunb 0).choose (fun _ prev ↦ (hunb (prev + 1)).choose)
  have hτ_mono : StrictMono τ :=
    strictMono_nat_of_lt_succ fun n ↦ (hunb (τ n + 1)).choose_spec.1
  have hτ_mem : ∀ m, act (ψ (τ m)) k = u := by
    rintro (_ | m)
    · exact (hunb 0).choose_spec.2
    · exact (hunb (τ m + 1)).choose_spec.2
  obtain ⟨y, _, ρ, hρ_mono, hρ_lim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (lo k) (hi k)) fun m ↦ hf (ψ (τ m)) k
  exact ⟨τ ∘ ρ, y, u, hτ_mono.comp hρ_mono, hρ_lim, fun m ↦ hτ_mem (ρ m)⟩

/-- Elementary Cantor diagonalization extracting a common subsequence along which a uniformly
coordinatewise-bounded family of real sequences converges pointwise and a family of binary action
sequences stabilizes eventually at every coordinate. -/
theorem cantor_diagonal_subseq (f : ℕ → ℕ → ℝ) (lo hi : ℕ → ℝ)
    (hf : ∀ n k, f n k ∈ Set.Icc (lo k) (hi k)) (act : ℕ → ℕ → Fin 2) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℝ) (aStar : ℕ → Fin 2), StrictMono φ ∧
      (∀ k, Tendsto (fun m ↦ f (φ m) k) Filter.atTop (𝓝 (g k))) ∧
      (∀ k, ∀ᶠ m in Filter.atTop, act (φ m) k = aStar k) := by
  classical
  let step : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun k ψ ↦ (cantor_single_step f lo hi hf act k ψ).choose
  have hs : ∀ k ψ, ∃ (y : ℝ) (u : Fin 2), StrictMono (step k ψ) ∧
      Tendsto (fun m ↦ f (ψ (step k ψ m)) k) Filter.atTop (𝓝 y) ∧
        ∀ m, act (ψ (step k ψ m)) k = u :=
    fun k ψ ↦ (cantor_single_step f lo hi hf act k ψ).choose_spec
  let seq : ℕ → ℕ → ℕ := Nat.rec (step 0 id) (fun k s ↦ s ∘ step (k + 1) s)
  have hseq_mono : ∀ k, StrictMono (seq k) := fun k ↦ by
    induction k with
    | zero => exact (hs 0 id).choose_spec.choose_spec.1
    | succ k ih => exact ih.comp (hs (k + 1) (seq k)).choose_spec.choose_spec.1
  let φ : ℕ → ℕ := fun n ↦ seq n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hseq_mono n
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      ((hs (n + 1) (seq n)).choose_spec.choose_spec.1.id_le _))
  have hfactor : ∀ k j : ℕ, ∃ τ : ℕ → ℕ, seq (k + j) = seq k ∘ τ := fun k j ↦ by
    induction j with
    | zero => exact ⟨id, rfl⟩
    | succ j ih =>
      obtain ⟨τ, hτ⟩ := ih
      refine ⟨τ ∘ step (k + j + 1) (seq (k + j)), ?_⟩
      change seq (k + j + 1) = seq k ∘ (τ ∘ step (k + j + 1) (seq (k + j)))
      rw [← Function.comp_assoc, ← hτ]
  let g : ℕ → ℝ := fun k ↦ match k with
    | 0 => (hs 0 id).choose
    | k + 1 => (hs (k + 1) (seq k)).choose
  let aStar : ℕ → Fin 2 := fun k ↦ match k with
    | 0 => (hs 0 id).choose_spec.choose
    | k + 1 => (hs (k + 1) (seq k)).choose_spec.choose
  have hcol_lim : ∀ k, Tendsto (fun m ↦ f (seq k m) k) Filter.atTop (𝓝 (g k)) := by
    rintro (_ | k)
    · exact (hs 0 id).choose_spec.choose_spec.2.1
    · exact (hs (k + 1) (seq k)).choose_spec.choose_spec.2.1
  have hcol_act : ∀ k m, act (seq k m) k = aStar k := by
    rintro (_ | k) m
    · exact (hs 0 id).choose_spec.choose_spec.2.2 m
    · exact (hs (k + 1) (seq k)).choose_spec.choose_spec.2.2 m
  refine ⟨φ, g, aStar, hφ_mono, fun k ↦ ?_, fun k ↦ ?_⟩
  · let idx : ℕ → ℕ := fun m ↦ (hfactor k m).choose (k + m)
    have hidx : ∀ m, φ (k + m) = seq k (idx m) := fun m ↦
      congr_fun (hfactor k m).choose_spec (k + m)
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦ (hseq_mono k).lt_iff_lt.mp
      (by rw [← hidx m, ← hidx (m + 1)]; exact hφ_mono (Nat.add_lt_add_left (Nat.lt_succ_self m) k))
    have hshift : Tendsto (fun m ↦ f (φ (m + k)) k) Filter.atTop (𝓝 (g k)) := by
      have hfun : (fun m ↦ f (φ (m + k)) k) = (fun r ↦ f (seq k r) k) ∘ idx := by
        ext m; simp [Nat.add_comm m k, hidx]
      rw [hfun]; exact (hcol_lim k).comp hidx_mono.tendsto_atTop
    exact (tendsto_add_atTop_iff_nat k).mp hshift
  · refine Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show φ (k + m) = seq k ((hfactor k m).choose (k + m)) from
      congr_fun (hfactor k m).choose_spec (k + m), hcol_act]

private lemma tele_sum_le {u v : ℕ → ℝ} {g : ℝ}
    (h : ∀ i : ℕ, u i - g + v (i + 1) ≤ v i) (n : ℕ) :
    ∑ i ∈ Finset.range n, u i ≤ (n : ℝ) * g + v 0 - v n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.cast_succ]; linarith [h n]

private lemma le_avgCostFrom_of_supermartingale {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β g s₀ K : ℝ) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (S : (ℕ → AgeState d₁ d₂ × Fin 2) → ℕ → ℝ)
    (h0 : ∫ ω, S ω 0 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) = s₀)
    (hstep : ∀ i : ℕ, ∫ ω, S ω i ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ≤
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) - g +
      ∫ ω, S ω (i + 1) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀))
    (hbd : ∀ n : ℕ, |∫ ω, S ω n ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)| ≤ K) :
    g ≤ avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  let B := |s₀| + K
  have hlow : ∀ n : ℕ, 1 ≤ n → g - B / (n : ℝ) ≤
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htele := tele_sum_le (u := fun i ↦ -∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ)
      (v := fun m ↦ -∫ ω, S ω m ∂μ) (g := -g) (fun i ↦ by linarith [hstep i]) n
    simp only [Finset.sum_neg_distrib, sub_neg_eq_add] at htele
    have hbdn := (abs_le.mp (hbd n)).2
    have hdiff : g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ((n : ℝ) * g + s₀ - ∫ ω, S ω n ∂μ) := by
      rw [sub_le_iff_le_add, show (1 / (n : ℝ)) * ((n : ℝ) * g + s₀ - ∫ ω, S ω n ∂μ) +
        B / (n : ℝ) = g + (B + s₀ - ∫ ω, S ω n ∂μ) / (n : ℝ) by field_simp [hn_pos.ne']; ring,
        le_add_iff_nonneg_right]
      exact div_nonneg (by dsimp only [B]; linarith [neg_abs_le s₀]) hn_pos.le
    exact hdiff.trans (mul_le_mul_of_nonneg_left (by rw [← h0]; linarith) (by positivity))
  let U : ℝ := d₁ * (a₀ : ℝ) + (d₁ ^ 2 / (1 - p₂) + |β| * d₁ + 1 / 2 * d₁ ^ 2)
  have ha₀_nn := AgeState.nonneg hd₁ hd₂.le a₀
  have hU : 0 ≤ U := by positivity
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ) :=
    Filter.isBoundedUnder_of_eventually_le (a := U) (Filter.Eventually.of_forall fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hU]
      · have hsum : ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ ≤ (n : ℝ) * U :=
          (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
            (abs_integral_instCost_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β π a₀ i)).trans_eq
            (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl)
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith)
  have ht : Tendsto (fun n : ℕ ↦ g - B / (n : ℝ)) Filter.atTop (𝓝 g) := by
    simpa using (tendsto_const_nhds (x := g)).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim := Filter.limsup_le_limsup (Filter.eventually_ge_atTop 1 |>.mono hlow)
    ht.isCoboundedUnder_le hbdd
  rwa [ht.limsup_eq] at hlim

private lemma avgCostFrom_eq_of_martingale {d₁ d₂ p₁ p₂ : ℝ}
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (β g s₀ K : ℝ) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (S : (ℕ → AgeState d₁ d₂ × Fin 2) → ℕ → ℝ)
    (h0 : ∫ ω, S ω 0 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) = s₀)
    (hstep : ∀ i : ℕ, ∫ ω, S ω i ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) - g +
      ∫ ω, S ω (i + 1) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀))
    (hbd : ∀ n : ℕ, |∫ ω, S ω n ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)| ≤ K) :
    avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β = g := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  change ∫ ω, S ω 0 ∂μ = s₀ at h0
  change ∀ i : ℕ, ∫ ω, S ω i ∂μ =
    ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ - g + ∫ ω, S ω (i + 1) ∂μ at hstep
  change ∀ n : ℕ, |∫ ω, S ω n ∂μ| ≤ K at hbd
  have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
      (n : ℝ) * g + s₀ - ∫ ω, S ω n ∂μ := fun n ↦ by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; linarith [hstep n]
  let B := |s₀| + K
  have hdiff : ∀ n : ℕ, 1 ≤ n → |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ - g| ≤ B / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [htele n, show (1 / (n : ℝ)) * ((n : ℝ) * g + s₀ - ∫ ω, S ω n ∂μ) - g =
      (s₀ - ∫ ω, S ω n ∂μ) / (n : ℝ) by field_simp [hn_pos.ne']; ring,
      abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl (hbd n))) hn_pos.le
  have ht0 : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ) Filter.atTop (𝓝 g) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub ht0)
      (by simpa using ht0.const_add g)
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by linarith [(abs_le.mp (hdiff n hn)).1])
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by linarith [(abs_le.mp (hdiff n hn)).2])
  exact htend.limsup_eq

/-- Poisson optimality inequality lower bound: if a linearly bounded relative value function
$h : \mathcal{S} \to \mathbb{R}$ and scalar $g$ satisfy $g + h(a) \le C(a, u) + p_u h(a + d_u) +
(1 - p_u) h(d_u)$ for all $a \in \mathcal{S}$ and $u \in \mathrm{Fin}\,2$, then $g \le
J(\pi, \beta; a_0)$ for every causal policy $\pi$ and initial state $a_0$. -/
theorem le_avgCostFrom_of_poisson_ineq {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β g : ℝ) (h : AgeState d₁ d₂ → ℝ)
    (hpois : ∀ a u, g + h a ≤ instCost d₁ d₂ a u β +
      errProb p₁ p₂ u * h (AgeState.addDelay d₁ d₂ a u) +
      (1 - errProb p₁ p₂ u) * h (AgeState.ofDelay d₁ d₂ u))
    (hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    g ≤ avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ β := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  obtain ⟨C₀, C₁, hC₁, hbd⟩ := hbound
  refine le_avgCostFrom_of_supermartingale hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    β g (h a₀) (C₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + C₀) π a₀ (fun ω n ↦ h (ω n).1) ?_
    (fun i ↦ ?_) (fun n ↦ ?_)
  · rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (fun q ↦ h q.1)]
    have hsum : (∑ u : Fin 2, ((π.initRule a₀) u).toReal) = 1 := by
      have hts := (π.initRule a₀).tsum_coe
      rw [tsum_fintype, Fin.sum_univ_two] at hts
      rw [Fin.sum_univ_two, ← ENNReal.toReal_add (PMF.apply_ne_top _ 0)
        (PMF.apply_ne_top _ 1), hts, ENNReal.toReal_one]
    simp_rw [← Finset.sum_mul, hsum, one_mul]
  · rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i h]
    have hi_h : Integrable (fun ω ↦ h (ω i).1) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun q ↦ h q.1)
    have hi_c : Integrable (fun ω ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
    have hi_cg : Integrable (fun ω ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β - g) μ :=
      hi_c.sub (integrable_const g)
    have hi_n : Integrable (fun ω ↦
        (1 - errProb p₁ p₂ (ω i).2) * h (AgeState.ofDelay d₁ d₂ (ω i).2) +
          errProb p₁ p₂ (ω i).2 * h (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) μ :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ i
        (fun q ↦ (1 - errProb p₁ p₂ q.2) * h (AgeState.ofDelay d₁ d₂ q.2) +
          errProb p₁ p₂ q.2 * h (AgeState.addDelay d₁ d₂ q.1 q.2))
    have hmono := integral_mono hi_h (hi_cg.add hi_n) fun ω ↦ by
      simp only [Pi.add_apply]; linarith [hpois (ω i).1 (ω i).2]
    have hconst : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, g ∂μ = g := by
      rw [integral_const, probReal_univ, one_smul]
    change ∫ ω, h (ω i).1 ∂μ ≤ ∫ ω, ((instCost d₁ d₂ (ω i).1 (ω i).2 β - g) +
        ((1 - errProb p₁ p₂ (ω i).2) * h (AgeState.ofDelay d₁ d₂ (ω i).2) +
          errProb p₁ p₂ (ω i).2 * h (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2))) ∂μ at hmono
    rwa [integral_add hi_cg hi_n, integral_sub hi_c (integrable_const g), hconst] at hmono
  · have hi_h := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n (fun q ↦ h q.1)
    have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n (fun q ↦ (q.1 : ℝ))
    have hmono := integral_mono hi_h.norm ((hi_a.const_mul C₁).add (integrable_const C₀))
      (fun ω ↦ by simpa [Real.norm_eq_abs] using hbd (ω n).1)
    change ∫ ω, ‖h (ω n).1‖ ∂μ ≤ ∫ ω, (C₁ * ((ω n).1 : ℝ) + C₀) ∂μ at hmono
    rw [integral_add (hi_a.const_mul C₁) (integrable_const C₀), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hnorm : |∫ ω, h (ω n).1 ∂μ| ≤ ∫ ω, ‖h (ω n).1‖ ∂μ :=
      (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    have hmul := mul_le_mul_of_nonneg_left
      (integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π a₀ n) hC₁
    linarith

/-- Constructive Sennott vanishing-discount optimality theorem: any sequence of greedy
stationary deterministic policies for discount factors $\alpha_n \uparrow 1$ admits a subsequence
converging pointwise to a stationary deterministic policy $\pi^\star$ satisfying the average-cost
Poisson optimality equation and achieving $J(\pi^\star, \beta; a_0) = \inf_\pi J(\pi, \beta; a_0)$
for every initial state $a_0 \in \mathcal{S}$. -/
theorem exists_stationary_avgOptimal_limit {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ)
    (α : ℕ → ℝ) (hα : ∀ n, 0 < α n ∧ α n < 1) (hα_lim : Tendsto α Filter.atTop (𝓝 1))
    (πSeq : ℕ → StationaryPolicy d₁ d₂)
    (hgreedy : ∀ n a,
      qVal d₁ d₂ p₁ p₂ β (α n)
        (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β (α n)) a (πSeq n a) =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β (α n)) :
    ∃ (φ : ℕ → ℕ) (πStar : StationaryPolicy d₁ d₂) (g : ℝ) (h : AgeState d₁ d₂ → ℝ),
      StrictMono φ ∧
      (∀ a, ∀ᶠ k in Filter.atTop, πSeq (φ k) a = πStar a) ∧
      (∀ a, 0 ≤ h a ∧ h a ≤ (d₁ / (1 - p₂)) * (a : ℝ)) ∧
      (∀ a u, g + h a ≤ instCost d₁ d₂ a u β +
        errProb p₁ p₂ u * h (AgeState.addDelay d₁ d₂ a u) +
        (1 - errProb p₁ p₂ u) * h (AgeState.ofDelay d₁ d₂ u)) ∧
      (∀ a, g + h a = instCost d₁ d₂ a (πStar a) β +
        errProb p₁ p₂ (πStar a) * h (AgeState.addDelay d₁ d₂ a (πStar a)) +
        (1 - errProb p₁ p₂ (πStar a)) * h (AgeState.ofDelay d₁ d₂ (πStar a))) ∧
      (∀ a₀, avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ β = g ∧
        optAvgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a₀ β = g) := by
  classical
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  obtain ⟨enum, henum⟩ := exists_surjective_nat (AgeState d₁ d₂)
  let V : ℕ → AgeState d₁ d₂ → ℝ := fun n x ↦
    optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β (α n)
  let f : ℕ → ℕ → ℝ := fun n k ↦ match k with
    | 0 => (1 - α n) * V n 0
    | k + 1 => V n (enum k) - V n 0
  let lo : ℕ → ℝ := fun k ↦ match k with
    | 0 => min (instCost d₁ d₂ 0 0 β) (instCost d₁ d₂ 0 1 β)
    | _ + 1 => 0
  let hi : ℕ → ℝ := fun k ↦ match k with
    | 0 => instCost d₁ d₂ 0 1 β + d₁ * d₂ / (1 - p₂)
    | k + 1 => (d₁ / (1 - p₂)) * ((enum k : AgeState d₁ d₂) : ℝ)
  have hf_mem : ∀ n k, f n k ∈ Set.Icc (lo k) (hi k) := fun n k ↦ by
    rcases k with _ | k
    · exact scaled_optDiscCost_zero_bounds hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
        β (hα n).1 (hα n).2
    · have h0k : (0 : AgeState d₁ d₂) ≤ enum k := AgeState.coe_le_coe.mp (by
        rw [AgeState.coe_zero]; exact AgeState.nonneg hd₁ hd₂.le (enum k))
      have hsub := optDiscCost_sub_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β (hα n).1.le
        (hα n).2 h0k
      rwa [AgeState.coe_zero, sub_zero] at hsub
  let act : ℕ → ℕ → Fin 2 := fun n k ↦ match k with | 0 => 0 | k + 1 => πSeq n (enum k)
  obtain ⟨φ, gLim, aLim, hφ_mono, hgLim, haLim⟩ := cantor_diagonal_subseq f lo hi hf_mem act
  let g : ℝ := gLim 0
  let idxOf : AgeState d₁ d₂ → ℕ := fun a ↦ (henum a).choose
  have hidxOf : ∀ a, enum (idxOf a) = a := fun a ↦ (henum a).choose_spec
  let h : AgeState d₁ d₂ → ℝ := fun a ↦ gLim (idxOf a + 1)
  let πStar : StationaryPolicy d₁ d₂ := fun a ↦ aLim (idxOf a + 1)
  have hh_lim : ∀ a, Tendsto (fun m ↦ V (φ m) a - V (φ m) 0) Filter.atTop (𝓝 (h a)) := fun a ↦ by
    have h1 := hgLim (idxOf a + 1)
    rwa [show (fun m ↦ f (φ m) (idxOf a + 1)) = fun m ↦ V (φ m) a - V (φ m) 0 by
      ext m; dsimp only [f]; rw [hidxOf a]] at h1
  have hpi_lim : ∀ a, ∀ᶠ k in Filter.atTop, πSeq (φ k) a = πStar a := fun a ↦
    (haLim (idxOf a + 1)).mono fun m hm ↦ by dsimp only [act] at hm; rwa [hidxOf a] at hm
  have hα_sub : Tendsto (fun m ↦ α (φ m)) Filter.atTop (𝓝 1) := hα_lim.comp hφ_mono.tendsto_atTop
  have hid_q : ∀ n a u, (1 - α n) * V n 0 + (qVal d₁ d₂ p₁ p₂ β (α n) (V n) a u - V n 0) =
      instCost d₁ d₂ a u β + α n * errProb p₁ p₂ u * (V n (AgeState.addDelay d₁ d₂ a u) - V n 0) +
        α n * (1 - errProb p₁ p₂ u) * (V n (AgeState.ofDelay d₁ d₂ u) - V n 0) :=
    fun n a u ↦ by rw [qVal_def]; ring
  have hq_lim : ∀ a u, Tendsto (fun m ↦ instCost d₁ d₂ a u β +
      α (φ m) * errProb p₁ p₂ u * (V (φ m) (AgeState.addDelay d₁ d₂ a u) - V (φ m) 0) +
      α (φ m) * (1 - errProb p₁ p₂ u) * (V (φ m) (AgeState.ofDelay d₁ d₂ u) - V (φ m) 0))
      Filter.atTop (𝓝 (instCost d₁ d₂ a u β + errProb p₁ p₂ u * h (AgeState.addDelay d₁ d₂ a u) +
        (1 - errProb p₁ p₂ u) * h (AgeState.ofDelay d₁ d₂ u))) := fun a u ↦ by
    simpa only [one_mul] using ((tendsto_const_nhds (x := instCost d₁ d₂ a u β)).add
      ((hα_sub.mul_const _).mul (hh_lim _))).add ((hα_sub.mul_const _).mul (hh_lim _))
  have h_bound : ∀ a, 0 ≤ h a ∧ h a ≤ (d₁ / (1 - p₂)) * (a : ℝ) := fun a ↦ by
    have h0a : (0 : AgeState d₁ d₂) ≤ a :=
      AgeState.coe_le_coe.mp (AgeState.coe_zero d₁ d₂ ▸ AgeState.nonneg hd₁ hd₂.le a)
    refine ⟨ge_of_tendsto (hh_lim a) (Filter.Eventually.of_forall fun m ↦
        (optDiscCost_sub_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
          β (hα (φ m)).1.le (hα (φ m)).2 h0a).1),
      le_of_tendsto (hh_lim a) (Filter.Eventually.of_forall fun m ↦ by
        have h2 := (optDiscCost_sub_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
          β (hα (φ m)).1.le (hα (φ m)).2 h0a).2
        rwa [AgeState.coe_zero, sub_zero] at h2)⟩
  have h_ineq : ∀ a u, g + h a ≤ instCost d₁ d₂ a u β +
      errProb p₁ p₂ u * h (AgeState.addDelay d₁ d₂ a u) +
      (1 - errProb p₁ p₂ u) * h (AgeState.ofDelay d₁ d₂ u) := fun a u ↦
    le_of_tendsto_of_tendsto' ((hgLim 0).add (hh_lim a)) (hq_lim a u) fun m ↦ by
      rw [← hid_q (φ m) a u]
      have hbell := optDiscCost_bellman hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
        β (hα (φ m)).1.le (hα (φ m)).2 a
      have hq := bellmanOp_le_qVal d₁ d₂ p₁ p₂ β (α (φ m)) (V (φ m)) a u
      change V (φ m) a = bellmanOp d₁ d₂ p₁ p₂ β (α (φ m)) (V (φ m)) a at hbell
      linarith
  have h_eq : ∀ a, g + h a = instCost d₁ d₂ a (πStar a) β +
      errProb p₁ p₂ (πStar a) * h (AgeState.addDelay d₁ d₂ a (πStar a)) +
      (1 - errProb p₁ p₂ (πStar a)) * h (AgeState.ofDelay d₁ d₂ (πStar a)) := fun a ↦
    tendsto_nhds_unique (((hgLim 0).add (hh_lim a)).congr' ((hpi_lim a).mono fun m hm ↦ by
      dsimp only [f]; rw [← hid_q (φ m) a (πStar a), ← hm, hgreedy (φ m) a])) (hq_lim a (πStar a))
  refine ⟨φ, πStar, g, h, hφ_mono, hpi_lim, h_bound, h_ineq, h_eq, fun a₀ ↦ ?_⟩
  have hC₁ : 0 ≤ d₁ / (1 - p₂) := div_nonneg hd₁ (sub_pos.mpr hp₂_lt).le
  have hlin : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀ :=
    ⟨0, d₁ / (1 - p₂), hC₁, fun a ↦ by
      rw [abs_of_nonneg (h_bound a).1, add_zero]; exact (h_bound a).2⟩
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀
  have hstar : avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ β = g := by
    refine avgCostFrom_eq_of_martingale hp₁₀ hp₁₁ hp₂₀ hp₂₁ β g (h a₀)
      ((d₁ / (1 - p₂)) * ((a₀ : ℝ) + d₁ / (1 - p₂))) πStar.toCausalPolicy a₀
      (fun ω n ↦ h (ω n).1) ?_ (fun i ↦ ?_) (fun n ↦ ?_)
    · rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ (fun q ↦ h q.1)]
      rcases Fin.exists_fin_two.mp ⟨πStar a₀, rfl⟩ with h0 | h0 <;> simp [h0]
    · rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ i h]
      have hae : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ h (ω i).1) =ᵐ[μ]
          fun ω ↦ (instCost d₁ d₂ (ω i).1 (ω i).2 β - g) +
            ((1 - errProb p₁ p₂ (ω i).2) * h (AgeState.ofDelay d₁ d₂ (ω i).2) +
              errProb p₁ p₂ (ω i).2 * h (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) := by
        filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar a₀] with ω hω
        rw [hω i]; linarith [h_eq (ω i).1]
      have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ i
        (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
      have hi_cg : Integrable (fun ω ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β - g) μ :=
        hi_c.sub (integrable_const g)
      have hi_n := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ i
        (fun q ↦ (1 - errProb p₁ p₂ q.2) * h (AgeState.ofDelay d₁ d₂ q.2) +
          errProb p₁ p₂ q.2 * h (AgeState.addDelay d₁ d₂ q.1 q.2))
      rw [integral_congr_ae hae, integral_add hi_cg hi_n,
        integral_sub hi_c (integrable_const g), integral_const, probReal_univ, one_smul]
    · have hi_h := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ n
        (fun q ↦ h q.1)
      have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy a₀ n
        (fun q ↦ (q.1 : ℝ))
      have hmono := integral_mono hi_h.norm (hi_a.const_mul (d₁ / (1 - p₂))) fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h_bound (ω n).1).1]; exact (h_bound (ω n).1).2
      change ∫ ω, ‖h (ω n).1‖ ∂μ ≤ ∫ ω, (d₁ / (1 - p₂)) * ((ω n).1 : ℝ) ∂μ at hmono
      rw [integral_const_mul] at hmono
      have hnorm : |∫ ω, h (ω n).1 ∂μ| ≤ ∫ ω, ‖h (ω n).1‖ ∂μ :=
        (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
      have hmul := mul_le_mul_of_nonneg_left
        (integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt πStar.toCausalPolicy a₀ n) hC₁
      linarith
  have hopt_le := (ciInf_le (bddBelow_range_avgCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hp₁₂ hp₂_lt a₀ β) πStar.toCausalPolicy).trans_eq hstar
  have hle_opt := le_ciInf fun π ↦ le_avgCostFrom_of_poisson_ineq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    hp₁₂ hp₂_lt β g h h_ineq hlin π a₀
  exact ⟨hstar, le_antisymm hopt_le hle_opt⟩

private lemma stationary_qVal_eq_discCostFrom {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (ζ : StationaryPolicy d₁ d₂) (a : AgeState d₁ d₂) :
    qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x β α) a (ζ a) =
    discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a β α := by
  let c : AgeState d₁ d₂ → ℝ := fun x ↦ instCost d₁ d₂ x (ζ x) β
  let T := stationaryStepOp d₁ d₂ p₁ p₂ ζ
  let S : ℕ → AgeState d₁ d₂ → ℝ := fun n x ↦ ∑ i ∈ Finset.range n, α ^ i *
    ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x)
  have hT_iter : ∀ x i, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x) = T^[i] c x := fun x i ↦ by
    rw [integral_stationary_pair_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ x i (fun q ↦ instCost d₁ d₂ q.1 q.2 β)]
    exact integral_stationary_state_eq hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ x i c
  have hT_sum : ∀ n x, T (fun y ↦ ∑ i ∈ Finset.range n, α ^ i * T^[i] c y) x =
      ∑ i ∈ Finset.range n, α ^ i * T (T^[i] c) x := fun n x ↦ by
    induction n with
    | zero => dsimp only [T]; rw [stationaryStepOp_def]; simp
    | succ n ih =>
      have hs : (fun y ↦ ∑ i ∈ Finset.range (n + 1), α ^ i * T^[i] c y) =
          fun y ↦ (∑ i ∈ Finset.range n, α ^ i * T^[i] c y) + α ^ n * T^[n] c y :=
        funext fun y ↦ Finset.sum_range_succ _ n
      have hlin : ∀ f g r, T (fun y ↦ f y + r * g y) x = T f x + r * T g x := fun f g r ↦ by
        dsimp only [T]; rw [stationaryStepOp_def, stationaryStepOp_def, stationaryStepOp_def]; ring
      rw [hs, hlin, ih, Finset.sum_range_succ]
  have hrec : ∀ n : ℕ, S (n + 1) a = c a + α * T (S n) a := fun n ↦ by
    have hSn : S n = fun y ↦ ∑ i ∈ Finset.range n, α ^ i * T^[i] c y :=
      funext fun y ↦ by dsimp only [S]; simp_rw [hT_iter y]
    have hS1 : S (n + 1) a = ∑ i ∈ Finset.range (n + 1), α ^ i * T^[i] c a := by
      dsimp only [S]; simp_rw [hT_iter a]
    rw [hSn, hT_sum, hS1, Finset.sum_range_succ', pow_zero, one_mul, Function.iterate_zero_apply,
      add_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', mul_assoc, ← congr_fun (Function.iterate_succ_apply' T i c) a]
  have hS_lim : ∀ x, Tendsto (fun n ↦ S n x) Filter.atTop
      (𝓝 (discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x β α)) := fun x ↦ by
    set M := d₁ * (x : ℝ) + (d₁ ^ 2 / (1 - p₂) + |β| * d₁ + 1 / 2 * d₁ ^ 2)
    have hsum : Summable (fun i : ℕ ↦ α ^ i * ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x)) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hα₀ hα₁).mul_right M) fun i ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα₀ i)]
        exact mul_le_mul_of_nonneg_left (abs_integral_instCost_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          hp₁₂ hp₂_lt β ζ.toCausalPolicy x i) (pow_nonneg hα₀ i)
    have ht := hsum.hasSum.tendsto_sum_nat
    change Tendsto _ Filter.atTop (𝓝 (Filter.limsup (fun n ↦ S n x) Filter.atTop))
    rwa [ht.limsup_eq]
  have hR : Tendsto (fun n ↦ c a + α * T (S n) a) Filter.atTop (𝓝 (qVal d₁ d₂ p₁ p₂ β α
      (fun x ↦ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy x β α) a (ζ a))) := by
    dsimp only [T]; simp_rw [stationaryStepOp_def]
    have ht := (tendsto_const_nhds (x := c a)).add
      ((((hS_lim (AgeState.ofDelay d₁ d₂ (ζ a))).const_mul (1 - errProb p₁ p₂ (ζ a))).add
        ((hS_lim (AgeState.addDelay d₁ d₂ a (ζ a))).const_mul (errProb p₁ p₂ (ζ a)))).const_mul α)
    convert ht using 2; rw [qVal_def]; dsimp only [c]; ring
  exact (tendsto_nhds_unique (((hS_lim a).comp (tendsto_add_atTop_nat 1)).congr hrec) hR).symm

/-- For any sequence of discount factors $\alpha_n \in (0, 1)$ converging to $1$ and any
$\alpha_n$-discounted optimal stationary deterministic policies $\pi^{\alpha_n}$, there exist a
subsequence $\alpha_{\varphi(k)}$ and a stationary deterministic policy $\pi^\star$ that is the
pointwise limit of $\pi^{\alpha_{\varphi(k)}}$ and is average-cost optimal. -/
theorem lemma3_candi_part1 {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ)
    (α : ℕ → ℝ) (hα : ∀ n, 0 < α n ∧ α n < 1) (hα_lim : Tendsto α Filter.atTop (𝓝 1))
    (πSeq : ℕ → StationaryPolicy d₁ d₂)
    (hopt : ∀ n a, discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (πSeq n).toCausalPolicy a β (α n) =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β (α n)) :
    ∃ (φ : ℕ → ℕ) (πStar : StationaryPolicy d₁ d₂), StrictMono φ ∧
      (∀ a, ∀ᶠ k in Filter.atTop, πSeq (φ k) a = πStar a) ∧
      avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ πStar.toCausalPolicy β =
        optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  have hgreedy : ∀ n a, qVal d₁ d₂ p₁ p₂ β (α n)
      (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β (α n)) a (πSeq n a) =
      optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ a β (α n) := fun n a ↦ by
    have hfun : (fun x ↦ optDiscCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ x β (α n)) =
        fun x ↦ discCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (πSeq n).toCausalPolicy x β (α n) :=
      funext fun x ↦ (hopt n x).symm
    rw [hfun, ← hopt n a]
    exact stationary_qVal_eq_discCostFrom hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      β (hα n).1.le (hα n).2 (πSeq n) a
  obtain ⟨φ, πStar, _, _, hφ, hpi, _, _, _, havg⟩ :=
    exists_stationary_avgOptimal_limit hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      β α hα hα_lim πSeq hgreedy
  exact ⟨φ, πStar, hφ, hpi, (havg 0).1.trans (havg 0).2.symm⟩

/-- In the strict low-after-threshold regime $d_1(1 - p_2) < d_2(1 - p_1)$ (or when $d_1 = d_2$
and $p_1 = p_2$), any pointwise limit $\pi^\star$ of `discOptPolicyLowAfter ... (α (φ k))` as
$\alpha(\varphi(k)) \to 1$ is antitone (non-increasing) in age $a$. -/
theorem lemma3_candi_part2_lowAfter {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁) ∨ (d₁ = d₂ ∧ p₁ = p₂))
    (β : ℝ) (α : ℕ → ℝ) (hα : ∀ n, 0 < α n ∧ α n < 1)
    (hα_lim : Tendsto α Filter.atTop (𝓝 1)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (πStar : StationaryPolicy d₁ d₂)
    (hlim : ∀ a, ∀ᶠ k in Filter.atTop,
      discOptPolicyLowAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β (α (φ k)) a = πStar a) :
    Antitone πStar := fun a₁ a₂ ha ↦ by
  have hcond : ∀ᶠ k : ℕ in Filter.atTop, (1 - α (φ k) * p₂) * d₁ ≤ (1 - α (φ k) * p₁) * d₂ := by
    rcases hreg with hlt | ⟨rfl, rfl⟩
    · have htend : Tendsto (fun k ↦ (1 - α (φ k) * p₁) * d₂ - (1 - α (φ k) * p₂) * d₁)
          Filter.atTop (𝓝 ((1 - 1 * p₁) * d₂ - (1 - 1 * p₂) * d₁)) :=
        ((tendsto_const_nhds.sub ((hα_lim.comp hφ.tendsto_atTop).mul_const p₁)).mul_const d₂).sub
          ((tendsto_const_nhds.sub ((hα_lim.comp hφ.tendsto_atTop).mul_const p₂)).mul_const d₁)
      exact (htend.eventually (Ioi_mem_nhds (by linarith :
        0 < (1 - 1 * p₁) * d₂ - (1 - 1 * p₂) * d₁))).mono fun k hk ↦ by linarith
    · exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hev : ∀ᶠ k : ℕ in Filter.atTop, πStar a₂ ≤ πStar a₁ := by
    filter_upwards [hcond, hlim a₁, hlim a₂] with k hk h1 h2
    rw [← h1, ← h2]
    exact discOptPolicyLowAfter_antitone hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      β (hα (φ k)).1 (hα (φ k)).2 hk ha
  exact hev.exists.choose_spec

/-- When $d_2(1 - p_1) \le d_1(1 - p_2)$, any pointwise limit $\pi^\star$ of
`discOptPolicyHighAfter ... (α (φ k))` along discount factors in $(0, 1)$ is monotone
(non-decreasing) in age $a$. -/
theorem lemma3_candi_part2_highAfter {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    (β : ℝ) (α : ℕ → ℝ) (hα : ∀ n, 0 < α n ∧ α n < 1) (φ : ℕ → ℕ)
    (πStar : StationaryPolicy d₁ d₂)
    (hlim : ∀ a, ∀ᶠ k in Filter.atTop,
      discOptPolicyHighAfter d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β (α (φ k)) a = πStar a) :
    Monotone πStar := fun a₁ a₂ ha ↦ by
  have hev : ∀ᶠ k : ℕ in Filter.atTop, πStar a₁ ≤ πStar a₂ := by
    filter_upwards [hlim a₁, hlim a₂] with k h1 h2
    have hcond : (1 - α (φ k) * p₁) * d₂ ≤ (1 - α (φ k) * p₂) * d₁ := by
      have := mul_nonneg (sub_nonneg.mpr (hα (φ k)).2.le) (sub_nonneg.mpr hd₁₂)
      have := mul_nonneg (hα (φ k)).1.le (sub_nonneg.mpr hreg)
      linarith
    rw [← h1, ← h2]
    exact discOptPolicyHighAfter_monotone hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      β (hα (φ k)).1 (hα (φ k)).2 hcond ha
  exact hev.exists.choose_spec

end VanishingDiscountAndCandi

end Papers.arxiv_2012_09351
