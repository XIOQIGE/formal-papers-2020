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

public import Papers.arxiv_2012_09351.CostEquivalence

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Threshold Policies, Integer Thresholds, Poisson Potentials, and Average Cost Formulas

This module defines the two families of stationary deterministic threshold policies in
Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age
of Information"* (`arXiv:2012.09351v1`), proves their integer threshold bounds, constructs explicit
Poisson potentials solving the average-cost Poisson equation, evaluates their exact long-run
average cost in terms of `avgCostLowAfter` and `avgCostHighAfter`, and establishes monotonicity
properties of $J_2(m_2, k_2, \beta)$ for the high-after-threshold regime.

## Main declarations

- `lowAfterThresholdPolicy`, `highAfterThresholdPolicy`: deterministic threshold policies.
- `intThresM₁`, `intThresN₁`, `intThresK₁`, `intThresM₂`, `intThresN₂`, `intThresK₂`: integer
  thresholds $(m_1, n_1, k_1)$ and $(m_2, n_2, k_2)$, with `intThresK₁_le_floor` and
  `intThresK₂_mem_zero_one`.
- `avgCostFrom_eq_of_poisson`, `avgCost_eq_of_poisson`: Poisson potential verification theorems.
- `avgCost_lowAfterThresholdPolicy_of_lt`, `avgCost_lowAfterThresholdPolicy_of_ge`: closed-form
  average cost `avgCostLowAfter` for `lowAfterThresholdPolicy`.
- `avgCost_highAfterThresholdPolicy_of_lt`, `avgCost_highAfterThresholdPolicy_of_ge`: exact
  closed-form average cost `avgCostHighAfter` for `highAfterThresholdPolicy`.
- `avgCostHighAfter_zero_le_one`, `avgCostHighAfter_le_succ_m₂`, `avgCostHighAfter_zero_zero_le`:
  monotonicity of $J_2(m_2, k_2, \beta)$ in $k_2$ and $m_2$ when $d_1(1 - p_2) \ge d_2(1 - p_1)$
  and $\beta \le \beta_{\max}$.

## Source correspondence

- `structure_algo.tex` (Section 4.1.1 `\label{struc}`; Section 4.2 `\label{alg}`, Table 1
  `\label{notations}`, Theorem `CONVEXITY` (ii)).
- `appendix6.tex` (Appendix G `\label{convex_prop}`, stationary
  balance/potential evaluation of $J_1$ and $J_2$ and proof of Theorem `CONVEXITY` (ii)).
-/

open Filter MeasureTheory
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2012_09351

section ThresholdPolicies

/-- Stationary deterministic low-after-threshold policy: chooses high rate (`1`, paper rate $2$)
when $a \le a_1^*$ and low rate (`0`, paper rate $1$) when $a > a_1^*$. -/
noncomputable def lowAfterThresholdPolicy (d₁ d₂ a₁Star : ℝ) : StationaryPolicy d₁ d₂ := fun a ↦
  if (a : ℝ) ≤ a₁Star then 1 else 0

/-- Stationary deterministic high-after-threshold policy: chooses low rate (`0`, paper rate $1$)
when $a \le a_2^*$ and high rate (`1`, paper rate $2$) when $a > a_2^*$. -/
noncomputable def highAfterThresholdPolicy (d₁ d₂ a₂Star : ℝ) : StationaryPolicy d₁ d₂ := fun a ↦
  if (a : ℝ) ≤ a₂Star then 0 else 1

lemma lowAfterThresholdPolicy_apply (d₁ d₂ a₁Star : ℝ) (a : AgeState d₁ d₂) :
    lowAfterThresholdPolicy d₁ d₂ a₁Star a = if (a : ℝ) ≤ a₁Star then 1 else 0 := rfl

lemma highAfterThresholdPolicy_apply (d₁ d₂ a₂Star : ℝ) (a : AgeState d₁ d₂) :
    highAfterThresholdPolicy d₁ d₂ a₂Star a = if (a : ℝ) ≤ a₂Star then 0 else 1 := rfl

lemma lowAfterThresholdPolicy_eq_zero_of_neg {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    {a₁Star : ℝ} (ha : a₁Star < 0) :
    lowAfterThresholdPolicy d₁ d₂ a₁Star = fun _ ↦ 0 := by
  ext a
  have ha_nn := AgeState.nonneg (hd₂.trans hd₁₂) hd₂ a
  simp [lowAfterThresholdPolicy, not_le.mpr (ha.trans_le ha_nn)]

lemma highAfterThresholdPolicy_eq_one_of_neg {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    {a₂Star : ℝ} (ha : a₂Star < 0) :
    highAfterThresholdPolicy d₁ d₂ a₂Star = fun _ ↦ 1 := by
  ext a
  have ha_nn := AgeState.nonneg (hd₂.trans hd₁₂) hd₂ a
  simp [highAfterThresholdPolicy, not_le.mpr (ha.trans_le ha_nn)]

lemma exists_nat_add_mul_gt {x d : ℝ} (hd : 0 < d) (y : ℝ) :
    ∃ l : ℕ, y < x + (l : ℝ) * d := by
  obtain ⟨l, hl⟩ := exists_nat_gt ((y - x) / d)
  refine ⟨l, ?_⟩
  have h1 : y - x < (l : ℝ) * d := (div_lt_iff₀ hd).mp hl
  linarith

/-- Integer threshold $m_1 = \min\{l \in \mathbb{N} : a_1^* < d_1 + l d_2\}$ for the
low-after-threshold policy. -/
noncomputable def intThresM₁ (d₁ d₂ a₁Star : ℝ) : ℕ :=
  by classical exact
    if hd₂ : 0 < d₂ then Nat.find (exists_nat_add_mul_gt (x := d₁) hd₂ a₁Star) else 0

/-- Integer threshold $n_1 = \min\{l \in \mathbb{N} : a_1^* < d_2 + l d_2\}$ for the
low-after-threshold policy. -/
noncomputable def intThresN₁ (d₂ a₁Star : ℝ) : ℕ :=
  by classical exact
    if hd₂ : 0 < d₂ then Nat.find (exists_nat_add_mul_gt (x := d₂) hd₂ a₁Star) else 0

/-- Integer threshold offset $k_1 = n_1 - m_1$ for the low-after-threshold policy. -/
noncomputable def intThresK₁ (d₁ d₂ a₁Star : ℝ) : ℕ :=
  intThresN₁ d₂ a₁Star - intThresM₁ d₁ d₂ a₁Star

/-- Integer threshold $m_2 = \min\{l \in \mathbb{N} : a_2^* < d_1 + l d_1\}$ for the
high-after-threshold policy. -/
noncomputable def intThresM₂ (d₁ a₂Star : ℝ) : ℕ :=
  by classical exact
    if hd₁ : 0 < d₁ then Nat.find (exists_nat_add_mul_gt (x := d₁) hd₁ a₂Star) else 0

/-- Integer threshold $n_2 = \min\{l \in \mathbb{N} : a_2^* < d_2 + l d_1\}$ for the
high-after-threshold policy. -/
noncomputable def intThresN₂ (d₁ d₂ a₂Star : ℝ) : ℕ :=
  by classical exact
    if hd₁ : 0 < d₁ then Nat.find (exists_nat_add_mul_gt (x := d₂) hd₁ a₂Star) else 0

/-- Integer threshold offset $k_2 = n_2 - m_2$ for the high-after-threshold policy. -/
noncomputable def intThresK₂ (d₁ d₂ a₂Star : ℝ) : ℕ :=
  intThresN₂ d₁ d₂ a₂Star - intThresM₂ d₁ a₂Star

private lemma intThresM₁_pos (d₁ : ℝ) {d₂ : ℝ} (h : 0 < d₂) (s : ℝ) :
    intThresM₁ d₁ d₂ s = Nat.find (exists_nat_add_mul_gt (x := d₁) h s) := by
  classical dsimp [intThresM₁]; split_ifs; rfl

private lemma intThresN₁_pos {d₂ : ℝ} (h : 0 < d₂) (s : ℝ) :
    intThresN₁ d₂ s = Nat.find (exists_nat_add_mul_gt (x := d₂) h s) := by
  classical dsimp [intThresN₁]; split_ifs; rfl

private lemma intThresM₂_pos {d₁ : ℝ} (h : 0 < d₁) (s : ℝ) :
    intThresM₂ d₁ s = Nat.find (exists_nat_add_mul_gt (x := d₁) h s) := by
  classical dsimp [intThresM₂]; split_ifs; rfl

private lemma intThresN₂_pos {d₁ : ℝ} (h : 0 < d₁) (d₂ s : ℝ) :
    intThresN₂ d₁ d₂ s = Nat.find (exists_nat_add_mul_gt (x := d₂) h s) := by
  classical dsimp [intThresN₂]; split_ifs; rfl

lemma lt_d₁_add_intThresM₁ (d₁ : ℝ) {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star : ℝ) :
    a₁Star < d₁ + (intThresM₁ d₁ d₂ a₁Star : ℝ) * d₂ := by
  classical
  rw [intThresM₁_pos d₁ hd₂]
  exact Nat.find_spec (exists_nat_add_mul_gt (x := d₁) hd₂ a₁Star)

lemma d₁_add_mul_le_of_lt_intThresM₁ {d₁ d₂ a₁Star : ℝ} {l : ℕ}
    (hl : l < intThresM₁ d₁ d₂ a₁Star) :
    d₁ + (l : ℝ) * d₂ ≤ a₁Star := by
  classical
  by_cases hd₂ : 0 < d₂
  · rw [intThresM₁_pos d₁ hd₂] at hl
    exact not_lt.mp (Nat.find_min (exists_nat_add_mul_gt (x := d₁) hd₂ a₁Star) hl)
  · have hz : intThresM₁ d₁ d₂ a₁Star = 0 := by classical dsimp only [intThresM₁]; split_ifs; rfl
    omega

lemma lt_d₂_add_intThresN₁ {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star : ℝ) :
    a₁Star < d₂ + (intThresN₁ d₂ a₁Star : ℝ) * d₂ := by
  classical
  rw [intThresN₁_pos hd₂]
  exact Nat.find_spec (exists_nat_add_mul_gt (x := d₂) hd₂ a₁Star)

lemma d₂_add_mul_le_of_lt_intThresN₁ {d₂ a₁Star : ℝ} {l : ℕ}
    (hl : l < intThresN₁ d₂ a₁Star) :
    d₂ + (l : ℝ) * d₂ ≤ a₁Star := by
  classical
  by_cases hd₂ : 0 < d₂
  · rw [intThresN₁_pos hd₂] at hl
    exact not_lt.mp (Nat.find_min (exists_nat_add_mul_gt (x := d₂) hd₂ a₁Star) hl)
  · have hz : intThresN₁ d₂ a₁Star = 0 := by classical dsimp only [intThresN₁]; split_ifs; rfl
    omega

lemma intThresM₁_le_intThresN₁ {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (a₁Star : ℝ) :
    intThresM₁ d₁ d₂ a₁Star ≤ intThresN₁ d₂ a₁Star := by
  classical
  rw [intThresM₁_pos d₁ hd₂]
  refine Nat.find_min' (exists_nat_add_mul_gt (x := d₁) hd₂ a₁Star) ?_
  have hn := lt_d₂_add_intThresN₁ hd₂ a₁Star
  linarith

lemma intThresN₁_eq_add_intThresK₁ {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (a₁Star : ℝ) :
    intThresN₁ d₂ a₁Star = intThresM₁ d₁ d₂ a₁Star + intThresK₁ d₁ d₂ a₁Star :=
  (Nat.add_sub_of_le (intThresM₁_le_intThresN₁ hd₂ hd₁₂ a₁Star)).symm

lemma intThresK₁_le_floor {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star : ℝ) :
    intThresK₁ d₁ d₂ a₁Star ≤ Nat.floor (d₁ / d₂) := by
  classical
  have hm := lt_d₁_add_intThresM₁ d₁ hd₂ a₁Star
  set q := Nat.floor (d₁ / d₂)
  have hq_lt : d₁ / d₂ < (q : ℝ) + 1 := Nat.lt_floor_add_one (d₁ / d₂)
  have hd₁_lt : d₁ < ((q : ℝ) + 1) * d₂ := (div_lt_iff₀ hd₂).mp hq_lt
  have hn_le : intThresN₁ d₂ a₁Star ≤ intThresM₁ d₁ d₂ a₁Star + q := by
    rw [intThresN₁_pos hd₂]
    refine Nat.find_min' (exists_nat_add_mul_gt (x := d₂) hd₂ a₁Star) ?_
    push_cast
    nlinarith
  exact Nat.sub_le_of_le_add (by omega)

lemma lt_d₁_add_intThresM₂ {d₁ : ℝ} (hd₁ : 0 < d₁) (a₂Star : ℝ) :
    a₂Star < d₁ + (intThresM₂ d₁ a₂Star : ℝ) * d₁ := by
  classical
  rw [intThresM₂_pos hd₁]
  exact Nat.find_spec (exists_nat_add_mul_gt (x := d₁) hd₁ a₂Star)

lemma d₁_add_mul_le_of_lt_intThresM₂ {d₁ a₂Star : ℝ} {l : ℕ}
    (hl : l < intThresM₂ d₁ a₂Star) :
    d₁ + (l : ℝ) * d₁ ≤ a₂Star := by
  classical
  by_cases hd₁ : 0 < d₁
  · rw [intThresM₂_pos hd₁] at hl
    exact not_lt.mp (Nat.find_min (exists_nat_add_mul_gt (x := d₁) hd₁ a₂Star) hl)
  · have hz : intThresM₂ d₁ a₂Star = 0 := by classical dsimp only [intThresM₂]; split_ifs; rfl
    omega

lemma lt_d₂_add_intThresN₂ {d₁ : ℝ} (hd₁ : 0 < d₁) (d₂ a₂Star : ℝ) :
    a₂Star < d₂ + (intThresN₂ d₁ d₂ a₂Star : ℝ) * d₁ := by
  classical
  rw [intThresN₂_pos hd₁]
  exact Nat.find_spec (exists_nat_add_mul_gt (x := d₂) hd₁ a₂Star)

lemma d₂_add_mul_le_of_lt_intThresN₂ {d₁ d₂ a₂Star : ℝ} {l : ℕ}
    (hl : l < intThresN₂ d₁ d₂ a₂Star) :
    d₂ + (l : ℝ) * d₁ ≤ a₂Star := by
  classical
  by_cases hd₁ : 0 < d₁
  · rw [intThresN₂_pos hd₁] at hl
    exact not_lt.mp (Nat.find_min (exists_nat_add_mul_gt (x := d₂) hd₁ a₂Star) hl)
  · have hz : intThresN₂ d₁ d₂ a₂Star = 0 := by classical dsimp only [intThresN₂]; split_ifs; rfl
    omega

lemma intThresM₂_le_intThresN₂ {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₂ ≤ d₁) (a₂Star : ℝ) :
    intThresM₂ d₁ a₂Star ≤ intThresN₂ d₁ d₂ a₂Star := by
  classical
  rw [intThresM₂_pos hd₁]
  refine Nat.find_min' (exists_nat_add_mul_gt (x := d₁) hd₁ a₂Star) ?_
  have hn := lt_d₂_add_intThresN₂ hd₁ d₂ a₂Star
  linarith

lemma intThresN₂_eq_add_intThresK₂ {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₂ ≤ d₁) (a₂Star : ℝ) :
    intThresN₂ d₁ d₂ a₂Star = intThresM₂ d₁ a₂Star + intThresK₂ d₁ d₂ a₂Star :=
  (Nat.add_sub_of_le (intThresM₂_le_intThresN₂ hd₁ hd₁₂ a₂Star)).symm

lemma intThresK₂_mem_zero_one {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (a₂Star : ℝ) :
    intThresK₂ d₁ d₂ a₂Star = 0 ∨ intThresK₂ d₁ d₂ a₂Star = 1 := by
  classical
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  have hm := lt_d₁_add_intThresM₂ hd₁ a₂Star
  have hn_le : intThresN₂ d₁ d₂ a₂Star ≤ intThresM₂ d₁ a₂Star + 1 := by
    rw [intThresN₂_pos hd₁]
    refine Nat.find_min' (exists_nat_add_mul_gt (x := d₂) hd₁ a₂Star) ?_
    push_cast
    linarith
  have hk_le : intThresK₂ d₁ d₂ a₂Star ≤ 1 := Nat.sub_le_of_le_add (by omega)
  omega

end ThresholdPolicies

section PoissonAverageCost

/-- General Poisson potential verification theorem: if a stationary deterministic policy $\zeta$
admits a linearly bounded relative value function $h : \mathcal{S} \to \mathbb{R}$ and scalar $g$
satisfying the average-cost Poisson equation $g + h(a) = C(a, \zeta(a)) + p_{\zeta(a)} h(a +
d_{\zeta(a)}) + (1 - p_{\zeta(a)}) h(d_{\zeta(a)})$ at every state $a \in \mathcal{S}$, then
`avgCostFrom` from every initial state $a_0$ (and hence `avgCost`) equals $g$. -/
theorem avgCostFrom_eq_of_poisson {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ)
    (ζ : StationaryPolicy d₁ d₂) (g : ℝ) (h : AgeState d₁ d₂ → ℝ)
    (hpois : ∀ a, g + h a = instCost d₁ d₂ a (ζ a) β +
      errProb p₁ p₂ (ζ a) * h (AgeState.addDelay d₁ d₂ a (ζ a)) +
      (1 - errProb p₁ p₂ (ζ a)) * h (AgeState.ofDelay d₁ d₂ (ζ a)))
    (hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀)
    (a₀ : AgeState d₁ d₂) :
    avgCostFrom d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ β = g := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hstep : ∀ i : ℕ,
      ∫ ω, h (ω i).1 ∂μ =
        ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ - g + ∫ ω, h (ω (i + 1)).1 ∂μ := fun i ↦ by
    rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i h]
    have hae : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ h (ω i).1) =ᵐ[μ]
        fun ω ↦ (instCost d₁ d₂ (ω i).1 (ω i).2 β - g) +
          ((1 - errProb p₁ p₂ (ω i).2) * h (AgeState.ofDelay d₁ d₂ (ω i).2) +
            errProb p₁ p₂ (ω i).2 * h (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) := by
      filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀] with ω hω
      have hp := hpois (ω i).1
      rw [hω i]
      linarith
    have hi_c : Integrable (fun ω ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β - g) μ :=
      (integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
        (fun q ↦ instCost d₁ d₂ q.1 q.2 β)).sub (integrable_const g)
    have hi_n := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
      (fun q ↦ (1 - errProb p₁ p₂ q.2) * h (AgeState.ofDelay d₁ d₂ q.2) +
        errProb p₁ p₂ q.2 * h (AgeState.addDelay d₁ d₂ q.1 q.2))
    have hc_base := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ i
      (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
    have hconst : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, g ∂μ = g := by
      rw [integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hae, integral_add hi_c hi_n,
      integral_sub hc_base (integrable_const g), hconst]
  have htele : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
        (n : ℝ) * g + h a₀ - ∫ ω, h (ω n).1 ∂μ := by
    intro n
    induction n with
    | zero =>
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ (fun q ↦ h q.1)]
      rcases Fin.exists_fin_two.mp ⟨ζ a₀, rfl⟩ with h0 | h0 <;> simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
      linarith [hstep n]
  obtain ⟨C₀, C₁, hC₁, hbd⟩ := hbound
  have hint_bound : ∀ n : ℕ,
      |∫ ω, h (ω n).1 ∂μ| ≤ C₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + C₀ := fun n ↦ by
    have hi_h :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ n (fun q ↦ h q.1)
    have hi_a :=
      integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ n (fun q ↦ (q.1 : ℝ))
    have hage : ∫ ω, ((ω n).1 : ℝ) ∂μ ≤ (a₀ : ℝ) + d₁ / (1 - p₂) :=
      integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt ζ.toCausalPolicy a₀ n
    have h1 : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, C₁ * ((ω n).1 : ℝ) ∂μ =
        C₁ * ∫ ω, ((ω n).1 : ℝ) ∂μ :=
      integral_const_mul C₁ (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ ((ω n).1 : ℝ))
    have h2 : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, C₀ ∂μ = C₀ := by
      rw [integral_const, probReal_univ, one_smul]
    have hmono := integral_mono hi_h.norm ((hi_a.const_mul C₁).add (integrable_const C₀))
      (fun ω ↦ by simpa [Real.norm_eq_abs] using hbd (ω n).1)
    change ∫ ω, ‖h (ω n).1‖ ∂μ ≤ ∫ ω, (C₁ * ((ω n).1 : ℝ) + C₀) ∂μ at hmono
    rw [integral_add (hi_a.const_mul C₁) (integrable_const C₀), h1, h2] at hmono
    have hnorm : |∫ ω, h (ω n).1 ∂μ| ≤ ∫ ω, ‖h (ω n).1‖ ∂μ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have hmul := mul_le_mul_of_nonneg_left hage hC₁
    linarith
  have h0_nn : 0 ≤ C₀ := by
    have h0 := (abs_nonneg (h 0)).trans (hbd 0)
    have hz : ((0 : AgeState d₁ d₂) : ℝ) = 0 := AgeState.coe_zero d₁ d₂
    rw [hz, mul_zero, zero_add] at h0
    exact h0
  let B := |h a₀| + (C₁ * ((a₀ : ℝ) + d₁ / (1 - p₂)) + C₀)
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _)
    (add_nonneg (mul_nonneg hC₁ (add_nonneg (AgeState.nonneg hd₁ hd₂.le a₀)
      (div_nonneg hd₁ (sub_pos.mpr hp₂_lt).le))) h0_nn)
  have hdiff_le : ∀ n : ℕ, 1 ≤ n →
      |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ - g| ≤
        B / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    rw [htele n]
    have heq : (1 / (n : ℝ)) * ((n : ℝ) * g + h a₀ - ∫ ω, h (ω n).1 ∂μ) - g =
        (h a₀ - ∫ ω, h (ω n).1 ∂μ) / (n : ℝ) := by field_simp [hn_ne]; ring
    rw [heq, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    exact (abs_sub _ _).trans (add_le_add_right (hint_bound n) _)
  have ht_zero : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend : Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ)
      Filter.atTop (𝓝 g) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub ht_zero)
      (by simpa using ht_zero.const_add g)
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by linarith [(abs_le.mp (hdiff_le n hn)).1])
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by linarith [(abs_le.mp (hdiff_le n hn)).2])
  change Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀))
    Filter.atTop (𝓝 g) at htend
  exact htend.limsup_eq

theorem avgCost_eq_of_poisson {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (β : ℝ)
    (ζ : StationaryPolicy d₁ d₂) (g : ℝ) (h : AgeState d₁ d₂ → ℝ)
    (hpois : ∀ a, g + h a = instCost d₁ d₂ a (ζ a) β +
      errProb p₁ p₂ (ζ a) * h (AgeState.addDelay d₁ d₂ a (ζ a)) +
      (1 - errProb p₁ p₂ (ζ a)) * h (AgeState.ofDelay d₁ d₂ (ζ a)))
    (hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy β = g :=
  avgCostFrom_eq_of_poisson hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β ζ g h hpois hbound 0

end PoissonAverageCost

section ClosedFormThresholdCosts

private noncomputable def geomSum0 (p : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, p ^ j

private noncomputable def geomSum1 (p : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, (j : ℝ) * p ^ j

private lemma geomSum0_zero (p : ℝ) : geomSum0 p 0 = 0 := by simp [geomSum0]

private lemma geomSum0_succ (p : ℝ) (M : ℕ) : geomSum0 p (M + 1) = 1 + p * geomSum0 p M := by
  simp only [geomSum0, Finset.sum_range_succ']
  rw [pow_zero, add_comm]; congr 1; simp_rw [pow_succ', Finset.mul_sum]

private lemma geomSum1_zero (p : ℝ) : geomSum1 p 0 = 0 := by simp [geomSum1]

private lemma geomSum1_succ (p : ℝ) (M : ℕ) :
    geomSum1 p (M + 1) = p * geomSum0 p M + p * geomSum1 p M := by
  simp only [geomSum1, geomSum0, Finset.sum_range_succ', CharP.cast_eq_zero, zero_mul, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, pow_succ']
  ring

private lemma one_sub_mul_geomSum0 (p : ℝ) (M : ℕ) :
    (1 - p) * geomSum0 p M = 1 - p ^ M := by
  induction M with
  | zero => simp [geomSum0_zero]
  | succ M ih =>
    rw [geomSum0_succ, pow_succ']
    linear_combination p * ih

private lemma one_sub_sq_mul_geomSum1 (p : ℝ) (M : ℕ) :
    (1 - p) ^ 2 * geomSum1 p M = p - (M : ℝ) * p ^ M + ((M : ℝ) - 1) * p ^ (M + 1) := by
  induction M with
  | zero => simp [geomSum1_zero]
  | succ M ih =>
    rw [geomSum1_succ, Nat.cast_add, Nat.cast_one]
    have h0 := one_sub_mul_geomSum0 p M
    have hp1 : p ^ (M + 1) = p * p ^ M := pow_succ' p M
    have hp2 : p ^ (M + 1 + 1) = p * p * p ^ M := by rw [pow_succ', pow_succ']; ring
    rw [hp1, hp2]
    linear_combination (1 - p) * p * h0 + p * ih

private lemma pot_sum_abs_le {d p : ℝ} (hd : 0 ≤ d) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {a : ℝ} (ha_nn : 0 ≤ a) (β shift₀ tailConst : ℝ) {K Kmax : ℕ} (hK : K ≤ Kmax) :
    |∑ j ∈ Finset.range K,
        p ^ j * (((a - β) * d + 1 / 2 * d ^ 2) + (j : ℝ) * d ^ 2 + shift₀)| +
      |p ^ K * tailConst| ≤
      (Kmax : ℝ) * (d * a + (|β| * d + 1 / 2 * d ^ 2 + (Kmax : ℝ) * d ^ 2 + |shift₀|)) +
        |tailConst| := by
  have hK_R : (K : ℝ) ≤ Kmax := Nat.cast_le.mpr hK
  have hp_le1 : ∀ j : ℕ, p ^ j ≤ 1 := fun j ↦ pow_le_one₀ hp₀ hp₁
  set A₀ := |β| * d + 1 / 2 * d ^ 2 + (Kmax : ℝ) * d ^ 2 + |shift₀|
  have hsum_le : |∑ j ∈ Finset.range K,
      p ^ j * (((a - β) * d + 1 / 2 * d ^ 2) + (j : ℝ) * d ^ 2 + shift₀)| ≤
      (Kmax : ℝ) * (d * a + A₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range K,
        |p ^ j * (((a - β) * d + 1 / 2 * d ^ 2) + (j : ℝ) * d ^ 2 + shift₀)| ≤
          d * a + A₀ := fun j hj ↦ by
      have hj_le : (j : ℝ) ≤ Kmax := (Nat.cast_le.mpr (Finset.mem_range.mp hj).le).trans hK_R
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp₀ j)]
      have hc : |(a - β) * d + 1 / 2 * d ^ 2| ≤ d * a + |β| * d + 1 / 2 * d ^ 2 := by
        have h1 : |(a - β) * d + 1 / 2 * d ^ 2| ≤ |a * d| + |-β * d| + |1 / 2 * d ^ 2| := by
          have h0 : (a - β) * d + 1 / 2 * d ^ 2 = a * d + (-β * d) + 1 / 2 * d ^ 2 := by ring
          rw [h0]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha_nn, abs_of_nonneg hd,
          abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg d))] at h1
        linarith
      have hjsq : |(j : ℝ) * d ^ 2| ≤ (Kmax : ℝ) * d ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right hj_le (by positivity)
      have hsub : |((a - β) * d + 1 / 2 * d ^ 2) + (j : ℝ) * d ^ 2 + shift₀| ≤ d * a + A₀ := by
        have h2 := (abs_add_le (((a - β) * d + 1 / 2 * d ^ 2) + (j : ℝ) * d ^ 2) shift₀).trans
          (add_le_add (abs_add_le ((a - β) * d + 1 / 2 * d ^ 2) ((j : ℝ) * d ^ 2)) le_rfl)
        dsimp only [A₀]; linarith
      simpa using mul_le_mul (hp_le1 j) hsub (abs_nonneg _) zero_le_one
    calc ∑ j ∈ Finset.range K,
          |p ^ j * (((a - β) * d + 1 / 2 * d ^ 2) + (j : ℝ) * d ^ 2 + shift₀)|
      _ ≤ ∑ _j ∈ Finset.range K, (d * a + A₀) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (d * a + A₀) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Kmax : ℝ) * (d * a + A₀) := mul_le_mul_of_nonneg_right hK_R (by positivity)
  have htail : |p ^ K * tailConst| ≤ |tailConst| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp₀ K)]
    simpa using mul_le_mul_of_nonneg_right (hp_le1 K) (abs_nonneg _)
  calc _
    _ ≤ (Kmax : ℝ) * (d * a + A₀) + |tailConst| := add_le_add hsum_le htail
    _ = (Kmax : ℝ) * (d * a + (|β| * d + 1 / 2 * d ^ 2 + (Kmax : ℝ) * d ^ 2 + |shift₀|)) +
        |tailConst| := by dsimp only [A₀]

private noncomputable def lowAfterK (d₂ a₁Star a : ℝ) : ℕ :=
  by classical exact
    if hd₂ : 0 < d₂ then Nat.find (exists_nat_add_mul_gt (x := a) hd₂ a₁Star) else 0

private lemma lowAfterK_of_pos {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star a : ℝ) :
    lowAfterK d₂ a₁Star a = Nat.find (exists_nat_add_mul_gt (x := a) hd₂ a₁Star) := by
  classical dsimp [lowAfterK]; split_ifs; rfl

private lemma lt_add_mul_lowAfterK {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star a : ℝ) :
    a₁Star < a + (lowAfterK d₂ a₁Star a : ℝ) * d₂ := by
  classical
  rw [lowAfterK_of_pos hd₂]
  exact Nat.find_spec (exists_nat_add_mul_gt (x := a) hd₂ a₁Star)

private lemma lowAfterK_eq_zero {d₂ : ℝ} (hd₂ : 0 < d₂) {a₁Star a : ℝ} (ha : a₁Star < a) :
    lowAfterK d₂ a₁Star a = 0 := by
  classical rw [lowAfterK_of_pos hd₂]
  exact Nat.eq_zero_of_le_zero
    (Nat.find_min' (exists_nat_add_mul_gt (x := a) hd₂ a₁Star) (by simpa using ha))

private lemma lowAfterK_eq_succ_add {d₂ : ℝ} (hd₂ : 0 < d₂) {a₁Star a : ℝ} (ha : a ≤ a₁Star) :
    lowAfterK d₂ a₁Star a = lowAfterK d₂ a₁Star (a + d₂) + 1 := by
  classical
  have hne : lowAfterK d₂ a₁Star a ≠ 0 := fun h0 ↦ by
    have hspec := lt_add_mul_lowAfterK hd₂ a₁Star a
    rw [h0, CharP.cast_eq_zero, zero_mul, add_zero] at hspec; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have h1 : lowAfterK d₂ a₁Star (a + d₂) ≤ k := by
    rw [lowAfterK_of_pos hd₂]
    refine Nat.find_min' (exists_nat_add_mul_gt (x := a + d₂) hd₂ a₁Star) ?_
    have hspec := lt_add_mul_lowAfterK hd₂ a₁Star a
    rw [hk, Nat.cast_succ] at hspec; linarith
  have h2 : lowAfterK d₂ a₁Star a ≤ lowAfterK d₂ a₁Star (a + d₂) + 1 := by
    rw [lowAfterK_of_pos hd₂]
    refine Nat.find_min' (exists_nat_add_mul_gt (x := a) hd₂ a₁Star) ?_
    have hspec := lt_add_mul_lowAfterK hd₂ a₁Star (a + d₂)
    rw [Nat.cast_add, Nat.cast_one]; linarith
  omega

private lemma lowAfterK_d₁ (d₁ : ℝ) {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star : ℝ) :
    lowAfterK d₂ a₁Star d₁ = intThresM₁ d₁ d₂ a₁Star := by
  classical rw [lowAfterK_of_pos hd₂, intThresM₁_pos d₁ hd₂]

private lemma lowAfterK_d₂ {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star : ℝ) :
    lowAfterK d₂ a₁Star d₂ = intThresN₁ d₂ a₁Star := by
  classical rw [lowAfterK_of_pos hd₂, intThresN₁_pos hd₂]

private noncomputable def lowAfterPot (d₁ d₂ p₁ p₂ β a₁Star g h₂ : ℝ)
    (a : AgeState d₁ d₂) : ℝ :=
  let K := lowAfterK d₂ a₁Star (a : ℝ)
  let E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
  (∑ j ∈ Finset.range K,
      p₂ ^ j * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) + (j : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))) +
    p₂ ^ K * (d₁ / (1 - p₁) * ((a : ℝ) + (K : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁))

private lemma lowAfterPot_poisson {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁ : p₁ < 1) (β a₁Star g h₂ : ℝ)
    (h1 : lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ (AgeState.ofDelay d₁ d₂ 0) = 0)
    (h2 : lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ (AgeState.ofDelay d₁ d₂ 1) = h₂)
    (a : AgeState d₁ d₂) :
    g + lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a =
      instCost d₁ d₂ a (lowAfterThresholdPolicy d₁ d₂ a₁Star a) β +
      errProb p₁ p₂ (lowAfterThresholdPolicy d₁ d₂ a₁Star a) *
        lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂
          (AgeState.addDelay d₁ d₂ a (lowAfterThresholdPolicy d₁ d₂ a₁Star a)) +
      (1 - errProb p₁ p₂ (lowAfterThresholdPolicy d₁ d₂ a₁Star a)) *
        lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂
          (AgeState.ofDelay d₁ d₂ (lowAfterThresholdPolicy d₁ d₂ a₁Star a)) := by
  have hp₁_ne : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  dsimp only [lowAfterThresholdPolicy]
  split_ifs with ha
  · rw [errProb_one, h2]
    set a' := AgeState.addDelay d₁ d₂ a 1
    have ha' : (a' : ℝ) = (a : ℝ) + d₂ := by rw [AgeState.coe_addDelay, delay_one]
    set K' := lowAfterK d₂ a₁Star (a' : ℝ)
    have hK : lowAfterK d₂ a₁Star (a : ℝ) = K' + 1 := by
      dsimp only [K']; rw [ha']; exact lowAfterK_eq_succ_add hd₂ ha
    have hsum : (∑ x ∈ Finset.range K',
        p₂ ^ (x + 1) * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
          ((x + 1 : ℕ) : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))) =
        p₂ * ∑ x ∈ Finset.range K',
          p₂ ^ x * ((((a' : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
            (x : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ, Nat.cast_add, Nat.cast_one, ha']
      ring
    have hL : g + lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a =
        g + (p₂ * ∑ x ∈ Finset.range K',
          p₂ ^ x * ((((a' : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
            (x : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))) +
          ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) + (-g + (1 - p₂) * h₂)) +
          p₂ ^ (K' + 1) * (d₁ / (1 - p₁) * ((a : ℝ) + ((K' + 1 : ℕ) : ℝ) * d₂ - d₁) +
            (d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2 - g) / (1 - p₁)) := by
      dsimp only [lowAfterPot]; rw [hK, Finset.sum_range_succ', pow_zero, CharP.cast_eq_zero,
        zero_mul, add_zero, one_mul, hsum]; ring
    have hR : instCost d₁ d₂ a 1 β +
        p₂ * lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a' + (1 - p₂) * h₂ =
        instCost d₁ d₂ a 1 β +
        p₂ * ((∑ x ∈ Finset.range K',
          p₂ ^ x * ((((a' : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
            (x : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))) +
          p₂ ^ K' * (d₁ / (1 - p₁) * ((a' : ℝ) + (K' : ℝ) * d₂ - d₁) +
            (d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2 - g) / (1 - p₁))) +
        (1 - p₂) * h₂ := rfl
    rw [hL, hR, instCost_def, delay_one, ha', pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  · push Not at ha
    rw [errProb_zero, h1]
    set a' := AgeState.addDelay d₁ d₂ a 0
    have ha' : (a' : ℝ) = (a : ℝ) + d₁ := by rw [AgeState.coe_addDelay, delay_zero]
    have hd₁_pos : 0 < d₁ := hd₂.trans_le hd₁₂
    have hK0 : lowAfterK d₂ a₁Star (a : ℝ) = 0 := lowAfterK_eq_zero hd₂ ha
    have hK1 : lowAfterK d₂ a₁Star (a' : ℝ) = 0 :=
      lowAfterK_eq_zero hd₂ (by rw [ha']; linarith)
    have hL : g + lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a =
        g + (d₁ / (1 - p₁) * ((a : ℝ) - d₁) +
          (d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2 - g) / (1 - p₁)) := by
      dsimp only [lowAfterPot]; rw [hK0]
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, CharP.cast_eq_zero, zero_mul,
        add_zero, one_mul, zero_add]
    have hR : instCost d₁ d₂ a 0 β +
        p₁ * lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a' + (1 - p₁) * 0 =
        instCost d₁ d₂ a 0 β +
        p₁ * (d₁ / (1 - p₁) * ((a' : ℝ) - d₁) +
          (d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2 - g) / (1 - p₁)) := by
      dsimp only [lowAfterPot]; rw [hK1]
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, CharP.cast_eq_zero, zero_mul,
        add_zero, one_mul, zero_add, mul_zero]
    rw [hL, hR, instCost_def, delay_zero, ha']
    field_simp [hp₁_ne]
    ring

private lemma lowAfterK_le_ceil {d₂ : ℝ} (hd₂ : 0 < d₂) (a₁Star : ℝ) {a : ℝ} (ha_nn : 0 ≤ a) :
    lowAfterK d₂ a₁Star a ≤ Nat.ceil (max a₁Star 0 / d₂) + 1 := by
  classical
  rw [lowAfterK_of_pos hd₂]
  refine Nat.find_min' (exists_nat_add_mul_gt (x := a) hd₂ a₁Star) ?_
  have h2 : max a₁Star 0 ≤ (Nat.ceil (max a₁Star 0 / d₂) : ℝ) * d₂ :=
    (div_le_iff₀ hd₂).mp (Nat.le_ceil _)
  push_cast; nlinarith [le_max_left a₁Star 0, le_max_right a₁Star 0]

private lemma lowAfterPot_linear_bound {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁ : p₁ < 1) (hp₂₀ : 0 ≤ p₂) (hp₂ : p₂ < 1) (β a₁Star g h₂ : ℝ) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a : AgeState d₁ d₂,
      |lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a| ≤ C₁ * (a : ℝ) + C₀ := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁
  set Kmax := Nat.ceil (max a₁Star 0 / d₂) + 1
  set E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
  set C₁ := (Kmax : ℝ) * d₂ + d₁ / (1 - p₁)
  set A₀ := |β| * d₂ + 1 / 2 * d₂ ^ 2 + (Kmax : ℝ) * d₂ ^ 2 + |-g + (1 - p₂) * h₂|
  set B₀ := d₁ / (1 - p₁) * ((Kmax : ℝ) * d₂ + d₁) + |(E₁ - g) / (1 - p₁)|
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨(Kmax : ℝ) * A₀ + B₀, C₁, hC₁, fun a ↦ ?_⟩
  have ha_nn := AgeState.nonneg hd₁ hd₂.le a
  set K := lowAfterK d₂ a₁Star (a : ℝ)
  have hK_le : K ≤ Kmax := lowAfterK_le_ceil hd₂ a₁Star ha_nn
  have hK_R : (K : ℝ) ≤ Kmax := Nat.cast_le.mpr hK_le
  set tail := d₁ / (1 - p₁) * ((a : ℝ) + (K : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)
  have htail_le : |tail| ≤ d₁ / (1 - p₁) * (a : ℝ) + B₀ := by
    have habs : |(a : ℝ) + (K : ℝ) * d₂ - d₁| ≤ (a : ℝ) + (Kmax : ℝ) * d₂ + d₁ := by
      rw [abs_le]; constructor <;> nlinarith
    calc |tail|
      _ ≤ d₁ / (1 - p₁) * |(a : ℝ) + (K : ℝ) * d₂ - d₁| + |(E₁ - g) / (1 - p₁)| := by
        rw [← abs_of_nonneg (div_nonneg hd₁ h1p₁.le), ← abs_mul]; exact abs_add_le _ _
      _ ≤ d₁ / (1 - p₁) * ((a : ℝ) + (Kmax : ℝ) * d₂ + d₁) + |(E₁ - g) / (1 - p₁)| :=
        add_le_add (mul_le_mul_of_nonneg_left habs (div_nonneg hd₁ h1p₁.le)) le_rfl
      _ = d₁ / (1 - p₁) * (a : ℝ) + B₀ := by dsimp only [B₀]; ring
  have hmain := pot_sum_abs_le hd₂.le hp₂₀ hp₂.le ha_nn β (-g + (1 - p₂) * h₂) tail hK_le
  have hA₀ : |β| * d₂ + 1 / 2 * d₂ ^ 2 + (Kmax : ℝ) * d₂ ^ 2 + |-g + (1 - p₂) * h₂| = A₀ := rfl
  rw [hA₀] at hmain
  dsimp only [lowAfterPot]
  refine (abs_add_le _ _).trans (hmain.trans ?_)
  calc (Kmax : ℝ) * (d₂ * (a : ℝ) + A₀) + |tail|
    _ ≤ (Kmax : ℝ) * (d₂ * (a : ℝ) + A₀) + (d₁ / (1 - p₁) * (a : ℝ) + B₀) :=
      add_le_add_right htail_le _
    _ = C₁ * (a : ℝ) + ((Kmax : ℝ) * A₀ + B₀) := by dsimp only [C₁]; ring

private lemma lowAfterPot_eq_geomSum {d₁ d₂ p₁ p₂ β a₁Star g h₂ : ℝ} (a : AgeState d₁ d₂) :
    let K := lowAfterK d₂ a₁Star (a : ℝ)
    let E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
    lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ a =
      (((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 - g + (1 - p₂) * h₂) * geomSum0 p₂ K +
        d₂ ^ 2 * geomSum1 p₂ K +
        p₂ ^ K * (d₁ / (1 - p₁) * ((a : ℝ) + (K : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)) := by
  dsimp only [lowAfterPot, geomSum0, geomSum1]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mul_log_pow_div_log (p : ℝ) (hp_nn : 0 ≤ p) (hp_lt : p < 1) (m : ℕ) :
    p ^ m * (Real.log (p ^ m) / Real.log p) = (m : ℝ) * p ^ m := by
  rcases eq_or_lt_of_le hp_nn with rfl | hp_pos
  · rcases m with _ | m <;> simp
  · have hlog_ne : Real.log p ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hp_pos hp_lt.ne
    rw [Real.log_pow, mul_div_cancel_right₀ _ hlog_ne, mul_comm]

private lemma ageState_pos_ge {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (a : AgeState d₁ d₂) (ha : (a : ℝ) ≠ 0) : d₂ ≤ (a : ℝ) := by
  rcases a with ⟨x, l, v, rfl⟩
  have hlv : l ≠ 0 ∨ v ≠ 0 := by by_contra h0; push Not at h0; simp [h0.1, h0.2] at ha
  rcases hlv with hl | hv
  · have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hl)
    have : 0 ≤ (v : ℝ) * d₂ := by positivity
    change d₂ ≤ (l : ℝ) * d₁ + (v : ℝ) * d₂; nlinarith
  · have : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hv)
    have : 0 ≤ (l : ℝ) * d₁ := mul_nonneg (Nat.cast_nonneg l) (hd₂.le.trans hd₁₂)
    change d₂ ≤ (l : ℝ) * d₁ + (v : ℝ) * d₂; nlinarith

/-- When $a_1^* < d_2$, `lowAfterThresholdPolicy` yields the constant low-rate average cost
`(d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁`. -/
theorem avgCost_lowAfterThresholdPolicy_of_lt {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) {a₁Star : ℝ} (ha_lt : a₁Star < d₂) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy β =
      (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁ := by
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  have hp₁_ne : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁_lt.ne'
  set g := (d₁ / (1 - p₁) - β + 1 / 2 * d₁) * d₁
  let h : AgeState d₁ d₂ → ℝ := fun a ↦
    if (a : ℝ) ≤ a₁Star then instCost d₁ d₂ a 1 β - g + d₁ / (1 - p₁) * d₂
    else d₁ / (1 - p₁) * (a : ℝ)
  have hgt_of_ne_zero : ∀ a : AgeState d₁ d₂, (a : ℝ) ≠ 0 → a₁Star < (a : ℝ) :=
    fun a ha ↦ ha_lt.trans_le (ageState_pos_ge hd₂ hd₁₂ a ha)
  have hd₁_pos : 0 < d₁ := hd₂.trans_le hd₁₂
  have hpois : ∀ a : AgeState d₁ d₂, g + h a =
      instCost d₁ d₂ a (lowAfterThresholdPolicy d₁ d₂ a₁Star a) β +
      errProb p₁ p₂ (lowAfterThresholdPolicy d₁ d₂ a₁Star a) *
        h (AgeState.addDelay d₁ d₂ a (lowAfterThresholdPolicy d₁ d₂ a₁Star a)) +
      (1 - errProb p₁ p₂ (lowAfterThresholdPolicy d₁ d₂ a₁Star a)) *
        h (AgeState.ofDelay d₁ d₂ (lowAfterThresholdPolicy d₁ d₂ a₁Star a)) := by
    intro a
    dsimp only [lowAfterThresholdPolicy]
    split_ifs with ha
    · have ha0 : (a : ℝ) = 0 := by by_contra hne; linarith [hgt_of_ne_zero a hne]
      have hadd_gt : ¬ ((AgeState.addDelay d₁ d₂ a 1 : AgeState d₁ d₂) : ℝ) ≤ a₁Star := by
        rw [AgeState.coe_addDelay, delay_one, ha0, zero_add]; exact not_le.mpr ha_lt
      have hof_gt : ¬ ((AgeState.ofDelay d₁ d₂ 1 : AgeState d₁ d₂) : ℝ) ≤ a₁Star := by
        rw [AgeState.coe_ofDelay, delay_one]; exact not_le.mpr ha_lt
      have heq1 : h a = instCost d₁ d₂ a 1 β - g + d₁ / (1 - p₁) * d₂ := by
        dsimp only [h]; split_ifs; rfl
      have heq2 : h (AgeState.addDelay d₁ d₂ a 1) =
          d₁ / (1 - p₁) * ((AgeState.addDelay d₁ d₂ a 1 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      have heq3 : h (AgeState.ofDelay d₁ d₂ 1) =
          d₁ / (1 - p₁) * ((AgeState.ofDelay d₁ d₂ 1 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      rw [heq1, heq2, heq3, errProb_one, AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_one,
        ha0, zero_add]
      ring
    · push Not at ha
      have hadd_gt : ¬ ((AgeState.addDelay d₁ d₂ a 0 : AgeState d₁ d₂) : ℝ) ≤ a₁Star := by
        rw [AgeState.coe_addDelay, delay_zero]; exact not_le.mpr (by linarith)
      have hof_gt : ¬ ((AgeState.ofDelay d₁ d₂ 0 : AgeState d₁ d₂) : ℝ) ≤ a₁Star := by
        rw [AgeState.coe_ofDelay, delay_zero]; exact not_le.mpr (by linarith)
      have heq1 : h a = d₁ / (1 - p₁) * (a : ℝ) := by
        dsimp only [h]; split_ifs <;> linarith
      have heq2 : h (AgeState.addDelay d₁ d₂ a 0) =
          d₁ / (1 - p₁) * ((AgeState.addDelay d₁ d₂ a 0 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      have heq3 : h (AgeState.ofDelay d₁ d₂ 0) =
          d₁ / (1 - p₁) * ((AgeState.ofDelay d₁ d₂ 0 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      rw [heq1, heq2, heq3, errProb_zero, AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_zero,
        instCost_def, delay_zero]
      dsimp only [g]
      field_simp [hp₁_ne]
      ring
  refine avgCost_eq_of_poisson hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
    (lowAfterThresholdPolicy d₁ d₂ a₁Star) g h hpois ?_
  refine ⟨|instCost d₁ d₂ 0 1 β - g + d₁ / (1 - p₁) * d₂|, d₁ / (1 - p₁),
    div_nonneg hd₁_pos.le (sub_pos.mpr hp₁_lt).le, fun a ↦ ?_⟩
  have ha_nn := AgeState.nonneg hd₁_pos.le hd₂.le a
  dsimp only [h]
  split_ifs with ha
  · have ha0 : (a : ℝ) = 0 := by by_contra hne; linarith [hgt_of_ne_zero a hne]
    have ha_eq0 : a = 0 := AgeState.ext ha0
    rw [ha_eq0]
    simp only [AgeState.coe_zero, mul_zero, zero_add]
    exact le_rfl
  · rw [abs_mul, abs_of_nonneg (div_nonneg hd₁_pos.le (sub_pos.mpr hp₁_lt).le),
      abs_of_nonneg ha_nn]
    exact le_add_of_le_of_nonneg le_rfl (abs_nonneg _)

private lemma coeffA₁_eq (d₁ d₂ p₁ p₂ : ℝ) (k₁ : ℕ) : coeffA₁ d₁ d₂ p₁ p₂ k₁ =
    p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * (d₂ * ((k₁ : ℝ) + 1) - d₁) := rfl

private lemma coeffB₁_eq (d₁ d₂ p₁ p₂ β : ℝ) (k₁ : ℕ) : coeffB₁ d₁ d₂ p₁ p₂ β k₁ =
    -coeffA₁ d₁ d₂ p₁ p₂ k₁ + p₂ ^ k₁ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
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

private lemma avgCostHighAfter_eq (d₁ d₂ p₁ p₂ : ℝ) (m₂ k₂ : ℕ) (β : ℝ) :
    avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂ β =
      (coeffA₂ d₁ d₂ p₁ p₂ k₂ * p₁ ^ (2 * m₂) + coeffB₂ d₁ d₂ p₁ p₂ β k₂ * p₁ ^ m₂ +
        coeffC₂ d₁ p₁ p₂ β + coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂) /
      (1 - p₂ + (1 - p₁ - p₁ ^ k₂ * (1 - p₂)) * p₁ ^ m₂) := rfl

theorem avgCost_lowAfterThresholdPolicy_of_ge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1)
    {a₁Star : ℝ} (ha_ge : d₂ ≤ a₁Star) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (lowAfterThresholdPolicy d₁ d₂ a₁Star).toCausalPolicy β =
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ intThresM₁ d₁ d₂ a₁Star)
        (intThresK₁ d₁ d₂ a₁Star) β := by
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  have hp₁_ne : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁_lt.ne'
  have hp₂_ne : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂_lt.ne'
  set m := intThresM₁ d₁ d₂ a₁Star
  set k := intThresK₁ d₁ d₂ a₁Star
  set n := intThresN₁ d₂ a₁Star
  have hn_eq : n = m + k := intThresN₁_eq_add_intThresK₁ hd₂ hd₁₂ a₁Star
  have hn_pos : 0 < n := by
    by_contra hn0
    have hlt := lt_d₂_add_intThresN₁ hd₂ a₁Star
    change a₁Star < d₂ + (n : ℝ) * d₂ at hlt
    rw [Nat.eq_zero_of_not_pos hn0, CharP.cast_eq_zero, zero_mul, add_zero] at hlt; linarith
  have hp₂n_pos : 0 < p₂ ^ n := pow_pos hp₂_pos n
  have h1pm_nn : 0 ≤ 1 - p₂ ^ m := sub_nonneg.mpr (pow_le_one₀ hp₂₀ hp₂_lt.le)
  have hΔ_pos : 0 < 1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m := by
    have heq : 1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m =
        (1 - p₁) * (1 - p₂ ^ m) + (1 - p₂) * p₂ ^ n := by
      rw [hn_eq, pow_add]; ring
    rw [heq]
    nlinarith [sub_pos.mpr hp₁_lt, sub_pos.mpr hp₂_lt]
  have hΔ_ne : 1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m ≠ 0 := hΔ_pos.ne'
  set g := avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m) k β
  set E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
  set U₁ := ((d₁ - β) * d₂ + 1 / 2 * d₂ ^ 2) * geomSum0 p₂ m + d₂ ^ 2 * geomSum1 p₂ m +
    p₂ ^ m * (d₁ / (1 - p₁) * (d₁ + (m : ℝ) * d₂ - d₁) + E₁ / (1 - p₁))
  set U₂ := ((d₂ - β) * d₂ + 1 / 2 * d₂ ^ 2) * geomSum0 p₂ n + d₂ ^ 2 * geomSum1 p₂ n +
    p₂ ^ n * (d₁ / (1 - p₁) * (d₂ + (n : ℝ) * d₂ - d₁) + E₁ / (1 - p₁))
  set c₁ := (1 - p₂ ^ m) / (1 - p₂) + p₂ ^ m / (1 - p₁)
  set c₂ := (1 - p₂ ^ n) / (1 - p₂) + p₂ ^ n / (1 - p₁)
  set h₂ := (U₂ - c₂ * g) / p₂ ^ n
  have hG0m : geomSum0 p₂ m = (1 - p₂ ^ m) / (1 - p₂) :=
    eq_div_of_mul_eq hp₂_ne ((mul_comm _ _).trans (one_sub_mul_geomSum0 p₂ m))
  have hG0n : geomSum0 p₂ n = (1 - p₂ ^ n) / (1 - p₂) :=
    eq_div_of_mul_eq hp₂_ne ((mul_comm _ _).trans (one_sub_mul_geomSum0 p₂ n))
  have hg_rel : (1 - p₂ ^ m) * U₂ + p₂ ^ n * U₁ =
      ((1 - p₂ ^ m) * c₂ + p₂ ^ n * c₁) * g := by
    have hcoeff : (1 - p₂ ^ m) * c₂ + p₂ ^ n * c₁ =
        (1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m) / ((1 - p₁) * (1 - p₂)) := by
      dsimp only [c₁, c₂]; rw [hn_eq, pow_add]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hcoeff]
    have hp₂2_ne : (1 - p₂) ^ 2 ≠ 0 := pow_ne_zero 2 hp₂_ne
    have hG1m : geomSum1 p₂ m =
        (p₂ - (m : ℝ) * p₂ ^ m + ((m : ℝ) - 1) * p₂ ^ (m + 1)) / (1 - p₂) ^ 2 :=
      eq_div_of_mul_eq hp₂2_ne ((mul_comm _ _).trans (one_sub_sq_mul_geomSum1 p₂ m))
    have hG1n : geomSum1 p₂ n =
        (p₂ - (n : ℝ) * p₂ ^ n + ((n : ℝ) - 1) * p₂ ^ (n + 1)) / (1 - p₂) ^ 2 :=
      eq_div_of_mul_eq hp₂2_ne ((mul_comm _ _).trans (one_sub_sq_mul_geomSum1 p₂ n))
    set numG := coeffA₁ d₁ d₂ p₁ p₂ k * (p₂ ^ m) ^ 2 +
      coeffB₁ d₁ d₂ p₁ p₂ β k * p₂ ^ m + coeffC₁ d₂ p₁ p₂ β +
      coeffD₁ d₁ d₂ p₁ p₂ k * p₂ ^ m * (Real.log (p₂ ^ m) / Real.log p₂)
    have hg_eq : g = numG / (1 - p₁ + (-1 + p₁ + p₂ ^ k * (1 - p₂)) * p₂ ^ m) := rfl
    rw [hg_eq, div_mul_div_comm, mul_comm _ numG, mul_div_mul_right numG _ hΔ_ne]
    rw [eq_div_iff (mul_ne_zero hp₁_ne hp₂_ne)]
    dsimp only [numG]
    rw [mul_assoc (coeffD₁ d₁ d₂ p₁ p₂ k), mul_log_pow_div_log p₂ hp₂₀ hp₂_lt m]
    dsimp only [U₁, U₂, E₁]
    rw [coeffB₁_eq, coeffA₁_eq, coeffC₁_eq, coeffD₁_eq]
    rw [hG0m, hG0n, hG1m, hG1n]
    have hn_cast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast hn_eq
    have hp2n_mul : p₂ ^ n = p₂ ^ m * p₂ ^ k := by rw [hn_eq, pow_add]
    have hp2m1 : p₂ ^ (m + 1) = p₂ ^ m * p₂ := pow_succ p₂ m
    have hp2n1 : p₂ ^ (n + 1) = p₂ ^ m * p₂ ^ k * p₂ := by rw [pow_succ, hp2n_mul]
    rw [hn_cast, hp2n_mul, hp2m1, hp2n1]
    field_simp [hp₁_ne, hp₂_ne, hp₂2_ne]
    ring
  have hh1 : lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ (AgeState.ofDelay d₁ d₂ 0) = 0 := by
    rw [lowAfterPot_eq_geomSum, AgeState.coe_ofDelay, delay_zero, lowAfterK_d₁ d₁ hd₂ a₁Star]
    have hsub1 : ((d₁ - β) * d₂ + 1 / 2 * d₂ ^ 2 - g + (1 - p₂) * h₂) * geomSum0 p₂ m +
        d₂ ^ 2 * geomSum1 p₂ m +
        p₂ ^ m * (d₁ / (1 - p₁) * (d₁ + (m : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)) =
        U₁ + (1 - p₂ ^ m) * h₂ - c₁ * g := by
      dsimp only [U₁, c₁]; rw [hG0m]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hsub1]
    dsimp only [h₂]
    have hdiv : U₁ + (1 - p₂ ^ m) * ((U₂ - c₂ * g) / p₂ ^ n) - c₁ * g =
        ((1 - p₂ ^ m) * U₂ + p₂ ^ n * U₁ - ((1 - p₂ ^ m) * c₂ + p₂ ^ n * c₁) * g) /
          p₂ ^ n := by
      field_simp [hp₂n_pos.ne']
      ring
    rw [hdiv, hg_rel, sub_self, zero_div]
  have hh2 : lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂ (AgeState.ofDelay d₁ d₂ 1) = h₂ := by
    rw [lowAfterPot_eq_geomSum, AgeState.coe_ofDelay, delay_one, lowAfterK_d₂ hd₂ a₁Star]
    have hsub2 : ((d₂ - β) * d₂ + 1 / 2 * d₂ ^ 2 - g + (1 - p₂) * h₂) * geomSum0 p₂ n +
        d₂ ^ 2 * geomSum1 p₂ n +
        p₂ ^ n * (d₁ / (1 - p₁) * (d₂ + (n : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)) =
        U₂ + (1 - p₂ ^ n) * h₂ - c₂ * g := by
      dsimp only [U₂, c₂]; rw [hG0n]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hsub2]
    dsimp only [h₂]; field_simp [hp₂n_pos.ne']; ring
  exact avgCost_eq_of_poisson hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
    (lowAfterThresholdPolicy d₁ d₂ a₁Star) g (lowAfterPot d₁ d₂ p₁ p₂ β a₁Star g h₂)
    (lowAfterPot_poisson hd₂ hd₁₂ hp₁_lt β a₁Star g h₂ hh1 hh2)
    (lowAfterPot_linear_bound hd₂ hd₁₂ hp₁_lt hp₂₀ hp₂_lt β a₁Star g h₂)

private noncomputable def highAfterK (d₁ a₂Star a : ℝ) : ℕ :=
  by classical exact
    if hd₁ : 0 < d₁ then Nat.find (exists_nat_add_mul_gt (x := a) hd₁ a₂Star) else 0

private lemma highAfterK_of_pos {d₁ : ℝ} (hd₁ : 0 < d₁) (a₂Star a : ℝ) :
    highAfterK d₁ a₂Star a = Nat.find (exists_nat_add_mul_gt (x := a) hd₁ a₂Star) := by
  classical dsimp [highAfterK]; split_ifs; rfl

private lemma lt_add_mul_highAfterK {d₁ : ℝ} (hd₁ : 0 < d₁) (a₂Star a : ℝ) :
    a₂Star < a + (highAfterK d₁ a₂Star a : ℝ) * d₁ := by
  classical
  rw [highAfterK_of_pos hd₁]
  exact Nat.find_spec (exists_nat_add_mul_gt (x := a) hd₁ a₂Star)

private lemma highAfterK_eq_zero {d₁ : ℝ} (hd₁ : 0 < d₁) {a₂Star a : ℝ} (ha : a₂Star < a) :
    highAfterK d₁ a₂Star a = 0 := by
  classical rw [highAfterK_of_pos hd₁]
  exact Nat.eq_zero_of_le_zero
    (Nat.find_min' (exists_nat_add_mul_gt (x := a) hd₁ a₂Star) (by simpa using ha))

private lemma highAfterK_eq_succ_add {d₁ : ℝ} (hd₁ : 0 < d₁) {a₂Star a : ℝ} (ha : a ≤ a₂Star) :
    highAfterK d₁ a₂Star a = highAfterK d₁ a₂Star (a + d₁) + 1 := by
  classical
  have hne : highAfterK d₁ a₂Star a ≠ 0 := fun h0 ↦ by
    have hspec := lt_add_mul_highAfterK hd₁ a₂Star a
    rw [h0, CharP.cast_eq_zero, zero_mul, add_zero] at hspec; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have h1 : highAfterK d₁ a₂Star (a + d₁) ≤ k := by
    rw [highAfterK_of_pos hd₁]
    refine Nat.find_min' (exists_nat_add_mul_gt (x := a + d₁) hd₁ a₂Star) ?_
    have hspec := lt_add_mul_highAfterK hd₁ a₂Star a
    rw [hk, Nat.cast_succ] at hspec; linarith
  have h2 : highAfterK d₁ a₂Star a ≤ highAfterK d₁ a₂Star (a + d₁) + 1 := by
    rw [highAfterK_of_pos hd₁]
    refine Nat.find_min' (exists_nat_add_mul_gt (x := a) hd₁ a₂Star) ?_
    have hspec := lt_add_mul_highAfterK hd₁ a₂Star (a + d₁)
    rw [Nat.cast_add, Nat.cast_one]; linarith
  omega

private lemma highAfterK_d₁ {d₁ : ℝ} (hd₁ : 0 < d₁) (a₂Star : ℝ) :
    highAfterK d₁ a₂Star d₁ = intThresM₂ d₁ a₂Star := by
  classical rw [highAfterK_of_pos hd₁, intThresM₂_pos hd₁]

private lemma highAfterK_d₂ {d₁ : ℝ} (hd₁ : 0 < d₁) (d₂ a₂Star : ℝ) :
    highAfterK d₁ a₂Star d₂ = intThresN₂ d₁ d₂ a₂Star := by
  classical rw [highAfterK_of_pos hd₁, intThresN₂_pos hd₁]

private noncomputable def highAfterPot (d₁ d₂ p₁ p₂ β a₂Star g h₁ : ℝ)
    (a : AgeState d₁ d₂) : ℝ :=
  let K := highAfterK d₁ a₂Star (a : ℝ)
  let E₂ := d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2
  (∑ j ∈ Finset.range K,
      p₁ ^ j * ((((a : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2) + (j : ℝ) * d₁ ^ 2 + (-g + (1 - p₁) * h₁))) +
    p₁ ^ K * (d₂ / (1 - p₂) * ((a : ℝ) + (K : ℝ) * d₁ - d₂) + (E₂ - g) / (1 - p₂))

private lemma highAfterPot_poisson {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₂ : p₂ < 1) (β a₂Star g h₁ : ℝ)
    (h1 : highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ (AgeState.ofDelay d₁ d₂ 0) = h₁)
    (h2 : highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ (AgeState.ofDelay d₁ d₂ 1) = 0)
    (a : AgeState d₁ d₂) :
    g + highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a =
      instCost d₁ d₂ a (highAfterThresholdPolicy d₁ d₂ a₂Star a) β +
      errProb p₁ p₂ (highAfterThresholdPolicy d₁ d₂ a₂Star a) *
        highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁
          (AgeState.addDelay d₁ d₂ a (highAfterThresholdPolicy d₁ d₂ a₂Star a)) +
      (1 - errProb p₁ p₂ (highAfterThresholdPolicy d₁ d₂ a₂Star a)) *
        highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁
          (AgeState.ofDelay d₁ d₂ (highAfterThresholdPolicy d₁ d₂ a₂Star a)) := by
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  have hp₂_ne : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂.ne'
  dsimp only [highAfterThresholdPolicy]
  split_ifs with ha
  · rw [errProb_zero, h1]
    set a' := AgeState.addDelay d₁ d₂ a 0
    have ha' : (a' : ℝ) = (a : ℝ) + d₁ := by rw [AgeState.coe_addDelay, delay_zero]
    set K' := highAfterK d₁ a₂Star (a' : ℝ)
    have hK : highAfterK d₁ a₂Star (a : ℝ) = K' + 1 := by
      dsimp only [K']; rw [ha']; exact highAfterK_eq_succ_add hd₁ ha
    have hsum : (∑ x ∈ Finset.range K',
        p₁ ^ (x + 1) * ((((a : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2) +
          ((x + 1 : ℕ) : ℝ) * d₁ ^ 2 + (-g + (1 - p₁) * h₁))) =
        p₁ * ∑ x ∈ Finset.range K',
          p₁ ^ x * ((((a' : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2) +
            (x : ℝ) * d₁ ^ 2 + (-g + (1 - p₁) * h₁)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ, Nat.cast_add, Nat.cast_one, ha']
      ring
    have hL : g + highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a =
        g + (p₁ * ∑ x ∈ Finset.range K',
          p₁ ^ x * ((((a' : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2) +
            (x : ℝ) * d₁ ^ 2 + (-g + (1 - p₁) * h₁))) +
          ((((a : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2) + (-g + (1 - p₁) * h₁)) +
          p₁ ^ (K' + 1) * (d₂ / (1 - p₂) * ((a : ℝ) + ((K' + 1 : ℕ) : ℝ) * d₁ - d₂) +
            (d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2 - g) / (1 - p₂)) := by
      dsimp only [highAfterPot]; rw [hK, Finset.sum_range_succ', pow_zero, CharP.cast_eq_zero,
        zero_mul, add_zero, one_mul, hsum]; ring
    have hR : instCost d₁ d₂ a 0 β +
        p₁ * highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a' + (1 - p₁) * h₁ =
        instCost d₁ d₂ a 0 β +
        p₁ * ((∑ x ∈ Finset.range K',
          p₁ ^ x * ((((a' : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2) +
            (x : ℝ) * d₁ ^ 2 + (-g + (1 - p₁) * h₁))) +
          p₁ ^ K' * (d₂ / (1 - p₂) * ((a' : ℝ) + (K' : ℝ) * d₁ - d₂) +
            (d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2 - g) / (1 - p₂))) +
        (1 - p₁) * h₁ := rfl
    rw [hL, hR, instCost_def, delay_zero, ha', pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  · push Not at ha
    rw [errProb_one, h2]
    set a' := AgeState.addDelay d₁ d₂ a 1
    have ha' : (a' : ℝ) = (a : ℝ) + d₂ := by rw [AgeState.coe_addDelay, delay_one]
    have hK0 : highAfterK d₁ a₂Star (a : ℝ) = 0 := highAfterK_eq_zero hd₁ ha
    have hK1 : highAfterK d₁ a₂Star (a' : ℝ) = 0 :=
      highAfterK_eq_zero hd₁ (by rw [ha']; linarith)
    have hL : g + highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a =
        g + (d₂ / (1 - p₂) * ((a : ℝ) - d₂) +
          (d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2 - g) / (1 - p₂)) := by
      dsimp only [highAfterPot]; rw [hK0]
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, CharP.cast_eq_zero, zero_mul,
        add_zero, one_mul, zero_add]
    have hR : instCost d₁ d₂ a 1 β +
        p₂ * highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a' + (1 - p₂) * 0 =
        instCost d₁ d₂ a 1 β +
        p₂ * (d₂ / (1 - p₂) * ((a' : ℝ) - d₂) +
          (d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2 - g) / (1 - p₂)) := by
      dsimp only [highAfterPot]; rw [hK1]
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, CharP.cast_eq_zero, zero_mul,
        add_zero, one_mul, zero_add, mul_zero]
    rw [hL, hR, instCost_def, delay_one, ha']
    field_simp [hp₂_ne]
    ring

private lemma highAfterK_le_ceil {d₁ : ℝ} (hd₁ : 0 < d₁) (a₂Star : ℝ) {a : ℝ} (ha_nn : 0 ≤ a) :
    highAfterK d₁ a₂Star a ≤ Nat.ceil (max a₂Star 0 / d₁) + 1 := by
  classical
  rw [highAfterK_of_pos hd₁]
  refine Nat.find_min' (exists_nat_add_mul_gt (x := a) hd₁ a₂Star) ?_
  have h2 : max a₂Star 0 ≤ (Nat.ceil (max a₂Star 0 / d₁) : ℝ) * d₁ :=
    (div_le_iff₀ hd₁).mp (Nat.le_ceil _)
  push_cast; nlinarith [le_max_left a₂Star 0, le_max_right a₂Star 0]

private lemma highAfterPot_linear_bound {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁ : p₁ < 1) (hp₂ : p₂ < 1) (β a₂Star g h₁ : ℝ) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a : AgeState d₁ d₂,
      |highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a| ≤ C₁ * (a : ℝ) + C₀ := by
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂
  set Kmax := Nat.ceil (max a₂Star 0 / d₁) + 1
  set E₂ := d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2
  set C₁ := (Kmax : ℝ) * d₁ + d₂ / (1 - p₂)
  set A₀ := |β| * d₁ + 1 / 2 * d₁ ^ 2 + (Kmax : ℝ) * d₁ ^ 2 + |-g + (1 - p₁) * h₁|
  set B₀ := d₂ / (1 - p₂) * ((Kmax : ℝ) * d₁ + d₂) + |(E₂ - g) / (1 - p₂)|
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨(Kmax : ℝ) * A₀ + B₀, C₁, hC₁, fun a ↦ ?_⟩
  have ha_nn := AgeState.nonneg hd₁.le hd₂.le a
  set K := highAfterK d₁ a₂Star (a : ℝ)
  have hK_le : K ≤ Kmax := highAfterK_le_ceil hd₁ a₂Star ha_nn
  have hK_R : (K : ℝ) ≤ Kmax := Nat.cast_le.mpr hK_le
  set tail := d₂ / (1 - p₂) * ((a : ℝ) + (K : ℝ) * d₁ - d₂) + (E₂ - g) / (1 - p₂)
  have htail_le : |tail| ≤ d₂ / (1 - p₂) * (a : ℝ) + B₀ := by
    have habs : |(a : ℝ) + (K : ℝ) * d₁ - d₂| ≤ (a : ℝ) + (Kmax : ℝ) * d₁ + d₂ := by
      rw [abs_le]; constructor <;> nlinarith
    calc |tail|
      _ ≤ d₂ / (1 - p₂) * |(a : ℝ) + (K : ℝ) * d₁ - d₂| + |(E₂ - g) / (1 - p₂)| := by
        rw [← abs_of_nonneg (div_nonneg hd₂.le h1p₂.le), ← abs_mul]; exact abs_add_le _ _
      _ ≤ d₂ / (1 - p₂) * ((a : ℝ) + (Kmax : ℝ) * d₁ + d₂) + |(E₂ - g) / (1 - p₂)| :=
        add_le_add (mul_le_mul_of_nonneg_left habs (div_nonneg hd₂.le h1p₂.le)) le_rfl
      _ = d₂ / (1 - p₂) * (a : ℝ) + B₀ := by dsimp only [B₀]; ring
  have hmain := pot_sum_abs_le hd₁.le hp₁₀ hp₁.le ha_nn β (-g + (1 - p₁) * h₁) tail hK_le
  have hA₀ : |β| * d₁ + 1 / 2 * d₁ ^ 2 + (Kmax : ℝ) * d₁ ^ 2 + |-g + (1 - p₁) * h₁| = A₀ := rfl
  rw [hA₀] at hmain
  dsimp only [highAfterPot]
  refine (abs_add_le _ _).trans (hmain.trans ?_)
  calc (Kmax : ℝ) * (d₁ * (a : ℝ) + A₀) + |tail|
    _ ≤ (Kmax : ℝ) * (d₁ * (a : ℝ) + A₀) + (d₂ / (1 - p₂) * (a : ℝ) + B₀) :=
      add_le_add_right htail_le _
    _ = C₁ * (a : ℝ) + ((Kmax : ℝ) * A₀ + B₀) := by dsimp only [C₁]; ring

private lemma highAfterPot_eq_geomSum {d₁ d₂ p₁ p₂ β a₂Star g h₁ : ℝ} (a : AgeState d₁ d₂) :
    let K := highAfterK d₁ a₂Star (a : ℝ)
    let E₂ := d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2
    highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ a =
      (((a : ℝ) - β) * d₁ + 1 / 2 * d₁ ^ 2 - g + (1 - p₁) * h₁) * geomSum0 p₁ K +
        d₁ ^ 2 * geomSum1 p₁ K +
        p₁ ^ K * (d₂ / (1 - p₂) * ((a : ℝ) + (K : ℝ) * d₁ - d₂) + (E₂ - g) / (1 - p₂)) := by
  dsimp only [highAfterPot, geomSum0, geomSum1]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- When $a_2^* < d_2$, `highAfterThresholdPolicy` yields the constant high-rate average cost
`(d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂`. -/
theorem avgCost_highAfterThresholdPolicy_of_lt {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) {a₂Star : ℝ} (ha_lt : a₂Star < d₂) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (highAfterThresholdPolicy d₁ d₂ a₂Star).toCausalPolicy β =
      (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂ := by
  have hp₂_ne : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂_lt.ne'
  set g := (d₂ / (1 - p₂) - β + 1 / 2 * d₂) * d₂
  let h : AgeState d₁ d₂ → ℝ := fun a ↦
    if (a : ℝ) ≤ a₂Star then instCost d₁ d₂ a 0 β - g + d₂ / (1 - p₂) * d₁
    else d₂ / (1 - p₂) * (a : ℝ)
  have hgt_of_ne_zero : ∀ a : AgeState d₁ d₂, (a : ℝ) ≠ 0 → a₂Star < (a : ℝ) :=
    fun a ha ↦ ha_lt.trans_le (ageState_pos_ge hd₂ hd₁₂ a ha)
  have hpois : ∀ a : AgeState d₁ d₂, g + h a =
      instCost d₁ d₂ a (highAfterThresholdPolicy d₁ d₂ a₂Star a) β +
      errProb p₁ p₂ (highAfterThresholdPolicy d₁ d₂ a₂Star a) *
        h (AgeState.addDelay d₁ d₂ a (highAfterThresholdPolicy d₁ d₂ a₂Star a)) +
      (1 - errProb p₁ p₂ (highAfterThresholdPolicy d₁ d₂ a₂Star a)) *
        h (AgeState.ofDelay d₁ d₂ (highAfterThresholdPolicy d₁ d₂ a₂Star a)) := by
    intro a
    dsimp only [highAfterThresholdPolicy]
    split_ifs with ha
    · have ha0 : (a : ℝ) = 0 := by by_contra hne; linarith [hgt_of_ne_zero a hne]
      have hadd_gt : ¬ ((AgeState.addDelay d₁ d₂ a 0 : AgeState d₁ d₂) : ℝ) ≤ a₂Star := by
        rw [AgeState.coe_addDelay, delay_zero, ha0, zero_add]; exact not_le.mpr (by linarith)
      have hof_gt : ¬ ((AgeState.ofDelay d₁ d₂ 0 : AgeState d₁ d₂) : ℝ) ≤ a₂Star := by
        rw [AgeState.coe_ofDelay, delay_zero]; exact not_le.mpr (by linarith)
      have heq1 : h a = instCost d₁ d₂ a 0 β - g + d₂ / (1 - p₂) * d₁ := by
        dsimp only [h]; split_ifs; rfl
      have heq2 : h (AgeState.addDelay d₁ d₂ a 0) =
          d₂ / (1 - p₂) * ((AgeState.addDelay d₁ d₂ a 0 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      have heq3 : h (AgeState.ofDelay d₁ d₂ 0) =
          d₂ / (1 - p₂) * ((AgeState.ofDelay d₁ d₂ 0 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      rw [heq1, heq2, heq3, errProb_zero, AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_zero,
        ha0, zero_add]
      ring
    · push Not at ha
      have hadd_gt : ¬ ((AgeState.addDelay d₁ d₂ a 1 : AgeState d₁ d₂) : ℝ) ≤ a₂Star := by
        rw [AgeState.coe_addDelay, delay_one]; exact not_le.mpr (by linarith)
      have hof_gt : ¬ ((AgeState.ofDelay d₁ d₂ 1 : AgeState d₁ d₂) : ℝ) ≤ a₂Star := by
        rw [AgeState.coe_ofDelay, delay_one]; exact not_le.mpr (by linarith)
      have heq1 : h a = d₂ / (1 - p₂) * (a : ℝ) := by
        dsimp only [h]; split_ifs <;> linarith
      have heq2 : h (AgeState.addDelay d₁ d₂ a 1) =
          d₂ / (1 - p₂) * ((AgeState.addDelay d₁ d₂ a 1 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      have heq3 : h (AgeState.ofDelay d₁ d₂ 1) =
          d₂ / (1 - p₂) * ((AgeState.ofDelay d₁ d₂ 1 : AgeState d₁ d₂) : ℝ) := by
        dsimp only [h]; split_ifs; rfl
      rw [heq1, heq2, heq3, errProb_one, AgeState.coe_addDelay, AgeState.coe_ofDelay, delay_one,
        instCost_def, delay_one]
      dsimp only [g]
      field_simp [hp₂_ne]
      ring
  refine avgCost_eq_of_poisson hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
    (highAfterThresholdPolicy d₁ d₂ a₂Star) g h hpois ?_
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  refine ⟨|instCost d₁ d₂ 0 0 β - g + d₂ / (1 - p₂) * d₁|, d₂ / (1 - p₂),
    div_nonneg hd₂.le (sub_pos.mpr hp₂_lt).le, fun a ↦ ?_⟩
  have ha_nn := AgeState.nonneg hd₁ hd₂.le a
  dsimp only [h]
  split_ifs with ha
  · have ha0 : (a : ℝ) = 0 := by by_contra hne; linarith [hgt_of_ne_zero a hne]
    have ha_eq0 : a = 0 := AgeState.ext ha0
    rw [ha_eq0]
    simp only [AgeState.coe_zero, mul_zero, zero_add]
    exact le_rfl
  · rw [abs_mul, abs_of_nonneg (div_nonneg hd₂.le (sub_pos.mpr hp₂_lt).le),
      abs_of_nonneg ha_nn]
    exact le_add_of_le_of_nonneg le_rfl (abs_nonneg _)

theorem avgCost_highAfterThresholdPolicy_of_ge {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    {a₂Star : ℝ} (ha_ge : d₂ ≤ a₂Star) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (highAfterThresholdPolicy d₁ d₂ a₂Star).toCausalPolicy β =
      avgCostHighAfter d₁ d₂ p₁ p₂ (intThresM₂ d₁ a₂Star)
        (intThresK₂ d₁ d₂ a₂Star) β := by
  have hd₁ : 0 < d₁ := hd₂.trans_le hd₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  have hp₁_ne : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁_lt.ne'
  have hp₂_ne : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂_lt.ne'
  set m := intThresM₂ d₁ a₂Star
  set k := intThresK₂ d₁ d₂ a₂Star
  set n := intThresN₂ d₁ d₂ a₂Star
  have hn_eq : n = m + k := intThresN₂_eq_add_intThresK₂ hd₁ hd₁₂ a₂Star
  have hn_pos : 0 < n := by
    by_contra hn0
    have hlt := lt_d₂_add_intThresN₂ hd₁ d₂ a₂Star
    change a₂Star < d₂ + (n : ℝ) * d₁ at hlt
    rw [Nat.eq_zero_of_not_pos hn0, CharP.cast_eq_zero, zero_mul, add_zero] at hlt; linarith
  have h1pn_pos : 0 < 1 - p₁ ^ n := by
    rcases eq_or_lt_of_le hp₁₀ with rfl | hp₁_pos
    · simp [hn_pos.ne']
    · exact sub_pos.mpr (pow_lt_one₀ hp₁₀ hp₁_lt hn_pos.ne')
  have hΔ_pos : 0 < 1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m := by
    have heq : 1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m =
        (1 - p₂) * (1 - p₁ ^ n) + (1 - p₁) * p₁ ^ m := by
      rw [hn_eq, pow_add]; ring
    rw [heq]
    have hp₁m_nn : 0 ≤ p₁ ^ m := pow_nonneg hp₁₀ m
    nlinarith [sub_pos.mpr hp₂_lt, sub_pos.mpr hp₁_lt]
  have hΔ_ne : 1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m ≠ 0 := hΔ_pos.ne'
  set g := avgCostHighAfter d₁ d₂ p₁ p₂ m k β
  set E₂ := d₂ ^ 2 / (1 - p₂) - β * d₂ + 1 / 2 * d₂ ^ 2
  set U₁ := ((d₁ - β) * d₁ + 1 / 2 * d₁ ^ 2) * geomSum0 p₁ m + d₁ ^ 2 * geomSum1 p₁ m +
    p₁ ^ m * (d₂ / (1 - p₂) * (d₁ + (m : ℝ) * d₁ - d₂) + E₂ / (1 - p₂))
  set U₂ := ((d₂ - β) * d₁ + 1 / 2 * d₁ ^ 2) * geomSum0 p₁ n + d₁ ^ 2 * geomSum1 p₁ n +
    p₁ ^ n * (d₂ / (1 - p₂) * (d₂ + (n : ℝ) * d₁ - d₂) + E₂ / (1 - p₂))
  set c₁ := (1 - p₁ ^ m) / (1 - p₁) + p₁ ^ m / (1 - p₂)
  set c₂ := (1 - p₁ ^ n) / (1 - p₁) + p₁ ^ n / (1 - p₂)
  set h₁ := (c₂ * g - U₂) / (1 - p₁ ^ n)
  have hG0m : geomSum0 p₁ m = (1 - p₁ ^ m) / (1 - p₁) :=
    eq_div_of_mul_eq hp₁_ne ((mul_comm _ _).trans (one_sub_mul_geomSum0 p₁ m))
  have hG0n : geomSum0 p₁ n = (1 - p₁ ^ n) / (1 - p₁) :=
    eq_div_of_mul_eq hp₁_ne ((mul_comm _ _).trans (one_sub_mul_geomSum0 p₁ n))
  have hg_rel : (1 - p₁ ^ n) * U₁ + p₁ ^ m * U₂ =
      ((1 - p₁ ^ n) * c₁ + p₁ ^ m * c₂) * g := by
    have hcoeff : (1 - p₁ ^ n) * c₁ + p₁ ^ m * c₂ =
        (1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m) / ((1 - p₁) * (1 - p₂)) := by
      dsimp only [c₁, c₂]; rw [hn_eq, pow_add]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hcoeff]
    have hp₁2_ne : (1 - p₁) ^ 2 ≠ 0 := pow_ne_zero 2 hp₁_ne
    have hG1m : geomSum1 p₁ m =
        (p₁ - (m : ℝ) * p₁ ^ m + ((m : ℝ) - 1) * p₁ ^ (m + 1)) / (1 - p₁) ^ 2 :=
      eq_div_of_mul_eq hp₁2_ne ((mul_comm _ _).trans (one_sub_sq_mul_geomSum1 p₁ m))
    have hG1n : geomSum1 p₁ n =
        (p₁ - (n : ℝ) * p₁ ^ n + ((n : ℝ) - 1) * p₁ ^ (n + 1)) / (1 - p₁) ^ 2 :=
      eq_div_of_mul_eq hp₁2_ne ((mul_comm _ _).trans (one_sub_sq_mul_geomSum1 p₁ n))
    set numG := coeffA₂ d₁ d₂ p₁ p₂ k * p₁ ^ (2 * m) +
      coeffB₂ d₁ d₂ p₁ p₂ β k * p₁ ^ m + coeffC₂ d₁ p₁ p₂ β +
      coeffD₂ d₁ d₂ p₁ p₂ * (m : ℝ) * p₁ ^ m
    have hg_eq : g = numG / (1 - p₂ + (1 - p₁ - p₁ ^ k * (1 - p₂)) * p₁ ^ m) := rfl
    rw [hg_eq, div_mul_div_comm, mul_comm _ numG, mul_div_mul_right numG _ hΔ_ne]
    rw [eq_div_iff (mul_ne_zero hp₁_ne hp₂_ne)]
    dsimp only [U₁, U₂, E₂, numG]
    rw [coeffA₂_eq, coeffB₂_eq, coeffC₂_eq, coeffD₂_eq]
    rw [hG0m, hG0n, hG1m, hG1n]
    have hn_cast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast hn_eq
    have hp1n_mul : p₁ ^ n = p₁ ^ m * p₁ ^ k := by rw [hn_eq, pow_add]
    have hp1m1 : p₁ ^ (m + 1) = p₁ ^ m * p₁ := pow_succ p₁ m
    have hp1n1 : p₁ ^ (n + 1) = p₁ ^ m * p₁ ^ k * p₁ := by rw [pow_succ, hp1n_mul]
    rw [hn_cast, hp1n_mul, hp1m1, hp1n1]
    field_simp [hp₁_ne, hp₂_ne, hp₁2_ne]
    ring
  have hh1 : highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ (AgeState.ofDelay d₁ d₂ 0) = h₁ := by
    rw [highAfterPot_eq_geomSum, AgeState.coe_ofDelay, delay_zero, highAfterK_d₁ hd₁ a₂Star]
    have hsub1 : ((d₁ - β) * d₁ + 1 / 2 * d₁ ^ 2 - g + (1 - p₁) * h₁) * geomSum0 p₁ m +
        d₁ ^ 2 * geomSum1 p₁ m +
        p₁ ^ m * (d₂ / (1 - p₂) * (d₁ + (m : ℝ) * d₁ - d₂) + (E₂ - g) / (1 - p₂)) =
        U₁ + (1 - p₁ ^ m) * h₁ - c₁ * g := by
      dsimp only [U₁, c₁]; rw [hG0m]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hsub1]
    have hdiff : U₁ - p₁ ^ m * h₁ - c₁ * g = 0 := by
      dsimp only [h₁]
      have hdiv' : U₁ - p₁ ^ m * ((c₂ * g - U₂) / (1 - p₁ ^ n)) - c₁ * g =
          ((1 - p₁ ^ n) * U₁ + p₁ ^ m * U₂ - ((1 - p₁ ^ n) * c₁ + p₁ ^ m * c₂) * g) /
            (1 - p₁ ^ n) := by
        field_simp [h1pn_pos.ne']
        ring
      rw [hdiv', hg_rel, sub_self, zero_div]
    linarith
  have hh2 : highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁ (AgeState.ofDelay d₁ d₂ 1) = 0 := by
    rw [highAfterPot_eq_geomSum, AgeState.coe_ofDelay, delay_one, highAfterK_d₂ hd₁ d₂ a₂Star]
    have hsub2 : ((d₂ - β) * d₁ + 1 / 2 * d₁ ^ 2 - g + (1 - p₁) * h₁) * geomSum0 p₁ n +
        d₁ ^ 2 * geomSum1 p₁ n +
        p₁ ^ n * (d₂ / (1 - p₂) * (d₂ + (n : ℝ) * d₁ - d₂) + (E₂ - g) / (1 - p₂)) =
        U₂ + (1 - p₁ ^ n) * h₁ - c₂ * g := by
      dsimp only [U₂, c₂]; rw [hG0n]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hsub2]
    dsimp only [h₁]; field_simp [h1pn_pos.ne']; ring
  exact avgCost_eq_of_poisson hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
    (highAfterThresholdPolicy d₁ d₂ a₂Star) g (highAfterPot d₁ d₂ p₁ p₂ β a₂Star g h₁)
    (highAfterPot_poisson hd₂ hd₁₂ hp₂_lt β a₂Star g h₁ hh1 hh2)
    (highAfterPot_linear_bound hd₂ hd₁₂ hp₁₀ hp₁_lt hp₂_lt β a₂Star g h₁)

/-- Monotonicity of $J_2(m_2, k_2, \beta)$ in $k_2 \in \{0, 1\}$ under $d_1(1 - p_2) \ge
d_2(1 - p_1)$ and $\beta \le \beta_{\max}$ (`appendix6.tex` eqs. (52)–(64)). -/
theorem avgCostHighAfter_zero_le_one {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (m₂ : ℕ) :
    avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 0 β ≤ avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 1 β := by
  have hd₁_nn : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have hp₁m_nn : 0 ≤ p₁ ^ m₂ := pow_nonneg hp₁₀ m₂
  have hp₁m_le : p₁ ^ m₂ ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
  set E := d₁ * (1 - p₂) - d₂ * (1 - p₁)
  have hE : 0 ≤ E := sub_nonneg.mpr hreg
  have hβ₂ : 0 ≤ (1 / (1 - p₂) + 1 / 2) * d₂ - β :=
    sub_nonneg.mpr (hβ.trans (min_le_right _ _))
  set F₀ := 1 - p₂ + (1 - p₁ - (1 - p₂)) * p₁ ^ m₂
  set F₁ := 1 - p₂ + (1 - p₁ - p₁ * (1 - p₂)) * p₁ ^ m₂
  have hF0_pos : 0 < F₀ := by
    have heq : F₀ = (1 - p₂) * (1 - p₁ ^ m₂) + (1 - p₁) * p₁ ^ m₂ := by dsimp only [F₀]; ring
    rw [heq]
    rcases eq_or_lt_of_le hp₁m_le with h1 | hlt
    · rw [h1]; nlinarith
    · have : 0 < 1 - p₁ ^ m₂ := sub_pos.mpr hlt
      nlinarith [mul_pos h1p₂ this, mul_nonneg h1p₁.le hp₁m_nn]
  have hF1_pos : 0 < F₁ := by
    have hp₁m1_le : p₁ ^ (m₂ + 1) ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
    have heq : F₁ = (1 - p₂) * (1 - p₁ ^ (m₂ + 1)) + (1 - p₁) * p₁ ^ m₂ := by
      dsimp only [F₁]; rw [pow_succ']; ring
    rw [heq]
    rcases eq_or_lt_of_le hp₁m1_le with h1 | hlt
    · have hp₁m_eq1 : p₁ ^ m₂ = 1 := by
        rw [pow_succ'] at h1
        nlinarith [mul_le_of_le_one_left hp₁m_nn hp₁_lt.le]
      rw [h1, hp₁m_eq1]; nlinarith
    · have : 0 < 1 - p₁ ^ (m₂ + 1) := sub_pos.mpr hlt
      nlinarith [mul_pos h1p₂ this, mul_nonneg h1p₁.le hp₁m_nn]
  set c_y := ((1 - p₁) ^ 2 * d₂ - (1 - p₁) * d₁ + p₁ * (1 - p₂) * d₁) * E
  set extra := 1 / 2 * (1 - p₁) ^ 2 * (1 - p₂) * (d₁ - d₂) * d₁
  set g₁ := p₁ ^ m₂ * c_y + (m₂ : ℝ) * d₁ * (1 - p₁) * (1 - p₂) * E +
    (1 - p₁) ^ 2 * (1 - p₂) * ((d₁ - d₂) * ((1 / (1 - p₂) + 1 / 2) * d₂ - β)) +
    ((1 - p₁) * d₁ + (1 - p₁) * (1 - p₂) * (d₁ - d₂) -
      (1 - p₂) * (d₁ - (1 - p₁) * d₂)) * E + extra
  set N₀ := coeffA₂ d₁ d₂ p₁ p₂ 0 * p₁ ^ (2 * m₂) +
    coeffB₂ d₁ d₂ p₁ p₂ β 0 * p₁ ^ m₂ + coeffC₂ d₁ p₁ p₂ β +
    coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂
  set N₁ := coeffA₂ d₁ d₂ p₁ p₂ 1 * p₁ ^ (2 * m₂) +
    coeffB₂ d₁ d₂ p₁ p₂ β 1 * p₁ ^ m₂ + coeffC₂ d₁ p₁ p₂ β +
    coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂
  have hnum_eq : N₁ * F₀ - N₀ * F₁ = p₁ ^ (2 * m₂) * g₁ := by
    dsimp only [N₀, N₁, F₀, F₁, g₁, c_y, extra, E]
    rw [coeffA₂_eq, coeffA₂_eq, coeffB₂_eq, coeffB₂_eq, coeffC₂_eq, coeffD₂_eq]
    simp only [pow_zero, pow_one, one_mul, mul_one, CharP.cast_eq_zero, sub_zero]
    have hp2m : p₁ ^ (2 * m₂) = p₁ ^ m₂ * p₁ ^ m₂ := by rw [two_mul, pow_add]
    rw [hp2m]
    field_simp [h1p₁.ne', h1p₂.ne']
    ring
  have hdiv_eq : avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 1 β - avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 0 β =
      p₁ ^ (2 * m₂) * g₁ / (F₁ * F₀) := by
    have h0 : avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 0 β = N₀ / F₀ := by
      rw [avgCostHighAfter_eq]; simp only [N₀, F₀, pow_zero, one_mul]
    have h1 : avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 1 β = N₁ / F₁ := by
      rw [avgCostHighAfter_eq]; simp only [N₁, F₁, pow_one]
    rw [h0, h1, div_sub_div _ _ hF1_pos.ne' hF0_pos.ne', mul_comm F₁ N₀, hnum_eq]
  rw [← sub_nonneg, hdiv_eq]
  refine div_nonneg (mul_nonneg (pow_nonneg hp₁₀ (2 * m₂)) ?_) (mul_nonneg hF1_pos.le hF0_pos.le)
  have hcy_nonpos : c_y ≤ 0 := by
    have heq : (1 - p₁) ^ 2 * d₂ - (1 - p₁) * d₁ + p₁ * (1 - p₂) * d₁ =
        -(1 - p₁) * E - (p₂ - p₁) * d₁ := by dsimp only [E]; ring
    have hp_sub : 0 ≤ p₂ - p₁ := sub_nonneg.mpr hp₁₂
    have hfac : (1 - p₁) ^ 2 * d₂ - (1 - p₁) * d₁ + p₁ * (1 - p₂) * d₁ ≤ 0 := by
      rw [heq]; linarith [mul_nonneg h1p₁.le hE, mul_nonneg hp_sub hd₁_nn]
    exact mul_nonpos_of_nonpos_of_nonneg hfac hE
  have ht1 : c_y ≤ p₁ ^ m₂ * c_y := by
    have hmul := mul_le_mul_of_nonpos_right hp₁m_le hcy_nonpos
    simpa [mul_comm] using hmul
  have ht2 : 0 ≤ (m₂ : ℝ) * d₁ * (1 - p₁) * (1 - p₂) * E := by positivity
  have hd_sub : 0 ≤ d₁ - d₂ := sub_nonneg.mpr hd₁₂
  have ht3 :
      0 ≤ (1 - p₁) ^ 2 * (1 - p₂) * ((d₁ - d₂) * ((1 / (1 - p₂) + 1 / 2) * d₂ - β)) := by
    positivity
  have hextra : 0 ≤ extra := by dsimp only [extra]; positivity
  have hrem : c_y + ((1 - p₁) * d₁ + (1 - p₁) * (1 - p₂) * (d₁ - d₂) -
      (1 - p₂) * (d₁ - (1 - p₁) * d₂)) * E = (1 - p₁) ^ 2 * d₂ * E := by dsimp only [c_y]; ring
  have hpos_rem : 0 ≤ (1 - p₁) ^ 2 * d₂ * E := by positivity
  dsimp only [g₁]
  linarith

/-- Monotonicity of $J_2(m_2, 0, \beta)$ in $m_2 \in \mathbb{N}$ under $d_1(1 - p_2) \ge
d_2(1 - p_1)$ and $\beta \le \beta_{\max}$ (`appendix6.tex` eqs. (65)–(71)). -/
theorem avgCostHighAfter_le_succ_m₂ {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (m₂ : ℕ) :
    avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 0 β ≤ avgCostHighAfter d₁ d₂ p₁ p₂ (m₂ + 1) 0 β := by
  have hd₁_nn : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
  have hp₁m_nn : 0 ≤ p₁ ^ m₂ := pow_nonneg hp₁₀ m₂
  have hp₁m_le : p₁ ^ m₂ ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
  set E := d₁ * (1 - p₂) - d₂ * (1 - p₁)
  have hE : 0 ≤ E := sub_nonneg.mpr hreg
  have hβ₂ : 0 ≤ (1 / (1 - p₂) + 1 / 2) * d₂ - β :=
    sub_nonneg.mpr (hβ.trans (min_le_right _ _))
  set F₀ := 1 - p₂ + (1 - p₁ - (1 - p₂)) * p₁ ^ m₂
  set Fs := 1 - p₂ + (1 - p₁ - (1 - p₂)) * p₁ ^ (m₂ + 1)
  have hF0_pos : 0 < F₀ := by
    have heq : F₀ = (1 - p₂) * (1 - p₁ ^ m₂) + (1 - p₁) * p₁ ^ m₂ := by dsimp only [F₀]; ring
    rw [heq]
    rcases eq_or_lt_of_le hp₁m_le with h1 | hlt
    · rw [h1]; nlinarith
    · have : 0 < 1 - p₁ ^ m₂ := sub_pos.mpr hlt
      nlinarith [mul_pos h1p₂ this, mul_nonneg h1p₁.le hp₁m_nn]
  have hFs_pos : 0 < Fs := by
    have hp₁m1_le : p₁ ^ (m₂ + 1) ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
    have hp₁m1_nn : 0 ≤ p₁ ^ (m₂ + 1) := pow_nonneg hp₁₀ (m₂ + 1)
    have heq : Fs = (1 - p₂) * (1 - p₁ ^ (m₂ + 1)) + (1 - p₁) * p₁ ^ (m₂ + 1) := by
      dsimp only [Fs]; ring
    rw [heq]
    rcases eq_or_lt_of_le hp₁m1_le with h1 | hlt
    · rw [h1]; nlinarith
    · have : 0 < 1 - p₁ ^ (m₂ + 1) := sub_pos.mpr hlt
      nlinarith [mul_pos h1p₂ this, mul_nonneg h1p₁.le hp₁m1_nn]
  set c₂ := p₁ * (1 - p₁) * (p₂ - p₁) * (d₁ - d₂) * E
  set c₁ := ((1 - p₁ ^ 2) * (1 - p₂) * (d₁ - d₂) + p₁ * (p₂ - p₁) * d₁) * E
  set extra := 1 / 2 * (1 - p₁) ^ 2 * (1 - p₂) * (d₁ - d₂) * d₁
  set g₂ := -(p₁ ^ (2 * m₂) * c₂) - p₁ ^ m₂ * c₁ +
    (m₂ : ℝ) * d₁ * (1 - p₁) * (1 - p₂) * E +
    (1 - p₁) ^ 2 * (1 - p₂) * ((d₁ - d₂) * ((1 / (1 - p₂) + 1 / 2) * d₂ - β)) +
    ((1 - p₁) * d₁ + (1 - p₁) * (1 - p₂) * (d₁ - d₂) - p₁ * (1 - p₂) * d₁) * E + extra
  set N₀ := coeffA₂ d₁ d₂ p₁ p₂ 0 * p₁ ^ (2 * m₂) +
    coeffB₂ d₁ d₂ p₁ p₂ β 0 * p₁ ^ m₂ + coeffC₂ d₁ p₁ p₂ β +
    coeffD₂ d₁ d₂ p₁ p₂ * (m₂ : ℝ) * p₁ ^ m₂
  set Ns := coeffA₂ d₁ d₂ p₁ p₂ 0 * p₁ ^ (2 * (m₂ + 1)) +
    coeffB₂ d₁ d₂ p₁ p₂ β 0 * p₁ ^ (m₂ + 1) + coeffC₂ d₁ p₁ p₂ β +
    coeffD₂ d₁ d₂ p₁ p₂ * ((m₂ + 1 : ℕ) : ℝ) * p₁ ^ (m₂ + 1)
  have hnum_eq : Ns * F₀ - N₀ * Fs = p₁ ^ m₂ * g₂ := by
    dsimp only [N₀, Ns, F₀, Fs, g₂, c₂, c₁, extra, E]
    rw [coeffA₂_eq, coeffB₂_eq, coeffC₂_eq, coeffD₂_eq]
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have h2m : p₁ ^ (2 * m₂) = p₁ ^ m₂ * p₁ ^ m₂ := by rw [two_mul, pow_add]
    have h2ms : p₁ ^ (2 * (m₂ + 1)) = p₁ ^ m₂ * p₁ ^ m₂ * p₁ * p₁ := by
      rw [mul_add, two_mul, pow_add, pow_add]; ring
    have hms : p₁ ^ (m₂ + 1) = p₁ ^ m₂ * p₁ := pow_succ p₁ m₂
    rw [h2m, h2ms, hms]
    field_simp [h1p₁.ne', h1p₂.ne']
    ring
  have hdiv_eq : avgCostHighAfter d₁ d₂ p₁ p₂ (m₂ + 1) 0 β -
      avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 0 β = p₁ ^ m₂ * g₂ / (Fs * F₀) := by
    have h0 : avgCostHighAfter d₁ d₂ p₁ p₂ m₂ 0 β = N₀ / F₀ := by
      rw [avgCostHighAfter_eq]; simp only [N₀, F₀, pow_zero, one_mul]
    have hs : avgCostHighAfter d₁ d₂ p₁ p₂ (m₂ + 1) 0 β = Ns / Fs := by
      rw [avgCostHighAfter_eq]; simp only [Ns, Fs, pow_zero, one_mul]
    rw [h0, hs, div_sub_div _ _ hFs_pos.ne' hF0_pos.ne', mul_comm Fs N₀, hnum_eq]
  rw [← sub_nonneg, hdiv_eq]
  refine div_nonneg (mul_nonneg hp₁m_nn ?_) (mul_nonneg hFs_pos.le hF0_pos.le)
  have hd_sub : 0 ≤ d₁ - d₂ := sub_nonneg.mpr hd₁₂
  have hp_sub : 0 ≤ p₂ - p₁ := sub_nonneg.mpr hp₁₂
  have h1p1_sq : 0 ≤ 1 - p₁ ^ 2 := by nlinarith
  have hc2_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc1_nn : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hp2m_le : p₁ ^ (2 * m₂) ≤ 1 := pow_le_one₀ hp₁₀ hp₁_lt.le
  have ht1 : p₁ ^ (2 * m₂) * c₂ ≤ c₂ := by simpa using mul_le_mul_of_nonneg_right hp2m_le hc2_nn
  have ht2 : p₁ ^ m₂ * c₁ ≤ c₁ := by simpa using mul_le_mul_of_nonneg_right hp₁m_le hc1_nn
  have ht3 : 0 ≤ (m₂ : ℝ) * d₁ * (1 - p₁) * (1 - p₂) * E := by positivity
  have ht4 :
      0 ≤ (1 - p₁) ^ 2 * (1 - p₂) * ((d₁ - d₂) * ((1 / (1 - p₂) + 1 / 2) * d₂ - β)) := by
    positivity
  have hextra : 0 ≤ extra := by dsimp only [extra]; positivity
  have hrem : -c₂ - c₁ + ((1 - p₁) * d₁ + (1 - p₁) * (1 - p₂) * (d₁ - d₂) -
      p₁ * (1 - p₂) * d₁) * E = (1 - p₁) ^ 2 * (d₁ * (1 - p₁) + d₂ * p₁) * E := by
    dsimp only [c₂, c₁]; ring
  have hpos_rem : 0 ≤ (1 - p₁) ^ 2 * (d₁ * (1 - p₁) + d₂ * p₁) * E := by positivity
  dsimp only [g₂]
  linarith

/-- Combined monotonicity of $J_2(m_2, k_2, \beta)$: for all $(m_2, k_2) \in \mathbb{N} \times
\{0, 1\}$, $J_2(0, 0, \beta) \le J_2(m_2, k_2, \beta)$ whenever $d_1(1 - p_2) \ge d_2(1 - p_1)$
and $\beta \le \beta_{\max}$. -/
theorem avgCostHighAfter_zero_zero_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂))
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) (m₂ : ℕ) {k₂ : ℕ} (hk₂ : k₂ = 0 ∨ k₂ = 1) :
    avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β ≤ avgCostHighAfter d₁ d₂ p₁ p₂ m₂ k₂ β := by
  have hm : ∀ n : ℕ,
      avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β ≤ avgCostHighAfter d₁ d₂ p₁ p₂ n 0 β :=
    Nat.rec le_rfl fun n ih ↦
      ih.trans (avgCostHighAfter_le_succ_m₂ hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ n)
  rcases hk₂ with rfl | rfl
  · exact hm m₂
  · exact (hm m₂).trans
      (avgCostHighAfter_zero_le_one hd₂ hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg hβ m₂)

end ClosedFormThresholdCosts

end Papers.arxiv_2012_09351
