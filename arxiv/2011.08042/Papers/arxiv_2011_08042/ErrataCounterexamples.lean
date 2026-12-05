module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Landro, Ignazio Gallo, Riccardo La
   Grassa, "Mixing ADAM and SGD: a Combined Optimization Method", arXiv:2011.08042 (v1),
   https://arxiv.org/abs/2011.08042. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08042.GeometryAndToyExamples
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples for Formalization Notes

Provides machine-checked counterexamples for the typographical and boundary discrepancies
documented in `README.md` (`## Formalization Notes`, `arXiv:2011.08042v1`):

1. **Algorithm 2 (lines 280–285) vs. Eqs. (13), (15), (16), (20)**:
   The pseudocode denominator `√v̂_k / (√(1 - β₂) + ε)` disagrees with the display-equation
   formula `d_k = (√(1 - β₂) · m_k) / (√v̂_k + ε)` and divides by zero when `v̂_k = 0`.
2. **Algorithm 1 (lines 155–165) zero-momentum branch**:
   Skipping `if m ≠ 0` when `μ = 0` returns `v₀ = 0` instead of the weight-decayed gradient
   `∇̂ = ∇ + γ w_k`.
3. **Theorem 4.1 (lines 482–516)**:
   - Under a diminishing schedule `η_k = 1 / (k + 1)` with `∑ η_k = ∞`, convergence of `∑ η_k v_k`
     does not imply `v_k → 0` (Eq. (22), witnessed by `v_k = (-1)^k`).
   - Under uncoupled schedules (`η_k = (1/4)^k`, `η_{a,k} = 1`), `∑ η_k v_k` and `∑ η_{a,k} d_k`
     can both converge while the MAS step product fails to vanish.
   - Under the closed-loop optimizer reading on `ℒ(w) = w² / 2`, standalone `sgdRollout` and
     standalone `paperAdamRollout` can both converge to `0` from `w₀ = 1` under an admissible
     configuration while coupled `masRollout` diverges and violates the Cauchy necessary condition,
     confirming why the series hypotheses must hold along the coupled trajectory as in the paper's
     proof (`masRollout_cauchy_necessary_condition`).
4. **Theorem 4.2 boundary degeneracy at `η = 0` (lines 521–522)**:
   If `η = 0` with independent `η_a = 1`, `∑ η v_k → η m₁` holds for all `m₁ ∈ ℝ` while the
   right-hand side depends on `m₁`, confirming why `η ≠ 0` is required when `η_a` is uncoupled.
5. **Equation (29) Rosenbrock variable placement (line 624)**:
   `(a - y)² + b(y - x²)²` vanishes at both `(1, 1)` and `(-1, 1)` for `a = 1, b = 100`.

## Main declarations

- `Papers.arxiv_2011_08042.alg2PseudocodeDirection`,
  `Papers.arxiv_2011_08042.alg2_pseudocode_ne_display_eq`,
  `Papers.arxiv_2011_08042.alg2_pseudocode_zero_at_zero_second_moment`: discrepancy witnesses
  between Algorithm 2 and Eq. (16).
- `Papers.arxiv_2011_08042.alg1PseudocodeDirection`,
  `Papers.arxiv_2011_08042.alg1_pseudocode_momentum_zero_ne_weightDecayGrad`: discrepancy witness
  for Algorithm 1 at `μ = 0`.
- `Papers.arxiv_2011_08042.alternating_harmonic_partial_sums_converge`,
  `Papers.arxiv_2011_08042.not_tendsto_neg_one_pow_zero`: witness that `∑ η_k v_k` can
  converge with `∑ η_k = ∞` while `v_k ↛ 0`.
- `Papers.arxiv_2011_08042.uncoupled_schedule_mas_cauchy_counterexample`: sharpness of
  proportional learning-rate schedules in `mas_cauchy_necessary_condition_schedule`.
- `Papers.arxiv_2011_08042.standalone_sgd_and_adam_converge_mas_diverges`: witness on
  `sgdRollout`, `paperAdamRollout`, and `masRollout` that uncoupled standalone convergence does
  not imply the MAS Cauchy necessary condition without coupled series convergence.
- `Papers.arxiv_2011_08042.theorem42_boundary_eta_zero_nonuniqueness`: necessity of `η ≠ 0` in
  Theorem 4.2 when `η_a` is uncoupled.
- `Papers.arxiv_2011_08042.rosenbrockObj_two_minimizers`: two global minimizers `(±1, 1)` of
  Eq. (29) for `a = 1, b = 100`.

## Source correspondence

- Algorithm 2 (lines 280–285) vs. Eq. (16) (line 385):
  `alg2_pseudocode_ne_display_eq`, `alg2_pseudocode_zero_at_zero_second_moment`.
- Algorithm 1 (lines 155–165) vs. Eqs. (3)–(4):
  `alg1_pseudocode_momentum_zero_ne_weightDecayGrad`.
- Theorem 4.1 (Eq. (22), lines 482–516):
  `alternating_harmonic_partial_sums_converge`, `not_tendsto_neg_one_pow_zero`,
  `uncoupled_schedule_mas_cauchy_counterexample`,
  `standalone_sgd_and_adam_converge_mas_diverges`.
- Theorem 4.2 (lines 521–522): `theorem42_boundary_eta_zero_nonuniqueness`.
- Eq. (29) (line 624): `rosenbrockObj_two_minimizers`.

## Implementation notes

- All items in this module document the exact discrepancies recorded in
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_08042

open Filter Topology

/-! ### Discrepancy 1: Algorithm 2 Pseudocode vs. Display Equations -/

/-- Literal ADAM direction formula from the Algorithm 2 pseudocode:
`m / (√v̂ / (√(1 - β₂) + ε))`. -/
noncomputable def alg2PseudocodeDirection (β₂ ε m vHat : ℝ) : ℝ :=
  m / (Real.sqrt vHat / (Real.sqrt (1 - β₂) + ε))

/-- Display-equation ADAM direction formula (Eq. (16)):
`(√(1 - β₂) · m) / (√v̂ + ε)`. -/
noncomputable def displayEqAdamDirection (β₂ ε m vHat : ℝ) : ℝ :=
  (Real.sqrt (1 - β₂) * m) / (Real.sqrt vHat + ε)

/-- At `vHat = 0`, `alg2PseudocodeDirection` suffers division by zero (returning `0` in Lean's
totalized division), whereas `displayEqAdamDirection` is strictly positive for
`m > 0, β₂ < 1, ε > 0`. -/
theorem alg2_pseudocode_zero_at_zero_second_moment :
    alg2PseudocodeDirection 0 1 1 0 = 0 ∧ displayEqAdamDirection 0 1 1 0 = 1 := by
  simp [alg2PseudocodeDirection, displayEqAdamDirection]

/-- Even when `vHat = 1 > 0`, `alg2PseudocodeDirection` and `displayEqAdamDirection` disagree
(`2 ≠ 1 / 2` at `β₂ = 0, ε = 1, m = 1, vHat = 1`). -/
theorem alg2_pseudocode_ne_display_eq :
    alg2PseudocodeDirection 0 1 1 1 ≠ displayEqAdamDirection 0 1 1 1 := by
  simp [alg2PseudocodeDirection, displayEqAdamDirection]
  norm_num

/-! ### Discrepancy 2: Theorem 4.1 (Eq. (22)) under Diminishing Schedules -/

/-- The alternating sequence `v_k = (-1)^k` does not converge to `0` as `k → ∞`. -/
theorem not_tendsto_neg_one_pow_zero :
    ¬Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ k) atTop (nhds 0) := by
  intro h
  have hnorm : Tendsto (fun k : ℕ ↦ ‖(-1 : ℝ) ^ k‖) atTop (nhds ‖(0 : ℝ)‖) := h.norm
  have hconst : (fun k : ℕ ↦ ‖(-1 : ℝ) ^ k‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    simp
  rw [hconst, norm_zero] at hnorm
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hnorm tendsto_const_nhds
  norm_num at h01

/-- Under the diminishing schedule `η_k = 1 / (k + 1)` and `v_k = (-1)^k`, the even partial sums
`S_{2m + 1} = ∑_{k=0}^{2m+1} (-1)^k / (k + 1)` are strictly increasing and bounded above by `1`,
and `S_{2m} - S_{2m+1} = 1 / (2m + 2) → 0`, so the full partial sums converge even though
`v_k ↛ 0`. -/
theorem alternating_harmonic_partial_sums_converge :
    ∃ L : ℝ,
      Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k)
        atTop (nhds L) := by
  let a : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 1)) * (-1 : ℝ) ^ k
  let s : ℕ → ℝ := fun p ↦ ∑ k ∈ Finset.range (p + 1), a k
  have ha_pair : ∀ m : ℕ, a (2 * m) + a (2 * m + 1) =
      1 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) := by
    intro m
    dsimp [a]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [heven, hodd]
    push_cast
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [h1, h3]
    ring
  have hs_even_step : ∀ m : ℕ, s (2 * m + 1) =
      ∑ j ∈ Finset.range (m + 1), 1 / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2)) := by
    intro m
    induction m with
    | zero =>
      dsimp [s]
      rw [Finset.sum_range_succ]
      simp only [Finset.range_one, Finset.sum_singleton]
      simpa using ha_pair 0
    | succ m ih =>
      have hsplit :
          s (2 * (m + 1) + 1) = s (2 * m + 1) + (a (2 * (m + 1)) + a (2 * (m + 1) + 1)) := by
        dsimp [s]
        have hidx : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 := by omega
        rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        congr 1
      rw [hsplit, ih, ha_pair (m + 1), Finset.sum_range_succ _ (m + 1)]
  have hmono : Monotone (fun m ↦ s (2 * m + 1)) := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    rw [hs_even_step m, hs_even_step (m + 1), Finset.sum_range_succ _ (m + 1)]
    have hpos : 0 ≤ 1 / ((2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 2)) := by
      positivity
    linarith
  have hbdd_pt : ∀ m : ℕ, s (2 * m + 1) ≤ 1 := by
    intro m
    rw [hs_even_step m]
    have htele : ∀ j : ℕ,
        1 / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2)) ≤
          1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
      intro j
      have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
      have h3 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have h4 : ((j : ℝ) + 2) ≠ 0 := by positivity
      rw [div_sub_div _ _ h3 h4]
      simp only [one_mul, mul_one]
      have hnum : ((j : ℝ) + 2) - ((j : ℝ) + 1) = 1 := by ring
      rw [hnum]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    calc ∑ j ∈ Finset.range (m + 1), 1 / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 2))
        ≤ ∑ j ∈ Finset.range (m + 1), (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) :=
          Finset.sum_le_sum fun j _ ↦ htele j
      _ = 1 - 1 / ((m : ℝ) + 2) := by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            push_cast
            ring
      _ ≤ 1 := by
          have : 0 ≤ 1 / ((m : ℝ) + 2) := by positivity
          linarith
  obtain ⟨L, hL⟩ :=
    (tendsto_atTop_of_monotone hmono).resolve_left fun htop ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htop 2
      linarith [hbdd_pt N, hN N le_rfl]
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (2 * N₁ + 1) (2 * N₂ + 2), fun p hp ↦ ?_⟩
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : N₁ ≤ m := by omega
    have hm2 : N₂ ≤ m := by omega
    have hsp : s (m + m) = s (2 * m + 1) - a (2 * m + 1) := by
      dsimp [s]
      have hidx : 2 * m + 1 + 1 = (m + m + 1) + 1 := by omega
      have h2m : m + m + 1 = 2 * m + 1 := by omega
      rw [hidx, Finset.sum_range_succ _ (m + m + 1), h2m, add_sub_cancel_right]
    have ha_odd : a (2 * m + 1) = -(1 / (2 * (m : ℝ) + 2)) := by
      dsimp [a]
      have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
      rw [hodd]
      push_cast
      ring
    have hdist1 : dist (s (2 * m + 1)) L < ε / 2 := hN₁ m hm1
    rw [Real.dist_eq] at hdist1 ⊢
    have hsmall : 1 / (2 * (m : ℝ) + 2) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hm_cast : (N₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
      have h2ε : 2 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      nlinarith
    have hpos_term : 0 < 1 / (2 * (m : ℝ) + 2) := by positivity
    change |s (m + m) - L| < ε
    rw [hsp, ha_odd]
    have habs : |s (2 * m + 1) - -(1 / (2 * (m : ℝ) + 2)) - L| ≤
        |s (2 * m + 1) - L| + |1 / (2 * (m : ℝ) + 2)| := by
      have : s (2 * m + 1) - -(1 / (2 * (m : ℝ) + 2)) - L =
          (s (2 * m + 1) - L) + 1 / (2 * (m : ℝ) + 2) := by ring
      rw [this]
      exact abs_add_le _ _
    rw [abs_of_pos hpos_term] at habs
    linarith
  · have hm1 : N₁ ≤ m := by omega
    have hdist1 : dist (s (2 * m + 1)) L < ε / 2 := hN₁ m hm1
    linarith

/-! ### Discrepancy 3: Necessity of `η ≠ 0` in Theorem 4.2 -/

/-- When `η = 0` and `η_a = 1`, `∑ η v_k → η m₁` holds trivially for both `m₁ = 0` and `m₁ = 1`,
whereas the MAS series limit expression takes distinct values `0 ≠ 1`. -/
theorem theorem42_boundary_eta_zero_nonuniqueness :
    (Tendsto (fun p ↦ ∑ _k ∈ Finset.range (p + 1), (0 : ℝ) * 0) atTop (nhds ((0 : ℝ) * 0)) ∧
      Tendsto (fun p ↦ ∑ _k ∈ Finset.range (p + 1), (0 : ℝ) * 0) atTop (nhds ((0 : ℝ) * 1))) ∧
    ((1 : ℝ) ^ 2 * 0 * 0 + 1 ^ 2 * 1 * 0 + 1 * 1 * 1 * 0 + 1 * 1 * 0 * 0 ≠
      1 ^ 2 * 0 * 1 + 1 ^ 2 * 1 * 0 + 1 * 1 * 1 * 1 + 1 * 1 * 0 * 0) := by
  refine ⟨⟨?_, ?_⟩, by norm_num⟩ <;> simp

/-! ### Discrepancy 4: Eq. (29) Rosenbrock Variable Placement -/

/-- Because `rosenbrockObj a b x y = (a - y)² + b(y - x²)²` places `y` rather than `x` in the
first squared term, both `(1, 1)` and `(-1, 1)` are global minimizers when `a = 1, b = 100`. -/
theorem rosenbrockObj_two_minimizers :
    rosenbrockObj 1 100 1 1 = 0 ∧ rosenbrockObj 1 100 (-1) 1 = 0 := by
  simp [rosenbrockObj_def]

/-! ### Discrepancy 5: Algorithm 1 Zero-Momentum Branch -/

/-- Literal `Δ_SGD` pseudocode branch from Algorithm 1 lines 153–165, which skips updating
`v_k` when `μ = 0`. -/
noncomputable def alg1PseudocodeDirection (γ μ d : ℝ) (nesterov : Bool) (step : ℕ)
    (v w g : ℝ) : ℝ :=
  let gHat := g + γ * w
  if μ ≠ 0 then
    let vNext := if step = 0 then gHat else v * μ + gHat * (1 - d)
    if nesterov then gHat + vNext * μ else vNext
  else v

/-- At `step = 0` with initial buffer `v₀ = 0` and zero momentum `μ = 0`, literal
`alg1PseudocodeDirection` returns `0` even for nonzero gradient `g = 1`, disagreeing with
`sgdDirection` (Eqs. (3)–(4)). -/
theorem alg1_pseudocode_momentum_zero_ne_weightDecayGrad :
    alg1PseudocodeDirection 0 0 0 false 0 0 1 1 = 0 ∧
      sgdDirection
        { lr := 1, weightDecay := 0, momentum := 0, dampening := 0, nesterov := false }
        0 0 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) 0 = 1 := by
  simp [alg1PseudocodeDirection, weightDecayGrad_def]

/-! ### Discrepancy 6: Uncoupled Schedules & Standalone vs. Coupled Trajectories in Theorem 4.1 -/

/-- Sharpness of proportional step-size schedules in `mas_cauchy_necessary_condition_schedule`:
with `η_k = (1 / 4)^k`, `v_k = 2^k`, uncoupled `η_{a,k} = 1`, `d_k = 0`, and `λ_s = λ_a = 1 / 2`,
both `∑_{k=0}^p η_k v_k` and `∑_{k=0}^p η_{a,k} d_k` converge, yet the MAS step terms remain
bounded below by `1 / 4` and do not converge to `0`. -/
theorem uncoupled_schedule_mas_cauchy_counterexample :
    (∃ L_s : ℝ,
      Tendsto (fun p ↦ ∑ k ∈ Finset.range (p + 1), ((1 / 4 : ℝ) ^ k) * (2 : ℝ) ^ k)
        atTop (nhds L_s)) ∧
    (∃ L_a : ℝ,
      Tendsto (fun p ↦ ∑ _k ∈ Finset.range (p + 1), (1 : ℝ) * 0)
        atTop (nhds L_a)) ∧
    ¬Tendsto
      (fun p : ℕ ↦
        ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ p + (1 / 2) * 1) *
          ((1 / 2) * (2 : ℝ) ^ p + (1 / 2) * 0))
      atTop (nhds 0) := by
  refine ⟨?_, ⟨0, by simp⟩, ?_⟩
  · have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (1 - 1 / 2)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum := (tendsto_add_atTop_iff_nat 1).mpr hgeom.tendsto_sum_nat
    refine ⟨(1 - 1 / 2)⁻¹, ?_⟩
    have heq :
        (fun p ↦ ∑ k ∈ Finset.range (p + 1), (1 / 2 : ℝ) ^ k) =
        (fun p ↦ ∑ k ∈ Finset.range (p + 1), ((1 / 4 : ℝ) ^ k) * (2 : ℝ) ^ k) := by
      ext p
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_pow]
      norm_num
    rwa [heq] at hsum
  · intro h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 (1 / 8) (by norm_num)
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hpow0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
    have hge :
        (1 / 4 : ℝ) ≤
          ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ N + (1 / 2) * 1) *
            ((1 / 2) * (2 : ℝ) ^ N + (1 / 2) * 0) := by
      nlinarith
    have habs :
        (1 / 4 : ℝ) ≤
          |((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ N + (1 / 2) * 1) *
            ((1 / 2) * (2 : ℝ) ^ N + (1 / 2) * 0)| :=
      le_trans hge (le_abs_self _)
    linarith

/-- Admissible MAS configuration witnessing that standalone convergence of `sgdRollout` and
`paperAdamRollout` on `ℒ(w) = w² / 2` does not imply the Cauchy necessary condition for coupled
`masRollout` unless the step-series hypotheses hold along the coupled trajectory. -/
noncomputable def decoupledCounterexampleCfg : MasHyperparameters where
  lr := 1
  weightDecay := 0
  momentum := 0
  dampening := 0
  nesterov := false
  beta1 := 0
  beta2 := 0
  eps := 1
  amsgrad := false
  sgdWeight := 1
  adamWeight := 1

/-- On the convex quadratic gradient `quadGrad _ w = w` starting from `w₀ = ![1]` under the
admissible configuration `decoupledCounterexampleCfg`, both standalone `sgdRollout` and standalone
`paperAdamRollout` converge to the global minimizer `0`, yet coupled `masRollout` produces step
increments of magnitude at least `2` at every step and therefore violates the Cauchy necessary
convergence condition. -/
theorem standalone_sgd_and_adam_converge_mas_diverges :
    let cfg := decoupledCounterexampleCfg
    let quadGrad : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ w ↦ w
    let w₀ : Fin 1 → ℝ := fun _ ↦ 1
    cfg.IsAdmissible ∧
    Tendsto (fun k ↦ (sgdRollout cfg.toSgd quadGrad k (SgdIterate.init w₀)).weights 0)
      atTop (nhds 0) ∧
    Tendsto (fun k ↦ (paperAdamRollout cfg.toAdam quadGrad k (PaperAdamIterate.init w₀)).weights 0)
      atTop (nhds 0) ∧
    ¬Tendsto
      (fun k ↦
        let s := masRollout cfg quadGrad k (MasIterate.init w₀)
        masStepIncrement cfg s (quadGrad s.step s.weights) 0)
      atTop (nhds 0) := by
  intro cfg quadGrad w₀
  have hcfg : cfg.IsAdmissible := by
    rw [MasHyperparameters.isAdmissible_iff, SgdHyperparameters.isAdmissible_iff,
      PaperAdamHyperparameters.isAdmissible_iff]
    dsimp [cfg, decoupledCounterexampleCfg]
    norm_num
  have hsgd :
      Tendsto (fun k ↦ (sgdRollout cfg.toSgd quadGrad k (SgdIterate.init w₀)).weights 0)
        atTop (nhds 0) := by
    have hsucc :
        (fun k ↦ (sgdRollout cfg.toSgd quadGrad (k + 1) (SgdIterate.init w₀)).weights 0) =
        fun _ ↦ (0 : ℝ) := by
      ext k
      rw [sgdRollout_succ]
      simp [cfg, decoupledCounterexampleCfg, quadGrad, sgdStep_weights, sgdDirection_def,
        weightDecayGrad_def]
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    rw [hsucc]
    exact tendsto_const_nhds
  have hadam :
      Tendsto
        (fun k ↦ (paperAdamRollout cfg.toAdam quadGrad k (PaperAdamIterate.init w₀)).weights 0)
        atTop (nhds 0) := by
    have hx_inv :
        ∀ k : ℕ,
          0 < (paperAdamRollout cfg.toAdam quadGrad k (PaperAdamIterate.init w₀)).weights 0 ∧
          (paperAdamRollout cfg.toAdam quadGrad k (PaperAdamIterate.init w₀)).weights 0 ≤
            1 / ((k : ℝ) + 1) := by
      intro k
      induction k with
      | zero =>
        dsimp [w₀]
        norm_num
      | succ k ih =>
        rw [paperAdamRollout_succ]
        set st := paperAdamRollout cfg.toAdam quadGrad k (PaperAdamIterate.init w₀)
        rcases ih with ⟨hpos, hle⟩
        have hstep :
            (paperAdamStep cfg.toAdam st (quadGrad st.step st.weights)).weights 0 =
              (st.weights 0) ^ 2 / (st.weights 0 + 1) := by
          suffices st.weights 0 - st.weights 0 / (|st.weights 0| + 1) =
              st.weights 0 ^ 2 / (st.weights 0 + 1) by
            dsimp [cfg, decoupledCounterexampleCfg, quadGrad]
            simpa [paperAdamLearningRate_def, paperAdamDirection_def,
              paperAdamFirstMomentNext_def, paperAdamMaxSecondMomentNext_def,
              paperAdamSecondMomentNext_def, weightDecayGrad_def, Real.sqrt_sq_eq_abs] using this
          rw [abs_of_pos hpos]
          have hden : st.weights 0 + 1 ≠ 0 := by linarith
          field_simp [hden]
          ring
        rw [hstep]
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have hk1 : st.weights 0 * ((k : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
        have hx1 : st.weights 0 ≤ 1 := by nlinarith
        push_cast
        nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ le_of_lt (hx_inv k).1)
      (fun k ↦ (hx_inv k).2)
  have hmas :
      ¬Tendsto
        (fun k ↦
          let s := masRollout cfg quadGrad k (MasIterate.init w₀)
          masStepIncrement cfg s (quadGrad s.step s.weights) 0)
        atTop (nhds 0) := by
    have hy_ge : ∀ k : ℕ, 1 ≤ |(masRollout cfg quadGrad k (MasIterate.init w₀)).weights 0| := by
      intro k
      induction k with
      | zero =>
        dsimp [w₀]
        norm_num
      | succ k ih =>
        rw [masRollout_succ]
        set st := masRollout cfg quadGrad k (MasIterate.init w₀)
        have hstep :
            (masStep cfg st (quadGrad st.step st.weights)).weights 0 =
              -(st.weights 0 * (1 + 2 / (|st.weights 0| + 1))) := by
          suffices st.weights 0 - (1 + 1) * (st.weights 0 + st.weights 0 / (|st.weights 0| + 1)) =
              -(st.weights 0 * (1 + 2 / (|st.weights 0| + 1))) by
            dsimp [cfg, decoupledCounterexampleCfg, quadGrad]
            simpa [masStepIncrement_def, masLearningRate_def, masMergedDirection_def,
              sgdDirection_def, paperAdamLearningRate_def, paperAdamDirection_def,
              paperAdamFirstMomentNext_def, paperAdamMaxSecondMomentNext_def,
              paperAdamSecondMomentNext_def, weightDecayGrad_def, Real.sqrt_sq_eq_abs] using this
          have hden : |st.weights 0| + 1 ≠ 0 := by positivity
          field_simp [hden]
          ring
        rw [hstep, abs_neg, abs_mul]
        have hpos : 0 ≤ 2 / (|st.weights 0| + 1) := by positivity
        rw [abs_of_nonneg (a := 1 + 2 / (|st.weights 0| + 1)) (by linarith)]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ |st.weights 0| * (1 + 2 / (|st.weights 0| + 1)) :=
            mul_le_mul ih (by linarith) zero_le_one (le_trans zero_le_one ih)
    intro h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    dsimp only at hdist
    set st := masRollout cfg quadGrad N (MasIterate.init w₀)
    have hinc_eq :
        masStepIncrement cfg st (quadGrad st.step st.weights) 0 =
          2 * st.weights 0 * (1 + 1 / (|st.weights 0| + 1)) := by
      suffices (1 + 1) * (st.weights 0 + st.weights 0 / (|st.weights 0| + 1)) =
          2 * st.weights 0 * (1 + 1 / (|st.weights 0| + 1)) by
        dsimp [cfg, decoupledCounterexampleCfg, quadGrad]
        simpa [masStepIncrement_def, masLearningRate_def, masMergedDirection_def,
          sgdDirection_def, paperAdamLearningRate_def, paperAdamDirection_def,
          paperAdamFirstMomentNext_def, paperAdamMaxSecondMomentNext_def,
          paperAdamSecondMomentNext_def, weightDecayGrad_def, Real.sqrt_sq_eq_abs] using this
      have hden : |st.weights 0| + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [hinc_eq] at hdist
    have hge2 : 2 ≤ |2 * st.weights 0 * (1 + 1 / (|st.weights 0| + 1))| := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (a := (2 : ℝ)) (by norm_num)]
      have hpos : 0 ≤ 1 / (|st.weights 0| + 1) := by positivity
      rw [abs_of_nonneg (a := 1 + 1 / (|st.weights 0| + 1)) (by linarith)]
      have h1 : 1 ≤ |st.weights 0| * (1 + 1 / (|st.weights 0| + 1)) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ |st.weights 0| * (1 + 1 / (|st.weights 0| + 1)) :=
            mul_le_mul (hy_ge N) (by linarith) zero_le_one (le_trans zero_le_one (hy_ge N))
      linarith
    linarith
  exact ⟨hcfg, hsgd, hadam, hmas⟩

end Papers.arxiv_2011_08042
