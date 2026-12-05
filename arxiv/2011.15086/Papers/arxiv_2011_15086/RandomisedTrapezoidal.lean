module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086, https://arxiv.org/abs/2011.15086. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15086.RandomisedTrapezoidalMartingale

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional-Order $L^p$ Error Bounds for Randomised Trapezoidal Quadrature

This module completes Section 3.2 (`\label{sec:rtr}`, Theorem `\label{thm:random_trap}`) of Yue
Wu, *A randomised trapezoidal quadrature*
(`arXiv:2011.15086v3`), establishing the symmetric midpoint decomposition for $\sigma \in (1, 2)$
and the maximal and terminal $L^p$ error bounds of order $O(h^{1/2 + \sigma})$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15086.rtqMidpointError1`, `rtqMidpointError2`,
  `rtq_symmetric_midpoint_rewrite`, `rtqIncrement_eq_sub_midpointErrors`,
  `rtqMidpointError1_eq_double_integral`, `rtqMidpointError2_eq_double_integral`,
  `norm_rtqMidpointError1_le`, `norm_rtqMidpointError2_le`: symmetric midpoint decomposition
  and double-integral bounds for $\sigma \in (1, 2)$.
* `Papers.arxiv_2011_15086.rtq_sigma_gt_one_sum_bound`: quadratic-sum $L^p$ bound in the
  fractional regime $\sigma \in (1, 2)$.
* `Papers.arxiv_2011_15086.rtqErrorConst`, `randomisedTrapezoidal_max_lp_bound`,
  `stepRandomisedTrapezoidal_max_lp_bound`, `randomisedTrapezoidal_lp_bound`,
  `exists_randomisedTrapezoidal_lp_bound`: main $O(h^{1/2 + \sigma})$ maximal and terminal $L^p$
  error bounds for $g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$ with $\sigma \in [1, 2)$ and
  $p \in [2, \infty)$.

## Source correspondence

* Symmetric midpoint decomposition `\label{eqn:rewrite1}`,
  `\label{eqn:e2 alternative1}` (`main_v3.tex`, Section 3.2):
  `rtq_symmetric_midpoint_rewrite`, `rtqMidpointError1`, `rtqMidpointError2`,
  `rtqMidpointError1_eq_double_integral`, `rtqMidpointError2_eq_double_integral`,
  `rtq_sigma_gt_one_sum_bound`.
* Theorem 3.2 `\label{thm:random_trap}` and `\label{eqn:main bound2}` (`main_v3.tex`, Section 3.2):
  `rtqErrorConst`, `randomisedTrapezoidal_max_lp_bound`, `stepRandomisedTrapezoidal_max_lp_bound`,
  `randomisedTrapezoidal_lp_bound`, `exists_randomisedTrapezoidal_lp_bound`.

## Formalization Notes

* In `main_v3.tex`, the integrand inside the double-integral
  representation of $E_2^{i,i+1}$ is written $\dot{g}(s) - \dot{g}(r)$ rather than
  $\dot{g}(r) - \dot{g}(s)$; the norm estimate is unaffected.
* In `main_v3.tex` (Section 1 & Theorem `\label{thm:random_trap}`), $n \in [N] = \{1, \ldots, N\}$
  requires $N \ge 1$ so that $h_N = T / N > 0$ and $t_N = T$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Function

namespace Papers.arxiv_2011_15086

section SubintervalBounds

/-- Midpoint quadrature error $E_1^{i,i+1} = \int_{t_i}^{t_{i+1}} (g(t) - g(t_{i+1/2}))\,dt$
(`main_v3.tex`). -/
@[expose] def rtqMidpointError1 {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ t in gridNode T N i..gridNode T N (i + 1), (g t - g (gridMidpoint T N i))

theorem rtqMidpointError1_def {d : ℕ} :
    rtqMidpointError1 (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) ↦
      ∫ t in gridNode T N i..gridNode T N (i + 1), (g t - g (gridMidpoint T N i)) := rfl

theorem rtqMidpointError1_apply {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) :
    rtqMidpointError1 g T N i =
      ∫ t in gridNode T N i..gridNode T N (i + 1), (g t - g (gridMidpoint T N i)) := rfl

/-- Randomised midpoint correction $E_2^{i,i+1}(u) = \frac{1}{2} \int_{t_i}^{t_{i+1}}
\bigl(\int_{t_{i+1/2}}^{t_i + u h} g'(s)\,ds +
\int_{t_{i+1/2}}^{t_i + (1 - u) h} g'(s)\,ds\bigr)\,dt$
(`main_v3.tex`). -/
@[expose] def rtqMidpointError2 {d : ℕ} (g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) (u : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • ∫ _t in gridNode T N i..gridNode T N (i + 1),
    ((∫ s in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' s) +
      ∫ s in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' s)

theorem rtqMidpointError2_def {d : ℕ} :
    rtqMidpointError2 (d := d) =
      fun (g' : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) (u : ℝ) ↦
        (1 / 2 : ℝ) • ∫ _t in gridNode T N i..gridNode T N (i + 1),
          ((∫ s in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' s) +
            ∫ s in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' s) := rfl

theorem rtqMidpointError2_apply {d : ℕ} (g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) (u : ℝ) :
    rtqMidpointError2 g' T N i u =
      (1 / 2 : ℝ) • ∫ _t in gridNode T N i..gridNode T N (i + 1),
        ((∫ s in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' s) +
          ∫ s in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' s) := rfl

/-- Symmetric midpoint rewrite (`main_v3.tex`):
$g(t_i + u h) + g(t_i + (1 - u) h) = 2 g(t_{i+1/2}) + \int_{t_{i+1/2}}^{t_i + u h} g'(s)\,ds +
\int_{t_{i+1/2}}^{t_i + (1 - u) h} g'(s)\,ds$. -/
theorem rtq_symmetric_midpoint_rewrite {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    g (gridNode T N i + u * gridStep T N) + g (gridNode T N i + (1 - u) * gridStep T N) =
      (2 : ℝ) • g (gridMidpoint T N i) +
        (∫ s in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' s) +
        ∫ s in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' s := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hm := gridMidpoint_mem_Icc hreg.T_pos.le hN0 hi
  have hu1 := gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN0 hi hu
  have hu1_sub : (1 - u) ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hu2 := gridNode_add_step_mul_mem_Icc_interval hreg.T_pos.le hN0 hi hu1_sub
  have h1 : g (gridNode T N i + u * gridStep T N) =
      g (gridMidpoint T N i) +
        ∫ s in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' s := by
    rw [← hreg.fundamental_thm hm hu1]; abel
  have h2 : g (gridNode T N i + (1 - u) * gridStep T N) =
      g (gridMidpoint T N i) +
        ∫ s in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' s := by
    rw [← hreg.fundamental_thm hm hu2]; abel
  rw [h1, h2, two_smul]
  abel

/-- Decomposition $\xi_i(\omega) = E_1^{i,i+1} - E_2^{i,i+1}(\tau_i(\omega))$ when
$\tau_i(\omega) \in [0, 1]$. -/
theorem rtqIncrement_eq_sub_midpointErrors {d : ℕ} {Ω : Type*}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N i : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N) {ω : Ω} (hω : τ i ω ∈ Set.Icc 0 1) :
    rtqIncrement g T N τ i ω =
      rtqMidpointError1 g T N i - rtqMidpointError2 g' T N i (τ i ω) := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have hg_int : IntervalIntegrable g volume (gridNode T N i) (gridNode T N (i + 1)) :=
    (hreg.continuousOn.mono (Set.Icc_subset_Icc
      (gridNode_mem_Icc hreg.T_pos.le hN0 hi.le).1
      (gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hi)).2)).intervalIntegrable_of_Icc
      hstep_le
  rw [rtqIncrement_apply, rtqMidpointError1_apply, rtqMidpointError2_apply,
    rtq_symmetric_midpoint_rewrite hreg hi hω,
    intervalIntegral.integral_sub hg_int intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, gridNode_succ_sub]
  module

/-- Double-integral symmetry representation of $E_1^{i,i+1}$ (`main_v3.tex`). -/
theorem rtqMidpointError1_eq_double_integral {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N) :
    rtqMidpointError1 g T N i =
      (gridStep T N)⁻¹ • ∫ t in gridNode T N i..gridNode T N (i + 1),
        ∫ s in gridNode T N i..gridNode T N (i + 1),
          ∫ _r in gridMidpoint T N i..t, (g' _r - g' s) := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hi)
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have ha0 := gridNode_mem_Icc hreg.T_pos.le hN0 hi.le
  have hb0 := gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hi)
  have hm0 := gridMidpoint_mem_Icc hreg.T_pos.le hN0 hi
  have hg'_int : IntervalIntegrable g' volume (gridNode T N i) (gridNode T N (i + 1)) :=
    hreg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
      exact Set.Icc_subset_Icc ha0.1 hb0.2)
  have hinner : ∀ t ∈ Set.uIcc (gridNode T N i) (gridNode T N (i + 1)),
      ∫ s in gridNode T N i..gridNode T N (i + 1),
        ∫ _r in gridMidpoint T N i..t, (g' _r - g' s) =
      gridStep T N • (g t - g (gridMidpoint T N i)) -
        (t - gridMidpoint T N i) • ∫ s in gridNode T N i..gridNode T N (i + 1), g' s := by
    intro t ht
    rw [Set.uIcc_of_le hstep_le] at ht
    have ht0 : t ∈ Set.Icc 0 T := ⟨ha0.1.trans ht.1, ht.2.trans hb0.2⟩
    have hr_int : IntervalIntegrable g' volume (gridMidpoint T N i) t :=
      hg'_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hstep_le]; exact gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i)
        (by rw [Set.uIcc_of_le hstep_le]; exact ht))
    have hconst : ∀ s : ℝ, ∫ _r in gridMidpoint T N i..t, (g' _r - g' s) =
        (g t - g (gridMidpoint T N i)) - (t - gridMidpoint T N i) • g' s := fun s ↦ by
      rw [intervalIntegral.integral_sub hr_int intervalIntegrable_const,
        hreg.fundamental_thm hm0 ht0]
      simp
    simp_rw [hconst]
    rw [intervalIntegral.integral_sub
        (f := fun _s ↦ g t - g (gridMidpoint T N i))
        (g := fun s ↦ (t - gridMidpoint T N i) • g' s)
        intervalIntegrable_const (hg'_int.smul (t - gridMidpoint T N i)),
      intervalIntegral.integral_const, gridNode_succ_sub,
      intervalIntegral.integral_smul (t - gridMidpoint T N i) g']
  have hid_int :
      IntervalIntegrable (fun t : ℝ ↦ t) volume (gridNode T N i) (gridNode T N (i + 1)) :=
    (continuous_id : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _
  have h1_int : IntervalIntegrable g volume (gridNode T N i) (gridNode T N (i + 1)) :=
    (hreg.continuousOn.mono (Set.Icc_subset_Icc ha0.1 hb0.2)).intervalIntegrable_of_Icc hstep_le
  have hterm2_int : IntervalIntegrable
      (fun t : ℝ ↦ (t - gridMidpoint T N i) • ∫ s in gridNode T N i..gridNode T N (i + 1), g' s)
      volume (gridNode T N i) (gridNode T N (i + 1)) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (t - gridMidpoint T N i) •
        ∫ s in gridNode T N i..gridNode T N (i + 1), g' s).intervalIntegrable _ _
  rw [rtqMidpointError1_apply, intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub
      (f := fun t ↦ gridStep T N • (g t - g (gridMidpoint T N i)))
      (g := fun t ↦ (t - gridMidpoint T N i) • ∫ s in gridNode T N i..gridNode T N (i + 1), g' s)
      ((h1_int.sub intervalIntegrable_const).smul (gridStep T N)) hterm2_int,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul_const]
  have hzero : ∫ t in gridNode T N i..gridNode T N (i + 1), (t - gridMidpoint T N i) = 0 := by
    rw [intervalIntegral.integral_sub hid_int intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul, gridMidpoint_apply]
    ring
  rw [hzero, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]

/-- Double-integral symmetry representation of $E_2^{i,i+1}(u)$ (`main_v3.tex`). -/
theorem rtqMidpointError2_eq_double_integral {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    rtqMidpointError2 g' T N i u =
      (2 * gridStep T N)⁻¹ • ∫ _t in gridNode T N i..gridNode T N (i + 1),
        ∫ s in gridNode T N i..gridNode T N (i + 1),
          ((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
            ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
              (g' _r - g' s)) := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hi)
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have ha0 := gridNode_mem_Icc hreg.T_pos.le hN0 hi.le
  have hb0 := gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hi)
  have hu1 := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu
  have hu1_sub : (1 - u) ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hu2 := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu1_sub
  have hg'_int : IntervalIntegrable g' volume (gridNode T N i) (gridNode T N (i + 1)) :=
    hreg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
      exact Set.Icc_subset_Icc ha0.1 hb0.2)
  have hr1 : IntervalIntegrable g' volume
      (gridMidpoint T N i) (gridNode T N i + u * gridStep T N) :=
    hg'_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hstep_le]; exact gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i)
      (by rw [Set.uIcc_of_le hstep_le]; exact hu1))
  have hr2 : IntervalIntegrable g' volume
      (gridMidpoint T N i) (gridNode T N i + (1 - u) * gridStep T N) :=
    hg'_int.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hstep_le]; exact gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i)
      (by rw [Set.uIcc_of_le hstep_le]; exact hu2))
  have hs_id : ∀ s : ℝ,
      (∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
        (∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), (g' _r - g' s)) =
      (∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' _r) +
        (∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' _r) := fun s ↦ by
    rw [intervalIntegral.integral_sub hr1 intervalIntegrable_const,
      intervalIntegral.integral_sub hr2 intervalIntegrable_const]
    simp only [intervalIntegral.integral_const]
    have h0 : (gridNode T N i + u * gridStep T N - gridMidpoint T N i) +
        (gridNode T N i + (1 - u) * gridStep T N - gridMidpoint T N i) = 0 := by
      rw [gridMidpoint_eq_add_half_step]; ring
    have hcancel :
        ((gridNode T N i + u * gridStep T N - gridMidpoint T N i) +
          (gridNode T N i + (1 - u) * gridStep T N - gridMidpoint T N i)) • g' s = 0 := by
      rw [h0, zero_smul]
    calc ((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' _r) -
            (gridNode T N i + u * gridStep T N - gridMidpoint T N i) • g' s) +
          ((∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' _r) -
            (gridNode T N i + (1 - u) * gridStep T N - gridMidpoint T N i) • g' s) =
        ((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' _r) +
          (∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' _r)) -
        ((gridNode T N i + u * gridStep T N - gridMidpoint T N i) +
          (gridNode T N i + (1 - u) * gridStep T N - gridMidpoint T N i)) • g' s := by
          rw [add_smul]; abel
      _ = (∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' _r) +
            (∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N), g' _r) := by
          rw [hcancel, sub_zero]
  simp_rw [hs_id]
  rw [rtqMidpointError2_apply]
  simp only [intervalIntegral.integral_const, gridNode_succ_sub]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hh.ne']

private theorem norm_integral_deriv_diff_le_double {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N)
    {x : ℝ} (hx : x ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1))) (s : ℝ) :
    ‖∫ r in gridMidpoint T N i..x, (g' r - g' s)‖ ≤
      ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hi).ne'
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have hm := gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i
  have hg'_int : IntervalIntegrable (fun r ↦ g' r - g' s) volume
      (gridNode T N i) (gridNode T N (i + 1)) :=
    (hreg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
      exact Set.Icc_subset_Icc (gridNode_mem_Icc hreg.T_pos.le hN0 hi.le).1
        (gridNode_mem_Icc hreg.T_pos.le hN0 (Nat.succ_le_of_lt hi)).2)).sub
      intervalIntegrable_const
  calc ‖∫ r in gridMidpoint T N i..x, (g' r - g' s)‖ ≤
        |∫ r in gridMidpoint T N i..x, ‖g' r - g' s‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ = ∫ r in Set.uIoc (gridMidpoint T N i) x, ‖g' r - g' s‖ := by
        by_cases hle : gridMidpoint T N i ≤ x
        · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle,
            abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
        · have hge : x ≤ gridMidpoint T N i := le_of_not_ge hle
          rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hge,
            Set.uIoc_of_ge hge,
            abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
    _ ≤ ∫ r in Set.uIoc (gridNode T N i) (gridNode T N (i + 1)), ‖g' r - g' s‖ :=
        MeasureTheory.setIntegral_mono_set hg'_int.norm.def'
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall fun _ hz ↦
            Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc
              (Set.uIcc_subset_uIcc
                (by rw [Set.uIcc_of_le hstep_le]; exact hm)
                (by rw [Set.uIcc_of_le hstep_le]; exact hx)) hz)
    _ = ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        rw [Set.uIoc_of_le hstep_le]
        exact (intervalIntegral.integral_of_le hstep_le).symm

private theorem intervalIntegrable_integral_norm_sub {d : ℕ} {g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b) (hg' : IntervalIntegrable g' volume a b) :
    IntervalIntegrable (fun s ↦ ∫ r in a..b, ‖g' r - g' s‖) volume a b := by
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖g' p.1 - g' p.2‖)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) :=
    ((hg'.aestronglyMeasurable.comp_fst).sub (hg'.aestronglyMeasurable.comp_snd)).norm
  have hmeas : AEStronglyMeasurable (fun s ↦ ∫ r in a..b, ‖g' r - g' s‖)
      (volume.restrict (Set.Ioc a b)) := by
    refine hprod_meas.integral_prod_right'.congr (.of_forall fun s ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [norm_sub_rev]
  have hg'_norm_ioc : IntegrableOn (fun s ↦ ‖g' s‖) (Set.Ioc a b) volume := by
    have h := hg'.norm.def'
    rwa [Set.uIoc_of_le hab] at h
  have hdom : IntegrableOn (fun s ↦ (∫ r in a..b, ‖g' r‖) + (b - a) * ‖g' s‖)
      (Set.Ioc a b) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hg'_norm_ioc.const_mul (b - a))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine hdom.mono' hmeas (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]
  calc ∫ r in a..b, ‖g' r - g' s‖ ≤ ∫ r in a..b, (‖g' r‖ + ‖g' s‖) :=
        intervalIntegral.integral_mono_on hab
          (hg'.sub intervalIntegrable_const).norm
          (hg'.norm.add intervalIntegrable_const)
          fun r _ ↦ norm_sub_le (g' r) (g' s)
    _ = (∫ r in a..b, ‖g' r‖) + (b - a) * ‖g' s‖ := by
        rw [intervalIntegral.integral_add hg'.norm intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]

/-- Pointwise bound $\|E_1^{i,i+1}\| \le \int_{t_i}^{t_{i+1}} \int_{t_i}^{t_{i+1}}
\|g'(r) - g'(s)\|\,dr\,ds$. -/
theorem norm_rtqMidpointError1_le {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N) :
    ‖rtqMidpointError1 g T N i‖ ≤
      ∫ s in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hi)
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have hsub : IntervalIntegrable g' volume (gridNode T N i) (gridNode T N (i + 1)) :=
    hreg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
      exact Set.Icc_subset_Icc
        (gridNode_mem_Icc hreg.T_pos.le (Nat.zero_lt_of_lt hi).ne' hi.le).1
        (gridNode_mem_Icc hreg.T_pos.le (Nat.zero_lt_of_lt hi).ne' (Nat.succ_le_of_lt hi)).2)
  rw [rtqMidpointError1_eq_double_integral hreg hi, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ∫ s in gridNode T N i..gridNode T N (i + 1),
      ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖)
    (a := gridNode T N i) (b := gridNode T N (i + 1)) fun t ht ↦ by
      rw [Set.uIoc_of_le hstep_le] at ht
      have ht_Icc := Set.Ioc_subset_Icc_self ht
      calc ‖∫ s in gridNode T N i..gridNode T N (i + 1),
              ∫ r in gridMidpoint T N i..t, (g' r - g' s)‖ ≤
            ∫ s in gridNode T N i..gridNode T N (i + 1),
              ‖∫ r in gridMidpoint T N i..t, (g' r - g' s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hstep_le
        _ ≤ ∫ s in gridNode T N i..gridNode T N (i + 1),
              ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
            have hmeas : AEStronglyMeasurable
                (fun s ↦ ‖∫ r in gridMidpoint T N i..t, (g' r - g' s)‖)
                (volume.restrict (Set.uIoc (gridNode T N i) (gridNode T N (i + 1)))) := by
              rw [Set.uIoc_of_le hstep_le]
              have huIcc : Set.uIcc (gridMidpoint T N i) t ⊆
                  Set.uIcc (gridNode T N i) (gridNode T N (i + 1)) :=
                Set.uIcc_subset_uIcc
                  (by rw [Set.uIcc_of_le hstep_le]
                      exact gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i)
                  (by rw [Set.uIcc_of_le hstep_le]; exact ht_Icc)
              have hlin : ∀ s, ‖∫ r in gridMidpoint T N i..t, (g' r - g' s)‖ =
                  ‖(∫ r in gridMidpoint T N i..t, g' r) -
                    (t - gridMidpoint T N i) • g' s‖ := fun s ↦ by
                have hr : IntervalIntegrable g' volume (gridMidpoint T N i) t :=
                  hsub.mono_set huIcc
                rw [intervalIntegral.integral_sub hr intervalIntegrable_const]
                simp
              simp_rw [hlin]
              have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
                  ‖(∫ r in gridMidpoint T N i..t, g' r) -
                    (t - gridMidpoint T N i) • v‖ := by fun_prop
              exact hcont.comp_aestronglyMeasurable hsub.aestronglyMeasurable
            have hrhs_int := intervalIntegrable_integral_norm_sub hstep_le hsub
            refine intervalIntegral.integral_mono_on hstep_le
              (hrhs_int.mono_fun hmeas (.of_forall fun s ↦ ?_)) hrhs_int
              fun s _ ↦ norm_integral_deriv_diff_le_double hreg hi ht_Icc s
            dsimp only
            rw [Real.norm_of_nonneg (norm_nonneg _),
              Real.norm_of_nonneg
                (intervalIntegral.integral_nonneg hstep_le fun _ _ ↦ norm_nonneg _)]
            exact norm_integral_deriv_diff_le_double hreg hi ht_Icc s
  rw [abs_of_nonneg (sub_nonneg.mpr hstep_le), gridNode_succ_sub] at hb
  calc (gridStep T N)⁻¹ * ‖∫ t in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridMidpoint T N i..t, (g' r - g' s)‖ ≤
        (gridStep T N)⁻¹ * ((∫ s in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) * gridStep T N) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
    _ = ∫ s in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        rw [mul_comm _ (gridStep T N), ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

/-- Pointwise bound $\|E_2^{i,i+1}(u)\| \le \int_{t_i}^{t_{i+1}} \int_{t_i}^{t_{i+1}}
\|g'(r) - g'(s)\|\,dr\,ds$ for every $u \in [0, 1]$. -/
theorem norm_rtqMidpointError2_le {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N i : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hi : i < N)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ‖rtqMidpointError2 g' T N i u‖ ≤
      ∫ s in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos (Nat.zero_lt_of_lt hi)
  have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
  have hsub : IntervalIntegrable g' volume (gridNode T N i) (gridNode T N (i + 1)) :=
    hreg.intervalIntegrable_deriv.mono_set (by
      rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
      exact Set.Icc_subset_Icc
        (gridNode_mem_Icc hreg.T_pos.le (Nat.zero_lt_of_lt hi).ne' hi.le).1
        (gridNode_mem_Icc hreg.T_pos.le (Nat.zero_lt_of_lt hi).ne' (Nat.succ_le_of_lt hi)).2)
  have hu1 := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu
  have hu1_sub : (1 - u) ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hu2 := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu1_sub
  rw [rtqMidpointError2_eq_double_integral hreg hi hu, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  simp only [intervalIntegral.integral_const, gridNode_succ_sub, norm_smul,
    Real.norm_of_nonneg hh.le]
  have hinner : ‖∫ s in gridNode T N i..gridNode T N (i + 1),
      ((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
        ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
          (g' _r - g' s))‖ ≤
      (2 : ℝ) * ∫ s in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
    calc ‖∫ s in gridNode T N i..gridNode T N (i + 1),
            ((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
              ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                (g' _r - g' s))‖ ≤
          ∫ s in gridNode T N i..gridNode T N (i + 1),
            ‖(∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
              ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                (g' _r - g' s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hstep_le
      _ ≤ ∫ s in gridNode T N i..gridNode T N (i + 1),
            (2 : ℝ) * ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
          have hmeas : AEStronglyMeasurable (fun s ↦
              ‖(∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
                ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                  (g' _r - g' s)‖)
              (volume.restrict (Set.uIoc (gridNode T N i) (gridNode T N (i + 1)))) := by
            rw [Set.uIoc_of_le hstep_le]
            have hlin : ∀ s,
                ‖(∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
                  ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                    (g' _r - g' s)‖ =
                ‖((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' _r) -
                    (gridNode T N i + u * gridStep T N - gridMidpoint T N i) • g' s) +
                  ((∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                      g' _r) -
                    (gridNode T N i + (1 - u) * gridStep T N -
                      gridMidpoint T N i) • g' s)‖ := fun s ↦ by
              have hm := gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i
              have hr1 : IntervalIntegrable g' volume
                  (gridMidpoint T N i) (gridNode T N i + u * gridStep T N) :=
                hsub.mono_set (Set.uIcc_subset_uIcc
                  (by rw [Set.uIcc_of_le hstep_le]; exact hm)
                  (by rw [Set.uIcc_of_le hstep_le]; exact hu1))
              have hr2 : IntervalIntegrable g' volume
                  (gridMidpoint T N i) (gridNode T N i + (1 - u) * gridStep T N) :=
                hsub.mono_set (Set.uIcc_subset_uIcc
                  (by rw [Set.uIcc_of_le hstep_le]; exact hm)
                  (by rw [Set.uIcc_of_le hstep_le]; exact hu2))
              rw [intervalIntegral.integral_sub hr1 intervalIntegrable_const,
                intervalIntegral.integral_sub hr2 intervalIntegrable_const]
              simp
            simp_rw [hlin]
            have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
                ‖((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), g' _r) -
                    (gridNode T N i + u * gridStep T N - gridMidpoint T N i) • v) +
                  ((∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                      g' _r) -
                    (gridNode T N i + (1 - u) * gridStep T N -
                      gridMidpoint T N i) • v)‖ := by fun_prop
            exact hcont.comp_aestronglyMeasurable hsub.aestronglyMeasurable
          have hrhs_int := (intervalIntegrable_integral_norm_sub hstep_le hsub).const_mul 2
          refine intervalIntegral.integral_mono_on hstep_le
            (hrhs_int.mono_fun hmeas (.of_forall fun s ↦ ?_)) hrhs_int fun s _ ↦ ?_
          · dsimp only
            rw [Real.norm_of_nonneg (norm_nonneg _),
              Real.norm_of_nonneg (mul_nonneg zero_le_two
                (intervalIntegral.integral_nonneg hstep_le fun _ _ ↦ norm_nonneg _))]
            have b1 := norm_integral_deriv_diff_le_double hreg hi hu1 s
            have b2 := norm_integral_deriv_diff_le_double hreg hi hu2 s
            linarith [norm_add_le
              (∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s))
              (∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                (g' _r - g' s))]
          · have b1 := norm_integral_deriv_diff_le_double hreg hi hu1 s
            have b2 := norm_integral_deriv_diff_le_double hreg hi hu2 s
            linarith [norm_add_le
              (∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s))
              (∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
                (g' _r - g' s))]
      _ = (2 : ℝ) * ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
          intervalIntegral.integral_const_mul _ _
  calc (2 * gridStep T N)⁻¹ * (gridStep T N * ‖∫ s in gridNode T N i..gridNode T N (i + 1),
          ((∫ _r in gridMidpoint T N i..(gridNode T N i + u * gridStep T N), (g' _r - g' s)) +
            ∫ _r in gridMidpoint T N i..(gridNode T N i + (1 - u) * gridStep T N),
              (g' _r - g' s))‖) ≤
        (2 * gridStep T N)⁻¹ * (gridStep T N * ((2 : ℝ) *
          ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hh.le)
          (inv_nonneg.mpr (by positivity))
    _ = ∫ s in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        field_simp [hh.ne']

/-- Quadratic-sum $L^p$ estimate in the $\sigma \in (1, 2)$ regime (`main_v3.tex`,
lines 286–333). -/
theorem rtq_sigma_gt_one_sum_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hN : 0 < N)
    (hσ : 1 < σ) :
    (∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
      2 * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) * fracSobolevNorm g g' T σ p := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have hp0 : 0 < p := hreg.p_pos
  have hp_gt1 : 1 < p := by linarith [hreg.two_le_p]
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos hN
  let q : ℝ := p / (p - 1)
  have hpq : 1 / p + 1 / q = 1 := by
    have hpm1 : 0 < p - 1 := sub_pos.mpr hp_gt1
    dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring
  have h1q : 1 / q = 1 - 1 / p := by linarith
  let Q : ℕ → Set (ℝ × ℝ) := fun i ↦
    Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
      Set.Ioo (gridNode T N i) (gridNode T N (i + 1))
  let K : ℝ × ℝ → ℝ := fun x ↦ ‖g' x.1 - g' x.2‖ ^ p / |x.1 - x.2| ^ (1 + (σ - 1) * p)
  let S : ℕ → ℝ := fun i ↦ ∫ x in Q i, K x ∂(volume.prod volume)
  have hQ_sub : ∀ i < N, Q i ⊆ Set.Ioo 0 T ×ˢ Set.Ioo 0 T := fun i hi ↦
    Set.prod_mono
      (Set.Ioo_subset_Ioo (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
        (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2)
      (Set.Ioo_subset_Ioo (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
        (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2)
  have hS_nonneg : ∀ i < N, 0 ≤ S i := fun i _ ↦
    integral_nonneg fun _ ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _)
  have hS_sum : ∑ i ∈ Finset.range N, S i ≤ fracSobolevNorm g g' T σ p ^ p := by
    have hdisj : Set.Pairwise (Finset.range N : Set ℕ) (Disjoint on Q) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := gridNode_mono hreg.T_pos.le N (Nat.succ_le_of_lt hlt)
        linarith [hxi.1.2, hxj.1.1]
      · have hle := gridNode_mono hreg.T_pos.le N (Nat.succ_le_of_lt hgt)
        linarith [hxj.1.2, hxi.1.1]
    have hunion : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ Finset.range N →
        ∑ i ∈ s, S i = ∫ x in ⋃ i ∈ s, Q i, K x ∂(volume.prod volume) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        simp only [Finset.coe_insert, Set.insert_subset_iff] at hs
        rw [Finset.sum_insert ha, ih hs.2, Finset.set_biUnion_insert,
          MeasureTheory.setIntegral_union]
        · exact Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj hs.1 (hs.2 hj) (fun h ↦ ha (h ▸ hj))
        · exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
        · exact (hreg.integrableOn_slobodeckij hσ).mono_set (hQ_sub a (Finset.mem_range.mp hs.1))
        · refine (hreg.integrableOn_slobodeckij hσ).mono_set ?_
          exact Set.iUnion₂_subset fun j hj ↦ hQ_sub j (Finset.mem_range.mp (hs.2 hj))
    rw [hunion (Finset.range N) Set.Subset.rfl]
    exact (MeasureTheory.setIntegral_mono_set (hreg.integrableOn_slobodeckij hσ)
      (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _))
      (Filter.Eventually.of_forall (Set.iUnion₂_subset fun i hi ↦
        hQ_sub i (Finset.mem_range.mp hi)))).trans (hreg.slobodeckij_le_fracSobolevNorm_rpow hσ)
  have hterm : ∀ i < N,
      (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p) ≤
        (2 * gridStep T N ^ (σ + (1 - 1 / p))) * S i ^ (1 / p) := by
    intro i hi
    have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
    let D : ℝ := ∫ s in gridNode T N i..gridNode T N (i + 1),
      ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖
    have hD_nn : 0 ≤ D := by
      dsimp only [D]
      exact intervalIntegral.integral_nonneg hstep_le fun _ _ ↦
        intervalIntegral.integral_nonneg hstep_le fun _ _ ↦ norm_nonneg _
    have h_ae : ∀ᵐ ω ∂P, ‖rtqIncrement g T N τ i ω‖ ≤ 2 * D := by
      filter_upwards [hτ.ae_mem_Icc hi] with ω hω
      rw [rtqIncrement_eq_sub_midpointErrors hreg hi hω]
      have b1 := norm_rtqMidpointError1_le hreg hi
      have b2 := norm_rtqMidpointError2_le hreg hi hω
      linarith [norm_sub_le (rtqMidpointError1 g T N i) (rtqMidpointError2 g' T N i (τ i ω))]
    have hint_le : ∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P ≤ (2 * D) ^ p := by
      calc ∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P ≤ ∫ _ω : Ω, (2 * D) ^ p ∂P :=
            integral_mono_ae (integrable_norm_rpow_rtqIncrement hreg hτ hi) (integrable_const _)
              (h_ae.mono fun ω hω ↦ Real.rpow_le_rpow (abs_nonneg _)
                (by simpa [abs_of_nonneg (norm_nonneg _)] using hω) hp0.le)
        _ = (2 * D) ^ p := by simp
    have hrpow_le : (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p) ≤ 2 * D := by
      rw [one_div]
      exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hint_le (by positivity)).trans_eq
        (Real.rpow_rpow_inv (mul_nonneg zero_le_two hD_nn) hp0.ne')
    have hF_meas : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖)
        ((volume.prod volume).restrict (Q i)) := by
      have hm0 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖)
          ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) :=
        ((hreg.intervalIntegrable_deriv.aestronglyMeasurable.comp_fst).sub
          (hreg.intervalIntegrable_deriv.aestronglyMeasurable.comp_snd)).norm
      rw [Measure.prod_restrict] at hm0
      refine hm0.mono_measure (Measure.restrict_mono ?_ le_rfl)
      exact Set.prod_mono
        (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc
          (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
          (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2))
        (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc
          (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
          (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2))
    have hF_p_int : IntegrableOn (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖ ^ p) (Q i)
        (volume.prod volume) := by
      have hexp_pos : 0 < 1 + (σ - 1) * p := by nlinarith [sub_pos.mpr hσ]
      refine ((hreg.integrableOn_slobodeckij hσ).mono_set (hQ_sub i hi) |>.const_mul
        (gridStep T N ^ (1 + (σ - 1) * p))).mono'
        (hF_meas.aemeasurable.pow_const p).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      have hdist : |x.1 - x.2| ≤ gridStep T N := by
        rw [abs_le, ← gridNode_succ_sub T N i]
        exact ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
      by_cases hxeq : x.1 = x.2
      · simp [hxeq, Real.zero_rpow hp0.ne']
      · have habs_pos : 0 < |x.1 - x.2| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
        have hpow_le : |x.1 - x.2| ^ (1 + (σ - 1) * p) ≤ gridStep T N ^ (1 + (σ - 1) * p) :=
          Real.rpow_le_rpow habs_pos.le hdist hexp_pos.le
        calc ‖g' x.1 - g' x.2‖ ^ p =
              |x.1 - x.2| ^ (1 + (σ - 1) * p) * K x := by
              dsimp only [K]; rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos habs_pos _).ne']
          _ ≤ gridStep T N ^ (1 + (σ - 1) * p) * K x :=
              mul_le_mul_of_nonneg_right hpow_le
                (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
                  (Real.rpow_nonneg (abs_nonneg _) _))
    have hD_hold := intervalIntegral_prod_le_rpow (F := fun s r ↦ ‖g' r - g' s‖)
      hstep_le hp_gt1 hpq (fun _ _ ↦ norm_nonneg _)
      (hF_meas.congr (.of_forall fun x ↦ norm_sub_rev _ _))
      (hF_p_int.congr_fun_ae (.of_forall fun x ↦ by simp [norm_sub_rev]))
    rw [gridNode_succ_sub] at hD_hold
    have hprod_le : ∫ x in Q i, ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume) ≤
        gridStep T N ^ (1 + (σ - 1) * p) * S i := by
      have hexp_pos : 0 < 1 + (σ - 1) * p := by nlinarith [sub_pos.mpr hσ]
      calc ∫ x in Q i, ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume) ≤
            ∫ x in Q i, gridStep T N ^ (1 + (σ - 1) * p) * K x ∂(volume.prod volume) := by
            refine MeasureTheory.setIntegral_mono_ae_restrict hF_p_int
              (((hreg.integrableOn_slobodeckij hσ).mono_set (hQ_sub i hi)).const_mul _) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx
            have hdist : |x.1 - x.2| ≤ gridStep T N := by
              rw [abs_le, ← gridNode_succ_sub T N i]
              exact ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
            by_cases hxeq : x.1 = x.2
            · simp [hxeq, K, Real.zero_rpow hp0.ne']
            · have habs_pos : 0 < |x.1 - x.2| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
              calc ‖g' x.1 - g' x.2‖ ^ p = |x.1 - x.2| ^ (1 + (σ - 1) * p) * K x := by
                    dsimp only [K]; rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos habs_pos _).ne']
                _ ≤ gridStep T N ^ (1 + (σ - 1) * p) * K x :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow habs_pos.le hdist hexp_pos.le)
                      (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
                        (Real.rpow_nonneg (abs_nonneg _) _))
        _ = gridStep T N ^ (1 + (σ - 1) * p) * S i := MeasureTheory.integral_const_mul _ _
    have hprod_rpow : (∫ x in Q i, ‖g' x.2 - g' x.1‖ ^ p ∂(volume.prod volume)) ^ (1 / p) ≤
        gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p) := by
      simp_rw [norm_sub_rev]
      calc (∫ x in Q i, ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p) ≤
            (gridStep T N ^ (1 + (σ - 1) * p) * S i) ^ (1 / p) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
              hprod_le (by positivity)
        _ = gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hh.le _) (hS_nonneg i hi),
              ← Real.rpow_mul hh.le,
              show (1 + (σ - 1) * p) * (1 / p) = 1 / p + (σ - 1) by field_simp [hp0.ne']]
    have hD_le : D ≤ gridStep T N ^ (2 / q) * (gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p)) :=
      hD_hold.trans (mul_le_mul_of_nonneg_left hprod_rpow (Real.rpow_nonneg hh.le _))
    calc (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p) ≤ 2 * D := hrpow_le
      _ ≤ 2 * (gridStep T N ^ (2 / q) * (gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p))) :=
          mul_le_mul_of_nonneg_left hD_le zero_le_two
      _ = (2 * gridStep T N ^ (σ + (1 - 1 / p))) * S i ^ (1 / p) := by
          rw [← mul_assoc (gridStep T N ^ (2 / q)), ← Real.rpow_add hh,
            show 2 / q + (1 / p + (σ - 1)) = σ + (1 - 1 / p) by
              rw [show 2 / q = 2 * (1 / q) by ring, h1q]; ring,
            ← mul_assoc (2 : ℝ)]
  have hmeas_i : ∀ i < N, AEStronglyMeasurable (fun ω ↦ ‖rtqIncrement g T N τ i ω‖) P :=
    fun i hi ↦ (((integrable_const (∫ t in gridNode T N i..gridNode T N (i + 1), g t)).sub
      (Integrable.smul (gridStep T N / 2)
        ((integrable_eval_uniform hreg hτ hi).add
          (integrable_eval_one_sub_uniform hreg hτ hi)))).aestronglyMeasurable.congr
      (.of_forall fun ω ↦ (rtqIncrement_apply g T N τ i ω).symm)).norm
  have hmink := rpow_integral_sum_sq_le (a := fun i ω ↦ ‖rtqIncrement g T N τ i ω‖)
    hreg.two_le_p hmeas_i (fun i hi ↦ integrable_norm_rpow_rtqIncrement hreg hτ hi)
  have hsum_term :
      (∑ i ∈ Finset.range N, (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
        (2 * gridStep T N ^ (σ + (1 - 1 / p))) *
          (∑ i ∈ Finset.range N, S i ^ (2 / p)) ^ (1 / 2 : ℝ) := by
    have hsq_le : ∑ i ∈ Finset.range N, (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (2 / p) ≤
        (2 * gridStep T N ^ (σ + (1 - 1 / p))) ^ 2 *
          ∑ i ∈ Finset.range N, S i ^ (2 / p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hsq : ((∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p)) ^ 2 ≤
          (2 * gridStep T N ^ (σ + (1 - 1 / p)) * S i ^ (1 / p)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _),
            abs_of_nonneg (mul_nonneg
              (mul_nonneg zero_le_two (Real.rpow_nonneg hh.le (σ + (1 - 1 / p))))
              (Real.rpow_nonneg (hS_nonneg i hiN) (1 / p)))]
          exact hterm i hiN)
      rw [mul_pow, ← Real.rpow_natCast ((∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (1 / p)) 2,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_natCast (S i ^ (1 / p)) 2, ← Real.rpow_mul (hS_nonneg i hiN),
        show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by norm_num; ring] at hsq
      exact hsq
    calc (∑ i ∈ Finset.range N,
            (∫ ω, |‖rtqIncrement g T N τ i ω‖| ^ p ∂P) ^ (2 / p)) ^ (1 / 2 : ℝ) ≤
          ((2 * gridStep T N ^ (σ + (1 - 1 / p))) ^ 2 *
            ∑ i ∈ Finset.range N, S i ^ (2 / p)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _) hsq_le (by norm_num)
      _ = (2 * gridStep T N ^ (σ + (1 - 1 / p))) *
            (∑ i ∈ Finset.range N, S i ^ (2 / p)) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun i hi ↦
            Real.rpow_nonneg (hS_nonneg i (Finset.mem_range.mp hi)) _),
            ← Real.rpow_natCast (2 * gridStep T N ^ (σ + (1 - 1 / p))) 2,
            ← Real.rpow_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hh.le _)),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hdisc := discrete_holder_subinterval_bound (α := σ) hreg.T_pos
    hh (mul_gridStep_self T hN.ne') hreg.two_le_p (fracSobolevNorm_nonneg g g' T σ p)
    hS_nonneg hS_sum
  calc (∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
        2 * (gridStep T N ^ (σ + (1 - 1 / p)) *
          (∑ i ∈ Finset.range N, S i ^ (2 / p)) ^ (1 / 2 : ℝ)) := by
        simpa only [mul_assoc] using hmink.trans hsum_term
    _ ≤ 2 * (T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) * fracSobolevNorm g g' T σ p) :=
        mul_le_mul_of_nonneg_left hdisc zero_le_two
    _ = 2 * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
          fracSobolevNorm g g' T σ p := by ring

end SubintervalBounds

/-! ### Main $L^p$ error bounds for randomised trapezoidal quadrature -/

section MainTheorem

/-- Explicit strictly positive constant $C_p = 2 C_{\mathrm{BDG}}(p)^{1/p}$ depending only on
$p$ in Theorem `\label{thm:random_trap}`. -/
@[expose] def rtqErrorConst (p : ℝ) : ℝ :=
  2 * MeasureTheory.discreteBdgConst p ^ (1 / p)

theorem rtqErrorConst_def (p : ℝ) :
    rtqErrorConst p = 2 * MeasureTheory.discreteBdgConst p ^ (1 / p) := rfl

theorem rtqErrorConst_pos (p : ℝ) : 0 < rtqErrorConst p := by
  rw [rtqErrorConst_def]
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) (1 / p))

/-- Maximal $L^p$ error bound for the partial randomised trapezoidal quadrature over all
$0 \le n \le N$ (`main_v3.tex`, Section 3.2). -/
theorem randomisedTrapezoidal_max_lp_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N : ℕ}
    {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) :
    (∫ ω, partialSups
        (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
        N ω ^ p ∂P) ^ (1 / p) ≤
      rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
        fracSobolevNorm g g' T σ p := by
  have hp0 : 0 < p := hreg.p_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hlhs : (∫ ω, partialSups
        (fun n ω' ↦ ‖partialIntegral g T 0 n - randomisedTrapezoidal g T 0 τ n ω'‖)
        0 ω ^ p ∂P) ^ (1 / p) = 0 := by
      rw [one_div]
      simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
    have hrhs : rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * gridStep T 0 ^ (1 / 2 + σ) *
        fracSobolevNorm g g' T σ p = 0 := by
      rw [gridStep_apply, Nat.cast_zero, div_zero,
        Real.zero_rpow (by linarith [hreg.one_le_sigma] : (1 / 2 + σ) ≠ 0)]
      ring
    rw [hlhs, hrhs]
  · have hbdg := rtqStoppedError_bdg_bound hreg hτ
    have hbdg_pos : 0 < MeasureTheory.discreteBdgConst p ^ (1 / p) :=
      Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) (1 / p)
    have hsum :
        (∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
          2 * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
            fracSobolevNorm g g' T σ p := by
      rcases eq_or_lt_of_le hreg.one_le_sigma with hσ1 | hσgt
      · have h1 := rtq_sigma_one_sum_bound hreg hτ hN hσ1.symm
        have hrhs_nn : 0 ≤ T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
            fracSobolevNorm g g' T σ p :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hreg.T_pos.le _)
            (Real.rpow_nonneg (gridStep_nonneg hreg.T_pos.le N) _))
            (fracSobolevNorm_nonneg g g' T σ p)
        linarith
      · exact rtq_sigma_gt_one_sum_bound hreg hτ hN hσgt
    calc (∫ ω, partialSups
            (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
            N ω ^ p ∂P) ^ (1 / p) ≤
          MeasureTheory.discreteBdgConst p ^ (1 / p) *
            (∫ ω, (∑ i ∈ Finset.range N, ‖rtqIncrement g T N τ i ω‖ ^ 2) ^ (p / 2) ∂P) ^ (1 / p) :=
          hbdg
      _ ≤ MeasureTheory.discreteBdgConst p ^ (1 / p) *
            (2 * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
              fracSobolevNorm g g' T σ p) :=
          mul_le_mul_of_nonneg_left hsum hbdg_pos.le
      _ = rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
            fracSobolevNorm g g' T σ p := by
          rw [rtqErrorConst_def]; ring

/-- Step-parameterized maximal $L^p$ error bound for arbitrary step size $0 < h$ and
$n \le N$ with $n h \le T$. -/
theorem stepRandomisedTrapezoidal_max_lp_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p h : ℝ} {N n : ℕ}
    {τ : ℕ → Ω → ℝ} (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ)
    (hnN : n ≤ N) (hh : 0 < h) (hnh : (n : ℝ) * h ≤ T) :
    (∫ ω, partialSups
        (fun k ω' ↦ ‖stepPartialIntegral g h k - stepRandomisedTrapezoidal g h τ k ω'‖)
        n ω ^ p ∂P) ^ (1 / p) ≤
      rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + σ) *
        fracSobolevNorm g g' T σ p := by
  have hp0 : 0 < p := hreg.p_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hlhs : (∫ ω, partialSups
        (fun k ω' ↦ ‖stepPartialIntegral g h k - stepRandomisedTrapezoidal g h τ k ω'‖)
        0 ω ^ p ∂P) ^ (1 / p) = 0 := by
      rw [one_div]
      simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
    rw [hlhs]
    exact mul_nonneg (mul_nonneg (mul_nonneg (rtqErrorConst_pos p).le
      (Real.rpow_nonneg hreg.T_pos.le _)) (Real.rpow_nonneg hh.le _))
      (fracSobolevNorm_nonneg g g' T σ p)
  · have hT'0 : 0 < (n : ℝ) * h := mul_pos (Nat.cast_pos.mpr hn0) hh
    obtain ⟨hreg', hnorm'⟩ := hreg.restrict hT'0 hnh
    have hstep : gridStep ((n : ℝ) * h) n = h := by
      rw [gridStep_apply, mul_div_cancel_left₀ h (Nat.cast_ne_zero.mpr hn0.ne')]
    have hmax := randomisedTrapezoidal_max_lp_bound hreg' (hτ.mono hnN)
    rw [hstep] at hmax
    have hT_mono : ((n : ℝ) * h) ^ ((p - 2) / (2 * p)) ≤ T ^ ((p - 2) / (2 * p)) :=
      Real.rpow_le_rpow hT'0.le hnh (div_nonneg (sub_nonneg.mpr hreg.two_le_p) (by positivity))
    have hcongr :
        (∫ ω, partialSups
            (fun k ω' ↦ ‖stepPartialIntegral g h k - stepRandomisedTrapezoidal g h τ k ω'‖)
            n ω ^ p ∂P) ^ (1 / p) =
          (∫ ω, partialSups
            (fun k ω' ↦ ‖partialIntegral g ((n : ℝ) * h) n k -
              randomisedTrapezoidal g ((n : ℝ) * h) n τ k ω'‖)
            n ω ^ p ∂P) ^ (1 / p) := by
      congr 2; ext ω
      simp only [Pi.partialSups_apply, partialSups_apply,
        partialIntegral_eq_stepPartialIntegral,
        randomisedTrapezoidal_eq_stepRandomisedTrapezoidal, hstep]
    rw [hcongr]
    calc (∫ ω, partialSups
            (fun k ω' ↦ ‖partialIntegral g ((n : ℝ) * h) n k -
              randomisedTrapezoidal g ((n : ℝ) * h) n τ k ω'‖)
            n ω ^ p ∂P) ^ (1 / p) ≤
          rtqErrorConst p * ((n : ℝ) * h) ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + σ) *
            fracSobolevNorm g g' ((n : ℝ) * h) σ p := hmax
      _ ≤ rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + σ) *
            fracSobolevNorm g g' T σ p := by
          have h1 : rtqErrorConst p * ((n : ℝ) * h) ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + σ) ≤
              rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * h ^ (1 / 2 + σ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT_mono (rtqErrorConst_pos p).le)
              (Real.rpow_nonneg hh.le _)
          exact mul_le_mul h1 hnorm' (fracSobolevNorm_nonneg _ _ _ _ _)
            (mul_nonneg (mul_nonneg (rtqErrorConst_pos p).le (Real.rpow_nonneg hreg.T_pos.le _))
              (Real.rpow_nonneg hh.le _))

/-- **$L^p$ error bound for randomised trapezoidal quadrature** (`main_v3.tex`, Theorem
`\label{thm:random_trap}`): for $g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$
with $\sigma \in [1, 2)$, $p \in [2, \infty)$, and $N \ge 1$,
$\|I[g] - RQ_h^{\tau,N}[g]\|_{L^p(\Omega; \mathbb{R}^d)} \le
C_p T^{(p-2)/(2p)} h_N^{1/2 + \sigma} \|g\|_{W^{\sigma,p}(0, T; \mathbb{R}^d)}$. -/
theorem randomisedTrapezoidal_lp_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hτ : IsIIDUniformUnit P N τ) (hN : 0 < N) :
    (∫ ω, ‖exactIntegral g T - randomisedTrapezoidal g T N τ N ω‖ ^ p ∂P) ^ (1 / p) ≤
      rtqErrorConst p * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
        fracSobolevNorm g g' T σ p := by
  have _ : IsProbabilityMeasure P := hτ.iIndepFun.isProbabilityMeasure
  have hp0 : 0 < p := hreg.p_pos
  have hmax := randomisedTrapezoidal_max_lp_bound hreg hτ
  have hsup_int : Integrable (fun ω ↦ partialSups
      (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
      N ω ^ p) P := by
    have h_each : ∀ n ≤ N, MemLp
        (fun ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
        (ENNReal.ofReal p) P := fun n hn ↦
      ((memLp_const (partialIntegral g T N n)).sub (randomisedTrapezoidal_memLp hreg hτ hn)).norm
    have h_sup_mem : MemLp (partialSups
        (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖) N)
        (ENNReal.ofReal p) P := by
      suffices ∀ m ≤ N, MemLp (partialSups
          (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖) m)
          (ENNReal.ofReal p) P from this N le_rfl
      intro m hm
      induction m with
      | zero =>
        simp only [partialSups_zero]
        exact h_each 0 (Nat.zero_le N)
      | succ k ih =>
        change MemLp (partialSups
          (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
          (Order.succ k)) (ENNReal.ofReal p) P
        rw [partialSups_succ]
        exact (ih (Nat.le_of_succ_le hm)).sup (h_each (k + 1) hm)
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have h_rpow := (integrable_norm_rpow_iff h_sup_mem.aestronglyMeasurable hp_ne0
      ENNReal.ofReal_ne_top).mpr h_sup_mem
    rw [ENNReal.toReal_ofReal hp0.le] at h_rpow
    refine h_rpow.congr (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ partialSups
        (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖) N ω := by
      rw [Pi.partialSups_apply]
      exact (norm_nonneg _).trans
        (le_partialSups_of_le
          (fun n ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω‖)
          (Nat.zero_le N))
    exact congrArg (· ^ p) (Real.norm_of_nonneg hnn)
  have hterm_int : Integrable
      (fun ω ↦ ‖exactIntegral g T - randomisedTrapezoidal g T N τ N ω‖ ^ p) P := by
    have hmem := ((memLp_const (exactIntegral g T)).sub
      (randomisedTrapezoidal_memLp hreg hτ le_rfl)).norm
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have h_rpow := (integrable_norm_rpow_iff hmem.aestronglyMeasurable hp_ne0
      ENNReal.ofReal_ne_top).mpr hmem
    rw [ENNReal.toReal_ofReal hp0.le] at h_rpow
    refine h_rpow.congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.sub_apply, Real.norm_of_nonneg (norm_nonneg _)]
  have hmono : ∫ ω, ‖exactIntegral g T - randomisedTrapezoidal g T N τ N ω‖ ^ p ∂P ≤
      ∫ ω, partialSups
        (fun n ω' ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω'‖)
        N ω ^ p ∂P := by
    refine integral_mono hterm_int hsup_int fun ω ↦ ?_
    rw [← partialIntegral_self (g := g) (T := T) hN.ne', Pi.partialSups_apply]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (le_partialSups_of_le
        (fun n ↦ ‖partialIntegral g T N n - randomisedTrapezoidal g T N τ n ω‖)
        le_rfl) hp0.le
  have hrpow_mono := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hmono (by positivity : 0 ≤ 1 / p)
  exact hrpow_mono.trans hmax

/-- Existential formulation of Theorem `\label{thm:random_trap}`,
exhibiting a strictly positive constant $C_p$ depending solely on $p$. -/
theorem exists_randomisedTrapezoidal_lp_bound (p : ℝ) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ : ℝ} {N : ℕ} {τ : ℕ → Ω → ℝ},
        HasFracSobolevReg g g' T σ p → IsIIDUniformUnit P N τ → 0 < N →
          (∫ ω, ‖exactIntegral g T - randomisedTrapezoidal g T N τ N ω‖ ^ p ∂P) ^ (1 / p) ≤
            C_p * |T| ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
              fracSobolevNorm g g' T σ p := by
  refine ⟨rtqErrorConst p, rtqErrorConst_pos p, fun hreg hτ hN ↦ ?_⟩
  rw [abs_of_pos hreg.T_pos]
  exact randomisedTrapezoidal_lp_bound hreg hτ hN

/-- Deterministic subinterval upper bounds $M_i \ge 0$ ($0 \le i < N$) for the increments
$\xi_i(\omega)$ whenever $\tau_i(\omega) \in [0, 1]$, satisfying
$\bigl(\sum_{i=0}^{N-1} M_i^2\bigr)^{1/2} \le 2 T^{(p-2)/(2p)} h_N^{1/2 + \sigma}
\|g\|_{W^{\sigma,p}(0, T; \mathbb{R}^d)}$. Used in Hoeffding's inequality for almost-sure
convergence (`main_v3.tex`, Theorem `\label{thm:as convergence}`). -/
theorem exists_det_bound_rtqIncrement {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)}
    {T σ p : ℝ} {N : ℕ} (hreg : HasFracSobolevReg g g' T σ p) (hN : 0 < N) :
    ∃ M : ℕ → ℝ,
      (∀ i < N, 0 ≤ M i) ∧
      (∀ {Ω : Type*} {τ : ℕ → Ω → ℝ} (i : ℕ), i < N → ∀ ω, τ i ω ∈ Set.Icc 0 1 →
        ‖rtqIncrement g T N τ i ω‖ ≤ M i) ∧
      (∑ i ∈ Finset.range N, M i ^ 2) ^ (1 / 2 : ℝ) ≤
        2 * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
          fracSobolevNorm g g' T σ p := by
  have hp0 : 0 < p := hreg.p_pos
  have hp_gt1 : 1 < p := by linarith [hreg.two_le_p]
  have hh : 0 < gridStep T N := gridStep_pos hreg.T_pos hN
  let q : ℝ := p / (p - 1)
  have hpq : 1 / p + 1 / q = 1 := by
    have hpm1 : 0 < p - 1 := sub_pos.mpr hp_gt1
    dsimp only [q]; field_simp [hp0.ne', hpm1.ne']; ring
  have h1q : 1 / q = 1 - 1 / p := by linarith
  rcases eq_or_lt_of_le hreg.one_le_sigma with hσ1 | hσgt
  · refine ⟨fun i ↦ gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖, ?_, ?_, ?_⟩
    · intro i _
      exact mul_nonneg hh.le
        (intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
          fun _ _ ↦ norm_nonneg _)
    · intro Ω τ i hi ω hω
      have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
      have ha0 := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le
      have hb0 := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)
      have hg_int : IntervalIntegrable g volume (gridNode T N i) (gridNode T N (i + 1)) :=
        (hreg.continuousOn.mono (Set.Icc_subset_Icc ha0.1 hb0.2)).intervalIntegrable_of_Icc
          hstep_le
      have hg'_int : IntervalIntegrable g' volume (gridNode T N i) (gridNode T N (i + 1)) :=
        hreg.intervalIntegrable_deriv.mono_set (by
          rw [Set.uIcc_of_le hstep_le, Set.uIcc_of_le hreg.T_pos.le]
          exact Set.Icc_subset_Icc ha0.1 hb0.2)
      have heval : ∀ {u : ℝ}, u ∈ Set.Icc 0 1 →
          ‖∫ t in gridNode T N i..gridNode T N (i + 1),
            (g t - g (gridNode T N i + u * gridStep T N))‖ ≤
          gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
        intro u hu
        have hu_sub := gridNode_add_step_mul_mem_Icc hreg.T_pos.le N i hu
        have hu0 : gridNode T N i + u * gridStep T N ∈ Set.Icc 0 T :=
          ⟨ha0.1.trans hu_sub.1, hu_sub.2.trans hb0.2⟩
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ g t - g (gridNode T N i + u * gridStep T N))
          (C := ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖)
          (a := gridNode T N i) (b := gridNode T N (i + 1)) fun t ht ↦ by
            rw [Set.uIoc_of_le hstep_le] at ht
            have ht_Icc := Set.Ioc_subset_Icc_self ht
            have ht0 : t ∈ Set.Icc 0 T := ⟨ha0.1.trans ht_Icc.1, ht_Icc.2.trans hb0.2⟩
            rw [hreg.fundamental_thm hu0 ht0]
            calc ‖∫ s in (gridNode T N i + u * gridStep T N)..t, g' s‖ ≤
                  |∫ s in (gridNode T N i + u * gridStep T N)..t, ‖g' s‖| :=
                  intervalIntegral.norm_integral_le_abs_integral_norm
              _ = ∫ s in Set.uIoc (gridNode T N i + u * gridStep T N) t, ‖g' s‖ := by
                  by_cases hle : gridNode T N i + u * gridStep T N ≤ t
                  · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle,
                      abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
                  · have hge : t ≤ gridNode T N i + u * gridStep T N := le_of_not_ge hle
                    rw [intervalIntegral.integral_symm, abs_neg,
                      intervalIntegral.integral_of_le hge, Set.uIoc_of_ge hge,
                      abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
              _ ≤ ∫ s in Set.uIoc (gridNode T N i) (gridNode T N (i + 1)), ‖g' s‖ :=
                  MeasureTheory.setIntegral_mono_set hg'_int.norm.def'
                    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                    (Filter.Eventually.of_forall fun _ hx ↦
                      Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc
                        (Set.uIcc_subset_uIcc
                          (by rw [Set.uIcc_of_le hstep_le]; exact hu_sub)
                          (by rw [Set.uIcc_of_le hstep_le]; exact ht_Icc)) hx)
              _ = ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
                  rw [Set.uIoc_of_le hstep_le]
                  exact (intervalIntegral.integral_of_le hstep_le).symm
        rwa [abs_of_nonneg (sub_nonneg.mpr hstep_le), gridNode_succ_sub,
          mul_comm (∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) (gridStep T N)] at hb
      have hsplit : rtqIncrement g T N τ i ω =
          ((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
            (g t - g (gridNode T N i + τ i ω * gridStep T N))) +
          ((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
            (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N))) := by
        rw [rtqIncrement_apply,
          intervalIntegral.integral_sub hg_int intervalIntegrable_const,
          intervalIntegral.integral_sub hg_int intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, gridNode_succ_sub]
        module
      rw [hsplit]
      have hb1 := heval hω
      have hb2 := heval ⟨sub_nonneg.mpr hω.2, sub_le_self 1 hω.1⟩
      calc ‖((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
              (g t - g (gridNode T N i + τ i ω * gridStep T N))) +
            ((1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
              (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N)))‖ ≤
            ‖(1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
              (g t - g (gridNode T N i + τ i ω * gridStep T N))‖ +
            ‖(1 / 2 : ℝ) • ∫ t in gridNode T N i..gridNode T N (i + 1),
              (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N))‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖∫ t in gridNode T N i..gridNode T N (i + 1),
              (g t - g (gridNode T N i + τ i ω * gridStep T N))‖ +
            (1 / 2 : ℝ) * ‖∫ t in gridNode T N i..gridNode T N (i + 1),
              (g t - g (gridNode T N i + (1 - τ i ω) * gridStep T N))‖ := by
            simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by linarith
    · let J : ℕ → ℝ := fun i ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ ^ p
      have hJ_nn : ∀ i < N, 0 ≤ J i := fun i _ ↦
        intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have hJ_sum : ∑ i ∈ Finset.range N, J i ≤ fracSobolevNorm g g' T σ p ^ p := by
        have hsplit : ∀ k ≤ N, ∑ i ∈ Finset.range k, J i =
            ∫ s in (0 : ℝ)..gridNode T N k, ‖g' s‖ ^ p := by
          intro k hk
          induction k with
          | zero => simp
          | succ m ih =>
            have hmN : m < N := Nat.lt_of_succ_le hk
            have h1 : IntervalIntegrable (fun s ↦ ‖g' s‖ ^ p) volume 0 (gridNode T N m) := by
              rw [← gridNode_zero T N]
              exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
                (gridNode_mono hreg.T_pos.le N (Nat.zero_le m))).mpr
                (hreg.integrableOn_deriv_rpow.mono_set (by
                  rw [gridNode_zero]
                  exact Set.Ioo_subset_Ioo_right
                    (gridNode_mem_Icc hreg.T_pos.le hN.ne' hmN.le).2))
            have h2 : IntervalIntegrable (fun s ↦ ‖g' s‖ ^ p) volume
                (gridNode T N m) (gridNode T N (m + 1)) :=
              (intervalIntegrable_iff_integrableOn_Ioo_of_le
                (gridNode_le_succ hreg.T_pos.le N m)).mpr
                (hreg.integrableOn_deriv_rpow.mono_set (Set.Ioo_subset_Ioo
                  (gridNode_mem_Icc hreg.T_pos.le hN.ne' hmN.le).1
                  (gridNode_mem_Icc hreg.T_pos.le hN.ne' hk).2))
            rw [Finset.sum_range_succ, ih hmN.le]
            exact intervalIntegral.integral_add_adjacent_intervals h1 h2
        rw [hsplit N le_rfl, gridNode_self T hN.ne', intervalIntegral.integral_of_le hreg.T_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact hreg.rpow_deriv_le_fracSobolevNorm_rpow
      have hterm : ∀ i < N,
          gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ ≤
            gridStep T N ^ (1 + (1 - 1 / p)) * J i ^ (1 / p) := by
        intro i hi
        have hg'_meas : AEStronglyMeasurable (fun s ↦ ‖g' s‖)
            (volume.restrict (Set.Ioc (gridNode T N i) (gridNode T N (i + 1)))) :=
          (hreg.intervalIntegrable_deriv.mono_set (by
            rw [Set.uIcc_of_le (gridNode_le_succ hreg.T_pos.le N i),
              Set.uIcc_of_le hreg.T_pos.le]
            exact Set.Icc_subset_Icc (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
              (gridNode_mem_Icc hreg.T_pos.le hN.ne'
                (Nat.succ_le_of_lt hi)).2)).aestronglyMeasurable.norm
        have hg'_p_int : IntegrableOn (fun s ↦ ‖‖g' s‖‖ ^ p)
            (Set.Ioc (gridNode T N i) (gridNode T N (i + 1))) volume := by
          simp_rw [norm_norm]
          rw [integrableOn_Ioc_iff_integrableOn_Ioo]
          exact hreg.integrableOn_deriv_rpow.mono_set (Set.Ioo_subset_Ioo
            (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
            (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2)
        have hhold := norm_intervalIntegral_le_rpow (gridNode_le_succ hreg.T_pos.le N i)
          hp_gt1 hpq hg'_meas hg'_p_int
        simp_rw [norm_norm] at hhold
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg
          (gridNode_le_succ hreg.T_pos.le N i) fun _ _ ↦ norm_nonneg _),
          gridNode_succ_sub, h1q] at hhold
        have hexp_ne : 1 + (1 - 1 / p) ≠ 0 := by
          have h1p : 1 / p ≤ 1 := div_le_one_of_le₀ (by linarith [hreg.two_le_p]) hp0.le
          linarith
        calc gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ ≤
              gridStep T N * (gridStep T N ^ (1 - 1 / p) * J i ^ (1 / p)) :=
              mul_le_mul_of_nonneg_left hhold hh.le
          _ = gridStep T N ^ (1 + (1 - 1 / p)) * J i ^ (1 / p) := by
              rw [← mul_assoc, ← Real.rpow_one_add' hh.le hexp_ne]
      have hsq_le : ∑ i ∈ Finset.range N,
          (gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) ^ 2 ≤
          (gridStep T N ^ (1 + (1 - 1 / p))) ^ 2 * ∑ i ∈ Finset.range N, J i ^ (2 / p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        have hsq := pow_le_pow_left₀ (mul_nonneg hh.le (intervalIntegral.integral_nonneg
          (gridNode_le_succ hreg.T_pos.le N i) fun _ _ ↦ norm_nonneg _)) (hterm i hiN) 2
        conv_rhs at hsq =>
          rw [mul_pow, ← Real.rpow_natCast (J i ^ (1 / p)) 2, ← Real.rpow_mul (hJ_nn i hiN),
            show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by norm_num; ring]
        exact hsq
      have h1 : (∑ i ∈ Finset.range N,
            (gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) ^ 2) ^
            (1 / 2 : ℝ) ≤
          T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
            fracSobolevNorm g g' T σ p := by
        calc (∑ i ∈ Finset.range N,
                (gridStep T N * ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) ^ 2) ^
                (1 / 2 : ℝ) ≤
              ((gridStep T N ^ (1 + (1 - 1 / p))) ^ 2 *
                ∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_le (by norm_num)
          _ = gridStep T N ^ (1 + (1 - 1 / p)) *
                (∑ i ∈ Finset.range N, J i ^ (2 / p)) ^ (1 / 2 : ℝ) := by
              rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun i hi ↦
                Real.rpow_nonneg (hJ_nn i (Finset.mem_range.mp hi)) _),
                ← Real.rpow_natCast (gridStep T N ^ (1 + (1 - 1 / p))) 2,
                ← Real.rpow_mul (Real.rpow_nonneg hh.le _),
                show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
                fracSobolevNorm g g' T σ p := by
              rw [← hσ1] at hJ_sum ⊢
              exact discrete_holder_subinterval_bound hreg.T_pos hh (mul_gridStep_self T hN.ne')
                hreg.two_le_p (fracSobolevNorm_nonneg g g' T 1 p) hJ_nn hJ_sum
      have hrhs_nn : 0 ≤ T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
          fracSobolevNorm g g' T σ p :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hreg.T_pos.le _) (Real.rpow_nonneg hh.le _))
          (fracSobolevNorm_nonneg g g' T σ p)
      linarith
  · refine ⟨fun i ↦ 2 * ∫ s in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖, ?_, ?_, ?_⟩
    · intro i _
      exact mul_nonneg zero_le_two
        (intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i) fun _ _ ↦
          intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
            fun _ _ ↦ norm_nonneg _)
    · intro Ω τ i hi ω hω
      rw [rtqIncrement_eq_sub_midpointErrors hreg hi hω]
      have b1 := norm_rtqMidpointError1_le hreg hi
      have b2 := norm_rtqMidpointError2_le hreg hi hω
      linarith [norm_sub_le (rtqMidpointError1 g T N i) (rtqMidpointError2 g' T N i (τ i ω))]
    · let Q : ℕ → Set (ℝ × ℝ) := fun i ↦
        Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1))
      let K : ℝ × ℝ → ℝ := fun x ↦ ‖g' x.1 - g' x.2‖ ^ p / |x.1 - x.2| ^ (1 + (σ - 1) * p)
      let S : ℕ → ℝ := fun i ↦ ∫ x in Q i, K x ∂(volume.prod volume)
      have hQ_sub : ∀ i < N, Q i ⊆ Set.Ioo 0 T ×ˢ Set.Ioo 0 T := fun i hi ↦
        Set.prod_mono
          (Set.Ioo_subset_Ioo (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
            (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2)
          (Set.Ioo_subset_Ioo (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
            (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2)
      have hS_nn : ∀ i < N, 0 ≤ S i := fun i _ ↦
        integral_nonneg fun _ ↦
          div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _)
      have hS_sum : ∑ i ∈ Finset.range N, S i ≤ fracSobolevNorm g g' T σ p ^ p := by
        have hdisj : Set.Pairwise (Finset.range N : Set ℕ) (Disjoint on Q) := by
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro x hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle := gridNode_mono hreg.T_pos.le N (Nat.succ_le_of_lt hlt)
            linarith [hxi.1.2, hxj.1.1]
          · have hle := gridNode_mono hreg.T_pos.le N (Nat.succ_le_of_lt hgt)
            linarith [hxj.1.2, hxi.1.1]
        have hunion : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ Finset.range N →
            ∑ i ∈ s, S i = ∫ x in ⋃ i ∈ s, Q i, K x ∂(volume.prod volume) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s' ha ih =>
            simp only [Finset.coe_insert, Set.insert_subset_iff] at hs
            rw [Finset.sum_insert ha, ih hs.2, Finset.set_biUnion_insert,
              MeasureTheory.setIntegral_union]
            · exact Set.disjoint_iUnion₂_right.mpr fun j hj ↦
                hdisj hs.1 (hs.2 hj) (fun h ↦ ha (h ▸ hj))
            · exact Finset.measurableSet_biUnion _ fun _ _ ↦
                measurableSet_Ioo.prod measurableSet_Ioo
            · exact (hreg.integrableOn_slobodeckij hσgt).mono_set
                (hQ_sub a (Finset.mem_range.mp hs.1))
            · refine (hreg.integrableOn_slobodeckij hσgt).mono_set ?_
              exact Set.iUnion₂_subset fun j hj ↦ hQ_sub j (Finset.mem_range.mp (hs.2 hj))
        rw [hunion (Finset.range N) Set.Subset.rfl]
        exact (MeasureTheory.setIntegral_mono_set (hreg.integrableOn_slobodeckij hσgt)
          (Filter.Eventually.of_forall fun _ ↦
            div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _))
          (Filter.Eventually.of_forall (Set.iUnion₂_subset fun i hi ↦
            hQ_sub i (Finset.mem_range.mp hi)))).trans
          (hreg.slobodeckij_le_fracSobolevNorm_rpow hσgt)
      have hterm : ∀ i < N,
          2 * ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ ≤
            (2 * gridStep T N ^ (σ + (1 - 1 / p))) * S i ^ (1 / p) := by
        intro i hi
        have hstep_le : gridNode T N i ≤ gridNode T N (i + 1) := gridNode_le_succ hreg.T_pos.le N i
        have hF_meas : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖)
            ((volume.prod volume).restrict (Q i)) := by
          have hm0 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖)
              ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) :=
            ((hreg.intervalIntegrable_deriv.aestronglyMeasurable.comp_fst).sub
              (hreg.intervalIntegrable_deriv.aestronglyMeasurable.comp_snd)).norm
          rw [Measure.prod_restrict] at hm0
          refine hm0.mono_measure (Measure.restrict_mono ?_ le_rfl)
          exact Set.prod_mono
            (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc
              (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
              (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2))
            (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc
              (gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le).1
              (gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)).2))
        have hF_p_int : IntegrableOn (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖ ^ p) (Q i)
            (volume.prod volume) := by
          have hexp_pos : 0 < 1 + (σ - 1) * p := by nlinarith [sub_pos.mpr hσgt]
          refine ((hreg.integrableOn_slobodeckij hσgt).mono_set (hQ_sub i hi) |>.const_mul
            (gridStep T N ^ (1 + (σ - 1) * p))).mono'
            (hF_meas.aemeasurable.pow_const p).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          have hdist : |x.1 - x.2| ≤ gridStep T N := by
            rw [abs_le, ← gridNode_succ_sub T N i]
            exact ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
          by_cases hxeq : x.1 = x.2
          · simp [hxeq, Real.zero_rpow hp0.ne']
          · have habs_pos : 0 < |x.1 - x.2| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
            calc ‖g' x.1 - g' x.2‖ ^ p = |x.1 - x.2| ^ (1 + (σ - 1) * p) * K x := by
                  dsimp only [K]; rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos habs_pos _).ne']
              _ ≤ gridStep T N ^ (1 + (σ - 1) * p) * K x :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow habs_pos.le hdist hexp_pos.le)
                    (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
                      (Real.rpow_nonneg (abs_nonneg _) _))
        have hD_hold := intervalIntegral_prod_le_rpow (F := fun s r ↦ ‖g' r - g' s‖)
          hstep_le hp_gt1 hpq (fun _ _ ↦ norm_nonneg _)
          (hF_meas.congr (.of_forall fun x ↦ norm_sub_rev _ _))
          (hF_p_int.congr_fun_ae (.of_forall fun x ↦ by simp [norm_sub_rev]))
        rw [gridNode_succ_sub] at hD_hold
        have hprod_le : ∫ x in Q i, ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume) ≤
            gridStep T N ^ (1 + (σ - 1) * p) * S i := by
          have hexp_pos : 0 < 1 + (σ - 1) * p := by nlinarith [sub_pos.mpr hσgt]
          calc ∫ x in Q i, ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume) ≤
                ∫ x in Q i, gridStep T N ^ (1 + (σ - 1) * p) * K x ∂(volume.prod volume) := by
                refine MeasureTheory.setIntegral_mono_ae_restrict hF_p_int
                  (((hreg.integrableOn_slobodeckij hσgt).mono_set (hQ_sub i hi)).const_mul _) ?_
                filter_upwards
                  [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx
                have hdist : |x.1 - x.2| ≤ gridStep T N := by
                  rw [abs_le, ← gridNode_succ_sub T N i]
                  exact ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
                by_cases hxeq : x.1 = x.2
                · simp [hxeq, K, Real.zero_rpow hp0.ne']
                · have habs_pos : 0 < |x.1 - x.2| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
                  calc ‖g' x.1 - g' x.2‖ ^ p = |x.1 - x.2| ^ (1 + (σ - 1) * p) * K x := by
                        dsimp only [K]; rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos habs_pos _).ne']
                    _ ≤ gridStep T N ^ (1 + (σ - 1) * p) * K x :=
                        mul_le_mul_of_nonneg_right
                          (Real.rpow_le_rpow habs_pos.le hdist hexp_pos.le)
                          (div_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
                            (Real.rpow_nonneg (abs_nonneg _) _))
            _ = gridStep T N ^ (1 + (σ - 1) * p) * S i := MeasureTheory.integral_const_mul _ _
        have hprod_rpow : (∫ x in Q i, ‖g' x.2 - g' x.1‖ ^ p ∂(volume.prod volume)) ^ (1 / p) ≤
            gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p) := by
          simp_rw [norm_sub_rev]
          calc (∫ x in Q i, ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p) ≤
                (gridStep T N ^ (1 + (σ - 1) * p) * S i) ^ (1 / p) :=
                Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
                  hprod_le (by positivity)
            _ = gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p) := by
                rw [Real.mul_rpow (Real.rpow_nonneg hh.le _) (hS_nn i hi),
                  ← Real.rpow_mul hh.le,
                  show (1 + (σ - 1) * p) * (1 / p) = 1 / p + (σ - 1) by field_simp [hp0.ne']]
        have hD_le :
            (∫ s in gridNode T N i..gridNode T N (i + 1),
              ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) ≤
            gridStep T N ^ (2 / q) * (gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p)) :=
          hD_hold.trans (mul_le_mul_of_nonneg_left hprod_rpow (Real.rpow_nonneg hh.le _))
        calc 2 * ∫ s in gridNode T N i..gridNode T N (i + 1),
                ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ ≤
              2 * (gridStep T N ^ (2 / q) *
                (gridStep T N ^ (1 / p + (σ - 1)) * S i ^ (1 / p))) :=
              mul_le_mul_of_nonneg_left hD_le zero_le_two
          _ = (2 * gridStep T N ^ (σ + (1 - 1 / p))) * S i ^ (1 / p) := by
              rw [← mul_assoc (gridStep T N ^ (2 / q)), ← Real.rpow_add hh,
                show 2 / q + (1 / p + (σ - 1)) = σ + (1 - 1 / p) by
                  rw [show 2 / q = 2 * (1 / q) by ring, h1q]; ring,
                ← mul_assoc (2 : ℝ)]
      have hsq_le : ∑ i ∈ Finset.range N,
          (2 * ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) ^ 2 ≤
          (2 * gridStep T N ^ (σ + (1 - 1 / p))) ^ 2 * ∑ i ∈ Finset.range N, S i ^ (2 / p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        have hsq := pow_le_pow_left₀ (mul_nonneg zero_le_two
          (intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i) fun _ _ ↦
            intervalIntegral.integral_nonneg (gridNode_le_succ hreg.T_pos.le N i)
              fun _ _ ↦ norm_nonneg _)) (hterm i hiN) 2
        conv_rhs at hsq =>
          rw [mul_pow, ← Real.rpow_natCast (S i ^ (1 / p)) 2, ← Real.rpow_mul (hS_nn i hiN),
            show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by norm_num; ring]
        exact hsq
      have hdisc := discrete_holder_subinterval_bound (α := σ) hreg.T_pos
        hh (mul_gridStep_self T hN.ne') hreg.two_le_p (fracSobolevNorm_nonneg g g' T σ p)
        hS_nn hS_sum
      calc (∑ i ∈ Finset.range N,
              (2 * ∫ s in gridNode T N i..gridNode T N (i + 1),
                ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) ^ 2) ^
              (1 / 2 : ℝ) ≤
            ((2 * gridStep T N ^ (σ + (1 - 1 / p))) ^ 2 *
              ∑ i ∈ Finset.range N, S i ^ (2 / p)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_le (by norm_num)
        _ = (2 * gridStep T N ^ (σ + (1 - 1 / p))) *
              (∑ i ∈ Finset.range N, S i ^ (2 / p)) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun i hi ↦
              Real.rpow_nonneg (hS_nn i (Finset.mem_range.mp hi)) _),
              ← Real.rpow_natCast (2 * gridStep T N ^ (σ + (1 - 1 / p))) 2,
              ← Real.rpow_mul (mul_nonneg zero_le_two (Real.rpow_nonneg hh.le _)),
              show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
        _ ≤ 2 * (T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
              fracSobolevNorm g g' T σ p) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdisc zero_le_two
        _ = 2 * T ^ ((p - 2) / (2 * p)) * gridStep T N ^ (1 / 2 + σ) *
              fracSobolevNorm g g' T σ p := by ring

end MainTheorem

end Papers.arxiv_2011_15086
