module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086, https://arxiv.org/abs/2011.15086. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15086.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Trapezoidal Quadrature Error Bounds in `W^{σ,p}(0, T; ℝ^d)`

This module formalizes Section 3.1 (`\label{sec:ctr}`, Theorem `\label{thm:general_trap}`) of
Yue Wu, *A randomised trapezoidal quadrature* (`arXiv:2011.15086v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15086.gridMidpoint_trapezoidal_identity`: the midpoint expansion
  $g(t_i) + g(t_{i+1}) = 2g(t_{i+1/2}) + \int_{t_{i+1/2}}^{t_i} \dot{g}(s)\,ds +
  \int_{t_{i+1/2}}^{t_{i+1}} \dot{g}(s)\,ds$.
* `Papers.arxiv_2011_15086.ctqSubintervalE1`, `ctqSubintervalE2`,
  `exactIntegral_sub_classicalTrapezoidal_eq_sum`: subinterval error decomposition
  $I[g] - Q_h[g] = \sum_{i=0}^{N-1} (E_1^{i,i+1} + E_2^{i,i+1})$.
* `Papers.arxiv_2011_15086.ctqShiftV`, `ctqShiftP`, `ctqSubintervalE1_eq_iterated_sub`,
  `ctqSubintervalE2_eq_iterated_sub`, `norm_ctqSubintervalE1_le`, `norm_ctqSubintervalE2_le`:
  mean-zero shift cancellations $V_i = 0$, $P_i = 0$, difference-of-derivatives integral
  identities, and subinterval double-integral norm bounds.
* `Papers.arxiv_2011_15086.ctq_intermediate_holder_bound`,
  `classicalTrapezoidal_error_bound_sigma_one`, `classicalTrapezoidal_error_bound_sigma_gt_one`:
  intermediate Hölder estimate and the $\sigma = 1$ and $\sigma \in (1, 2)$ branches.
* `Papers.arxiv_2011_15086.classicalTrapezoidal_error_bound`,
  `classicalTrapezoidal_error_bound_exists_const`: main $\mathcal{O}(h^\sigma)$ error bound
  $\|I[g] - Q_h[g]\| \le C T^{1 - 1/p} h^\sigma \|g\|_{W^{\sigma,p}(0,T)}$ with explicit constant
  $C = 3$ and existential $p$-dependent constant form.

## Source correspondence

* Midpoint trapezoidal expansion `\label{eqn:rewrite}` (`main_v3.tex`, Section 3.1):
  `gridMidpoint_trapezoidal_identity`.
* Subinterval error decomposition `\label{eqn:e1}`, `\label{eqn:e2}` (`main_v3.tex`, Section 3.1):
  `ctqSubintervalE1`, `ctqSubintervalE2`, `exactIntegral_sub_classicalTrapezoidal_eq_sum`.
* Mean-zero shift representations `\label{eqn:e1 alterntive}`, `\label{eqn:e2 alternative}`
  (`main_v3.tex`, Section 3.1): `ctqShiftV`, `ctqSubintervalE1_eq_iterated_sub`,
  `norm_ctqSubintervalE1_le`, `ctqShiftP`, `ctqSubintervalE2_eq_iterated_sub`,
  `norm_ctqSubintervalE2_le`.
* Intermediate Hölder bound `\label{eqn:intermediate_bound}` and $\sigma = 1$ / $\sigma \in (1, 2)$
  analysis (`main_v3.tex`, Section 3.1): `ctq_intermediate_holder_bound`,
  `classicalTrapezoidal_error_bound_sigma_one`, `classicalTrapezoidal_error_bound_sigma_gt_one`.
* Main Theorem `\label{thm:general_trap}` / `\label{eqn:main bound1}` (`main_v3.tex`, Section 3.1):
  `classicalTrapezoidal_error_bound` and `classicalTrapezoidal_error_bound_exists_const`.

## Formalization Notes

* In `main_v3.tex`, $E_2^{i,i+1}$ is defined with a leading $+$ sign despite
  entering $I[g] - Q_h[g]$ with a minus sign; `ctqSubintervalE2` incorporates the minus sign so
  that $I[g] - Q_h[g] = \sum_{i=0}^{N-1} (E_1^{i,i+1} + E_2^{i,i+1})$ holds literally.
* In `main_v3.tex`, a stray factor $\frac{1}{2}$ appears before the iterated
  integral representation of $E_1^{i,i+1}$, and in `\label{eqn:e1 alterntive}` a stray outer
  sum $\sum_{i=0}^{N-1}$ appears inside the single-subinterval formula for $E_1^{i,i+1}$.
* In `main_v3.tex`, the integrand difference is written
  $\dot{g}(s) - \dot{g}(r)$ with swapped integration variables $dr$ and $ds$; the exact identity
  for $E_2^{i,i+1}$ has $\dot{g}(r) - \dot{g}(s)$ inside the innermost $ds$ integral.
* In `main_v3.tex` (Section 3.1, displayed inequality for $\sigma > 1$), the final norm is written
  $\|g\|_{W^{1,p}}$ instead of $\|g\|_{W^{\sigma,p}}$.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2011_15086

/-! ### Subinterval error definitions and midpoint expansion -/

/-- First subinterval error term $E_1^{i,i+1} = \int_{t_i}^{t_{i+1}} (g(t) - g(t_{i+1/2}))\,dt$
in the classical trapezoidal error decomposition. -/
@[expose] def ctqSubintervalE1 {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∫ t in gridNode T N i..gridNode T N (i + 1), (g t - g (gridMidpoint T N i))

/-- Second subinterval error term
$E_2^{i,i+1} = -\frac{h}{2}\bigl(\int_{t_{i+1/2}}^{t_i} \dot{g}(s)\,ds +
  \int_{t_{i+1/2}}^{t_{i+1}} \dot{g}(s)\,ds\bigr)$
in the classical trapezoidal error decomposition. -/
@[expose] def ctqSubintervalE2 {d : ℕ} (g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  -((gridStep T N / 2) •
    ((∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
      (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s)))

/-- First mean-zero shift
$V_i = h^{-1} \bigl(\int_{t_i}^{t_{i+1}} (t - t_{i+1/2})\,dt\bigr)(g(t_{i+1}) - g(t_i))$
used to rewrite $E_1^{i,i+1}$ in terms of derivative increments. -/
@[expose] def ctqShiftV {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (gridStep T N)⁻¹ •
    ((∫ t in gridNode T N i..gridNode T N (i + 1), (t - gridMidpoint T N i)) •
      (g (gridNode T N (i + 1)) - g (gridNode T N i)))

/-- Second mean-zero shift
$P_i = \frac{t_i - t_{i+1/2}}{2h} \int_{t_i}^{t_{i+1}}\int_{t_i}^{t_{i+1}} \dot{g}(r)\,dr\,dt +
  \frac{t_{i+1} - t_{i+1/2}}{2h} \int_{t_i}^{t_{i+1}}\int_{t_i}^{t_{i+1}} \dot{g}(r)\,dr\,dt$
used to rewrite $E_2^{i,i+1}$ in terms of derivative increments. -/
@[expose] def ctqShiftP {d : ℕ} (g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N)) •
      (∫ _t in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) +
    ((gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N)) •
      (∫ _t in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), g' r)

section SubintervalErrorAPI

variable {d : ℕ} (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ)

theorem ctqSubintervalE1_def :
    ctqSubintervalE1 (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) ↦
      ∫ t in gridNode T N i..gridNode T N (i + 1), (g t - g (gridMidpoint T N i)) := rfl

@[simp] theorem ctqSubintervalE1_apply :
    ctqSubintervalE1 g T N i =
      ∫ t in gridNode T N i..gridNode T N (i + 1), (g t - g (gridMidpoint T N i)) := rfl

theorem ctqSubintervalE2_def :
    ctqSubintervalE2 (d := d) = fun (g' : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) ↦
      -((gridStep T N / 2) •
        ((∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
          (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s))) := rfl

@[simp] theorem ctqSubintervalE2_apply :
    ctqSubintervalE2 g' T N i =
      -((gridStep T N / 2) •
        ((∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
          (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s))) := rfl

theorem ctqShiftV_def :
    ctqShiftV (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) ↦
      (gridStep T N)⁻¹ •
        ((∫ t in gridNode T N i..gridNode T N (i + 1), (t - gridMidpoint T N i)) •
          (g (gridNode T N (i + 1)) - g (gridNode T N i))) := rfl

theorem ctqShiftV_apply :
    ctqShiftV g T N i =
      (gridStep T N)⁻¹ •
        ((∫ t in gridNode T N i..gridNode T N (i + 1), (t - gridMidpoint T N i)) •
          (g (gridNode T N (i + 1)) - g (gridNode T N i))) := rfl

theorem ctqShiftP_def :
    ctqShiftP (d := d) = fun (g' : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N i : ℕ) ↦
      ((gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) +
        ((gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) := rfl

theorem ctqShiftP_apply :
    ctqShiftP g' T N i =
      ((gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) +
        ((gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) := rfl

end SubintervalErrorAPI

/-! ### Grid regularity helpers and midpoint expansion -/

private theorem HasFracSobolevReg.intervalIntegrable_subinterval {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable g volume a b := by
  have hcont : ContinuousOn g (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hreg.T_pos.le]
    exact hreg.continuousOn
  refine hcont.intervalIntegrable.mono_set ?_
  rw [Set.uIcc_of_le hreg.T_pos.le]
  exact Set.uIcc_subset_Icc ha hb

private theorem HasFracSobolevReg.intervalIntegrable_deriv_subinterval {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable g' volume a b := by
  refine hreg.intervalIntegrable_deriv.mono_set ?_
  rw [Set.uIcc_of_le hreg.T_pos.le]
  exact Set.uIcc_subset_Icc ha hb

/-- Midpoint trapezoidal expansion:
$g(t_i) + g(t_{i+1}) = 2 g(t_{i+1/2}) + \int_{t_{i+1/2}}^{t_i} \dot{g}(s)\,ds +
  \int_{t_{i+1/2}}^{t_{i+1}} \dot{g}(s)\,ds$. -/
theorem gridMidpoint_trapezoidal_identity {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N i : ℕ} (hN : N ≠ 0) (hi : i < N) :
    g (gridNode T N i) + g (gridNode T N (i + 1)) =
      (2 : ℝ) • g (gridMidpoint T N i) +
        (∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
        (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s) := by
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN hi.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN (Nat.succ_le_of_lt hi)
  have hm_mem := gridMidpoint_mem_Icc hreg.T_pos.le hN hi
  have h1 := hreg.fundamental_thm hm_mem hi_mem
  have h2 := hreg.fundamental_thm hm_mem hi1_mem
  rw [two_smul]
  have hsum :
      (g (gridNode T N i) - g (gridMidpoint T N i)) +
        (g (gridNode T N (i + 1)) - g (gridMidpoint T N i)) =
      (∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
        (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s) :=
    congrArg₂ (· + ·) h1 h2
  calc g (gridNode T N i) + g (gridNode T N (i + 1))
      = (g (gridNode T N i) - g (gridMidpoint T N i)) +
          (g (gridNode T N (i + 1)) - g (gridMidpoint T N i)) +
          (g (gridMidpoint T N i) + g (gridMidpoint T N i)) := by abel
    _ = g (gridMidpoint T N i) + g (gridMidpoint T N i) +
          (∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
          (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s) := by
        rw [hsum]; abel

private theorem partialIntegral_eq_sum_subintervals {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N : ℕ} (hN : N ≠ 0) :
    ∀ n ≤ N, partialIntegral g T N n =
      ∑ i ∈ Finset.range n, ∫ t in gridNode T N i..gridNode T N (i + 1), g t
  | 0, _ => by simp
  | n + 1, hn => by
    have hn' : n ≤ N := Nat.le_of_succ_le hn
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hreg.T_pos.le⟩
    have hn_mem := gridNode_mem_Icc hreg.T_pos.le hN hn'
    have hn1_mem := gridNode_mem_Icc hreg.T_pos.le hN hn
    rw [partialIntegral_succ
      (hreg.intervalIntegrable_subinterval h0_mem hn_mem)
      (hreg.intervalIntegrable_subinterval hn_mem hn1_mem),
      partialIntegral_eq_sum_subintervals hreg hN n hn', Finset.sum_range_succ]

/-- Subinterval error decomposition:
$I[g] - Q_h[g] = \sum_{i=0}^{N-1} (E_1^{i,i+1} + E_2^{i,i+1})$. -/
theorem exactIntegral_sub_classicalTrapezoidal_eq_sum {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N : ℕ} (hN : 0 < N) :
    exactIntegral g T - classicalTrapezoidal g T N =
      ∑ i ∈ Finset.range N, (ctqSubintervalE1 g T N i + ctqSubintervalE2 g' T N i) := by
  have hI : exactIntegral g T =
      ∑ i ∈ Finset.range N, ∫ t in gridNode T N i..gridNode T N (i + 1), g t := by
    rw [← partialIntegral_self g T hN.ne']
    exact partialIntegral_eq_sum_subintervals hreg hN.ne' N le_rfl
  rw [hI, classicalTrapezoidal_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < N := Finset.mem_range.mp hi
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi'.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi')
  have hg_int := hreg.intervalIntegrable_subinterval hi_mem hi1_mem
  have hc_int : IntervalIntegrable (fun _ : ℝ ↦ g (gridMidpoint T N i)) volume
      (gridNode T N i) (gridNode T N (i + 1)) := intervalIntegrable_const
  rw [ctqSubintervalE1_apply, intervalIntegral.integral_sub hg_int hc_int,
    intervalIntegral.integral_const, gridNode_succ_sub,
    gridMidpoint_trapezoidal_identity hreg hN.ne' hi', smul_add, smul_add, smul_smul,
    div_mul_cancel₀ _ two_ne_zero, ctqSubintervalE2_apply, smul_add]
  module

/-! ### Mean-zero shifts `V_i = 0`, `P_i = 0` and difference-of-derivatives bounds -/

/-- Vanishing of the linear midpoint moment $\int_{t_i}^{t_{i+1}} (t - t_{i+1/2})\,dt = 0$. -/
theorem integral_sub_gridMidpoint_eq_zero (T : ℝ) (N i : ℕ) :
    ∫ t in gridNode T N i..gridNode T N (i + 1), (t - gridMidpoint T N i) = 0 := by
  have hid : Continuous (fun t : ℝ ↦ t) := continuous_id
  rw [intervalIntegral.integral_sub (hid.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul, gridMidpoint_apply]
  ring

/-- Vanishing of the first mean-zero shift $V_i = 0$. -/
@[simp] theorem ctqShiftV_eq_zero {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) : ctqShiftV g T N i = 0 := by
  rw [ctqShiftV_apply, integral_sub_gridMidpoint_eq_zero, zero_smul, smul_zero]

/-- Vanishing of the second mean-zero shift $P_i = 0$. -/
@[simp] theorem ctqShiftP_eq_zero {d : ℕ} (g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N i : ℕ) : ctqShiftP g' T N i = 0 := by
  rw [ctqShiftP_apply, ← add_smul]
  have hcoeff :
      (gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N) +
        (gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N) = 0 := by
    rw [gridMidpoint_apply]
    ring
  rw [hcoeff, zero_smul]

/-- Difference-of-derivatives representation for $E_1^{i,i+1}$:
$E_1^{i,i+1} = h^{-1} \int_{t_i}^{t_{i+1}} \int_{t_i}^{t_{i+1}} \int_{t_{i+1/2}}^t
  (\dot{g}(r) - \dot{g}(s))\,dr\,ds\,dt$. -/
theorem ctqSubintervalE1_eq_iterated_sub {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    ctqSubintervalE1 g T N i =
      (gridStep T N)⁻¹ •
        ∫ t in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridMidpoint T N i..t, (g' r - g' s) := by
  have hh_pos := gridStep_pos hreg.T_pos hN
  have hab := gridNode_le_succ hreg.T_pos.le N i
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)
  have hm_mem := gridMidpoint_mem_Icc hreg.T_pos.le hN.ne' hi
  have hg'_sub := hreg.intervalIntegrable_deriv_subinterval hi_mem hi1_mem
  have hstep : gridNode T N (i + 1) - gridNode T N i = gridStep T N := gridNode_succ_sub T N i
  have h1 :
      ctqSubintervalE1 g T N i =
        (gridStep T N)⁻¹ •
          ∫ t in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1),
              ∫ r in gridMidpoint T N i..t, g' r := by
    rw [ctqSubintervalE1_apply, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht_mem : t ∈ Set.Icc 0 T := ⟨hi_mem.1.trans ht.1, ht.2.trans hi1_mem.2⟩
    rw [intervalIntegral.integral_const, hstep, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul,
      hreg.fundamental_thm hm_mem ht_mem]
  have h2 :
      ctqShiftV g T N i =
        (gridStep T N)⁻¹ •
          ∫ t in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1),
              ∫ r in gridMidpoint T N i..t, g' s := by
    rw [ctqShiftV_apply]
    congr 1
    have hinner :
        ∀ t : ℝ,
          (∫ s in gridNode T N i..gridNode T N (i + 1), ∫ r in gridMidpoint T N i..t, g' s) =
            (t - gridMidpoint T N i) • (g (gridNode T N (i + 1)) - g (gridNode T N i)) := by
      intro t
      simp_rw [intervalIntegral.integral_const]
      rw [intervalIntegral.integral_smul, hreg.fundamental_thm hi_mem hi1_mem]
    simp_rw [hinner]
    rw [intervalIntegral.integral_smul_const]
  have hdiff : ctqSubintervalE1 g T N i = ctqSubintervalE1 g T N i - ctqShiftV g T N i := by
    rw [ctqShiftV_eq_zero, sub_zero]
  rw [hdiff, h1, h2, ← smul_sub]
  congr 1
  have hlin1 :
      IntervalIntegrable
        (fun t ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ∫ r in gridMidpoint T N i..t, g' r)
        volume (gridNode T N i) (gridNode T N (i + 1)) := by
    have hcont : ContinuousOn (fun t ↦ gridStep T N • (g t - g (gridMidpoint T N i)))
        (Set.Icc (gridNode T N i) (gridNode T N (i + 1))) :=
      (continuousOn_const (c := gridStep T N)).smul
        ((hreg.continuousOn.mono (Set.Icc_subset_Icc hi_mem.1 hi1_mem.2)).sub
          (continuousOn_const (c := g (gridMidpoint T N i))))
    refine (hcont.intervalIntegrable_of_Icc hab).congr fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1)) := by
      rw [← Set.uIcc_of_le hab]
      exact Set.uIoc_subset_uIcc ht
    have ht_mem : t ∈ Set.Icc 0 T := ⟨hi_mem.1.trans ht_icc.1, ht_icc.2.trans hi1_mem.2⟩
    rw [intervalIntegral.integral_const, hstep, hreg.fundamental_thm hm_mem ht_mem]
  have hlin2 :
      IntervalIntegrable
        (fun t ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ∫ r in gridMidpoint T N i..t, g' s)
        volume (gridNode T N i) (gridNode T N (i + 1)) := by
    have heq :
        (fun t ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ∫ r in gridMidpoint T N i..t, g' s) =
          fun t ↦ (t - gridMidpoint T N i) • (g (gridNode T N (i + 1)) - g (gridNode T N i)) := by
      ext t
      simp_rw [intervalIntegral.integral_const]
      rw [intervalIntegral.integral_smul, hreg.fundamental_thm hi_mem hi1_mem]
    rw [heq]
    exact ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hlin1 hlin2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  have ht_mem : t ∈ Set.Icc 0 T := ⟨hi_mem.1.trans ht.1, ht.2.trans hi1_mem.2⟩
  have hg'_t := hreg.intervalIntegrable_deriv_subinterval hm_mem ht_mem
  have hs1 : IntervalIntegrable (fun _ : ℝ ↦ ∫ r in gridMidpoint T N i..t, g' r)
      volume (gridNode T N i) (gridNode T N (i + 1)) := intervalIntegrable_const
  have hs2 : IntervalIntegrable (fun s : ℝ ↦ ∫ r in gridMidpoint T N i..t, g' s)
      volume (gridNode T N i) (gridNode T N (i + 1)) := by
    simp_rw [intervalIntegral.integral_const]
    exact hg'_sub.smul (t - gridMidpoint T N i)
  rw [← intervalIntegral.integral_sub hs1 hs2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← intervalIntegral.integral_sub hg'_t intervalIntegrable_const]

/-- Difference-of-derivatives representation for $E_2^{i,i+1}$:
$E_2^{i,i+1} = \frac{1}{2h} \int_{t_i}^{t_{i+1}} \int_{t_i}^{t_{i+1}}
  \bigl(\int_{t_{i+1/2}}^{t_i} (\dot{g}(r) - \dot{g}(s))\,ds +
   \int_{t_{i+1/2}}^{t_{i+1}} (\dot{g}(r) - \dot{g}(s))\,ds\bigr)\,dr\,dt$. -/
theorem ctqSubintervalE2_eq_iterated_sub {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    ctqSubintervalE2 g' T N i =
      (2 * gridStep T N)⁻¹ •
        ∫ _t in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1),
            ((∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) +
              (∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s))) := by
  have hh_pos := gridStep_pos hreg.T_pos hN
  have h2h_ne : 2 * gridStep T N ≠ 0 := mul_ne_zero two_ne_zero hh_pos.ne'
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)
  have hm_mem := gridMidpoint_mem_Icc hreg.T_pos.le hN.ne' hi
  have hg'_sub := hreg.intervalIntegrable_deriv_subinterval hi_mem hi1_mem
  have hsm : ∀ c : ℝ,
      IntervalIntegrable (fun r ↦ c • g' r) volume (gridNode T N i) (gridNode T N (i + 1)) :=
    fun c ↦ hg'_sub.smul c
  have hg'_left := hreg.intervalIntegrable_deriv_subinterval hm_mem hi_mem
  have hg'_right := hreg.intervalIntegrable_deriv_subinterval hm_mem hi1_mem
  have hstep : gridNode T N (i + 1) - gridNode T N i = gridStep T N := gridNode_succ_sub T N i
  have hdiff : ctqSubintervalE2 g' T N i = ctqSubintervalE2 g' T N i + ctqShiftP g' T N i := by
    rw [ctqShiftP_eq_zero, add_zero]
  rw [hdiff, ctqSubintervalE2_apply, ctqShiftP_apply]
  have hconst_int :
      (∫ _t in gridNode T N i..gridNode T N (i + 1),
        ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) =
      gridStep T N • (∫ r in gridNode T N i..gridNode T N (i + 1), g' r) := by
    rw [intervalIntegral.integral_const, hstep]
  have hleft_id :
      -((gridStep T N / 2) • ∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
        ((gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) =
      (2 * gridStep T N)⁻¹ •
        ∫ _t in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s) := by
    have hinner :
        (∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) =
        (gridNode T N i - gridMidpoint T N i) •
            (∫ r in gridNode T N i..gridNode T N (i + 1), g' r) -
          gridStep T N • (∫ s in gridMidpoint T N i..gridNode T N i, g' s) := by
      have hsub_r :
          ∀ r : ℝ,
            (∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) =
              (gridNode T N i - gridMidpoint T N i) • g' r -
                ∫ s in gridMidpoint T N i..gridNode T N i, g' s := fun r ↦ by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hg'_left,
          intervalIntegral.integral_const]
      simp_rw [hsub_r]
      rw [intervalIntegral.integral_sub (hsm _) intervalIntegrable_const,
        intervalIntegral.integral_smul, intervalIntegral.integral_const, hstep]
    rw [hconst_int]
    conv_rhs => rw [intervalIntegral.integral_const, hstep, hinner]
    rw [smul_sub, smul_sub]
    simp only [smul_smul, sub_eq_add_neg, ← neg_smul]
    rw [add_comm ((-((gridStep T N / 2))) • _)]
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp
  have hright_id :
      -((gridStep T N / 2) • ∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s) +
        ((gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) =
      (2 * gridStep T N)⁻¹ •
        ∫ _t in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s) := by
    have hinner :
        (∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)) =
        (gridNode T N (i + 1) - gridMidpoint T N i) •
            (∫ r in gridNode T N i..gridNode T N (i + 1), g' r) -
          gridStep T N • (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s) := by
      have hsub_r :
          ∀ r : ℝ,
            (∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)) =
              (gridNode T N (i + 1) - gridMidpoint T N i) • g' r -
                ∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s := fun r ↦ by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hg'_right,
          intervalIntegral.integral_const]
      simp_rw [hsub_r]
      rw [intervalIntegral.integral_sub (hsm _) intervalIntegrable_const,
        intervalIntegral.integral_smul, intervalIntegral.integral_const, hstep]
    rw [hconst_int]
    conv_rhs => rw [intervalIntegral.integral_const, hstep, hinner]
    rw [smul_sub, smul_sub]
    simp only [smul_smul, sub_eq_add_neg, ← neg_smul]
    rw [add_comm ((-((gridStep T N / 2))) • _)]
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp
  have hsplit :
      -((gridStep T N / 2) •
        ((∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
          (∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s))) +
      (((gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r) +
        ((gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r)) =
      (-((gridStep T N / 2) • ∫ s in gridMidpoint T N i..gridNode T N i, g' s) +
        ((gridNode T N i - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r)) +
      (-((gridStep T N / 2) • ∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s) +
        ((gridNode T N (i + 1) - gridMidpoint T N i) / (2 * gridStep T N)) •
          (∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), g' r)) := by
    rw [smul_add, neg_add]
    abel
  rw [hsplit, hleft_id, hright_id, ← smul_add]
  congr 1
  have hr1 :
      IntervalIntegrable
        (fun r ↦ ∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s))
        volume (gridNode T N i) (gridNode T N (i + 1)) := by
    have heq :
        (fun r ↦ ∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) =
          fun r ↦ (gridNode T N i - gridMidpoint T N i) • g' r -
            ∫ s in gridMidpoint T N i..gridNode T N i, g' s := funext fun r ↦ by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hg'_left,
        intervalIntegral.integral_const]
    rw [heq]
    exact (hsm _).sub intervalIntegrable_const
  have hr2 :
      IntervalIntegrable
        (fun r ↦ ∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s))
        volume (gridNode T N i) (gridNode T N (i + 1)) := by
    have heq :
        (fun r ↦ ∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)) =
          fun r ↦ (gridNode T N (i + 1) - gridMidpoint T N i) • g' r -
            ∫ s in gridMidpoint T N i..gridNode T N (i + 1), g' s := funext fun r ↦ by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hg'_right,
        intervalIntegral.integral_const]
    rw [heq]
    exact (hsm _).sub intervalIntegrable_const
  rw [← intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_const]
  refine intervalIntegral.integral_congr fun _t _ ↦ ?_
  exact (intervalIntegral.integral_add hr1 hr2).symm

/-! ### Product integrability and subinterval double-integral bounds -/

private theorem integrableOn_deriv_rpow_Ioo {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    IntegrableOn (fun t ↦ ‖g' t‖ ^ p) (Set.Ioo a b) volume :=
  hreg.integrableOn_deriv_rpow.mono_set (Set.Ioo_subset_Ioo ha hb)

private theorem integrableOn_deriv_sub_rpow_prod {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntegrableOn (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p)
      (Set.Ioo a b ×ˢ Set.Ioo a b) (volume.prod volume) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod_eq :
      (volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b) =
        (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)) :=
    (Measure.prod_restrict _ _).symm
  have hg'_int : IntervalIntegrable g' volume a b :=
    hreg.intervalIntegrable_deriv_subinterval ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Set.Ioo a b)) :=
    hg'_int.aestronglyMeasurable.mono_set Set.Ioo_subset_Ioc_self
  have hsub_meas :
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    ((hg'_meas.comp_fst.sub hg'_meas.comp_snd).norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hrpow := integrableOn_deriv_rpow_Ioo hreg ha hb
  have hdom :
      Integrable (fun q : ℝ × ℝ ↦ (2 : ℝ) ^ p * (‖g' q.1‖ ^ p + ‖g' q.2‖ ^ p))
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    ((hrpow.comp_fst (volume.restrict (Set.Ioo a b))).add
      (hrpow.comp_snd (volume.restrict (Set.Ioo a b)))).const_mul ((2 : ℝ) ^ p)
  rw [IntegrableOn, hprod_eq]
  refine hdom.mono' hsub_meas (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hp_pos := hreg.p_pos
  have htri : ‖g' q.1 - g' q.2‖ ≤ 2 * max ‖g' q.1‖ ‖g' q.2‖ := by
    have h1 := norm_sub_le (g' q.1) (g' q.2)
    have h2 : ‖g' q.1‖ ≤ max ‖g' q.1‖ ‖g' q.2‖ := le_max_left _ _
    have h3 : ‖g' q.2‖ ≤ max ‖g' q.1‖ ‖g' q.2‖ := le_max_right _ _
    linarith
  calc ‖g' q.1 - g' q.2‖ ^ p
      ≤ (2 * max ‖g' q.1‖ ‖g' q.2‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
    _ = (2 : ℝ) ^ p * (max ‖g' q.1‖ ‖g' q.2‖) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ p * (‖g' q.1‖ ^ p + ‖g' q.2‖ ^ p) := by
        gcongr
        rcases le_total ‖g' q.1‖ ‖g' q.2‖ with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.rpow_nonneg (norm_nonneg (g' q.1)) p]
        · rw [max_eq_left hle]
          linarith [Real.rpow_nonneg (norm_nonneg (g' q.2)) p]

private theorem intervalIntegrable_integral_norm_deriv_sub {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun s ↦ ∫ r in a..b, ‖g' r - g' s‖) volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hprod_eq :
      (volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b) =
        (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)) :=
    (Measure.prod_restrict _ _).symm
  have hrpow := integrableOn_deriv_sub_rpow_prod hreg ha hab hb
  have hg'_int : IntervalIntegrable g' volume a b :=
    hreg.intervalIntegrable_deriv_subinterval ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Set.Ioo a b)) :=
    hg'_int.aestronglyMeasurable.mono_set Set.Ioo_subset_Ioc_self
  have hmeas :
      AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    (hg'_meas.comp_fst.sub hg'_meas.comp_snd).norm
  have hmemLp :
      MemLp (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖) (ENNReal.ofReal p)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
    have hnorm : (fun q : ℝ × ℝ ↦ ‖‖g' q.1 - g' q.2‖‖ ^ p) =
        (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p) := by
      ext q; simp
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hreg.p_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hreg.p_pos.le, hnorm]
    rwa [IntegrableOn, hprod_eq] at hrpow
  have hprod_int :
      Integrable (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    hmemLp.integrable (ENNReal.one_le_ofReal.mpr (one_le_two.trans hreg.two_le_p))
  have hint_left : IntegrableOn (fun s ↦ ∫ r in Set.Ioo a b, ‖g' r - g' s‖) (Set.Ioo a b) volume :=
    hprod_int.integral_prod_right
  have heq : (fun s ↦ ∫ r in a..b, ‖g' r - g' s‖) =
      fun s ↦ ∫ r in Set.Ioo a b, ‖g' r - g' s‖ := funext fun s ↦ by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [heq]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hint_left

private theorem norm_integral_deriv_sub_le_double {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N i : ℕ} (hN : N ≠ 0) (hi : i < N)
    {u v : ℝ} (hu : u ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1)))
    (hv : v ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1))) (s : ℝ) :
    ‖∫ r in u..v, (g' r - g' s)‖ ≤
      ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN hi.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN (Nat.succ_le_of_lt hi)
  have hg'_sub := hreg.intervalIntegrable_deriv_subinterval hi_mem hi1_mem
  have hnorm_int : IntervalIntegrable (fun r ↦ ‖g' r - g' s‖)
      volume (gridNode T N i) (gridNode T N (i + 1)) :=
    (hg'_sub.sub intervalIntegrable_const).norm
  by_cases huv : u ≤ v
  · calc ‖∫ r in u..v, (g' r - g' s)‖
        ≤ ∫ r in u..v, ‖g' r - g' s‖ := intervalIntegral.norm_integral_le_integral_norm huv
      _ ≤ ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
          intervalIntegral.integral_mono_interval hu.1 huv hv.2
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int
  · push Not at huv
    rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ r in v..u, (g' r - g' s)‖
        ≤ ∫ r in v..u, ‖g' r - g' s‖ := intervalIntegral.norm_integral_le_integral_norm huv.le
      _ ≤ ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
          intervalIntegral.integral_mono_interval hv.1 huv.le hu.2
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int

/-- Double-integral derivative-difference bound for $E_1^{i,i+1}$:
$\|E_1^{i,i+1}\| \le \int_{t_i}^{t_{i+1}} \int_{t_i}^{t_{i+1}}
  \|\dot{g}(r) - \dot{g}(s)\|\,dr\,ds$. -/
theorem norm_ctqSubintervalE1_le {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    ‖ctqSubintervalE1 g T N i‖ ≤
      ∫ r in gridNode T N i..gridNode T N (i + 1),
        ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  have hh_pos := gridStep_pos hreg.T_pos hN
  have hab := gridNode_le_succ hreg.T_pos.le N i
  have hm_sub := gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)
  have hstep : gridNode T N (i + 1) - gridNode T N i = gridStep T N := gridNode_succ_sub T N i
  have houter_int :
      IntervalIntegrable (fun s ↦ ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖)
        volume (gridNode T N i) (gridNode T N (i + 1)) :=
    intervalIntegrable_integral_norm_deriv_sub hreg hi_mem.1 hab hi1_mem.2
  have hstep_bound :
      ∀ t ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1)),
        ‖∫ s in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridMidpoint T N i..t, (g' r - g' s)‖ ≤
          ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
    intro t ht
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun s _ ↦
        norm_integral_deriv_sub_le_double hreg hN.ne' hi hm_sub ht s)
      houter_int
  rw [ctqSubintervalE1_eq_iterated_sub hreg hN hi, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh_pos)]
  calc (gridStep T N)⁻¹ *
        ‖∫ t in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1),
            ∫ r in gridMidpoint T N i..t, (g' r - g' s)‖
      ≤ (gridStep T N)⁻¹ *
          ∫ _t in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1),
              ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        gcongr
        exact intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun t ht ↦ hstep_bound t (Set.Ioc_subset_Icc_self ht))
          intervalIntegrable_const
    _ = ∫ s in gridNode T N i..gridNode T N (i + 1),
          ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        rw [intervalIntegral.integral_const, hstep, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hh_pos.ne', one_mul]
    _ = ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        exact intervalIntegral.integral_congr fun s _ ↦ norm_sub_rev _ _

/-- Double-integral derivative-difference bound for $E_2^{i,i+1}$:
$\|E_2^{i,i+1}\| \le \frac{1}{2} \int_{t_i}^{t_{i+1}} \int_{t_i}^{t_{i+1}}
  \|\dot{g}(r) - \dot{g}(s)\|\,dr\,ds$. -/
theorem norm_ctqSubintervalE2_le {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    ‖ctqSubintervalE2 g' T N i‖ ≤
      (1 / 2) * ∫ r in gridNode T N i..gridNode T N (i + 1),
        ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  have hh_pos := gridStep_pos hreg.T_pos hN
  have hab := gridNode_le_succ hreg.T_pos.le N i
  have hm_sub := gridMidpoint_mem_Icc_subinterval hreg.T_pos.le N i
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi)
  have hstep : gridNode T N (i + 1) - gridNode T N i = gridStep T N := gridNode_succ_sub T N i
  have houter_int :
      IntervalIntegrable (fun r ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖)
        volume (gridNode T N i) (gridNode T N (i + 1)) := by
    have heq :
        (fun r ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) =
          fun r ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s - g' r‖ :=
      funext fun r ↦ intervalIntegral.integral_congr fun s _ ↦ norm_sub_rev _ _
    rw [heq]
    exact intervalIntegrable_integral_norm_deriv_sub hreg hi_mem.1 hab hi1_mem.2
  have hinner_bound :
      ∀ r : ℝ,
        ‖(∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) +
          (∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s))‖ ≤
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
    intro r
    have hnorm_int : IntervalIntegrable (fun s ↦ ‖g' r - g' s‖)
        volume (gridNode T N i) (gridNode T N (i + 1)) :=
      (intervalIntegrable_const.sub
        (hreg.intervalIntegrable_deriv_subinterval hi_mem hi1_mem)).norm
    have h1 :
        ‖∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)‖ ≤
          ∫ s in gridNode T N i..gridMidpoint T N i, ‖g' r - g' s‖ := by
      rw [intervalIntegral.integral_symm, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm hm_sub.1
    have h2 :
        ‖∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)‖ ≤
          ∫ s in gridMidpoint T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hm_sub.2
    calc ‖(∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) +
          (∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s))‖
        ≤ ‖∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)‖ +
            ‖∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)‖ :=
          norm_add_le _ _
      _ ≤ (∫ s in gridNode T N i..gridMidpoint T N i, ‖g' r - g' s‖) +
            (∫ s in gridMidpoint T N i..gridNode T N (i + 1), ‖g' r - g' s‖) :=
          add_le_add h1 h2
      _ = ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
          intervalIntegral.integral_add_adjacent_intervals
            (hnorm_int.mono_set (by
              rw [Set.uIcc_of_le hm_sub.1, Set.uIcc_of_le hab]
              exact Set.Icc_subset_Icc_right hm_sub.2))
            (hnorm_int.mono_set (by
              rw [Set.uIcc_of_le hm_sub.2, Set.uIcc_of_le hab]
              exact Set.Icc_subset_Icc_left hm_sub.1))
  rw [ctqSubintervalE2_eq_iterated_sub hreg hN hi, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mul_pos zero_lt_two hh_pos)), intervalIntegral.integral_const,
    hstep, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
  calc (2 * gridStep T N)⁻¹ *
        (gridStep T N *
          ‖∫ r in gridNode T N i..gridNode T N (i + 1),
            ((∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) +
              (∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)))‖)
      = (1 / 2) *
          ‖∫ r in gridNode T N i..gridNode T N (i + 1),
            ((∫ s in gridMidpoint T N i..gridNode T N i, (g' r - g' s)) +
              (∫ s in gridMidpoint T N i..gridNode T N (i + 1), (g' r - g' s)))‖ := by
        field_simp
    _ ≤ (1 / 2) *
          ∫ r in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
        gcongr
        exact intervalIntegral.norm_integral_le_of_norm_le hab
          (Filter.Eventually.of_forall fun r _ ↦ hinner_bound r)
          houter_int

/-! ### Intermediate Hölder bound and main theorem -/

private theorem one_lt_p_of_reg {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) : 1 < p :=
  lt_of_lt_of_le one_lt_two hreg.two_le_p

private theorem conjugate_exponent_eq {p : ℝ} (hp : 1 < p) :
    1 / p + 1 / (p / (p - 1)) = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  field_simp
  ring

private theorem one_div_conjugate_exponent {p : ℝ} (hp : 1 < p) :
    1 / (p / (p - 1)) = 1 - 1 / p := by
  linarith [conjugate_exponent_eq hp]

/-- Total double-integral derivative-difference bound across all subintervals. -/
theorem norm_exactIntegral_sub_classicalTrapezoidal_le_sum_double {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N : ℕ} (hN : 0 < N) :
    ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
      (3 / 2) * ∑ i ∈ Finset.range N,
        ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by
  rw [exactIntegral_sub_classicalTrapezoidal_eq_sum hreg hN, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i < N := Finset.mem_range.mp hi
  calc ‖ctqSubintervalE1 g T N i + ctqSubintervalE2 g' T N i‖
      ≤ ‖ctqSubintervalE1 g T N i‖ + ‖ctqSubintervalE2 g' T N i‖ := norm_add_le _ _
    _ ≤ (∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) +
        (1 / 2) * ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
        add_le_add (norm_ctqSubintervalE1_le hreg hN hi') (norm_ctqSubintervalE2_le hreg hN hi')
    _ = (3 / 2) * ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ := by ring

/-- Intermediate Hölder bound:
$\|I[g] - Q_h[g]\| \le \frac{3}{2} \sum_{i=0}^{N-1} h^{2(1 - 1/p)}
  \bigl(\iint_{(t_i, t_{i+1})^2} \|\dot{g}(r) - \dot{g}(s)\|^p\,dr\,ds\bigr)^{1/p}$. -/
theorem ctq_intermediate_holder_bound {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N : ℕ} (hN : 0 < N) :
    ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
      (3 / 2) * ∑ i ∈ Finset.range N,
        gridStep T N ^ (2 * (1 - 1 / p)) *
          (∫ q in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            ‖g' q.1 - g' q.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hp := one_lt_p_of_reg hreg
  have hpq := conjugate_exponent_eq hp
  have h2q : 2 / (p / (p - 1)) = 2 * (1 - 1 / p) := by
    rw [div_eq_mul_one_div, one_div_conjugate_exponent hp]
  refine (norm_exactIntegral_sub_classicalTrapezoidal_le_sum_double hreg hN).trans ?_
  gcongr with i hi
  have hi' : i < N := Finset.mem_range.mp hi
  have hab := gridNode_le_succ hreg.T_pos.le N i
  have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi'.le
  have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi')
  have hprod_eq :
      (volume.prod volume).restrict
        (Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1))) =
        (volume.restrict (Set.Ioo (gridNode T N i) (gridNode T N (i + 1)))).prod
          (volume.restrict (Set.Ioo (gridNode T N i) (gridNode T N (i + 1)))) :=
    (Measure.prod_restrict _ _).symm
  have hg'_meas :
      AEStronglyMeasurable g'
        (volume.restrict (Set.Ioo (gridNode T N i) (gridNode T N (i + 1)))) :=
    (hreg.intervalIntegrable_deriv_subinterval hi_mem hi1_mem).aestronglyMeasurable.mono_set
      Set.Ioo_subset_Ioc_self
  have hF_meas :
      AEStronglyMeasurable (fun x : ℝ × ℝ ↦ ‖g' x.1 - g' x.2‖)
        ((volume.prod volume).restrict
          (Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)))) := by
    rw [hprod_eq]
    exact (hg'_meas.comp_fst.sub hg'_meas.comp_snd).norm
  have hF_int := integrableOn_deriv_sub_rpow_prod hreg hi_mem.1 hab hi1_mem.2
  have hbound := intervalIntegral_prod_le_rpow (F := fun r s ↦ ‖g' r - g' s‖)
    hab hp hpq (fun _ _ ↦ norm_nonneg _) hF_meas hF_int
  rwa [gridNode_succ_sub, h2q] at hbound

private theorem sum_subinterval_Ioo_integral_le {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ f t)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (hf_int : IntegrableOn f (Set.Ioo 0 T) volume) :
    ∑ i ∈ Finset.range N, ∫ t in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), f t ≤
      ∫ t in Set.Ioo 0 T, f t := by
  have hmeas : ∀ i ∈ Finset.range N,
      MeasurableSet (Set.Ioo (gridNode T N i) (gridNode T N (i + 1))) := fun _ _ ↦
    measurableSet_Ioo
  have hsub : ∀ i ∈ Finset.range N,
      Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ⊆ Set.Ioo 0 T := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hi_mem := gridNode_mem_Icc hT hN.ne' hi'.le
    have hi1_mem := gridNode_mem_Icc hT hN.ne' (Nat.succ_le_of_lt hi')
    exact Set.Ioo_subset_Ioo hi_mem.1 hi1_mem.2
  have hdisj :
      (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun i ↦ Set.Ioo (gridNode T N i) (gridNode T N (i + 1))) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle := gridNode_mono hT N (Nat.succ_le_of_lt hlt)
      linarith [hxi.2, hxj.1]
    · have hle := gridNode_mono hT N (Nat.succ_le_of_lt hgt)
      linarith [hxj.2, hxi.1]
  rw [← MeasureTheory.integral_biUnion_finset (Finset.range N) hmeas hdisj
    (fun i hi ↦ hf_int.mono_set (hsub i hi))]
  exact MeasureTheory.setIntegral_mono_set hf_int
    (Filter.Eventually.of_forall hf_nonneg)
    (Filter.Eventually.of_forall (Set.iUnion₂_subset hsub))

private theorem sum_subinterval_prod_Ioo_integral_le {K : ℝ × ℝ → ℝ}
    (hK_nonneg : ∀ q, 0 ≤ K q) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (hK_int : IntegrableOn K (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume)) :
    ∑ i ∈ Finset.range N,
      ∫ q in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
        Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), K q ∂(volume.prod volume) ≤
      ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T, K q ∂(volume.prod volume) := by
  have hmeas : ∀ i ∈ Finset.range N,
      MeasurableSet (Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
        Set.Ioo (gridNode T N i) (gridNode T N (i + 1))) := fun _ _ ↦
    measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : ∀ i ∈ Finset.range N,
      Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
        Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ⊆ Set.Ioo 0 T ×ˢ Set.Ioo 0 T := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hi_mem := gridNode_mem_Icc hT hN.ne' hi'.le
    have hi1_mem := gridNode_mem_Icc hT hN.ne' (Nat.succ_le_of_lt hi')
    exact Set.prod_mono (Set.Ioo_subset_Ioo hi_mem.1 hi1_mem.2)
      (Set.Ioo_subset_Ioo hi_mem.1 hi1_mem.2)
  have hdisj :
      (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun i ↦ Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1))) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle := gridNode_mono hT N (Nat.succ_le_of_lt hlt)
      linarith [hxi.1.2, hxj.1.1]
    · have hle := gridNode_mono hT N (Nat.succ_le_of_lt hgt)
      linarith [hxj.1.2, hxi.1.1]
  rw [← MeasureTheory.integral_biUnion_finset (Finset.range N) hmeas hdisj
    (fun i hi ↦ hK_int.mono_set (hsub i hi))]
  exact MeasureTheory.setIntegral_mono_set hK_int
    (Filter.Eventually.of_forall hK_nonneg)
    (Filter.Eventually.of_forall (Set.iUnion₂_subset hsub))

/-- Error bound in the boundary Sobolev case $\sigma = 1$ ($g \in W^{1,p}(0, T; \mathbb{R}^d)$):
$\|I[g] - Q_h[g]\| \le 3 T^{1 - 1/p} h \|g\|_{W^{1,p}(0, T)}$. -/
theorem classicalTrapezoidal_error_bound_sigma_one {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hσ : σ = 1) {N : ℕ} (hN : 0 < N) :
    ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
      3 * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
  have hh_pos := gridStep_pos hreg.T_pos hN
  have hp := one_lt_p_of_reg hreg
  have hp_pos := hreg.p_pos
  have hpq := conjugate_exponent_eq hp
  have h1q := one_div_conjugate_exponent hp
  set q := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp)
  have hsub_bound :
      ∀ i ∈ Finset.range N,
        (3 / 2) * ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ ≤
        3 * gridStep T N * (gridStep T N ^ (1 / q) *
          (∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)) := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hab := gridNode_le_succ hreg.T_pos.le N i
    have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi'.le
    have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi')
    have hstep : gridNode T N (i + 1) - gridNode T N i = gridStep T N := gridNode_succ_sub T N i
    have hg'_sub := hreg.intervalIntegrable_deriv_subinterval hi_mem hi1_mem
    have hnorm_int : IntervalIntegrable (fun t ↦ ‖g' t‖)
        volume (gridNode T N i) (gridNode T N (i + 1)) := hg'_sub.norm
    have htri :
        ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ ≤
        2 * gridStep T N * ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r‖ := by
      have hinner :
          ∀ r : ℝ,
            ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ ≤
              gridStep T N * ‖g' r‖ + ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
        intro r
        calc ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖
            ≤ ∫ s in gridNode T N i..gridNode T N (i + 1), (‖g' r‖ + ‖g' s‖) :=
              intervalIntegral.integral_mono_on hab
                ((intervalIntegrable_const.sub hg'_sub).norm)
                (intervalIntegrable_const.add hnorm_int)
                (fun s _ ↦ norm_sub_le _ _)
          _ = gridStep T N * ‖g' r‖ + ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖ := by
              rw [intervalIntegral.integral_add intervalIntegrable_const hnorm_int,
                intervalIntegral.integral_const, hstep, smul_eq_mul]
      have hinner_int_symm :
          IntervalIntegrable (fun r ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖)
            volume (gridNode T N i) (gridNode T N (i + 1)) := by
        have heq :
            (fun r ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖) =
              fun r ↦ ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s - g' r‖ :=
          funext fun r ↦ intervalIntegral.integral_congr fun s _ ↦ norm_sub_rev _ _
        rw [heq]
        exact intervalIntegrable_integral_norm_deriv_sub hreg hi_mem.1 hab hi1_mem.2
      calc ∫ r in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖
          ≤ ∫ r in gridNode T N i..gridNode T N (i + 1),
              (gridStep T N * ‖g' r‖ + ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' s‖) :=
            intervalIntegral.integral_mono_on hab hinner_int_symm
              ((hnorm_int.const_mul _).add intervalIntegrable_const)
              (fun r _ ↦ hinner r)
        _ = 2 * gridStep T N * ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r‖ := by
            rw [intervalIntegral.integral_add (hnorm_int.const_mul _) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hstep,
              smul_eq_mul]
            ring
    have hholder :
        ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r‖ ≤
          gridStep T N ^ (1 / q) *
            (∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p) := by
      have hmeas : AEStronglyMeasurable (fun r ↦ ‖g' r‖)
          (volume.restrict (Set.Ioc (gridNode T N i) (gridNode T N (i + 1)))) :=
        hg'_sub.aestronglyMeasurable.norm
      have hrpow_ioc : IntegrableOn (fun t ↦ ‖‖g' t‖‖ ^ p)
          (Set.Ioc (gridNode T N i) (gridNode T N (i + 1))) volume := by
        simpa only [norm_norm] using
          (integrableOn_deriv_rpow_Ioo hreg hi_mem.1 hi1_mem.2).congr_set_ae
            Ioo_ae_eq_Ioc.symm
      have hb := norm_intervalIntegral_le_rpow hab hp hpq hmeas hrpow_ioc
      simp only [norm_norm] at hb
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _),
        hstep] at hb
      rwa [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab]
    calc (3 / 2) * ∫ r in gridNode T N i..gridNode T N (i + 1),
          ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖
        ≤ (3 / 2) * (2 * gridStep T N * ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r‖) := by
          gcongr
      _ = 3 * gridStep T N * ∫ r in gridNode T N i..gridNode T N (i + 1), ‖g' r‖ := by ring
      _ ≤ 3 * gridStep T N * (gridStep T N ^ (1 / q) *
            (∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)) := by
          gcongr
  have hdisc := sum_mul_le_rpow_mul_rpow (Finset.range N) hp hpq
    (a := fun i ↦ (∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p))
    (b := fun _ ↦ gridStep T N ^ (1 / q))
    (fun _ _ ↦ Real.rpow_nonneg (MeasureTheory.integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p) _)
    (fun _ _ ↦ Real.rpow_nonneg hh_pos.le _)
  have ha_pow :
      ∀ i ∈ Finset.range N,
        ((∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)) ^ p =
        ∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p := fun i _ ↦ by
    rw [one_div]
    exact Real.rpow_inv_rpow
      (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hp_pos.ne'
  have hb_pow : (gridStep T N ^ (1 / q)) ^ q = gridStep T N := by
    rw [one_div]
    exact Real.rpow_inv_rpow hh_pos.le hq_pos.ne'
  have hsum_h :
      (∑ _i ∈ Finset.range N, (gridStep T N ^ (1 / q)) ^ q) ^ (1 / q) = T ^ (1 - 1 / p) := by
    simp_rw [hb_pow]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_gridStep_self T hN.ne', h1q]
  have hsum_int :
      (∑ i ∈ Finset.range N,
        ((∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)) ^ p) ^
        (1 / p) ≤ fracSobolevNorm g g' T σ p := by
    rw [Finset.sum_congr rfl ha_pow]
    have hle1 :
        ∑ i ∈ Finset.range N,
          ∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p ≤
        fracSobolevNorm g g' T σ p ^ p :=
      (sum_subinterval_Ioo_integral_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        hreg.T_pos.le hN hreg.integrableOn_deriv_rpow).trans
        hreg.rpow_deriv_le_fracSobolevNorm_rpow
    calc (∑ i ∈ Finset.range N,
          ∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)
        ≤ (fracSobolevNorm g g' T σ p ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦
              Real.rpow_nonneg (norm_nonneg _) p)
            hle1 (by positivity)
      _ = fracSobolevNorm g g' T σ p := by
          rw [one_div]
          exact Real.rpow_rpow_inv (fracSobolevNorm_nonneg g g' T σ p) hp_pos.ne'
  have hTp_nn : 0 ≤ T ^ (1 - 1 / p) := Real.rpow_nonneg hreg.T_pos.le _
  calc ‖exactIntegral g T - classicalTrapezoidal g T N‖
      ≤ (3 / 2) * ∑ i ∈ Finset.range N,
          ∫ r in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
        norm_exactIntegral_sub_classicalTrapezoidal_le_sum_double hreg hN
    _ = ∑ i ∈ Finset.range N, (3 / 2) *
          ∫ r in gridNode T N i..gridNode T N (i + 1),
            ∫ s in gridNode T N i..gridNode T N (i + 1), ‖g' r - g' s‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range N, 3 * gridStep T N * (gridStep T N ^ (1 / q) *
          (∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)) :=
        Finset.sum_le_sum hsub_bound
    _ = 3 * gridStep T N * ∑ i ∈ Finset.range N,
          (∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p) *
            gridStep T N ^ (1 / q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 3 * gridStep T N *
          ((∑ i ∈ Finset.range N,
            ((∫ r in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), ‖g' r‖ ^ p) ^ (1 / p)) ^ p) ^
              (1 / p) *
            (∑ _i ∈ Finset.range N, (gridStep T N ^ (1 / q)) ^ q) ^ (1 / q)) := by
        gcongr
    _ ≤ 3 * gridStep T N * (fracSobolevNorm g g' T σ p * T ^ (1 - 1 / p)) := by
        rw [hsum_h]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_int hTp_nn) (by positivity)
    _ = 3 * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
        rw [hσ, Real.rpow_one]
        ring

/-- Error bound in the fractional Sobolev case $\sigma \in (1, 2)$
($g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$):
$\|I[g] - Q_h[g]\| \le 3 T^{1 - 1/p} h^\sigma \|g\|_{W^{\sigma,p}(0, T)}$. -/
theorem classicalTrapezoidal_error_bound_sigma_gt_one {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) (hσ : 1 < σ) {N : ℕ} (hN : 0 < N) :
    ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
      3 * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
  have hh_pos := gridStep_pos hreg.T_pos hN
  have hp := one_lt_p_of_reg hreg
  have hp_pos := hreg.p_pos
  have hpq := conjugate_exponent_eq hp
  have h1q := one_div_conjugate_exponent hp
  set q := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp)
  have hexp_pos : 0 < 1 + (σ - 1) * p := by
    have : 0 < (σ - 1) * p := mul_pos (sub_pos.mpr hσ) hp_pos
    linarith
  let K : ℝ × ℝ → ℝ := fun x ↦ ‖g' x.1 - g' x.2‖ ^ p / |x.1 - x.2| ^ (1 + (σ - 1) * p)
  have hK_nonneg : ∀ x, 0 ≤ K x := fun _ ↦
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _)
  have hK_int : IntegrableOn K (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume) :=
    hreg.integrableOn_slobodeckij hσ
  have hsub_bound :
      ∀ i ∈ Finset.range N,
        gridStep T N ^ (2 * (1 - 1 / p)) *
          (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p) ≤
        gridStep T N ^ σ * (gridStep T N ^ (1 / q) *
          (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            K x ∂(volume.prod volume)) ^ (1 / p)) := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hab := gridNode_le_succ hreg.T_pos.le N i
    have hi_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' hi'.le
    have hi1_mem := gridNode_mem_Icc hreg.T_pos.le hN.ne' (Nat.succ_le_of_lt hi')
    have hstep : gridNode T N (i + 1) - gridNode T N i = gridStep T N := gridNode_succ_sub T N i
    have hsub_prod :
        Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ⊆ Set.Ioo 0 T ×ˢ Set.Ioo 0 T :=
      Set.prod_mono (Set.Ioo_subset_Ioo hi_mem.1 hi1_mem.2)
        (Set.Ioo_subset_Ioo hi_mem.1 hi1_mem.2)
    have hptwise :
        ∀ x ∈ Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
          ‖g' x.1 - g' x.2‖ ^ p ≤ gridStep T N ^ (1 + (σ - 1) * p) * K x := by
      intro x hx
      by_cases hxeq : x.1 = x.2
      · simp [hxeq, Real.zero_rpow hp_pos.ne', K]
      · have habs_pos : 0 < |x.1 - x.2| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
        have habs_le : |x.1 - x.2| ≤ gridStep T N := by
          rw [abs_le, ← hstep]
          exact ⟨by linarith [hx.1.1, hx.2.2], by linarith [hx.1.2, hx.2.1]⟩
        have hpow_le : |x.1 - x.2| ^ (1 + (σ - 1) * p) ≤ gridStep T N ^ (1 + (σ - 1) * p) :=
          Real.rpow_le_rpow habs_pos.le habs_le hexp_pos.le
        have hdenom_pos : 0 < |x.1 - x.2| ^ (1 + (σ - 1) * p) :=
          Real.rpow_pos_of_pos habs_pos _
        calc ‖g' x.1 - g' x.2‖ ^ p
            = |x.1 - x.2| ^ (1 + (σ - 1) * p) * K x := by
              dsimp only [K]; rw [mul_div_cancel₀ _ hdenom_pos.ne']
          _ ≤ gridStep T N ^ (1 + (σ - 1) * p) * K x :=
              mul_le_mul_of_nonneg_right hpow_le (hK_nonneg x)
    have hint_le :
        ∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
          ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume) ≤
        gridStep T N ^ (1 + (σ - 1) * p) *
          ∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)), K x ∂(volume.prod volume) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_deriv_sub_rpow_prod hreg hi_mem.1 hab hi1_mem.2)
        ((hK_int.mono_set hsub_prod).const_mul _)
        (measurableSet_Ioo.prod measurableSet_Ioo) hptwise
    have hrpow_le :
        (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
          ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p) ≤
        gridStep T N ^ (1 / p + σ - 1) *
          (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            K x ∂(volume.prod volume)) ^ (1 / p) := by
      calc (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p)
          ≤ (gridStep T N ^ (1 + (σ - 1) * p) *
              ∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                K x ∂(volume.prod volume)) ^ (1 / p) :=
            Real.rpow_le_rpow
              (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
              hint_le (by positivity)
        _ = (gridStep T N ^ (1 + (σ - 1) * p)) ^ (1 / p) *
              (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                K x ∂(volume.prod volume)) ^ (1 / p) :=
            Real.mul_rpow (Real.rpow_nonneg hh_pos.le _) (MeasureTheory.integral_nonneg hK_nonneg)
        _ = gridStep T N ^ (1 / p + σ - 1) *
              (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                K x ∂(volume.prod volume)) ^ (1 / p) := by
            rw [← Real.rpow_mul hh_pos.le]
            congr 2
            field_simp
            ring
    calc gridStep T N ^ (2 * (1 - 1 / p)) *
          (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p)
        ≤ gridStep T N ^ (2 * (1 - 1 / p)) *
            (gridStep T N ^ (1 / p + σ - 1) *
              (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                K x ∂(volume.prod volume)) ^ (1 / p)) := by
          gcongr
      _ = (gridStep T N ^ (2 * (1 - 1 / p)) * gridStep T N ^ (1 / p + σ - 1)) *
            (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
              Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
              K x ∂(volume.prod volume)) ^ (1 / p) := by ring
      _ = gridStep T N ^ σ * (gridStep T N ^ (1 / q) *
            (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
              Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
              K x ∂(volume.prod volume)) ^ (1 / p)) := by
          rw [← Real.rpow_add hh_pos, ← mul_assoc, ← Real.rpow_add hh_pos, h1q]
          congr 2
          ring
  have hdisc := sum_mul_le_rpow_mul_rpow (Finset.range N) hp hpq
    (a := fun i ↦
      (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
        Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
        K x ∂(volume.prod volume)) ^ (1 / p))
    (b := fun _ ↦ gridStep T N ^ (1 / q))
    (fun _ _ ↦ Real.rpow_nonneg (MeasureTheory.integral_nonneg hK_nonneg) _)
    (fun _ _ ↦ Real.rpow_nonneg hh_pos.le _)
  have ha_pow :
      ∀ i ∈ Finset.range N,
        ((∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
          K x ∂(volume.prod volume)) ^ (1 / p)) ^ p =
        ∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
          K x ∂(volume.prod volume) := fun i _ ↦ by
    rw [one_div]
    exact Real.rpow_inv_rpow (MeasureTheory.integral_nonneg hK_nonneg) hp_pos.ne'
  have hb_pow : (gridStep T N ^ (1 / q)) ^ q = gridStep T N := by
    rw [one_div]
    exact Real.rpow_inv_rpow hh_pos.le hq_pos.ne'
  have hsum_h :
      (∑ _i ∈ Finset.range N, (gridStep T N ^ (1 / q)) ^ q) ^ (1 / q) = T ^ (1 - 1 / p) := by
    simp_rw [hb_pow]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_gridStep_self T hN.ne', h1q]
  have hsum_int :
      (∑ i ∈ Finset.range N,
        ((∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
          Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
          K x ∂(volume.prod volume)) ^ (1 / p)) ^ p) ^ (1 / p) ≤
        fracSobolevNorm g g' T σ p := by
    rw [Finset.sum_congr rfl ha_pow]
    have hle1 :
        ∑ i ∈ Finset.range N,
          ∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            K x ∂(volume.prod volume) ≤
        fracSobolevNorm g g' T σ p ^ p :=
      (sum_subinterval_prod_Ioo_integral_le hK_nonneg hreg.T_pos.le hN hK_int).trans
        (hreg.slobodeckij_le_fracSobolevNorm_rpow hσ)
    calc (∑ i ∈ Finset.range N,
          ∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
            Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
            K x ∂(volume.prod volume)) ^ (1 / p)
        ≤ (fracSobolevNorm g g' T σ p ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg hK_nonneg)
            hle1 (by positivity)
      _ = fracSobolevNorm g g' T σ p := by
          rw [one_div]
          exact Real.rpow_rpow_inv (fracSobolevNorm_nonneg g g' T σ p) hp_pos.ne'
  have hTp_nn : 0 ≤ T ^ (1 - 1 / p) := Real.rpow_nonneg hreg.T_pos.le _
  have h32 :
      ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
        (3 / 2) * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
    calc ‖exactIntegral g T - classicalTrapezoidal g T N‖
        ≤ (3 / 2) * ∑ i ∈ Finset.range N,
            gridStep T N ^ (2 * (1 - 1 / p)) *
              (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                ‖g' x.1 - g' x.2‖ ^ p ∂(volume.prod volume)) ^ (1 / p) :=
          ctq_intermediate_holder_bound hreg hN
      _ ≤ (3 / 2) * ∑ i ∈ Finset.range N,
            gridStep T N ^ σ * (gridStep T N ^ (1 / q) *
              (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                K x ∂(volume.prod volume)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsub_bound) (by norm_num)
      _ = (3 / 2) * gridStep T N ^ σ * ∑ i ∈ Finset.range N,
            (∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
              Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
              K x ∂(volume.prod volume)) ^ (1 / p) * gridStep T N ^ (1 / q) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (3 / 2) * gridStep T N ^ σ *
            ((∑ i ∈ Finset.range N,
              ((∫ x in Set.Ioo (gridNode T N i) (gridNode T N (i + 1)) ×ˢ
                Set.Ioo (gridNode T N i) (gridNode T N (i + 1)),
                K x ∂(volume.prod volume)) ^ (1 / p)) ^ p) ^ (1 / p) *
              (∑ _i ∈ Finset.range N, (gridStep T N ^ (1 / q)) ^ q) ^ (1 / q)) := by
          gcongr
      _ ≤ (3 / 2) * gridStep T N ^ σ * (fracSobolevNorm g g' T σ p * T ^ (1 - 1 / p)) := by
          rw [hsum_h]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_int hTp_nn)
            (by positivity)
      _ = (3 / 2) * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by ring
  have hnonneg :
      0 ≤ T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p :=
    mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hreg.T_pos.le _) (Real.rpow_nonneg hh_pos.le _))
      (fracSobolevNorm_nonneg g g' T σ p)
  nlinarith

/-- Main error bound for classical trapezoidal quadrature: for $g \in W^{\sigma,p}(0, T;
\mathbb{R}^d)$ with $\sigma \in [1, 2)$
and $p \in [2, \infty)$,
$\|I[g] - Q_h[g]\| \le 3 T^{1 - 1/p} h^\sigma \|g\|_{W^{\sigma,p}(0, T)}$. -/
theorem classicalTrapezoidal_error_bound {d : ℕ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}
    (hreg : HasFracSobolevReg g g' T σ p) {N : ℕ} (hN : 0 < N) :
    ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
      3 * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
  rcases eq_or_lt_of_le hreg.one_le_sigma with hσ | hσ
  · exact classicalTrapezoidal_error_bound_sigma_one hreg hσ.symm hN
  · exact classicalTrapezoidal_error_bound_sigma_gt_one hreg hσ hN

/-- Existential-constant form of Theorem `\label{thm:general_trap}`: for every $p \in \mathbb{R}$
there exists $C > 0$ depending only on $p$ such that
$\|I[g] - Q_h[g]\| \le C T^{1 - 1/p} h^\sigma \|g\|_{W^{\sigma,p}(0, T)}$ whenever
$g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$. -/
theorem classicalTrapezoidal_error_bound_exists_const {p : ℝ} :
    ∃ C > 0, ∀ {d : ℕ} (g g' : ℝ → EuclideanSpace ℝ (Fin d)) {T σ : ℝ},
      HasFracSobolevReg g g' T σ p → ∀ {N : ℕ}, 0 < N →
      ‖exactIntegral g T - classicalTrapezoidal g T N‖ ≤
        C * T ^ (1 - 1 / p) * gridStep T N ^ σ * fracSobolevNorm g g' T σ p := by
  refine ⟨3, by norm_num, ?_⟩
  intro d g g' T σ hreg N hN
  exact classicalTrapezoidal_error_bound hreg hN

end Papers.arxiv_2011_15086
