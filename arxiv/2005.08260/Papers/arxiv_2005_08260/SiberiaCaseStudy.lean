module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina V. Gromova, Anna V. Tur, Polina
   I. Barsuk, "A Pollution Control Problem for the Aluminum Production in Eastern Siberia:
   Differential Game Approach", arXiv:2005.08260, https://arxiv.org/abs/2005.08260. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08260.CoalitionShapley

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eastern Siberia Aluminum Smelters Differential Game Case Study

This module formalizes Section 3 and the Conclusion of Gromova, Tur, and Barsuk
(`arXiv:2005.08260v1`), calibrating and analyzing the three-player differential game of
pollution control for the Krasnoyarsk (KrAS, player `0`), Bratsk (BrAS, player `1`), and
Irkutsk (IrAS, player `2`) aluminum smelters in Eastern Siberia:

- **2016 data calibration** (eq. (11), Table 1): operating profits $P_i$, air
  emissions $V_i$, pollution payments $L_i$, and calibrated model coefficients $b_i = P_i / V_i$
  and $d_i = L_i / (V_1 + V_2 + V_3)$.
- **No-switching and global optimality verification** (Section 3): verification of
  $T \le t_0 + b_i / d_i$ and $T \le t_0 + b_i / d_N$ on $[0, 0.4]$ under both adverse
  ($\delta = 0.02$) and normal ($\delta = 0.2$) meteorological conditions, establishing global
  Nash equilibrium (`IsNashEquilibriumOn`) and global joint cooperative optimality.
- **Exact symbolic and numerical verification of Tables 2–6**: closed-form Nash controls
  $u_i^{\mathrm{NE}}$, cooperative controls $u_i^*$, instantaneous and terminal pollution
  reductions $x^{\mathrm{NE}}(T) - x^*(T)$, initial-stock-dependent Nash payoffs
  $K_i(x_0, T - t_0, u^{\mathrm{NE}})$, joint cooperative payoffs $\sum K_i(u^*)$,
  Gromova–Marova characteristic values $V^\eta(S, x_0, T - t_0)$, and Shapley values
  $\mathrm{Sh}_i(x_0, T - t_0)$ and cooperation gains.
- **Qualitative policy conclusions** (Section 3 & Conclusion): strict profitability of
  cooperation for every smelter, ordering of cooperation gains by pollution fine $d_i$, and
  strict amplification of both cooperation incentives and terminal pollution reduction during
  adverse weather conditions ($\delta = 0.02$ vs. $\delta = 0.2$).

## Main declarations

- `Papers.arxiv_2005_08260.Smelter`, `smelterProfit`, `smelterEmission`, `smelterPayment`,
  `calibratedB`, `calibratedD`, `siberiaB`, `siberiaD`, `siberiaT₀`, `siberiaT`, `deltaAdverse`,
  `deltaNormal`: RUSAL 2016 data and calibrated parameters.
- `Papers.arxiv_2005_08260.siberia_nash_equilibrium`, `siberia_coop_optimal`,
  `siberia_nashControl_adverse`, `siberia_nashControl_normal`, `siberia_coopControl_adverse`,
  `siberia_coopControl_normal`, `siberia_total_emission_diff`, `siberia_terminal_stock_diff_exact`.
- `Papers.arxiv_2005_08260.siberia_table2_nash_payoffs`, `siberia_table2_nash_payoffs_exact`,
  `siberia_table4_summary`, `siberia_table5_values`, `siberia_table5_values_exact`,
  `siberia_table6_shapley_values`, `siberia_table6_shapley_values_exact`,
  `siberia_table6_cooperation_gains`.
- `Papers.arxiv_2005_08260.siberia_cooperation_beneficial_all`, `siberia_gain_ordered_by_fine`,
  `siberia_adverse_weather_amplification`.

## Source correspondence

- `Gromova_Tur_Barsuk.tex`, Section 3 (eq. (11),
  Tables 1–6, lines 334–563) and Conclusion (lines 600–611), `arXiv:2005.08260v1`.

## Formalization notes

- Table 1 / Section 3 typographical slips (`58780,2` vs `58750.2` and `$L_2 = 18830$` subscript
  for IrAS), Table 3 truncated `4947,0` vs `4947.05`, and minor intermediate-rounding shifts in
  Tables 4–6; documented in `README.md` (`## Formalization Notes`).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2005_08260

open GameTheory CooperativeGame

section CalibrationAndParameters

/-- Player index type for the three Eastern Siberia aluminum smelters:
`0` = Krasnoyarsk (KrAS), `1` = Bratsk (BrAS), `2` = Irkutsk (IrAS). -/
abbrev Smelter := Fin 3

/-- 2016 operating profits $P_i$ in rubles (3412.23, 2979.51, and 1230.92 million rubles). -/
@[expose] noncomputable def smelterProfit : Smelter → ℝ :=
  ![3412.23e6, 2979.51e6, 1230.92e6]

/-- 2016 air emissions $V_i$ in tons (57800, 83578.707, and 25694.1 tons). -/
@[expose] noncomputable def smelterEmission : Smelter → ℝ :=
  ![57800, 83578.707, 25694.1]

/-- 2016 air-pollution payments $L_i$ in rubles (87723.95 thousand rubles for KrAS,
$0.9 \times 65278 = 58750.2$ thousand rubles for BrAS, and 18830 thousand rubles for IrAS). -/
@[expose] noncomputable def smelterPayment : Smelter → ℝ :=
  ![87723.95e3, 0.9 * 65278e3, 18830e3]

/-- Calibrated revenue parameter $b_i = P_i / V_i$. -/
@[expose] noncomputable def calibratedB (i : Smelter) : ℝ :=
  smelterProfit i / smelterEmission i

/-- Calibrated pollution fine parameter $d_i = L_i / (V_1 + V_2 + V_3)$. -/
@[expose] noncomputable def calibratedD (i : Smelter) : ℝ :=
  smelterPayment i / ∑ j : Smelter, smelterEmission j

/-- Rounded revenue parameters $b = (59035.12, 35649.15, 47906.72)$. -/
@[expose] noncomputable def siberiaB : Smelter → ℝ :=
  ![59035.12, 35649.15, 47906.72]

/-- Rounded pollution fine parameters $d = (525.06, 351.64, 112.71)$. -/
@[expose] noncomputable def siberiaD : Smelter → ℝ :=
  ![525.06, 351.64, 112.71]

/-- Initial time $t_0 = 0$. -/
@[expose] def siberiaT₀ : ℝ := 0

/-- Terminal horizon $T = 0.4$. -/
@[expose] def siberiaT : ℝ := 0.4

/-- Adverse-weather self-cleaning rate $\delta = 0.02$ (winter inversions). -/
@[expose] noncomputable def deltaAdverse : ℝ := 0.02

/-- Normal-weather self-cleaning rate $\delta = 0.2$. -/
@[expose] noncomputable def deltaNormal : ℝ := 0.2

/-- Verification of the volume-proportional profit split of 4210.43 million rubles between BrAS
(1,005,500 tons) and IrAS (415,400 tons). -/
theorem siberia_joint_profit_split :
    |4210.43e6 * (1005500 / (1005500 + 415400)) - smelterProfit 1| < 1e4 ∧
      |4210.43e6 * (415400 / (1005500 + 415400)) - smelterProfit 2| < 1e4 := by
  simp only [smelterProfit, Matrix.cons_val_one, Matrix.cons_val_two, abs_lt]
  constructor <;> constructor <;> norm_num

/-- Verification that the rounded parameters `siberiaB` match $P_i / V_i$ to two decimal
places. -/
theorem calibratedB_approx_siberiaB (i : Smelter) :
    |calibratedB i - siberiaB i| < 0.01 := by
  fin_cases i <;>
    simp only [calibratedB, smelterProfit, smelterEmission, siberiaB, abs_lt] <;>
    constructor <;> norm_num

/-- Verification that the rounded parameters `siberiaD` match $L_i / (V_1 + V_2 + V_3)$ to two
decimal places. -/
theorem calibratedD_approx_siberiaD (i : Smelter) :
    |calibratedD i - siberiaD i| < 0.01 := by
  fin_cases i <;>
    simp only [calibratedD, smelterPayment, smelterEmission, siberiaD, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, abs_lt] <;>
    constructor <;> norm_num

/-- Aggregate revenue parameter $b_N = 142590.99$ and aggregate fine $d_N = 989.41$. -/
theorem siberia_sum_params :
    (∑ i : Smelter, siberiaB i) = 142590.99 ∧
      (∑ i : Smelter, siberiaD i) = 989.41 := by
  simp only [Fin.sum_univ_three, siberiaB, siberiaD,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  constructor <;> norm_num

/-- Positivity of `siberiaB` and `siberiaD`. -/
theorem siberia_params_pos :
    (∀ i : Smelter, 0 < siberiaB i) ∧ (∀ i : Smelter, 0 < siberiaD i) := by
  constructor
  · intro i
    fin_cases i <;>
      simp [siberiaB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons] <;>
      norm_num
  · intro i
    fin_cases i <;>
      simp [siberiaD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons] <;>
      norm_num

/-- No-switching horizon inequality $T \le t_0 + b_i / d_i$ and $T \le t_0 + b_i / d_N$ for all
three smelters. -/
theorem siberia_no_switching :
    (∀ i : Smelter, siberiaT ≤ siberiaT₀ + siberiaB i / siberiaD i) ∧
      (∀ i : Smelter, siberiaT ≤ siberiaT₀ + siberiaB i / ∑ j : Smelter, siberiaD j) := by
  constructor
  · intro i
    fin_cases i <;>
      simp only [siberiaT, siberiaT₀, siberiaB, siberiaD] <;>
      norm_num
  · intro i
    fin_cases i <;>
      simp only [siberiaT, siberiaT₀, siberiaB, siberiaD, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num

/-- Global open-loop Nash equilibrium property for the interior profile `nashControl` in both
adverse ($\delta = 0.02$) and normal ($\delta = 0.2$) weather regimes. -/
theorem siberia_nash_equilibrium (x₀ : ℝ) :
    IsNashEquilibriumOn (admissibleControlSet siberiaB siberiaT₀ siberiaT)
      (fun i u ↦ playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse u i)
      (nashControl siberiaB siberiaD deltaAdverse siberiaT) ∧
    IsNashEquilibriumOn (admissibleControlSet siberiaB siberiaT₀ siberiaT)
      (fun i u ↦ playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal u i)
      (nashControl siberiaB siberiaD deltaNormal siberiaT) := by
  have ht₀ : siberiaT₀ ≤ siberiaT := by norm_num [siberiaT₀, siberiaT]
  have hb := siberia_params_pos.1
  have hd := siberia_params_pos.2
  have hT := siberia_no_switching.1
  exact ⟨isNashEquilibriumOn_nashControl_of_T_le ht₀ (by norm_num [deltaAdverse]) hb hd hT,
    isNashEquilibriumOn_nashControl_of_T_le ht₀ (by norm_num [deltaNormal]) hb hd hT⟩

/-- Global joint-payoff optimality of `coopControl` in both adverse ($\delta = 0.02$) and normal
($\delta = 0.2$) weather regimes. -/
theorem siberia_coop_optimal (x₀ : ℝ) {u : Smelter → ℝ → ℝ}
    (hu : u ∈ Set.pi Set.univ (admissibleControlSet siberiaB siberiaT₀ siberiaT)) :
    jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse u ≤
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (coopControl siberiaB siberiaD deltaAdverse siberiaT) ∧
    jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal u ≤
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (coopControl siberiaB siberiaD deltaNormal siberiaT) := by
  have ht₀ : siberiaT₀ ≤ siberiaT := by norm_num [siberiaT₀, siberiaT]
  have hb := siberia_params_pos.1
  have hd : 0 < ∑ j : Smelter, siberiaD j := by
    rw [siberia_sum_params.2]
    norm_num
  have hT := siberia_no_switching.2
  exact ⟨jointPayoff_le_coopControl_of_T_le ht₀ (by norm_num [deltaAdverse]) hb hd hT hu,
    jointPayoff_le_coopControl_of_T_le ht₀ (by norm_num [deltaNormal]) hb hd hT hu⟩

end CalibrationAndParameters

section ExactStrategiesAndEmissions

/-- Exact open-loop Nash equilibrium strategies for KrAS, BrAS, and IrAS under adverse weather
($\delta = 0.02$). -/
theorem siberia_nashControl_adverse (t : ℝ) :
    nashControl siberiaB siberiaD deltaAdverse siberiaT 0 t =
      32782.12 + 26253 * Real.exp (0.02 * t - 0.008) ∧
    nashControl siberiaB siberiaD deltaAdverse siberiaT 1 t =
      18067.15 + 17582 * Real.exp (0.02 * t - 0.008) ∧
    nashControl siberiaB siberiaD deltaAdverse siberiaT 2 t =
      42271.22 + 5635.5 * Real.exp (0.02 * t - 0.008) := by
  simp only [nashControl_apply, siberiaB, siberiaD, deltaAdverse, siberiaT,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    · have hexp : (0.02 : ℝ) * (t - 0.4) = 0.02 * t - 0.008 := by ring
      rw [hexp]
      norm_num

/-- Exact open-loop Nash equilibrium strategies for KrAS, BrAS, and IrAS under normal weather
($\delta = 0.2$). -/
theorem siberia_nashControl_normal (t : ℝ) :
    nashControl siberiaB siberiaD deltaNormal siberiaT 0 t =
      56409.82 + 2625.3 * Real.exp (0.2 * t - 0.08) ∧
    nashControl siberiaB siberiaD deltaNormal siberiaT 1 t =
      33890.95 + 1758.2 * Real.exp (0.2 * t - 0.08) ∧
    nashControl siberiaB siberiaD deltaNormal siberiaT 2 t =
      47343.17 + 563.55 * Real.exp (0.2 * t - 0.08) := by
  simp only [nashControl_apply, siberiaB, siberiaD, deltaNormal, siberiaT,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    · have hexp : (0.2 : ℝ) * (t - 0.4) = 0.2 * t - 0.08 := by ring
      rw [hexp]
      norm_num

/-- Exact optimal cooperative strategies for KrAS, BrAS, and IrAS under adverse weather
($\delta = 0.02$). -/
theorem siberia_coopControl_adverse (t : ℝ) :
    coopControl siberiaB siberiaD deltaAdverse siberiaT 0 t =
      9564.62 + 49470.5 * Real.exp (0.02 * t - 0.008) ∧
    coopControl siberiaB siberiaD deltaAdverse siberiaT 1 t =
      -13821.35 + 49470.5 * Real.exp (0.02 * t - 0.008) ∧
    coopControl siberiaB siberiaD deltaAdverse siberiaT 2 t =
      -1563.78 + 49470.5 * Real.exp (0.02 * t - 0.008) := by
  simp only [coopControl_apply, siberiaB, siberiaD, deltaAdverse, siberiaT, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    · have hexp : (0.02 : ℝ) * (t - 0.4) = 0.02 * t - 0.008 := by ring
      rw [hexp]
      norm_num

/-- Exact optimal cooperative strategies for KrAS, BrAS, and IrAS under normal weather
($\delta = 0.2$). -/
theorem siberia_coopControl_normal (t : ℝ) :
    coopControl siberiaB siberiaD deltaNormal siberiaT 0 t =
      54088.07 + 4947.05 * Real.exp (0.2 * t - 0.08) ∧
    coopControl siberiaB siberiaD deltaNormal siberiaT 1 t =
      30702.1 + 4947.05 * Real.exp (0.2 * t - 0.08) ∧
    coopControl siberiaB siberiaD deltaNormal siberiaT 2 t =
      42959.67 + 4947.05 * Real.exp (0.2 * t - 0.08) := by
  simp only [coopControl_apply, siberiaB, siberiaD, deltaNormal, siberiaT, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    · have hexp : (0.2 : ℝ) * (t - 0.4) = 0.2 * t - 0.08 := by ring
      rw [hexp]
      norm_num

/-- Exact instantaneous total emission reduction $\sum_i u_i^{\mathrm{NE}}(t) - \sum_i u_i^*(t)$
under adverse and normal weather. -/
theorem siberia_total_emission_diff (t : ℝ) :
    (∑ i : Smelter, nashControl siberiaB siberiaD deltaAdverse siberiaT i t) -
      (∑ i : Smelter, coopControl siberiaB siberiaD deltaAdverse siberiaT i t) =
        98941 * (1 - Real.exp (0.02 * t - 0.008)) ∧
    (∑ i : Smelter, nashControl siberiaB siberiaD deltaNormal siberiaT i t) -
      (∑ i : Smelter, coopControl siberiaB siberiaD deltaNormal siberiaT i t) =
        9894.1 * (1 - Real.exp (0.2 * t - 0.08)) := by
  constructor
  · have h := sum_coopControl_sub_sum_nashControl siberiaB siberiaD (δ := deltaAdverse)
      (by norm_num [deltaAdverse]) siberiaT t
    rw [siberia_sum_params.2] at h
    have hexp : deltaAdverse * (t - siberiaT) = 0.02 * t - 0.008 := by
      simp only [deltaAdverse, siberiaT]
      ring
    rw [hexp] at h
    simp only [Fintype.card_fin, Nat.cast_ofNat, deltaAdverse] at h ⊢
    norm_num at h ⊢
    linarith
  · have h := sum_coopControl_sub_sum_nashControl siberiaB siberiaD (δ := deltaNormal)
      (by norm_num [deltaNormal]) siberiaT t
    rw [siberia_sum_params.2] at h
    have hexp : deltaNormal * (t - siberiaT) = 0.2 * t - 0.08 := by
      simp only [deltaNormal, siberiaT]
      ring
    rw [hexp] at h
    simp only [Fintype.card_fin, Nat.cast_ofNat, deltaNormal] at h ⊢
    norm_num at h ⊢
    linarith

/-- Exact terminal pollution stock reduction $x^{\mathrm{NE}}(T) - x^*(T)$ independent of the
initial stock $x_0$. -/
theorem siberia_terminal_stock_diff_exact (x₀ : ℝ) :
    nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT -
      coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT =
        98941 / (2 * 0.02) - (98941 / 0.02) * Real.exp (-0.008) +
          (98941 / (2 * 0.02)) * Real.exp (-0.016) ∧
    nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT -
      coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT =
        9894.1 / (2 * 0.2) - (9894.1 / 0.2) * Real.exp (-0.08) +
          (9894.1 / (2 * 0.2)) * Real.exp (-0.16) := by
  constructor
  · simp only [nashTrajectory_apply, coopTrajectory_apply, siberia_sum_params.1,
      siberia_sum_params.2, siberiaT₀, siberiaT, deltaAdverse, Fintype.card_fin, Nat.cast_ofNat]
    have h0 : (0.02 : ℝ) * 0 = 0 := by ring
    have h1 : (0.02 : ℝ) * (0 - 0.4) = -0.008 := by ring
    have h2 : -(0.02 : ℝ) * 0.4 = -0.008 := by ring
    have h3 : (0.02 : ℝ) * (0.4 - 0.4) = 0 := by ring
    have hexp2 : Real.exp (-0.008 : ℝ) * Real.exp (-0.008 : ℝ) = Real.exp (-0.016 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [h0, h1, h2, h3, Real.exp_zero]
    calc
      (1 * (x₀ - 142590.99 / 0.02 + 989.41 / 0.02 ^ 2 -
          989.41 / (2 * 0.02 ^ 2) * Real.exp (-0.008)) * Real.exp (-0.008) +
        989.41 / (2 * 0.02 ^ 2) * 1 + 142590.99 / 0.02 - 989.41 / 0.02 ^ 2) -
      (1 * (x₀ - 142590.99 / 0.02 + 3 * 989.41 / 0.02 ^ 2 -
          3 * 989.41 / (2 * 0.02 ^ 2) * Real.exp (-0.008)) * Real.exp (-0.008) +
        3 * 989.41 / (2 * 0.02 ^ 2) * 1 + 142590.99 / 0.02 - 3 * 989.41 / 0.02 ^ 2)
        = 98941 / (2 * 0.02) - (98941 / 0.02) * Real.exp (-0.008) +
            (98941 / (2 * 0.02)) * (Real.exp (-0.008) * Real.exp (-0.008)) := by ring
      _ = 98941 / (2 * 0.02) - (98941 / 0.02) * Real.exp (-0.008) +
            (98941 / (2 * 0.02)) * Real.exp (-0.016) := by rw [hexp2]
  · simp only [nashTrajectory_apply, coopTrajectory_apply, siberia_sum_params.1,
      siberia_sum_params.2, siberiaT₀, siberiaT, deltaNormal, Fintype.card_fin, Nat.cast_ofNat]
    have h0 : (0.2 : ℝ) * 0 = 0 := by ring
    have h1 : (0.2 : ℝ) * (0 - 0.4) = -0.08 := by ring
    have h2 : -(0.2 : ℝ) * 0.4 = -0.08 := by ring
    have h3 : (0.2 : ℝ) * (0.4 - 0.4) = 0 := by ring
    have hexp2 : Real.exp (-0.08 : ℝ) * Real.exp (-0.08 : ℝ) = Real.exp (-0.16 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [h0, h1, h2, h3, Real.exp_zero]
    calc
      (1 * (x₀ - 142590.99 / 0.2 + 989.41 / 0.2 ^ 2 -
          989.41 / (2 * 0.2 ^ 2) * Real.exp (-0.08)) * Real.exp (-0.08) +
        989.41 / (2 * 0.2 ^ 2) * 1 + 142590.99 / 0.2 - 989.41 / 0.2 ^ 2) -
      (1 * (x₀ - 142590.99 / 0.2 + 3 * 989.41 / 0.2 ^ 2 -
          3 * 989.41 / (2 * 0.2 ^ 2) * Real.exp (-0.08)) * Real.exp (-0.08) +
        3 * 989.41 / (2 * 0.2 ^ 2) * 1 + 142590.99 / 0.2 - 3 * 989.41 / 0.2 ^ 2)
        = 9894.1 / (2 * 0.2) - (9894.1 / 0.2) * Real.exp (-0.08) +
            (9894.1 / (2 * 0.2)) * (Real.exp (-0.08) * Real.exp (-0.08)) := by ring
      _ = 9894.1 / (2 * 0.2) - (9894.1 / 0.2) * Real.exp (-0.08) +
            (9894.1 / (2 * 0.2)) * Real.exp (-0.16) := by rw [hexp2]

end ExactStrategiesAndEmissions

section NumericalTablesAndConclusions

private lemma exp_neg_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((∑ m ∈ Finset.range 10, x ^ m / m.factorial) + x ^ 10 * 11 / (3628800 * 10))⁻¹ ≤
        Real.exp (-x) ∧
      Real.exp (-x) ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial)⁻¹ := by
  have hlow : ∑ m ∈ Finset.range 10, x ^ m / m.factorial ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 10
  have hhigh :
      Real.exp x ≤
        (∑ m ∈ Finset.range 10, x ^ m / m.factorial) + x ^ 10 * 11 / (3628800 * 10) := by
    have h := Real.exp_bound' hx0 hx1 (n := 10) (by norm_num)
    norm_num [Nat.factorial] at h ⊢
    exact h
  have hsum_pos : 0 < ∑ m ∈ Finset.range 10, x ^ m / m.factorial := by
    have h0 : (0 : ℝ) < x ^ 0 / ((0 : ℕ).factorial : ℝ) := by norm_num
    have hmem : 0 ∈ Finset.range 10 := by decide
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun m : ℕ ↦ x ^ m / (m.factorial : ℝ))
        (fun m _ ↦ by positivity) hmem)
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ (Real.exp_pos x) hhigh, inv_anti₀ hsum_pos hlow⟩

private lemma exp_siberia_bounds :
    ((49601595741853 / 50000000000000 : ℝ) ≤ Real.exp (-0.008) ∧
      Real.exp (-0.008) ≤ 99203191483707 / 100000000000000) ∧
    ((12301591500691 / 12500000000000 : ℝ) ≤ Real.exp (-0.016) ∧
      Real.exp (-0.016) ≤ 98412732005529 / 100000000000000) ∧
    ((92311634638663 / 100000000000000 : ℝ) ≤ Real.exp (-0.08) ∧
      Real.exp (-0.08) ≤ 11538954329833 / 12500000000000) ∧
    ((85214378896621 / 100000000000000 : ℝ) ≤ Real.exp (-0.16) ∧
      Real.exp (-0.16) ≤ 42607189448311 / 50000000000000) := by
  have b1 := exp_neg_bounds (x := 0.008) (by norm_num) (by norm_num)
  have b2 := exp_neg_bounds (x := 0.016) (by norm_num) (by norm_num)
  have b3 := exp_neg_bounds (x := 0.08) (by norm_num) (by norm_num)
  have b4 := exp_neg_bounds (x := 0.16) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    at b1 b2 b3 b4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

private lemma affine_bound_shift {y a₁ b₁ a₂ b₂ ε₁ η₁ ε₂ η₂ x₀ : ℝ}
    (hy : |y - (a₁ - b₁ * x₀)| < ε₁ + η₁ * |x₀|)
    (ha : ε₁ + |a₁ - a₂| ≤ ε₂) (hb : η₁ + |b₁ - b₂| ≤ η₂) :
    |y - (a₂ - b₂ * x₀)| < ε₂ + η₂ * |x₀| := by
  have hdiff : |(a₁ - b₁ * x₀) - (a₂ - b₂ * x₀)| ≤ |a₁ - a₂| + |b₁ - b₂| * |x₀| := by
    calc
      |(a₁ - b₁ * x₀) - (a₂ - b₂ * x₀)| = |(a₁ - a₂) + (-(b₁ - b₂)) * x₀| := by ring_nf
      _ ≤ |a₁ - a₂| + |(-(b₁ - b₂)) * x₀| := abs_add_le _ _
      _ = |a₁ - a₂| + |b₁ - b₂| * |x₀| := by rw [abs_mul, abs_neg]
  have htri : |y - (a₂ - b₂ * x₀)| ≤ |y - (a₁ - b₁ * x₀)| + |(a₁ - b₁ * x₀) - (a₂ - b₂ * x₀)| :=
    abs_sub_le _ _ _
  have hmul : η₁ * |x₀| + |b₁ - b₂| * |x₀| ≤ η₂ * |x₀| := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg x₀)
  linarith

private lemma nash_payoff_adverse_bounds (x₀ : ℝ) :
    |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0 -
      (691063606.10553 - 209.18614 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1 -
      (250177865.59602 - 140.09487 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2 -
      (457730701.61982 - 44.90414 * x₀)| < 0.01 + 0.0001 * |x₀| := by
  have h0 := playerPayoff_nashControl_eq_affineExpPayoff siberiaB siberiaD
    (t₀ := siberiaT₀) (T := siberiaT) (x₀ := x₀) (δ := deltaAdverse) (by norm_num [deltaAdverse]) 0
  have h1 := playerPayoff_nashControl_eq_affineExpPayoff siberiaB siberiaD
    (t₀ := siberiaT₀) (T := siberiaT) (x₀ := x₀) (δ := deltaAdverse) (by norm_num [deltaAdverse]) 1
  have h2 := playerPayoff_nashControl_eq_affineExpPayoff siberiaB siberiaD
    (t₀ := siberiaT₀) (T := siberiaT) (x₀ := x₀) (δ := deltaAdverse) (by norm_num [deltaAdverse]) 2
  rw [h0, h1, h2]
  simp only [affineExpPayoff_apply, Fin.sum_univ_three, siberiaB, siberiaD, siberiaT₀, siberiaT,
    deltaAdverse, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hn1 : -(0.02 : ℝ) * (0.4 - 0) = -0.008 := by norm_num
  have hn2 : -2 * (0.02 : ℝ) * (0.4 - 0) = -0.016 := by norm_num
  rw [hn1, hn2]
  norm_num [Matrix.vecHead, Matrix.vecTail]
  obtain ⟨⟨e1L, e1U⟩, ⟨e2L, e2U⟩, _, _⟩ := exp_siberia_bounds
  have hx0_bounds : -|x₀| ≤ x₀ ∧ x₀ ≤ |x₀| := ⟨neg_abs_le x₀, le_abs_self x₀⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [abs_lt]
      constructor <;> nlinarith [hx0_bounds.1, hx0_bounds.2]

private lemma nash_payoff_normal_bounds (x₀ : ℝ) :
    |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 0 -
      (691203820.05630 - 201.84266 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 1 -
      (250271735.10964 - 135.17684 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 2 -
      (457760774.41041 - 43.32778 * x₀)| < 0.01 + 0.0001 * |x₀| := by
  have h0 := playerPayoff_nashControl_eq_affineExpPayoff siberiaB siberiaD
    (t₀ := siberiaT₀) (T := siberiaT) (x₀ := x₀) (δ := deltaNormal) (by norm_num [deltaNormal]) 0
  have h1 := playerPayoff_nashControl_eq_affineExpPayoff siberiaB siberiaD
    (t₀ := siberiaT₀) (T := siberiaT) (x₀ := x₀) (δ := deltaNormal) (by norm_num [deltaNormal]) 1
  have h2 := playerPayoff_nashControl_eq_affineExpPayoff siberiaB siberiaD
    (t₀ := siberiaT₀) (T := siberiaT) (x₀ := x₀) (δ := deltaNormal) (by norm_num [deltaNormal]) 2
  rw [h0, h1, h2]
  simp only [affineExpPayoff_apply, Fin.sum_univ_three, siberiaB, siberiaD, siberiaT₀, siberiaT,
    deltaNormal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hn1 : -(0.2 : ℝ) * (0.4 - 0) = -0.08 := by norm_num
  have hn2 : -2 * (0.2 : ℝ) * (0.4 - 0) = -0.16 := by norm_num
  rw [hn1, hn2]
  norm_num [Matrix.vecHead, Matrix.vecTail]
  obtain ⟨_, _, ⟨e1L, e1U⟩, ⟨e2L, e2U⟩⟩ := exp_siberia_bounds
  have hx0_bounds : -|x₀| ≤ x₀ ∧ x₀ ≤ |x₀| := ⟨neg_abs_le x₀, le_abs_self x₀⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [abs_lt]
      constructor <;> nlinarith [hx0_bounds.1, hx0_bounds.2]

/-- High-precision affine verification of the open-loop Nash equilibrium payoffs
$K_i(x_0, T - t_0, u^{\mathrm{NE}})$ as linear functions of $x_0$. -/
theorem siberia_table2_nash_payoffs_exact (x₀ : ℝ) :
    (|playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0 -
      (691063606.10553 - 209.18614 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1 -
      (250177865.59602 - 140.09487 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2 -
      (457730701.61982 - 44.90414 * x₀)| < 0.01 + 0.0001 * |x₀|) ∧
    (|playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 0 -
      (691203820.05630 - 201.84266 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 1 -
      (250271735.10964 - 135.17684 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 2 -
      (457760774.41041 - 43.32778 * x₀)| < 0.01 + 0.0001 * |x₀|) :=
  ⟨nash_payoff_adverse_bounds x₀, nash_payoff_normal_bounds x₀⟩

/-- Numerical verification of the open-loop Nash equilibrium payoffs
$K_i(x_0, T - t_0, u^{\mathrm{NE}})$ as affine functions of $x_0$ matching the reported
values to within $0.5 + 0.01 |x_0|$. -/
theorem siberia_table2_nash_payoffs (x₀ : ℝ) :
    (|playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0 -
      (691063605.8 - 209.19 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1 -
      (250177865.6 - 140.09 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2 -
      (457730701.9 - 44.9 * x₀)| < 0.5 + 0.01 * |x₀|) ∧
    (|playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 0 -
      (691203820 - 201.84 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 1 -
      (250271735 - 135.18 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 2 -
      (457760774.5 - 43.33 * x₀)| < 0.5 + 0.01 * |x₀|) := by
  obtain ⟨ha0, ha1, ha2⟩ := nash_payoff_adverse_bounds x₀
  obtain ⟨hn0, hn1, hn2⟩ := nash_payoff_normal_bounds x₀
  refine ⟨⟨affine_bound_shift ha0 (by norm_num) (by norm_num),
    affine_bound_shift ha1 (by norm_num) (by norm_num),
    affine_bound_shift ha2 (by norm_num) (by norm_num)⟩,
    ⟨affine_bound_shift hn0 (by norm_num) (by norm_num),
    affine_bound_shift hn1 (by norm_num) (by norm_num),
    affine_bound_shift hn2 (by norm_num) (by norm_num)⟩⟩

private lemma coalition_values_adverse (x₀ : ℝ) :
    let v := gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
    |v {0} - (691061319.89739 - 209.18614 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {1} - (250173552.85837 - 140.09487 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {2} - (457722552.19646 - 44.90414 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {0, 1} - (941245436.46280 - 349.28101 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {0, 2} - (1148794743.40050 - 254.09028 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {1, 2} - (707904166.77944 - 184.99902 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {0, 1, 2} - (1398986921.69053 - 394.18516 * x₀)| < 0.01 + 0.0001 * |x₀| := by
  intro v
  have hS (S : Finset Smelter) :
      v S = ∑ i ∈ S,
        affineExpPayoff siberiaB siberiaD (coalitionAlpha siberiaB siberiaD deltaAdverse S)
          (coalitionBeta siberiaD deltaAdverse S) siberiaT₀ siberiaT x₀ deltaAdverse i :=
    gromovaMarovaValue_eq_sum_affineExpPayoff siberiaB siberiaD (by norm_num [deltaAdverse]) S
  obtain ⟨⟨e1L, e1U⟩, ⟨e2L, e2U⟩, _, _⟩ := exp_siberia_bounds
  norm_num at e1L e1U e2L e2U
  generalize he1 : Real.exp (-(1 / 125)) = e1 at e1L e1U
  generalize he2 : Real.exp (-(2 / 125)) = e2 at e2L e2U
  have hs1L : (1 - 99203191483707 / 100000000000000 : ℝ) ^ 2 ≤ (1 - e1) ^ 2 := by nlinarith
  have hs1U : (1 - e1) ^ 2 ≤ (1 - 49601595741853 / 50000000000000 : ℝ) ^ 2 := by nlinarith
  norm_num at hs1L hs1U
  generalize hs1 : (1 - e1) ^ 2 = s1 at hs1L hs1U
  have hx0_bounds : -|x₀| ≤ x₀ ∧ x₀ ≤ |x₀| := ⟨neg_abs_le x₀, le_abs_self x₀⟩
  have hxe1L :
      x₀ * (49601595741853 / 50000000000000 : ℝ) - |x₀| * (1 / 100000000000000 : ℝ) ≤ e1 * x₀ := by
    nlinarith [e1L, e1U, hx0_bounds.1, hx0_bounds.2]
  have hxe1U :
      e1 * x₀ ≤ x₀ * (49601595741853 / 50000000000000 : ℝ) + |x₀| * (1 / 100000000000000 : ℝ) := by
    nlinarith [e1L, e1U, hx0_bounds.1, hx0_bounds.2]
  generalize hxe1 : e1 * x₀ = xe1 at hxe1L hxe1U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hS]
      simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Smelter) ≠ 1),
        Finset.sum_pair (by decide : (0 : Smelter) ≠ 2),
        Finset.sum_pair (by decide : (1 : Smelter) ≠ 2),
        Fin.sum_univ_three, affineExpPayoff_apply, coalitionAlpha_apply, coalitionBeta_apply,
        siberiaB, siberiaD, siberiaT₀, siberiaT, deltaAdverse,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hn1 : -(0.02 : ℝ) * (0.4 - 0) = -0.008 := by norm_num
      have hn2 : -2 * (0.02 : ℝ) * (0.4 - 0) = -0.016 := by norm_num
      rw [hn1, hn2]
      norm_num
      rw [he1, he2, hs1, abs_lt]
      ring_nf
      rw [hxe1]
      constructor <;>
        linarith [e1L, e1U, e2L, e2U, hs1L, hs1U, hxe1L, hxe1U, hx0_bounds.1, hx0_bounds.2]

private lemma coalition_values_normal (x₀ : ℝ) :
    let v := gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
    |v {0} - (691201653.08907 - 201.84266 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {1} - (250267647.30985 - 135.17684 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {2} - (457753050.03350 - 43.32778 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {0, 1} - (941479313.13862 - 337.01950 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {0, 2} - (1148965007.41852 - 245.17044 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {1, 2} - (708028338.59558 - 178.50462 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
    |v {0, 1, 2} - (1399250308.72028 - 380.34728 * x₀)| < 0.01 + 0.0001 * |x₀| := by
  intro v
  have hS (S : Finset Smelter) :
      v S = ∑ i ∈ S,
        affineExpPayoff siberiaB siberiaD (coalitionAlpha siberiaB siberiaD deltaNormal S)
          (coalitionBeta siberiaD deltaNormal S) siberiaT₀ siberiaT x₀ deltaNormal i :=
    gromovaMarovaValue_eq_sum_affineExpPayoff siberiaB siberiaD (by norm_num [deltaNormal]) S
  obtain ⟨_, _, ⟨e1L, e1U⟩, ⟨e2L, e2U⟩⟩ := exp_siberia_bounds
  norm_num at e1L e1U e2L e2U
  generalize he1 : Real.exp (-(2 / 25)) = e1 at e1L e1U
  generalize he2 : Real.exp (-(4 / 25)) = e2 at e2L e2U
  have hs1L : (1 - 11538954329833 / 12500000000000 : ℝ) ^ 2 ≤ (1 - e1) ^ 2 := by nlinarith
  have hs1U : (1 - e1) ^ 2 ≤ (1 - 92311634638663 / 100000000000000 : ℝ) ^ 2 := by nlinarith
  norm_num at hs1L hs1U
  generalize hs1 : (1 - e1) ^ 2 = s1 at hs1L hs1U
  have hx0_bounds : -|x₀| ≤ x₀ ∧ x₀ ≤ |x₀| := ⟨neg_abs_le x₀, le_abs_self x₀⟩
  have hxe1L :
      x₀ * (92311634638663 / 100000000000000 : ℝ) - |x₀| * (1 / 100000000000000 : ℝ) ≤ e1 * x₀ := by
    nlinarith [e1L, e1U, hx0_bounds.1, hx0_bounds.2]
  have hxe1U :
      e1 * x₀ ≤ x₀ * (92311634638663 / 100000000000000 : ℝ) + |x₀| * (1 / 100000000000000 : ℝ) := by
    nlinarith [e1L, e1U, hx0_bounds.1, hx0_bounds.2]
  generalize hxe1 : e1 * x₀ = xe1 at hxe1L hxe1U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hS]
      simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Smelter) ≠ 1),
        Finset.sum_pair (by decide : (0 : Smelter) ≠ 2),
        Finset.sum_pair (by decide : (1 : Smelter) ≠ 2),
        Fin.sum_univ_three, affineExpPayoff_apply, coalitionAlpha_apply, coalitionBeta_apply,
        siberiaB, siberiaD, siberiaT₀, siberiaT, deltaNormal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hn1 : -(0.2 : ℝ) * (0.4 - 0) = -0.08 := by norm_num
      have hn2 : -2 * (0.2 : ℝ) * (0.4 - 0) = -0.16 := by norm_num
      rw [hn1, hn2]
      norm_num
      rw [he1, he2, hs1, abs_lt]
      ring_nf
      rw [hxe1]
      constructor <;>
        linarith [e1L, e1U, e2L, e2U, hs1L, hs1U, hxe1L, hxe1U, hx0_bounds.1, hx0_bounds.2]

private lemma joint_coop_payoff_adverse_bounds (x₀ : ℝ) :
    |jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (coopControl siberiaB siberiaD deltaAdverse siberiaT) -
      (1398986921.69053 - 394.18516 * x₀)| < 0.01 + 0.0001 * |x₀| := by
  have huniv : ({0, 1, 2} : Finset Smelter) = Finset.univ := by decide
  have h := (coalition_values_adverse x₀).2.2.2.2.2.2
  rw [huniv, gromovaMarovaValue_univ] at h
  exact h

private lemma joint_coop_payoff_normal_bounds (x₀ : ℝ) :
    |jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (coopControl siberiaB siberiaD deltaNormal siberiaT) -
      (1399250308.72028 - 380.34728 * x₀)| < 0.01 + 0.0001 * |x₀| := by
  have huniv : ({0, 1, 2} : Finset Smelter) = Finset.univ := by decide
  have h := (coalition_values_normal x₀).2.2.2.2.2.2
  rw [huniv, gromovaMarovaValue_univ] at h
  exact h

private lemma stock_diff_bounds (x₀ : ℝ) :
    |(nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT -
        coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT) -
      157.044| < 0.002 ∧
    |(nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT -
        coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT) -
      146.2124| < 0.001 := by
  obtain ⟨⟨e1L, e1U⟩, ⟨e2L, e2U⟩, ⟨e3L, e3U⟩, ⟨e4L, e4U⟩⟩ := exp_siberia_bounds
  norm_num at e1L e1U e2L e2U e3L e3U e4L e4U
  ring_nf at e1L e1U e2L e2U e3L e3U e4L e4U
  have hstock := siberia_terminal_stock_diff_exact x₀
  refine ⟨?_, ?_⟩
  · rw [hstock.1, abs_lt]
    norm_num
    ring_nf
    generalize Real.exp (-1 / 125) = e1 at e1L e1U ⊢
    generalize Real.exp (-2 / 125) = e2 at e2L e2U ⊢
    constructor <;> linarith [e1L, e1U, e2L, e2U]
  · rw [hstock.2, abs_lt]
    norm_num
    ring_nf
    generalize Real.exp (-2 / 25) = e3 at e3L e3U ⊢
    generalize Real.exp (-4 / 25) = e4 at e4L e4U ⊢
    constructor <;> linarith [e3L, e3U, e4L, e4U]

private lemma jointPayoff_coop_sub_nash_eq_zero {ι : Type*} [Fintype ι] (b d : ι → ℝ)
    {t₀ T x₀ δ : ℝ} (hδ : δ ≠ 0) :
    jointPayoff b d t₀ T x₀ δ (coopControl b d δ T) -
      jointPayoff b d t₀ T x₀ δ (nashControl b d δ T) =
    jointPayoff b d t₀ T 0 δ (coopControl b d δ T) -
      jointPayoff b d t₀ T 0 δ (nashControl b d δ T) := by
  simp only [jointPayoff_apply, playerPayoff_coopControl_eq_affineExpPayoff b d hδ,
    playerPayoff_nashControl_eq_affineExpPayoff b d hδ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [affineExpPayoff_apply]
  ring

/-- Numerical verification of terminal stock reductions $x^{\mathrm{NE}}(T) - x^*(T)$,
initial-stock-dependent joint cooperative payoffs $\sum K_i(x_0, T - t_0, u^*)$, and
cooperation surpluses $\sum K_i(u^*) - \sum K_i(u^{\mathrm{NE}})$ (certifying both high-precision
and reported rounded-intermediate surplus values). -/
theorem siberia_table4_summary (x₀ : ℝ) :
    (|(nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT -
        coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT) -
      157.044| < 0.002 ∧
      |(nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT -
        coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT) -
      146.2124| < 0.001) ∧
    (|jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (coopControl siberiaB siberiaD deltaAdverse siberiaT) - (1398986922 - 394.18 * x₀)| <
        0.5 + 0.01 * |x₀| ∧
      |jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (coopControl siberiaB siberiaD deltaNormal siberiaT) - (1399250309 - 380.35 * x₀)| <
        0.5 + 0.01 * |x₀|) ∧
    ((|(jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (coopControl siberiaB siberiaD deltaAdverse siberiaT) -
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT)) - 14748.3692| < 0.05 ∧
      |(jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (coopControl siberiaB siberiaD deltaAdverse siberiaT) -
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT)) - 14748.7| < 0.5) ∧
      (|(jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (coopControl siberiaB siberiaD deltaNormal siberiaT) -
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT)) - 13979.1439| < 0.05 ∧
      |(jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (coopControl siberiaB siberiaD deltaNormal siberiaT) -
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT)) - 13979.5| < 0.5)) := by
  have hja0 := joint_coop_payoff_adverse_bounds 0
  have hjn0 := joint_coop_payoff_normal_bounds 0
  obtain ⟨na0, na1, na2⟩ := nash_payoff_adverse_bounds 0
  obtain ⟨nn0, nn1, nn2⟩ := nash_payoff_normal_bounds 0
  simp only [mul_zero, sub_zero, abs_zero, add_zero] at hja0 hjn0 na0 na1 na2 nn0 nn1 nn2
  rw [abs_lt] at hja0 hjn0 na0 na1 na2 nn0 nn1 nn2
  have hnea_sum :
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) =
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0 +
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1 +
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2 := by
    simp only [jointPayoff_apply, Fin.sum_univ_three]
  have hnen_sum :
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) =
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 0 +
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 1 +
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT 0 deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) 2 := by
    simp only [jointPayoff_apply, Fin.sum_univ_three]
  refine ⟨stock_diff_bounds x₀,
    ⟨affine_bound_shift (joint_coop_payoff_adverse_bounds x₀) (by norm_num) (by norm_num),
     affine_bound_shift (joint_coop_payoff_normal_bounds x₀) (by norm_num) (by norm_num)⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rw [jointPayoff_coop_sub_nash_eq_zero siberiaB siberiaD (by norm_num [deltaAdverse]),
      hnea_sum, abs_lt]
    constructor <;> linarith [hja0.1, hja0.2, na0.1, na0.2, na1.1, na1.2, na2.1, na2.2]
  · rw [jointPayoff_coop_sub_nash_eq_zero siberiaB siberiaD (by norm_num [deltaAdverse]),
      hnea_sum, abs_lt]
    constructor <;> linarith [hja0.1, hja0.2, na0.1, na0.2, na1.1, na1.2, na2.1, na2.2]
  · rw [jointPayoff_coop_sub_nash_eq_zero siberiaB siberiaD (by norm_num [deltaNormal]),
      hnen_sum, abs_lt]
    constructor <;> linarith [hjn0.1, hjn0.2, nn0.1, nn0.2, nn1.1, nn1.2, nn2.1, nn2.2]
  · rw [jointPayoff_coop_sub_nash_eq_zero siberiaB siberiaD (by norm_num [deltaNormal]),
      hnen_sum, abs_lt]
    constructor <;> linarith [hjn0.1, hjn0.2, nn0.1, nn0.2, nn1.1, nn1.2, nn2.1, nn2.2]

private lemma shapley_gromovaMarova_sub_nash_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b d : ι → ℝ) {t₀ T x₀ δ : ℝ} (hδ : δ ≠ 0) (i : ι) :
    shapleyValue (gromovaMarovaValue b d t₀ T x₀ δ) i -
      playerPayoff b d t₀ T x₀ δ (nashControl b d δ T) i =
    shapleyValue (gromovaMarovaValue b d t₀ T 0 δ) i -
      playerPayoff b d t₀ T 0 δ (nashControl b d δ T) i := by
  set c : ℝ := x₀ * ((1 - Real.exp (-δ * (T - t₀))) / δ)
  have hgm (S : Finset ι) :
      gromovaMarovaValue b d t₀ T x₀ δ S =
        gromovaMarovaValue b d t₀ T 0 δ S - (∑ j ∈ S, d j) * c := by
    simp only [gromovaMarovaValue_eq_sum_affineExpPayoff b d hδ, affineExpPayoff_apply,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    ring
  have hmc (S : Finset ι) (hi : i ∉ S) :
      gromovaMarovaValue b d t₀ T x₀ δ (insert i S) - gromovaMarovaValue b d t₀ T x₀ δ S =
        (gromovaMarovaValue b d t₀ T 0 δ (insert i S) -
          gromovaMarovaValue b d t₀ T 0 δ S) - d i * c := by
    simp only [hgm, Finset.sum_insert hi]
    ring
  have hsh :
      shapleyValue (gromovaMarovaValue b d t₀ T x₀ δ) i =
        shapleyValue (gromovaMarovaValue b d t₀ T 0 δ) i - d i * c := by
    rw [shapleyValue_def]
    calc
      ∑ S ∈ (Finset.univ.erase i).powerset,
          shapleyWeight (Fintype.card ι) S.card *
            (gromovaMarovaValue b d t₀ T x₀ δ (insert i S) -
              gromovaMarovaValue b d t₀ T x₀ δ S)
        = ∑ S ∈ (Finset.univ.erase i).powerset,
            (shapleyWeight (Fintype.card ι) S.card *
              (gromovaMarovaValue b d t₀ T 0 δ (insert i S) -
                gromovaMarovaValue b d t₀ T 0 δ S) -
              shapleyWeight (Fintype.card ι) S.card * (d i * c)) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hi : i ∉ S := (Finset.subset_erase.mp (Finset.mem_powerset.mp hS)).2
          rw [hmc S hi]
          ring
      _ = (∑ S ∈ (Finset.univ.erase i).powerset,
            shapleyWeight (Fintype.card ι) S.card *
              (gromovaMarovaValue b d t₀ T 0 δ (insert i S) -
                gromovaMarovaValue b d t₀ T 0 δ S)) -
            (∑ S ∈ (Finset.univ.erase i).powerset,
              shapleyWeight (Fintype.card ι) S.card) * (d i * c) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = shapleyValue (gromovaMarovaValue b d t₀ T 0 δ) i - d i * c := by
          simp only [shapleyValue_def, sum_shapleyWeight_powerset_erase, one_mul]
  have hne :
      playerPayoff b d t₀ T x₀ δ (nashControl b d δ T) i =
        playerPayoff b d t₀ T 0 δ (nashControl b d δ T) i - d i * c := by
    simp only [playerPayoff_nashControl_eq_affineExpPayoff b d hδ, affineExpPayoff_apply]
    dsimp only [c]
    ring
  rw [hsh, hne]
  ring

private lemma shapley_value_adverse_bounds (x₀ : ℝ) :
    let sha :=
      shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse)
    |sha 0 - (691072037.40424 - 209.18614 * x₀)| < 0.05 + 0.001 * |x₀| ∧
    |sha 1 - (250182865.57420 - 140.09487 * x₀)| < 0.05 + 0.001 * |x₀| ∧
    |sha 2 - (457732018.71209 - 44.90414 * x₀)| < 0.05 + 0.001 * |x₀| := by
  intro sha
  obtain ⟨ca0, ca1, ca2, ca01, ca02, ca12, ca012⟩ := coalition_values_adverse x₀
  rw [abs_lt] at ca0 ca1 ca2 ca01 ca02 ca12 ca012
  have hx0 : 0 ≤ |x₀| := abs_nonneg x₀
  have hx0L : -|x₀| ≤ x₀ := neg_abs_le x₀
  have hx0R : x₀ ≤ |x₀| := le_abs_self x₀
  refine ⟨?_, ?_, ?_⟩
  · change |shapleyValue
        (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 0 -
        (691072037.40424 - 209.18614 * x₀)| < 0.05 + 0.001 * |x₀|
    rw [shapleyValue_gromovaMarovaValue_fin_three_zero, abs_lt]
    constructor <;> linarith [hx0, hx0L, hx0R, ca0.1, ca0.2, ca1.1, ca1.2, ca2.1, ca2.2,
      ca01.1, ca01.2, ca02.1, ca02.2, ca12.1, ca12.2, ca012.1, ca012.2]
  · change |shapleyValue
        (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 1 -
        (250182865.57420 - 140.09487 * x₀)| < 0.05 + 0.001 * |x₀|
    rw [shapleyValue_gromovaMarovaValue_fin_three_one, abs_lt]
    constructor <;> linarith [hx0, hx0L, hx0R, ca0.1, ca0.2, ca1.1, ca1.2, ca2.1, ca2.2,
      ca01.1, ca01.2, ca02.1, ca02.2, ca12.1, ca12.2, ca012.1, ca012.2]
  · change |shapleyValue
        (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 2 -
        (457732018.71209 - 44.90414 * x₀)| < 0.05 + 0.001 * |x₀|
    rw [shapleyValue_gromovaMarovaValue_fin_three_two, abs_lt]
    constructor <;> linarith [hx0, hx0L, hx0R, ca0.1, ca0.2, ca1.1, ca1.2, ca2.1, ca2.2,
      ca01.1, ca01.2, ca02.1, ca02.2, ca12.1, ca12.2, ca012.1, ca012.2]

private lemma shapley_value_normal_bounds (x₀ : ℝ) :
    let shn := shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal)
    |shn 0 - (691211811.60689 - 201.84266 * x₀)| < 0.05 + 0.001 * |x₀| ∧
    |shn 1 - (250276474.30581 - 135.17684 * x₀)| < 0.05 + 0.001 * |x₀| ∧
    |shn 2 - (457762022.80759 - 43.32778 * x₀)| < 0.05 + 0.001 * |x₀| := by
  intro shn
  obtain ⟨cn0, cn1, cn2, cn01, cn02, cn12, cn012⟩ := coalition_values_normal x₀
  rw [abs_lt] at cn0 cn1 cn2 cn01 cn02 cn12 cn012
  have hx0 : 0 ≤ |x₀| := abs_nonneg x₀
  have hx0L : -|x₀| ≤ x₀ := neg_abs_le x₀
  have hx0R : x₀ ≤ |x₀| := le_abs_self x₀
  refine ⟨?_, ?_, ?_⟩
  · change |shapleyValue
        (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 0 -
        (691211811.60689 - 201.84266 * x₀)| < 0.05 + 0.001 * |x₀|
    rw [shapleyValue_gromovaMarovaValue_fin_three_zero, abs_lt]
    constructor <;> linarith [hx0, hx0L, hx0R, cn0.1, cn0.2, cn1.1, cn1.2, cn2.1, cn2.2,
      cn01.1, cn01.2, cn02.1, cn02.2, cn12.1, cn12.2, cn012.1, cn012.2]
  · change |shapleyValue
        (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 1 -
        (250276474.30581 - 135.17684 * x₀)| < 0.05 + 0.001 * |x₀|
    rw [shapleyValue_gromovaMarovaValue_fin_three_one, abs_lt]
    constructor <;> linarith [hx0, hx0L, hx0R, cn0.1, cn0.2, cn1.1, cn1.2, cn2.1, cn2.2,
      cn01.1, cn01.2, cn02.1, cn02.2, cn12.1, cn12.2, cn012.1, cn012.2]
  · change |shapleyValue
        (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 2 -
        (457762022.80759 - 43.32778 * x₀)| < 0.05 + 0.001 * |x₀|
    rw [shapleyValue_gromovaMarovaValue_fin_three_two, abs_lt]
    constructor <;> linarith [hx0, hx0L, hx0R, cn0.1, cn0.2, cn1.1, cn1.2, cn2.1, cn2.2,
      cn01.1, cn01.2, cn02.1, cn02.2, cn12.1, cn12.2, cn012.1, cn012.2]

private lemma shapley_gain_adverse_bounds (x₀ : ℝ) :
    |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 0 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0) - 8431.2987| < 0.05 ∧
    |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 1 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1) - 4999.9782| < 0.05 ∧
    |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 2 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2) - 1317.0923| < 0.05 := by
  have hδ : deltaAdverse ≠ 0 := by norm_num [deltaAdverse]
  simp only [shapley_gromovaMarova_sub_nash_eq_zero siberiaB siberiaD hδ]
  obtain ⟨ca0, ca1, ca2, ca01, ca02, ca12, ca012⟩ := coalition_values_adverse 0
  obtain ⟨na0, na1, na2⟩ := nash_payoff_adverse_bounds 0
  simp only [mul_zero, sub_zero, abs_zero, add_zero] at ca0 ca1 ca2 ca01 ca02 ca12 ca012 na0 na1 na2
  rw [abs_lt] at ca0 ca1 ca2 ca01 ca02 ca12 ca012 na0 na1 na2
  refine ⟨?_, ?_, ?_⟩
  · rw [shapleyValue_gromovaMarovaValue_fin_three_zero, abs_lt]
    constructor <;> linarith [ca0.1, ca0.2, ca1.1, ca1.2, ca2.1, ca2.2,
      ca01.1, ca01.2, ca02.1, ca02.2, ca12.1, ca12.2, ca012.1, ca012.2, na0.1, na0.2]
  · rw [shapleyValue_gromovaMarovaValue_fin_three_one, abs_lt]
    constructor <;> linarith [ca0.1, ca0.2, ca1.1, ca1.2, ca2.1, ca2.2,
      ca01.1, ca01.2, ca02.1, ca02.2, ca12.1, ca12.2, ca012.1, ca012.2, na1.1, na1.2]
  · rw [shapleyValue_gromovaMarovaValue_fin_three_two, abs_lt]
    constructor <;> linarith [ca0.1, ca0.2, ca1.1, ca1.2, ca2.1, ca2.2,
      ca01.1, ca01.2, ca02.1, ca02.2, ca12.1, ca12.2, ca012.1, ca012.2, na2.1, na2.2]

private lemma shapley_gain_normal_bounds (x₀ : ℝ) :
    |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 0 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 0) - 7991.5506| < 0.05 ∧
    |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 1 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 1) - 4739.1962| < 0.05 ∧
    |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 2 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 2) - 1248.3972| < 0.05 := by
  have hδ : deltaNormal ≠ 0 := by norm_num [deltaNormal]
  simp only [shapley_gromovaMarova_sub_nash_eq_zero siberiaB siberiaD hδ]
  obtain ⟨cn0, cn1, cn2, cn01, cn02, cn12, cn012⟩ := coalition_values_normal 0
  obtain ⟨nn0, nn1, nn2⟩ := nash_payoff_normal_bounds 0
  simp only [mul_zero, sub_zero, abs_zero, add_zero] at cn0 cn1 cn2 cn01 cn02 cn12 cn012 nn0 nn1 nn2
  rw [abs_lt] at cn0 cn1 cn2 cn01 cn02 cn12 cn012 nn0 nn1 nn2
  refine ⟨?_, ?_, ?_⟩
  · rw [shapleyValue_gromovaMarovaValue_fin_three_zero, abs_lt]
    constructor <;> linarith [cn0.1, cn0.2, cn1.1, cn1.2, cn2.1, cn2.2,
      cn01.1, cn01.2, cn02.1, cn02.2, cn12.1, cn12.2, cn012.1, cn012.2, nn0.1, nn0.2]
  · rw [shapleyValue_gromovaMarovaValue_fin_three_one, abs_lt]
    constructor <;> linarith [cn0.1, cn0.2, cn1.1, cn1.2, cn2.1, cn2.2,
      cn01.1, cn01.2, cn02.1, cn02.2, cn12.1, cn12.2, cn012.1, cn012.2, nn1.1, nn1.2]
  · rw [shapleyValue_gromovaMarovaValue_fin_three_two, abs_lt]
    constructor <;> linarith [cn0.1, cn0.2, cn1.1, cn1.2, cn2.1, cn2.2,
      cn01.1, cn01.2, cn02.1, cn02.2, cn12.1, cn12.2, cn012.1, cn012.2, nn2.1, nn2.2]

/-- High-precision affine verification of the Gromova–Marova characteristic function values
$V^\eta(S, x_0, T - t_0)$ for all proper nonempty coalitions $S \subsetneq N$ as linear functions
of the initial stock $x_0$. -/
theorem siberia_table5_values_exact (x₀ : ℝ) :
    let va := gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
    let vn := gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
    (|va {0} - (691061319.89739 - 209.18614 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |va {1} - (250173552.85837 - 140.09487 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |va {2} - (457722552.19646 - 44.90414 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |va {0, 1} - (941245436.46280 - 349.28101 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |va {0, 2} - (1148794743.40050 - 254.09028 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |va {1, 2} - (707904166.77944 - 184.99902 * x₀)| < 0.01 + 0.0001 * |x₀|) ∧
    (|vn {0} - (691201653.08907 - 201.84266 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |vn {1} - (250267647.30985 - 135.17684 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |vn {2} - (457753050.03350 - 43.32778 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |vn {0, 1} - (941479313.13862 - 337.01950 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |vn {0, 2} - (1148965007.41852 - 245.17044 * x₀)| < 0.01 + 0.0001 * |x₀| ∧
      |vn {1, 2} - (708028338.59558 - 178.50462 * x₀)| < 0.01 + 0.0001 * |x₀|) := by
  intro va vn
  obtain ⟨ca0, ca1, ca2, ca01, ca02, ca12, _⟩ := coalition_values_adverse x₀
  obtain ⟨cn0, cn1, cn2, cn01, cn02, cn12, _⟩ := coalition_values_normal x₀
  exact ⟨⟨ca0, ca1, ca2, ca01, ca02, ca12⟩, ⟨cn0, cn1, cn2, cn01, cn02, cn12⟩⟩

/-- Numerical verification of the Gromova–Marova characteristic function values
$V^\eta(S, x_0, T - t_0)$ for all proper nonempty coalitions $S \subsetneq N$ as affine functions
of the initial stock $x_0$, matching the reported values within $0.5 + 0.01 |x_0|$ ($1 + 0.01 |x_0|$
for `{1, 2}` under normal weather). -/
theorem siberia_table5_values (x₀ : ℝ) :
    let va := gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
    let vn := gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
    (|va {0} - (691061320.2 - 209.19 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |va {1} - (250173553 - 140.09 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |va {2} - (457722552.2 - 44.9 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |va {0, 1} - (941245436.6 - 349.28 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |va {0, 2} - (1148794743 - 254.09 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |va {1, 2} - (707904167 - 184.99 * x₀)| < 0.5 + 0.01 * |x₀|) ∧
    (|vn {0} - (691201653.2 - 201.84 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |vn {1} - (250267647.2 - 135.18 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |vn {2} - (457753050 - 43.33 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |vn {0, 1} - (941479313.4 - 337.02 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |vn {0, 2} - (1148965007 - 245.17 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |vn {1, 2} - (708028338 - 178.5 * x₀)| < 1 + 0.01 * |x₀|) := by
  intro va vn
  obtain ⟨⟨ca0, ca1, ca2, ca01, ca02, ca12⟩, ⟨cn0, cn1, cn2, cn01, cn02, cn12⟩⟩ :=
    siberia_table5_values_exact x₀
  exact ⟨⟨affine_bound_shift ca0 (by norm_num) (by norm_num),
    affine_bound_shift ca1 (by norm_num) (by norm_num),
    affine_bound_shift ca2 (by norm_num) (by norm_num),
    affine_bound_shift ca01 (by norm_num) (by norm_num),
    affine_bound_shift ca02 (by norm_num) (by norm_num),
    affine_bound_shift ca12 (by norm_num) (by norm_num)⟩,
    ⟨affine_bound_shift cn0 (by norm_num) (by norm_num),
    affine_bound_shift cn1 (by norm_num) (by norm_num),
    affine_bound_shift cn2 (by norm_num) (by norm_num),
    affine_bound_shift cn01 (by norm_num) (by norm_num),
    affine_bound_shift cn02 (by norm_num) (by norm_num),
    affine_bound_shift cn12 (by norm_num) (by norm_num)⟩⟩

/-- High-precision affine verification of the Shapley values $\mathrm{Sh}_i(x_0, T - t_0)$
for all three smelters under both adverse and normal weather regimes. -/
theorem siberia_table6_shapley_values_exact (x₀ : ℝ) :
    let sha :=
      shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse)
    let shn := shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal)
    (|sha 0 - (691072037.40424 - 209.18614 * x₀)| < 0.05 + 0.001 * |x₀| ∧
      |sha 1 - (250182865.57420 - 140.09487 * x₀)| < 0.05 + 0.001 * |x₀| ∧
      |sha 2 - (457732018.71209 - 44.90414 * x₀)| < 0.05 + 0.001 * |x₀|) ∧
    (|shn 0 - (691211811.60689 - 201.84266 * x₀)| < 0.05 + 0.001 * |x₀| ∧
      |shn 1 - (250276474.30581 - 135.17684 * x₀)| < 0.05 + 0.001 * |x₀| ∧
      |shn 2 - (457762022.80759 - 43.32778 * x₀)| < 0.05 + 0.001 * |x₀|) :=
  ⟨shapley_value_adverse_bounds x₀, shapley_value_normal_bounds x₀⟩

/-- Numerical verification of the Shapley values $\mathrm{Sh}_i(x_0, T - t_0)$ as affine
functions of the initial stock $x_0$, matching the reported values to within $0.5 + 0.01 |x_0|$. -/
theorem siberia_table6_shapley_values (x₀ : ℝ) :
    let sha :=
      shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse)
    let shn := shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal)
    (|sha 0 - (691072037.4 - 209.19 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |sha 1 - (250182865.8 - 140.09 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |sha 2 - (457732018.6 - 44.9 * x₀)| < 0.5 + 0.01 * |x₀|) ∧
    (|shn 0 - (691211811.9 - 201.84 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |shn 1 - (250276474.5 - 135.18 * x₀)| < 0.5 + 0.01 * |x₀| ∧
      |shn 2 - (457762022.7 - 43.33 * x₀)| < 0.5 + 0.01 * |x₀|) := by
  intro sha shn
  obtain ⟨⟨sa0, sa1, sa2⟩, ⟨sn0, sn1, sn2⟩⟩ := siberia_table6_shapley_values_exact x₀
  exact ⟨⟨affine_bound_shift sa0 (by norm_num) (by norm_num),
    affine_bound_shift sa1 (by norm_num) (by norm_num),
    affine_bound_shift sa2 (by norm_num) (by norm_num)⟩,
    ⟨affine_bound_shift sn0 (by norm_num) (by norm_num),
    affine_bound_shift sn1 (by norm_num) (by norm_num),
    affine_bound_shift sn2 (by norm_num) (by norm_num)⟩⟩

/-- Numerical verification of individual cooperation gains $\mathrm{Sh}_i - K_i(u^{\mathrm{NE}})$
for every initial stock $x_0$, certifying both high-precision values and reported rounded
differences. -/
theorem siberia_table6_cooperation_gains (x₀ : ℝ) :
    ((|(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 0 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
            (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0) - 8431.2987| < 0.05 ∧
        |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 0 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
            (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0) - 8431.6| < 0.5) ∧
      (|(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 1 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
            (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1) - 4999.9782| < 0.05 ∧
        |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 1 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
            (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1) - 5000.2| < 0.5) ∧
      (|(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 2 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
            (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2) - 1317.0923| < 0.05 ∧
        |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 2 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
            (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2) - 1316.7| < 0.5)) ∧
    ((|(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 0 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
            (nashControl siberiaB siberiaD deltaNormal siberiaT) 0) - 7991.5506| < 0.05 ∧
        |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 0 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
            (nashControl siberiaB siberiaD deltaNormal siberiaT) 0) - 7991.9| < 0.5) ∧
      (|(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 1 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
            (nashControl siberiaB siberiaD deltaNormal siberiaT) 1) - 4739.1962| < 0.05 ∧
        |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 1 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
            (nashControl siberiaB siberiaD deltaNormal siberiaT) 1) - 4739.5| < 0.5) ∧
      (|(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 2 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
            (nashControl siberiaB siberiaD deltaNormal siberiaT) 2) - 1248.3972| < 0.05 ∧
        |(shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 2 -
          playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
            (nashControl siberiaB siberiaD deltaNormal siberiaT) 2) - 1248.2| < 0.5)) := by
  obtain ⟨ga0, ga1, ga2⟩ := shapley_gain_adverse_bounds x₀
  obtain ⟨gn0, gn1, gn2⟩ := shapley_gain_normal_bounds x₀
  rw [abs_lt] at ga0 ga1 ga2 gn0 gn1 gn2
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact abs_lt.mpr ga0
  · rw [abs_lt]; constructor <;> linarith [ga0.1, ga0.2]
  · exact abs_lt.mpr ga1
  · rw [abs_lt]; constructor <;> linarith [ga1.1, ga1.2]
  · exact abs_lt.mpr ga2
  · rw [abs_lt]; constructor <;> linarith [ga2.1, ga2.2]
  · exact abs_lt.mpr gn0
  · rw [abs_lt]; constructor <;> linarith [gn0.1, gn0.2]
  · exact abs_lt.mpr gn1
  · rw [abs_lt]; constructor <;> linarith [gn1.1, gn1.2]
  · exact abs_lt.mpr gn2
  · rw [abs_lt]; constructor <;> linarith [gn2.1, gn2.2]

/-- Cooperation is strictly profitable for every smelter
($0 < \mathrm{Sh}_i - K_i(u^{\mathrm{NE}})$) in both adverse ($\delta = 0.02$) and normal
($\delta = 0.2$) weather regimes, uniformly over all initial pollution stocks $x_0$. -/
theorem siberia_cooperation_beneficial_all (x₀ : ℝ) (i : Smelter) :
    0 < shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) i -
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT) i ∧
    0 < shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) i -
      playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT) i := by
  have h := siberia_table6_cooperation_gains x₀
  match i with
  | 0 =>
    obtain ⟨ha, _⟩ := h.1.1
    obtain ⟨hn, _⟩ := h.2.1
    rw [abs_lt] at ha hn
    exact ⟨by linarith, by linarith⟩
  | 1 =>
    obtain ⟨ha, _⟩ := h.1.2.1
    obtain ⟨hn, _⟩ := h.2.2.1
    rw [abs_lt] at ha hn
    exact ⟨by linarith, by linarith⟩
  | 2 =>
    obtain ⟨ha, _⟩ := h.1.2.2
    obtain ⟨hn, _⟩ := h.2.2.2
    rw [abs_lt] at ha hn
    exact ⟨by linarith, by linarith⟩

/-- Higher pollution fine $d_i$ yields a strictly larger cooperation gain
$\mathrm{Sh}_i - K_i(u^{\mathrm{NE}})$: KrAS ($i = 0$) gains most, followed by BrAS ($i = 1$)
and IrAS ($i = 2$), in both weather regimes. -/
theorem siberia_gain_ordered_by_fine (x₀ : ℝ) :
    (siberiaD 2 < siberiaD 1 ∧ siberiaD 1 < siberiaD 0) ∧
    ((shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 2 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 2) <
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 1 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1) ∧
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 1 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 1) <
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) 0 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) 0)) ∧
    ((shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 2 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 2) <
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 1 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 1) ∧
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 1 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 1) <
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) 0 -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) 0)) := by
  have hd : siberiaD 2 < siberiaD 1 ∧ siberiaD 1 < siberiaD 0 := by
    simp only [siberiaD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    constructor <;> norm_num
  have h := siberia_table6_cooperation_gains x₀
  obtain ⟨⟨ha0, _⟩, ⟨ha1, _⟩, ⟨ha2, _⟩⟩ := h.1
  obtain ⟨⟨hn0, _⟩, ⟨hn1, _⟩, ⟨hn2, _⟩⟩ := h.2
  rw [abs_lt] at ha0 ha1 ha2 hn0 hn1 hn2
  exact ⟨hd, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- During adverse weather conditions ($\delta = 0.02 < 0.2$), every smelter has a strictly
stronger incentive to cooperate ($\mathrm{Sh}_i - K_i(u^{\mathrm{NE}})$ is strictly larger), the
aggregate cooperation surplus is strictly larger, and the cooperative reduction in terminal
accumulated pollution $x^{\mathrm{NE}}(T) - x^*(T)$ is strictly greater than under normal weather
($\delta = 0.2$). -/
theorem siberia_adverse_weather_amplification (x₀ : ℝ) :
    (∀ i : Smelter,
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal) i -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
          (nashControl siberiaB siberiaD deltaNormal siberiaT) i) <
      (shapleyValue (gromovaMarovaValue siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse) i -
        playerPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
          (nashControl siberiaB siberiaD deltaAdverse siberiaT) i)) ∧
    ((jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (coopControl siberiaB siberiaD deltaNormal siberiaT) -
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal
        (nashControl siberiaB siberiaD deltaNormal siberiaT)) <
      (jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (coopControl siberiaB siberiaD deltaAdverse siberiaT) -
      jointPayoff siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse
        (nashControl siberiaB siberiaD deltaAdverse siberiaT))) ∧
    ((nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT -
        coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaNormal siberiaT) <
      (nashTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT -
        coopTrajectory siberiaB siberiaD siberiaT₀ siberiaT x₀ deltaAdverse siberiaT)) := by
  have ht4 := siberia_table4_summary x₀
  have ht6 := siberia_table6_cooperation_gains x₀
  obtain ⟨hs_adv, hs_norm⟩ := ht4.1
  obtain ⟨⟨hj_adv, _⟩, ⟨hj_norm, _⟩⟩ := ht4.2.2
  obtain ⟨⟨ha0, _⟩, ⟨ha1, _⟩, ⟨ha2, _⟩⟩ := ht6.1
  obtain ⟨⟨hn0, _⟩, ⟨hn1, _⟩, ⟨hn2, _⟩⟩ := ht6.2
  rw [abs_lt] at hs_adv hs_norm hj_adv hj_norm ha0 ha1 ha2 hn0 hn1 hn2
  refine ⟨?_, by linarith, by linarith⟩
  intro i
  match i with
  | 0 => linarith [hn0.2, ha0.1]
  | 1 => linarith [hn1.2, ha1.1]
  | 2 => linarith [hn2.2, ha2.1]

end NumericalTablesAndConclusions

end Papers.arxiv_2005_08260
