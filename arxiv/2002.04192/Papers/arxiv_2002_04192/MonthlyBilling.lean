module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Umar Hashmi, José Luis Horta (Jose Horta),
   Diego Kiedanski, Lucas Pereira, Ana Bušić, Daniel Kofman, "Energy storage applications for low
   voltage consumers in Uruguay", arXiv:2002.04192 (v1), https://arxiv.org/abs/2002.04192. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2002_04192.Defs
public import Papers.arxiv_2002_04192.Contracts
public import Papers.arxiv_2002_04192.BatteryModel
public import Papers.arxiv_2002_04192.Arbitrage
public import Papers.arxiv_2002_04192.Control
import Mathlib.Tactic

/-!
# Monthly Energy Aggregation, `UruguayStorageControl`, `CalculateKfac`, and Profit Decomposition

This module formalizes the piecewise-linear reactive surcharge/bonus evaluation algorithm
(`CalculateKfac`), monthly variable consumption cost formulas for Contracts C1, C2, and C3,
additive co-optimization profit decomposition theorems, and the multi-step closed-loop execution of
`UruguayStorageControl` under standard Lean axioms.

## Main declarations

* `calculateKfac`, `alg2CalculateKfac`, `alg2CalculateKfacC3Verbatim`: Reactive factor evaluation
  across Contracts C1–C3, monotonicity in reactive energy reduction, and the C3 ratio discrepancy.
* `alg1MonthlyCostC1`, `table7MonthlyCostC1`, `alg1MonthlyCostC2`, `alg1MonthlyCostC3`,
  `alg1MonthlyCost`, `storageMonthlyProfit`: Monthly variable cost formulas, reactive cost
  monotonicity, and additive active-arbitrage plus reactive-compensation profit decomposition.
* `alg1ReactiveComp`, `uruguayStorageControl`, `uruguayStorageControlActiveOnly`: Closed-loop
  Algorithm 1 execution coupled to net load $P^i$, with feasibility, unclipped active power,
  converter bounds, C1 self-consumption, reactive/$K_{\mathrm{fac}}$ reduction, profit dominance,
  and 24-hour / $D$-day ToU cycle theorems.

## Source correspondence (`arXiv:2002.04192v1`, `UruguayStorageApplication.tex`)

* Section 5, `UruguayStorageControl` (Algorithm 1, lines 943–1012), and `CalculateKfac`
  (Algorithm 2, lines 1016–1080).

## Formalization notes

* In `UruguayStorageControl` (Algorithm 1, lines 993–994), C1 cost is written
  $(\lambda_{\mathrm{fixed}} + K_{\mathrm{fac}}) E_a$ (`alg1MonthlyCostC1`), whereas Table 7
  and Eq. (6) write $\lambda_{\mathrm{fixed}} E_a + K_{\mathrm{fac}} E_r$
  (`table7MonthlyCostC1`; divergence in `reactiveCostC1_ne_reactiveCostC1Alg_example`).
* In `CalculateKfac` (Algorithm 2, lines 1063–1067), the C3 branch writes $E_{rQ1} / E_a$
  twice alongside $E_{rQ1} / E_{a+}$. Canonical `calculateKfac` and `alg2CalculateKfac` use
  $E_{rQ1} / E_{a+}$ per lines 1069–1072 and Eqs. (11)–(12), while `alg2CalculateKfacC3Verbatim`
  records lines 1063–1067 (`alg2CalculateKfacC3Verbatim_ne_alg2CalculateKfac_example`).
* Under Contract C2 Eq. (10), $C_{\mathrm{reactive}}^{C2} = K_{\mathrm{fac}} E_a^{\mathrm{peak}}$
  uses signed $E_a^{\mathrm{peak}}$, so reactive profit dominance
  (`uruguayStorageControl_profit_ge_activeOnly_C2`) requires $0 \le E_a^{\mathrm{peak}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

open Finset

/-! ### Section 5: `CalculateKfac`, Monthly Variable Cost, and Profit Evaluation -/

/-- Computes $K_{\mathrm{fac}}$ for Contracts C1, C2, and C3 from monthly energy totals via
`kfacC1`, `kfacC2`, and `kfacC3`. -/
def calculateKfac (c : ContractType) (A B : ℝ) (m : MonthlyEnergyTotals) : ℝ :=
  match c with
  | .C1 => kfacC1 m.er m.ea
  | .C2 => kfacC2 B m.er m.ea
  | .C3 => kfacC3 A m.erQ1 m.eaPlus

@[simp] theorem calculateKfac_C1 (A B : ℝ) (m : MonthlyEnergyTotals) :
    calculateKfac .C1 A B m = kfacC1 m.er m.ea := by rfl

@[simp] theorem calculateKfac_C2 (A B : ℝ) (m : MonthlyEnergyTotals) :
    calculateKfac .C2 A B m = kfacC2 B m.er m.ea := by rfl

@[simp] theorem calculateKfac_C3 (A B : ℝ) (m : MonthlyEnergyTotals) :
    calculateKfac .C3 A B m = kfacC3 A m.erQ1 m.eaPlus := by rfl

/-- Explicit ratio-based evaluation of `CalculateKfac` via `kfacRatioC1` and `kfacRatioC2`. -/
def alg2CalculateKfac (c : ContractType) (A B : ℝ) (m : MonthlyEnergyTotals) : ℝ :=
  match c with
  | .C1 => kfacRatioC1 (m.er / m.ea)
  | .C2 => kfacRatioC2 B (m.er / m.ea)
  | .C3 => kfacRatioC2 A (m.erQ1 / m.eaPlus)

@[simp] theorem alg2CalculateKfac_C1 (A B : ℝ) (m : MonthlyEnergyTotals) :
    alg2CalculateKfac .C1 A B m = kfacRatioC1 (m.er / m.ea) := by rfl

@[simp] theorem alg2CalculateKfac_C2 (A B : ℝ) (m : MonthlyEnergyTotals) :
    alg2CalculateKfac .C2 A B m = kfacRatioC2 B (m.er / m.ea) := by rfl

@[simp] theorem alg2CalculateKfac_C3 (A B : ℝ) (m : MonthlyEnergyTotals) :
    alg2CalculateKfac .C3 A B m = kfacRatioC2 A (m.erQ1 / m.eaPlus) := by rfl

/-- Verbatim Contract C3 evaluation in Algorithm 2 (`CalculateKfac`, lines 1063–1067), mixing
$E_{rQ1} / E_a$ into the branch test and upper-slope first term alongside $E_{rQ1} / E_{a+}$. -/
def alg2CalculateKfacC3Verbatim (A : ℝ) (m : MonthlyEnergyTotals) : ℝ :=
  if m.erQ1 / m.ea ≤ 0.7 then
    (A / 100) * (m.erQ1 / m.eaPlus - 0.426)
  else
    (A / 100) * (m.erQ1 / m.ea - 0.426) + ((100 - A) / 100) * (m.erQ1 / m.eaPlus - 0.7)

theorem alg2CalculateKfacC3Verbatim_def (A : ℝ) (m : MonthlyEnergyTotals) :
    alg2CalculateKfacC3Verbatim A m =
      if m.erQ1 / m.ea ≤ 0.7 then (A / 100) * (m.erQ1 / m.eaPlus - 0.426)
      else (A / 100) * (m.erQ1 / m.ea - 0.426) +
        ((100 - A) / 100) * (m.erQ1 / m.eaPlus - 0.7) := by rfl

/-- Concrete witness ($E_a^{\mathrm{peak}} = -100$, $E_a^{\mathrm{mid\text{-}peak}} = 200$,
$E_a^{\mathrm{off\text{-}peak}} = 200$, $E_r = E_{rQ1} = 300$, $A = 23$) showing that
`alg2CalculateKfacC3Verbatim` diverges from `alg2CalculateKfac .C3` when $E_a \ne E_{a+}$. -/
theorem alg2CalculateKfacC3Verbatim_ne_alg2CalculateKfac_example :
    let m : MonthlyEnergyTotals :=
      { eaPeak := -100, eaMidPeak := 200, eaOffPeak := 200, er := 300, erQ1 := 300 }
    alg2CalculateKfacC3Verbatim 23 m ≠ alg2CalculateKfac .C3 23 0 m := by
  dsimp only
  let m : MonthlyEnergyTotals :=
    { eaPeak := -100, eaMidPeak := 200, eaOffPeak := 200, er := 300, erQ1 := 300 }
  have hea : m.ea = 300 := by rw [MonthlyEnergyTotals.ea_def]; norm_num [m]
  have heaPlus : m.eaPlus = 500 := by rw [MonthlyEnergyTotals.eaPlus_def]; norm_num [m]
  rw [alg2CalculateKfacC3Verbatim_def, alg2CalculateKfac_C3, hea, heaPlus]
  have hgt : ¬((300 : ℝ) / 300 ≤ 0.7) := by norm_num
  have hle : (300 : ℝ) / 500 ≤ 0.7 := by norm_num
  simp only [hgt, ↓reduceIte, kfacRatioC2_of_le_second 23 hle]; norm_num

/-- Monotonicity of `alg2CalculateKfac`: for fixed $E_a > 0$ (C1/C2) or $E_{a+} > 0$ (C3) and
$A, B \ge 0$, reducing reactive energy weakly reduces $K_{\mathrm{fac}}$. -/
theorem alg2CalculateKfac_le_of_reactive_le (c : ContractType) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {mNom mNew : MonthlyEnergyTotals}
    (hea : mNew.ea = mNom.ea) (heaPlus : mNew.eaPlus = mNom.eaPlus)
    (hea_pos : 0 < mNom.ea) (heaPlus_pos : 0 < mNom.eaPlus)
    (her : mNew.er ≤ mNom.er) (herQ1 : mNew.erQ1 ≤ mNom.erQ1) :
    alg2CalculateKfac c A B mNew ≤ alg2CalculateKfac c A B mNom := by
  cases c with
  | C1 =>
    simp only [alg2CalculateKfac_C1, hea]
    exact kfacRatioC1_monotone (div_le_div_of_nonneg_right her hea_pos.le)
  | C2 =>
    simp only [alg2CalculateKfac_C2, hea]
    exact kfacRatioC2_monotone hB (div_le_div_of_nonneg_right her hea_pos.le)
  | C3 =>
    simp only [alg2CalculateKfac_C3, heaPlus]
    exact kfacRatioC2_monotone hA (div_le_div_of_nonneg_right herQ1 heaPlus_pos.le)

/-- Under Contract C3 at voltage tier `v`, reducing $E_{rQ1}$ for fixed $E_{a+} > 0$ weakly
reduces `kfacRatioC3`. -/
theorem kfacRatioC3_le_of_erQ1_le (v : C3VoltageLevel) {mNom mNew : MonthlyEnergyTotals}
    (heaPlus : mNew.eaPlus = mNom.eaPlus) (heaPlus_pos : 0 < mNom.eaPlus)
    (herQ1 : mNew.erQ1 ≤ mNom.erQ1) :
    kfacRatioC3 (c3VoltageCoeff v) (mNew.erQ1 / mNew.eaPlus) ≤
      kfacRatioC3 (c3VoltageCoeff v) (mNom.erQ1 / mNom.eaPlus) := by
  rw [heaPlus]
  exact kfacRatioC3_monotone v (div_le_div_of_nonneg_right herQ1 heaPlus_pos.le)

/-- Monthly variable cost under Contract C1 as written in `UruguayStorageControl`:
$(\lambda_{\mathrm{fixed}} + K_{\mathrm{fac}}) E_a$. -/
def alg1MonthlyCostC1 (lambdaFixed : ℝ) (m : MonthlyEnergyTotals) : ℝ :=
  (lambdaFixed + kfacC1 m.er m.ea) * m.ea

theorem alg1MonthlyCostC1_def (lambdaFixed : ℝ) (m : MonthlyEnergyTotals) :
    alg1MonthlyCostC1 lambdaFixed m = (lambdaFixed + kfacC1 m.er m.ea) * m.ea := by rfl

/-- Monthly variable cost under Contract C1 per Table 7:
$\lambda_{\mathrm{fixed}} E_a + K_{\mathrm{fac}} E_r$. -/
def table7MonthlyCostC1 (lambdaFixed : ℝ) (m : MonthlyEnergyTotals) : ℝ :=
  variableCostTableC1 lambdaFixed m.ea m.er

theorem table7MonthlyCostC1_def (lambdaFixed : ℝ) (m : MonthlyEnergyTotals) :
    table7MonthlyCostC1 lambdaFixed m = lambdaFixed * m.ea + kfacC1 m.er m.ea * m.er := by
  rw [table7MonthlyCostC1, variableCostTableC1_def]

/-- Monthly variable cost under Contract C2 in `UruguayStorageControl`:
$(\lambda_{\mathrm{peak}} + K_{\mathrm{fac}}) E_a^{\mathrm{peak}} +
\lambda_{\mathrm{off\text{-}peak}} (E_a^{\mathrm{mid\text{-}peak}} +
E_a^{\mathrm{off\text{-}peak}})$. -/
def alg1MonthlyCostC2 (lambdaPeak lambdaOffPeak B : ℝ) (m : MonthlyEnergyTotals) : ℝ :=
  (lambdaPeak + kfacC2 B m.er m.ea) * m.eaPeak + lambdaOffPeak * (m.eaMidPeak + m.eaOffPeak)

theorem alg1MonthlyCostC2_def (lambdaPeak lambdaOffPeak B : ℝ) (m : MonthlyEnergyTotals) :
    alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B m =
      (lambdaPeak + kfacC2 B m.er m.ea) * m.eaPeak +
        lambdaOffPeak * (m.eaMidPeak + m.eaOffPeak) := by rfl

/-- Equivalence between `alg1MonthlyCostC2` and `variableCostTableC2`. -/
theorem alg1MonthlyCostC2_eq_variableCostTableC2 (lambdaPeak lambdaOffPeak B : ℝ)
    (m : MonthlyEnergyTotals) :
    alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B m =
      variableCostTableC2 B lambdaPeak lambdaOffPeak m.eaPeak
        (m.eaMidPeak + m.eaOffPeak) m.er := by
  rw [alg1MonthlyCostC2_def, variableCostTableC2_eq_factored,
    show m.ea = m.eaMidPeak + m.eaOffPeak + m.eaPeak by rw [MonthlyEnergyTotals.ea_def]; ring]

/-- Monthly variable cost under Contract C3 in `UruguayStorageControl`:
$\lambda_{\mathrm{peak}} E_a^{\mathrm{peak}} +
\lambda_{\mathrm{mid\text{-}peak}} E_a^{\mathrm{mid\text{-}peak}} +
\lambda_{\mathrm{off\text{-}peak}} E_a^{\mathrm{off\text{-}peak}} +
K_{\mathrm{fac}} |E_a^{\mathrm{peak}}|$. -/
def alg1MonthlyCostC3 (lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ)
    (m : MonthlyEnergyTotals) : ℝ :=
  lambdaPeak * m.eaPeak + lambdaMidPeak * m.eaMidPeak + lambdaOffPeak * m.eaOffPeak +
    kfacC3 A m.erQ1 m.eaPlus * |m.eaPeak|

theorem alg1MonthlyCostC3_def (lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ)
    (m : MonthlyEnergyTotals) :
    alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A m =
      lambdaPeak * m.eaPeak + lambdaMidPeak * m.eaMidPeak + lambdaOffPeak * m.eaOffPeak +
        kfacC3 A m.erQ1 m.eaPlus * |m.eaPeak| := by rfl

/-- Equivalence between `alg1MonthlyCostC3` and `variableCostTableC3`. -/
theorem alg1MonthlyCostC3_eq_variableCostTableC3 (lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ)
    (m : MonthlyEnergyTotals) :
    alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A m =
      variableCostTableC3 A lambdaPeak lambdaMidPeak lambdaOffPeak
        m.eaPeak m.eaMidPeak m.eaOffPeak m.erQ1 m.eaPlus |m.eaPeak| := by
  rw [alg1MonthlyCostC3_def, variableCostTableC3_def]

/-- Monthly consumer profit from energy storage: nominal cost minus storage-enabled cost. -/
def storageMonthlyProfit (nominalCost newCost : ℝ) : ℝ := nominalCost - newCost

theorem storageMonthlyProfit_def (nominalCost newCost : ℝ) :
    storageMonthlyProfit nominalCost newCost = nominalCost - newCost := by rfl

@[simp] theorem storageMonthlyProfit_self (cost : ℝ) :
    storageMonthlyProfit cost cost = 0 := sub_self cost

theorem storageMonthlyProfit_nonneg_iff (nominalCost newCost : ℝ) :
    0 ≤ storageMonthlyProfit nominalCost newCost ↔ newCost ≤ nominalCost := sub_nonneg

theorem storageMonthlyProfit_pos_iff (nominalCost newCost : ℝ) :
    0 < storageMonthlyProfit nominalCost newCost ↔ newCost < nominalCost := sub_pos

/-- Under `alg1MonthlyCostC1`, for fixed $E_a \ge 0$, reducing $K_{\mathrm{fac}}$ yields
non-negative monthly profit. -/
theorem alg1MonthlyProfitC1_nonneg_of_kfac_le (lambdaFixed : ℝ)
    {mNom mNew : MonthlyEnergyTotals} (hea : mNew.ea = mNom.ea) (hea_nonneg : 0 ≤ mNom.ea)
    (hkfac : calculateKfac .C1 0 0 mNew ≤ calculateKfac .C1 0 0 mNom) :
    0 ≤ storageMonthlyProfit (alg1MonthlyCostC1 lambdaFixed mNom)
      (alg1MonthlyCostC1 lambdaFixed mNew) := by
  simp only [calculateKfac_C1, hea] at hkfac
  rw [storageMonthlyProfit_nonneg_iff, alg1MonthlyCostC1_def, alg1MonthlyCostC1_def, hea]
  exact mul_le_mul_of_nonneg_right (by linarith) hea_nonneg

/-- Under `table7MonthlyCostC1`, for fixed $E_a$ and $0 \le E_r^{\mathrm{new}} \le
E_r^{\mathrm{nom}}$, reducing $K_{\mathrm{fac}}$ yields non-negative monthly profit. -/
theorem table7MonthlyProfitC1_nonneg_of_kfac_le (lambdaFixed : ℝ)
    {mNom mNew : MonthlyEnergyTotals} (hea : mNew.ea = mNom.ea)
    (her_nonneg : 0 ≤ mNew.er) (her_le : mNew.er ≤ mNom.er)
    (hkfac : calculateKfac .C1 0 0 mNew ≤ calculateKfac .C1 0 0 mNom) :
    0 ≤ storageMonthlyProfit (table7MonthlyCostC1 lambdaFixed mNom)
      (table7MonthlyCostC1 lambdaFixed mNew) := by
  simp only [calculateKfac_C1, hea] at hkfac
  rw [storageMonthlyProfit_nonneg_iff, table7MonthlyCostC1_def, table7MonthlyCostC1_def, hea]
  linarith [mul_le_mul hkfac her_le her_nonneg (kfacC1_nonneg mNom.er mNom.ea)]

/-- Under `alg1MonthlyCostC2`, for fixed active energy totals with $E_a^{\mathrm{peak}} \ge 0$,
reducing $K_{\mathrm{fac}}$ yields non-negative monthly profit. -/
theorem alg1MonthlyProfitC2_nonneg_of_kfac_le (lambdaPeak lambdaOffPeak B : ℝ)
    {mNom mNew : MonthlyEnergyTotals} (hPeak : mNew.eaPeak = mNom.eaPeak)
    (hMid : mNew.eaMidPeak = mNom.eaMidPeak) (hOff : mNew.eaOffPeak = mNom.eaOffPeak)
    (hPeak_nonneg : 0 ≤ mNom.eaPeak)
    (hkfac : calculateKfac .C2 0 B mNew ≤ calculateKfac .C2 0 B mNom) :
    0 ≤ storageMonthlyProfit (alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B mNom)
      (alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B mNew) := by
  simp only [calculateKfac_C2] at hkfac
  rw [storageMonthlyProfit_nonneg_iff, alg1MonthlyCostC2_def, alg1MonthlyCostC2_def,
    hPeak, hMid, hOff]
  linarith [mul_le_mul_of_nonneg_right (by linarith :
    lambdaPeak + kfacC2 B mNew.er mNew.ea ≤ lambdaPeak + kfacC2 B mNom.er mNom.ea) hPeak_nonneg]

/-- Under `alg1MonthlyCostC3`, for fixed active energy totals, reducing $K_{\mathrm{fac}}$ yields
non-negative monthly profit. -/
theorem alg1MonthlyProfitC3_nonneg_of_kfac_le (lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ)
    {mNom mNew : MonthlyEnergyTotals} (hPeak : mNew.eaPeak = mNom.eaPeak)
    (hMid : mNew.eaMidPeak = mNom.eaMidPeak) (hOff : mNew.eaOffPeak = mNom.eaOffPeak)
    (hkfac : calculateKfac .C3 A 0 mNew ≤ calculateKfac .C3 A 0 mNom) :
    0 ≤ storageMonthlyProfit (alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A mNom)
      (alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A mNew) := by
  simp only [calculateKfac_C3] at hkfac
  rw [storageMonthlyProfit_nonneg_iff, alg1MonthlyCostC3_def, alg1MonthlyCostC3_def,
    hPeak, hMid, hOff]
  linarith [mul_le_mul_of_nonneg_right hkfac (abs_nonneg mNom.eaPeak)]

/-- Additive decomposition of Contract C2 profit into active arbitrage plus reactive profit. -/
theorem alg1MonthlyProfitC2_decomposition (lambdaPeak lambdaOffPeak B : ℝ)
    (mNom mNew : MonthlyEnergyTotals) :
    storageMonthlyProfit
      (alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B mNom)
      (alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B mNew) =
      storageMonthlyProfit
        (activeCostC2 lambdaPeak lambdaOffPeak mNom.eaPeak (mNom.eaMidPeak + mNom.eaOffPeak))
        (activeCostC2 lambdaPeak lambdaOffPeak mNew.eaPeak (mNew.eaMidPeak + mNew.eaOffPeak)) +
      storageMonthlyProfit
        (kfacC2 B mNom.er mNom.ea * mNom.eaPeak) (kfacC2 B mNew.er mNew.ea * mNew.eaPeak) := by
  simp only [storageMonthlyProfit_def, alg1MonthlyCostC2_def, activeCostC2_def]; ring

/-- Additive decomposition of Contract C3 profit into active arbitrage plus reactive profit. -/
theorem alg1MonthlyProfitC3_decomposition (lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ)
    (mNom mNew : MonthlyEnergyTotals) :
    storageMonthlyProfit
      (alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A mNom)
      (alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A mNew) =
      storageMonthlyProfit
        (activeCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak
          mNom.eaPeak mNom.eaMidPeak mNom.eaOffPeak)
        (activeCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak
          mNew.eaPeak mNew.eaMidPeak mNew.eaOffPeak) +
      storageMonthlyProfit
        (kfacC3 A mNom.erQ1 mNom.eaPlus * |mNom.eaPeak|)
        (kfacC3 A mNew.erQ1 mNew.eaPlus * |mNew.eaPeak|) := by
  simp only [storageMonthlyProfit_def, alg1MonthlyCostC3_def, activeCostC3_def]; ring

/-- Under Contract C2, non-negative reactive cost savings imply total storage profit dominates
active-only arbitrage profit. -/
theorem alg1MonthlyProfitC2_ge_active_arbitrage_of_reactive_saving
    (lambdaPeak lambdaOffPeak B : ℝ) (mNom mNew : MonthlyEnergyTotals)
    (hReac : kfacC2 B mNew.er mNew.ea * mNew.eaPeak ≤ kfacC2 B mNom.er mNom.ea * mNom.eaPeak) :
    storageMonthlyProfit
      (activeCostC2 lambdaPeak lambdaOffPeak mNom.eaPeak (mNom.eaMidPeak + mNom.eaOffPeak))
      (activeCostC2 lambdaPeak lambdaOffPeak mNew.eaPeak (mNew.eaMidPeak + mNew.eaOffPeak)) ≤
    storageMonthlyProfit
      (alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B mNom)
      (alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B mNew) := by
  rw [alg1MonthlyProfitC2_decomposition]
  linarith [(storageMonthlyProfit_nonneg_iff _ _).mpr hReac]

/-- Under Contract C3, non-negative reactive cost savings imply total storage profit dominates
active-only arbitrage profit. -/
theorem alg1MonthlyProfitC3_ge_active_arbitrage_of_reactive_saving
    (lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ) (mNom mNew : MonthlyEnergyTotals)
    (hReac : kfacC3 A mNew.erQ1 mNew.eaPlus * |mNew.eaPeak| ≤
      kfacC3 A mNom.erQ1 mNom.eaPlus * |mNom.eaPeak|) :
    storageMonthlyProfit
      (activeCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak
        mNom.eaPeak mNom.eaMidPeak mNom.eaOffPeak)
      (activeCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak
        mNew.eaPeak mNew.eaMidPeak mNew.eaOffPeak) ≤
    storageMonthlyProfit
      (alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A mNom)
      (alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A mNew) := by
  rw [alg1MonthlyProfitC3_decomposition]
  linarith [(storageMonthlyProfit_nonneg_iff _ _).mpr hReac]

/-! ### Closed-Loop Multi-Step Execution of `UruguayStorageControl` -/

/-- Unified single-step reactive power compensation rule in Algorithm 1 (`UruguayStorageControl`,
lines 973–976). -/
def alg1ReactiveComp (c : ContractType) (p q s sMax : ℝ) : ℝ :=
  match c with
  | .C1 => myopicReactiveCompC1 (p + converterClampedActive s sMax) q s sMax
  | .C2 | .C3 => myopicReactiveCompC2C3 q s sMax

@[simp] theorem alg1ReactiveComp_C1 (p q s sMax : ℝ) :
    alg1ReactiveComp .C1 p q s sMax =
      myopicReactiveCompC1 (p + converterClampedActive s sMax) q s sMax := by rfl

@[simp] theorem alg1ReactiveComp_C2 (p q s sMax : ℝ) :
    alg1ReactiveComp .C2 p q s sMax = myopicReactiveCompC2C3 q s sMax := by rfl

@[simp] theorem alg1ReactiveComp_C3 (p q s sMax : ℝ) :
    alg1ReactiveComp .C3 p q s sMax = myopicReactiveCompC2C3 q s sMax := by rfl

/-- Single-step converter apparent-power bound $(P_B^i)^2 + (Q_B^i)^2 \le (S_B^{\max})^2$ across
all contract types in `UruguayStorageControl`. -/
theorem satisfiesConverterBound_alg1ReactiveComp (c : ContractType) {p q s sMax : ℝ}
    (hsMax : 0 ≤ sMax) :
    SatisfiesConverterBound sMax (converterClampedActive s sMax)
      (alg1ReactiveComp c p q s sMax) := by
  cases c with
  | C1 => exact satisfiesConverterBound_myopicReactiveCompC1 hsMax
  | C2 | C3 => exact satisfiesConverterBound_myopicReactiveCompC2C3 hsMax

theorem abs_add_alg1ReactiveComp_le_of_tou {c : ContractType} (hc : c = .C2 ∨ c = .C3)
    (p q s sMax : ℝ) : |q + alg1ReactiveComp c p q s sMax| ≤ |q| := by
  rcases hc with rfl | rfl <;> exact abs_add_myopicReactiveCompC2C3_le q s sMax

theorem add_alg1ReactiveComp_le_C1 (p q s sMax : ℝ) :
    q + alg1ReactiveComp .C1 p q s sMax ≤ q := add_myopicReactiveCompC1_le_self _ q s sMax

theorem add_alg1ReactiveComp_le_of_nonneg (c : ContractType) {q : ℝ} (hq : 0 ≤ q)
    (p s sMax : ℝ) : q + alg1ReactiveComp c p q s sMax ≤ q := by
  cases c with
  | C1 => exact add_myopicReactiveCompC1_le_self _ q s sMax
  | C2 | C3 => exact add_myopicReactiveCompC2C3_le_of_nonneg hq s sMax

/-- Unified end-of-month variable cost dispatcher in Algorithm 1 (`UruguayStorageControl`,
lines 990–1007). -/
def alg1MonthlyCost (c : ContractType)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (m : MonthlyEnergyTotals) : ℝ :=
  match c with
  | .C1 => alg1MonthlyCostC1 lambdaFixed m
  | .C2 => alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B m
  | .C3 => alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A m

@[simp] theorem alg1MonthlyCost_C1 (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (m : MonthlyEnergyTotals) :
    alg1MonthlyCost .C1 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B m =
      alg1MonthlyCostC1 lambdaFixed m := by rfl

@[simp] theorem alg1MonthlyCost_C2 (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (m : MonthlyEnergyTotals) :
    alg1MonthlyCost .C2 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B m =
      alg1MonthlyCostC2 lambdaPeak lambdaOffPeak B m := by rfl

@[simp] theorem alg1MonthlyCost_C3 (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (m : MonthlyEnergyTotals) :
    alg1MonthlyCost .C3 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B m =
      alg1MonthlyCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak A m := by rfl

/-- Single closed-loop step of Algorithm 1 (`UruguayStorageControl`), updating battery charge,
nominal monthly energy counters, and storage-controlled monthly energy counters. -/
def runStep (useReactiveComp : Bool) (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax : ℝ) (per : ToUPeriod) (pVal qVal : ℝ)
    (st : ℝ × MonthlyEnergyTotals × MonthlyEnergyTotals) :
    ℝ × MonthlyEnergyTotals × MonthlyEnergyTotals :=
  let x := alg1StepCharge c bp tOffPeak tPeak per pVal st.1
  let s := batteryActivePower bp x
  let pB := converterClampedActive s sMax
  let qB := if useReactiveComp then alg1ReactiveComp c pVal qVal s sMax else 0
  (nextBatteryCharge st.1 x, st.2.1.stepUpdate per pVal qVal bp.h,
    st.2.2.stepUpdate per (pVal + pB) (qVal + qB) bp.h)

/-- Multi-step closed-loop recursion for `UruguayStorageControl` starting from initial state
`(bInit, mNomInit, mNewInit)` over an $N$-step horizon. -/
def runUruguayStorageLoopFrom (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    (N : ℕ) → (Fin N → ToUPeriod) → (Fin N → ℝ) → (Fin N → ℝ) →
      (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × ℝ × MonthlyEnergyTotals × MonthlyEnergyTotals
  | 0, _, _, _ => (Fin.elim0, Fin.elim0, Fin.elim0, bInit, mNomInit, mNewInit)
  | N + 1, period, p, q =>
    let rPrev := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
    let last := Fin.last N
    let xLast := alg1StepCharge c bp tOffPeak tPeak (period last) (p last) rPrev.2.2.2.1
    let sLast := batteryActivePower bp xLast
    let pBLast := converterClampedActive sLast sMax
    let qBLast := if useReactiveComp then alg1ReactiveComp c (p last) (q last) sLast sMax else 0
    (Fin.snoc rPrev.1 xLast, Fin.snoc rPrev.2.1 pBLast, Fin.snoc rPrev.2.2.1 qBLast,
      runStep useReactiveComp c bp tOffPeak tPeak sMax (period last) (p last) (q last)
        rPrev.2.2.2)

/-- Multi-step closed-loop recursion for `UruguayStorageControl` initialized at zero monthly
energy counters. -/
def runUruguayStorageLoop (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax b0 : ℝ) (N : ℕ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × ℝ × MonthlyEnergyTotals × MonthlyEnergyTotals :=
  runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax b0
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero N period p q

/-- Multi-step closed-loop execution of Algorithm 1 (`UruguayStorageControl`, lines 943–1011) over
an $N$-step horizon from initial charge $b_0$, coupling both C1 step decisions and monthly energy
counters to the single net active load signal `p` ($P^i = d_i - r_i$). -/
def uruguayStorageControl {N : ℕ} (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) : UruguayStorageControlOutput N :=
  let (xStar, pB, qB, bFinal, mNom, mNew) :=
    runUruguayStorageLoop true c bp tOffPeak tPeak sMax b0 N period p q
  let nomCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNom
  let newCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNew
  { xStar := xStar, pB := pB, qB := qB, bFinal := bFinal, mNom := mNom, mNew := mNew,
    profit := storageMonthlyProfit nomCost newCost }

/-- Active-only baseline counterpart of `uruguayStorageControl` with reactive compensation
disabled ($Q_B \equiv 0$). -/
def uruguayStorageControlActiveOnly {N : ℕ} (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) : UruguayStorageControlOutput N :=
  let (xStar, pB, qB, bFinal, mNom, mNew) :=
    runUruguayStorageLoop false c bp tOffPeak tPeak sMax b0 N period p q
  let nomCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNom
  let newCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNew
  { xStar := xStar, pB := pB, qB := qB, bFinal := bFinal, mNom := mNom, mNew := mNew,
    profit := storageMonthlyProfit nomCost newCost }

theorem runStep_def (useReactiveComp : Bool) (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax : ℝ) (per : ToUPeriod) (pVal qVal : ℝ)
    (st : ℝ × MonthlyEnergyTotals × MonthlyEnergyTotals) :
    runStep useReactiveComp c bp tOffPeak tPeak sMax per pVal qVal st =
      let x := alg1StepCharge c bp tOffPeak tPeak per pVal st.1
      let s := batteryActivePower bp x
      let pB := converterClampedActive s sMax
      let qB := if useReactiveComp then alg1ReactiveComp c pVal qVal s sMax else 0
      (nextBatteryCharge st.1 x, st.2.1.stepUpdate per pVal qVal bp.h,
        st.2.2.stepUpdate per (pVal + pB) (qVal + qB) bp.h) := by rfl

@[simp] theorem runUruguayStorageLoopFrom_zero (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals)
    (period : Fin 0 → ToUPeriod) (p q : Fin 0 → ℝ) :
    runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit 0 period p q =
      (Fin.elim0, Fin.elim0, Fin.elim0, bInit, mNomInit, mNewInit) := by rfl

@[simp] theorem runUruguayStorageLoopFrom_succ (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) (N : ℕ)
    (period : Fin (N + 1) → ToUPeriod) (p q : Fin (N + 1) → ℝ) :
    runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit (N + 1) period p q =
      let rPrev := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      let last := Fin.last N
      let xLast := alg1StepCharge c bp tOffPeak tPeak (period last) (p last) rPrev.2.2.2.1
      let sLast := batteryActivePower bp xLast
      let pBLast := converterClampedActive sLast sMax
      let qBLast := if useReactiveComp then alg1ReactiveComp c (p last) (q last) sLast sMax else 0
      (Fin.snoc rPrev.1 xLast, Fin.snoc rPrev.2.1 pBLast, Fin.snoc rPrev.2.2.1 qBLast,
        runStep useReactiveComp c bp tOffPeak tPeak sMax (period last) (p last) (q last)
          rPrev.2.2.2) := by rfl

theorem runUruguayStorageLoop_def (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax b0 : ℝ) (N : ℕ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    runUruguayStorageLoop useReactiveComp c bp tOffPeak tPeak sMax b0 N period p q =
      runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax b0
        MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero N period p q := by rfl

theorem uruguayStorageControl_def {N : ℕ} (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    uruguayStorageControl c bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q =
      let (xStar, pB, qB, bFinal, mNom, mNew) :=
        runUruguayStorageLoop true c bp tOffPeak tPeak sMax b0 N period p q
      let nomCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNom
      let newCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNew
      { xStar := xStar, pB := pB, qB := qB, bFinal := bFinal, mNom := mNom, mNew := mNew,
        profit := storageMonthlyProfit nomCost newCost } := by rfl

theorem uruguayStorageControlActiveOnly_def {N : ℕ} (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    uruguayStorageControlActiveOnly c bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q =
      let (xStar, pB, qB, bFinal, mNom, mNew) :=
        runUruguayStorageLoop false c bp tOffPeak tPeak sMax b0 N period p q
      let nomCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNom
      let newCost := alg1MonthlyCost c lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B mNew
      { xStar := xStar, pB := pB, qB := qB, bFinal := bFinal, mNom := mNom, mNew := mNew,
        profit := storageMonthlyProfit nomCost newCost } := by rfl

@[simp] theorem uruguayStorageControl_zero (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin 0 → ToUPeriod) (p q : Fin 0 → ℝ) :
    let out := uruguayStorageControl c bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.mNom = MonthlyEnergyTotals.zero ∧ out.mNew = MonthlyEnergyTotals.zero ∧
      out.bFinal = b0 := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def,
    runUruguayStorageLoopFrom_zero, and_self]

private theorem sum_Iic_castSucc_snoc {N : ℕ} (f : Fin N → ℝ) (a : ℝ) (j : Fin N) :
    ∑ k ∈ Iic j.castSucc, Fin.snoc f a k = ∑ m ∈ Iic j, f m := by
  have hmap : Iic j.castSucc = (Iic j).map ⟨Fin.castSucc, Fin.castSucc_injective N⟩ := by
    ext k; simp only [mem_Iic, mem_map, Function.Embedding.coeFn_mk]; constructor
    · refine Fin.lastCases ?_ (fun m hk ↦ ⟨m, Fin.castSucc_le_castSucc_iff.mp hk, rfl⟩) k
      intro hk; exact absurd (lt_of_le_of_lt hk (Fin.castSucc_lt_last j)) (lt_irrefl _)
    · rintro ⟨m, hm, rfl⟩; exact Fin.castSucc_le_castSucc_iff.mpr hm
  rw [hmap, sum_map]; simp [Fin.snoc_castSucc]

/-- Horizon-concatenation law for `runUruguayStorageLoopFrom` across `M + K` steps. -/
theorem runUruguayStorageLoopFrom_add (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) (M : ℕ) :
    ∀ (K : ℕ) (period : Fin (M + K) → ToUPeriod) (p q : Fin (M + K) → ℝ),
      let r₁ := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit M (period ∘ Fin.castAdd K) (p ∘ Fin.castAdd K) (q ∘ Fin.castAdd K)
      (runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit (M + K) period p q).2.2.2 =
      (runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax
        r₁.2.2.2.1 r₁.2.2.2.2.1 r₁.2.2.2.2.2 K
        (period ∘ Fin.natAdd M) (p ∘ Fin.natAdd M) (q ∘ Fin.natAdd M)).2.2.2
  | 0, _, _, _ => by
    have hca : (Fin.castAdd 0 : Fin M → Fin (M + 0)) = id := funext fun _ ↦ Fin.ext rfl
    simp only [hca, Function.comp_id, runUruguayStorageLoopFrom_zero]; rfl
  | K + 1, period, p, q => by
    have ih := runUruguayStorageLoopFrom_add useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit M K (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
    have hlast : Fin.last (M + K) = Fin.natAdd M (Fin.last K) := Fin.ext rfl
    have hper : period (Fin.last (M + K)) = period (Fin.natAdd M (Fin.last K)) :=
      congrArg period hlast
    have hp : p (Fin.last (M + K)) = p (Fin.natAdd M (Fin.last K)) := congrArg p hlast
    have hq : q (Fin.last (M + K)) = q (Fin.natAdd M (Fin.last K)) := congrArg q hlast
    change (runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit ((M + K) + 1) period p q).2.2.2 = _
    simp only [runUruguayStorageLoopFrom_succ]
    rw [hper, hp, hq]
    exact congrArg (runStep useReactiveComp c bp tOffPeak tPeak sMax
      (period (Fin.natAdd M (Fin.last K))) (p (Fin.natAdd M (Fin.last K)))
      (q (Fin.natAdd M (Fin.last K)))) ih

private theorem runUruguayStorageLoopFrom_pB_eq (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (N : ℕ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) (i : Fin N),
      let res := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit N period p q
      res.2.1 i = converterClampedActive (batteryActivePower bp (res.1 i)) sMax ∧
        res.2.2.1 i = if useReactiveComp then
          alg1ReactiveComp c (p i) (q i) (batteryActivePower bp (res.1 i)) sMax else 0
  | 0, _, _, _, i => Fin.elim0 i
  | N + 1, period, p, q, i => by
    simp only [runUruguayStorageLoopFrom_succ]
    refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
    simp only [Fin.snoc_castSucc]
    exact runUruguayStorageLoopFrom_pB_eq useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc) j

private theorem runUruguayStorageLoopFrom_bFinal_and_feasible (useReactiveComp : Bool)
    (c : ContractType) {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak) (sMax : ℝ)
    {bInit : ℝ} (hbInit : bp.IsWithinCapacity bInit) (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (N : ℕ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ),
      let (xStar, _, _, bFinal, _, _) :=
        runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
          mNomInit mNewInit N period p q
      bFinal = bInit + ∑ j : Fin N, xStar j ∧
        bp.IsWithinCapacity bFinal ∧ IsFeasibleArbitrageControl bp bInit xStar
  | 0, _, _, _ => by
    simp only [runUruguayStorageLoopFrom_zero]; rw [univ_eq_empty, sum_empty, add_zero]
    rw [isFeasibleArbitrageControl_iff_withinCapacity]
    exact ⟨rfl, hbInit, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | N + 1, period, p, q => by
    have ih := runUruguayStorageLoopFrom_bFinal_and_feasible useReactiveComp c hbp htOff htPeak
      sMax hbInit mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
    simp only [runUruguayStorageLoopFrom_succ, runStep_def] at ih ⊢
    rcases ih with ⟨hbPrev_eq, hbPrev_cap, hfeasPrev⟩
    rw [isFeasibleArbitrageControl_iff_withinCapacity] at hfeasPrev ⊢
    rcases hfeasPrev with ⟨hstepPrev, hcapPrev⟩
    set rPrev := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
    set xLast := alg1StepCharge c bp tOffPeak tPeak (period (Fin.last N)) (p (Fin.last N))
      rPrev.2.2.2.1
    have hxLast := alg1StepCharge_isValidStepCharge c hbp htOff htPeak (period (Fin.last N))
      (p (Fin.last N)) hbPrev_cap
    have hbNext := alg1StepCharge_withinCapacity c hbp htOff htPeak (period (Fin.last N))
      (p (Fin.last N)) hbPrev_cap
    have hsum : bInit + ∑ j : Fin (N + 1), Fin.snoc rPrev.1 xLast j =
        nextBatteryCharge rPrev.2.2.2.1 xLast := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, nextBatteryCharge_def, hbPrev_eq]; ring
    refine ⟨hsum.symm, hbNext, Fin.lastCases (by simpa [Fin.snoc_last] using hxLast)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hstepPrev j), Fin.lastCases ?_ (fun j ↦ ?_)⟩
    · have hIic : (Iic (Fin.last N)) = univ := by ext k; simp [Fin.le_last]
      rw [batteryChargeAt_def, hIic, hsum]; exact hbNext
    · rw [batteryChargeAt_def, sum_Iic_castSucc_snoc, ← batteryChargeAt_def]; exact hcapPrev j

/-- Under Contracts C2 and C3, whenever reactive demand at each step lies within residual converter
capacity, `runUruguayStorageLoopFrom` preserves initial $E_r$ and $E_{rQ1}$. -/
theorem runUruguayStorageLoopFrom_er_eq_of_le {c : ContractType}
    (hc : c = .C2 ∨ c = .C3) (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (N : ℕ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ),
      (∀ i : Fin N, |q i| ≤ Real.sqrt (sMax ^ 2 -
        ((runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit mNomInit mNewInit
          N period p q).2.1 i) ^ 2)) →
      let res := runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit N period p q
      res.2.2.2.2.2.er = mNewInit.er ∧ res.2.2.2.2.2.erQ1 = mNewInit.erQ1
  | 0, _, _, _, _ => by simp only [runUruguayStorageLoopFrom_zero, and_self]
  | N + 1, period, p, q, hq => by
    have ih := runUruguayStorageLoopFrom_er_eq_of_le hc bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      (fun i ↦ by simpa [runUruguayStorageLoopFrom_succ, Fin.snoc_castSucc] using hq i.castSucc)
    have hlast := hq (Fin.last N)
    set rPrev := runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit mNomInit mNewInit N
      (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
    set sLast := batteryActivePower bp
      (alg1StepCharge c bp tOffPeak tPeak (period (Fin.last N)) (p (Fin.last N)) rPrev.2.2.2.1)
    simp only [runUruguayStorageLoopFrom_succ, runStep_def, ↓reduceIte, Fin.snoc_last] at hlast ⊢
    have hzero : q (Fin.last N) +
        alg1ReactiveComp c (p (Fin.last N)) (q (Fin.last N)) sLast sMax = 0 := by
      rcases hc with rfl | rfl <;> exact add_myopicReactiveCompC2C3_eq_zero_of_le hlast
    rw [MonthlyEnergyTotals.er_stepUpdate, MonthlyEnergyTotals.erQ1_stepUpdate, hzero,
      zero_mul, abs_zero, add_zero, add_zero]
    exact ih

/-- Nominal active energy accumulation across ToU periods in `runUruguayStorageLoopFrom`. -/
theorem runUruguayStorageLoopFrom_mNom_active (useReactiveComp : Bool) (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (N : ℕ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ),
      let res := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit N period p q
      res.2.2.2.2.1.eaPeak = mNomInit.eaPeak +
          (∑ i : Fin N, if period i = .peak then p i * bp.h else 0) ∧
        res.2.2.2.2.1.eaMidPeak = mNomInit.eaMidPeak +
          (∑ i : Fin N, if period i = .midPeak then p i * bp.h else 0) ∧
        res.2.2.2.2.1.eaOffPeak = mNomInit.eaOffPeak +
          (∑ i : Fin N, if period i = .offPeak then p i * bp.h else 0)
  | 0, _, _, _ => by simp [runUruguayStorageLoopFrom_zero]
  | N + 1, period, p, q => by
    rcases runUruguayStorageLoopFrom_mNom_active useReactiveComp c bp tOffPeak tPeak sMax
      bInit mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      with ⟨hp1, hp2, hp3⟩
    simp only [runUruguayStorageLoopFrom_succ, runStep_def]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    cases period (Fin.last N) <;> simp [hp1, hp2, hp3, add_assoc]

/-- Multi-step closed-loop battery feasibility of `uruguayStorageControl`: `xStar` satisfies
`IsFeasibleArbitrageControl` and `out.bFinal = b0 + ∑ j, out.xStar j ∈ [b_min, b_max]`. -/
theorem uruguayStorageControl_isFeasibleArbitrageControl {N : ℕ} (c : ContractType)
    {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (sMax : ℝ) {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    let out :=
      uruguayStorageControl c bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.bFinal = b0 + ∑ j : Fin N, out.xStar j ∧
      bp.IsWithinCapacity out.bFinal ∧ IsFeasibleArbitrageControl bp b0 out.xStar := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  exact runUruguayStorageLoopFrom_bFinal_and_feasible true c hbp htOff htPeak sMax hb0
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero N period p q

/-- Multi-step converter apparent-power feasibility of `uruguayStorageControl`: at every step
`i`, $(P_B^i)^2 + (Q_B^i)^2 \le (S_B^{\max})^2$ for $S_B^{\max} \ge 0$. -/
theorem uruguayStorageControl_satisfiesConverterBound {N : ℕ} (c : ContractType)
    (bp : BatteryParameters) (tOffPeak tPeak : ℝ) {sMax : ℝ} (hsMax : 0 ≤ sMax)
    (b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) (i : Fin N) :
    let out :=
      uruguayStorageControl c bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    SatisfiesConverterBound sMax (out.pB i) (out.qB i) := by
  have h := runUruguayStorageLoopFrom_pB_eq true c bp tOffPeak tPeak sMax b0
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero N period p q i
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  rw [h.1, h.2]; simp only [↓reduceIte]
  exact satisfiesConverterBound_alg1ReactiveComp c hsMax

private theorem runFrom_erQ1_le {c : ContractType} (hc : c = .C2 ∨ c = .C3)
    (bp : BatteryParameters) (tOffPeak tPeak sMax bInit : ℝ)
    {mNomInit mNewInit : MonthlyEnergyTotals} (hinit : mNewInit.erQ1 ≤ mNomInit.erQ1) :
    ∀ (M : ℕ) (per : Fin M → ToUPeriod) (pv qv : Fin M → ℝ),
      (runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit M per pv qv).2.2.2.2.2.erQ1 ≤
      (runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit M per pv qv).2.2.2.2.1.erQ1
  | 0, _, _, _ => hinit
  | M + 1, per, pv, qv => by
    have hprev := runFrom_erQ1_le hc bp tOffPeak tPeak sMax bInit hinit M
      (per ∘ Fin.castSucc) (pv ∘ Fin.castSucc) (qv ∘ Fin.castSucc)
    simp only [runUruguayStorageLoopFrom_succ, runStep_def, ↓reduceIte,
      MonthlyEnergyTotals.erQ1_stepUpdate, abs_mul]
    exact add_le_add hprev (mul_le_mul_of_nonneg_right
      (abs_add_alg1ReactiveComp_le_of_tou hc _ _ _ _) (abs_nonneg bp.h))

/-- Under Contracts C2 and C3, `uruguayStorageControl` weakly reduces Quadrant-1 reactive energy:
`out.mNew.erQ1 ≤ out.mNom.erQ1`. -/
theorem uruguayStorageControl_erQ1_le {N : ℕ} {c : ContractType} (hc : c = .C2 ∨ c = .C3)
    (bp : BatteryParameters) (tOffPeak tPeak sMax b0 : ℝ)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    let out :=
      uruguayStorageControl c bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.mNew.erQ1 ≤ out.mNom.erQ1 := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  exact runFrom_erQ1_le hc bp tOffPeak tPeak sMax b0 le_rfl N period p q

private theorem runFrom_er_le (c : ContractType) {bp : BatteryParameters} (hh : 0 ≤ bp.h)
    (tOffPeak tPeak sMax bInit : ℝ) {mNomInit mNewInit : MonthlyEnergyTotals}
    (hinit : mNewInit.er ≤ mNomInit.er) :
    ∀ (M : ℕ) (per : Fin M → ToUPeriod) (pv qv : Fin M → ℝ),
      (c = .C1 ∨ ∀ i : Fin M, 0 ≤ qv i) →
      (runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit M per pv qv).2.2.2.2.2.er ≤
      (runUruguayStorageLoopFrom true c bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit M per pv qv).2.2.2.2.1.er
  | 0, _, _, _, _ => hinit
  | M + 1, per, pv, qv, hq => by
    have hprev := runFrom_er_le c hh tOffPeak tPeak sMax bInit hinit M
      (per ∘ Fin.castSucc) (pv ∘ Fin.castSucc) (qv ∘ Fin.castSucc)
      (hq.imp id fun h i ↦ h i.castSucc)
    simp only [runUruguayStorageLoopFrom_succ, runStep_def, ↓reduceIte,
      MonthlyEnergyTotals.er_stepUpdate]
    refine add_le_add hprev (mul_le_mul_of_nonneg_right ?_ hh)
    rcases hq with rfl | hqv
    · exact add_alg1ReactiveComp_le_C1 _ _ _ _
    · exact add_alg1ReactiveComp_le_of_nonneg c (hqv (Fin.last M)) _ _ _

/-- Under Contract C1 with $h \ge 0$, `uruguayStorageControl` weakly reduces net reactive energy:
`out.mNew.er ≤ out.mNom.er`. -/
theorem uruguayStorageControl_er_le_C1 {N : ℕ} {bp : BatteryParameters} (hh : 0 ≤ bp.h)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    let out :=
      uruguayStorageControl .C1 bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.mNew.er ≤ out.mNom.er := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  exact runFrom_er_le .C1 hh tOffPeak tPeak sMax b0 le_rfl N period p q (Or.inl rfl)

/-- Across C1–C3, for inductive loads ($Q^i \ge 0$) and $h \ge 0$, `uruguayStorageControl` weakly
reduces net reactive energy: `out.mNew.er ≤ out.mNom.er`. -/
theorem uruguayStorageControl_er_le_of_nonneg_reactive {N : ℕ} (c : ContractType)
    {bp : BatteryParameters} (hh : 0 ≤ bp.h)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p : Fin N → ℝ) {q : Fin N → ℝ}
    (hq : ∀ i : Fin N, 0 ≤ q i) :
    let out :=
      uruguayStorageControl c bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.mNew.er ≤ out.mNom.er := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  exact runFrom_er_le c hh tOffPeak tPeak sMax b0 le_rfl N period p q (Or.inr hq)

private theorem runUruguayStorageLoop_active_agree (c : ContractType) (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 : ℝ) :
    ∀ (N : ℕ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ),
      let rT := runUruguayStorageLoop true c bp tOffPeak tPeak sMax b0 N period p q
      let rF := runUruguayStorageLoop false c bp tOffPeak tPeak sMax b0 N period p q
      rT.1 = rF.1 ∧ rT.2.1 = rF.2.1 ∧ rT.2.2.2.1 = rF.2.2.2.1 ∧ rT.2.2.2.2.1 = rF.2.2.2.2.1 ∧
        rT.2.2.2.2.2.eaPeak = rF.2.2.2.2.2.eaPeak ∧
        rT.2.2.2.2.2.eaMidPeak = rF.2.2.2.2.2.eaMidPeak ∧
        rT.2.2.2.2.2.eaOffPeak = rF.2.2.2.2.2.eaOffPeak ∧
        rF.2.2.2.2.2.er = rT.2.2.2.2.1.er ∧ rF.2.2.2.2.2.erQ1 = rT.2.2.2.2.1.erQ1
  | 0, _, _, _ => by simp [runUruguayStorageLoop_def, runUruguayStorageLoopFrom_zero]
  | N + 1, period, p, q => by
    rcases runUruguayStorageLoop_active_agree c bp tOffPeak tPeak sMax b0 N
      (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      with ⟨hx, hpB, hb, hmNom, hPeak, hMid, hOff, her, herQ1⟩
    simp only [runUruguayStorageLoop_def] at hx hpB hb hmNom hPeak hMid hOff her herQ1
    rw [hmNom] at her herQ1
    simp only [runUruguayStorageLoop_def, runUruguayStorageLoopFrom_succ, runStep_def]
    rw [hx, hpB, hb, hmNom]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    cases period (Fin.last N) <;> simp [hPeak, hMid, hOff, her, herQ1]

/-- Closed-loop profit dominance under Contract C3: for $A \ge 0$ and $E_{a+} > 0$, enabling
reactive compensation gives profit at least as high as `uruguayStorageControlActiveOnly`. -/
theorem uruguayStorageControl_profit_ge_activeOnly_C3 {N : ℕ} (bp : BatteryParameters)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (B : ℝ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ)
    (heaPlus :
      0 < (uruguayStorageControl .C3 bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).mNew.eaPlus) :
    (uruguayStorageControlActiveOnly .C3 bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).profit ≤
    (uruguayStorageControl .C3 bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).profit := by
  set out := uruguayStorageControl .C3 bp tOffPeak tPeak sMax b0
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
  set outA := uruguayStorageControlActiveOnly .C3 bp tOffPeak tPeak sMax b0
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
  rcases runUruguayStorageLoop_active_agree .C3 bp tOffPeak tPeak sMax b0 N period p q
    with ⟨_, _, _, hmNom, hPeak, hMid, hOff, _, herQ1⟩
  have herQ1_le : out.mNew.erQ1 ≤ outA.mNew.erQ1 := by
    have h1 := uruguayStorageControl_erQ1_le (Or.inr rfl) bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    simpa only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def,
      herQ1] using h1
  have heaPlus_eq : out.mNew.eaPlus = outA.mNew.eaPlus := by
    simp only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def,
      MonthlyEnergyTotals.eaPlus_def, hPeak, hMid, hOff]
  have hkfac : calculateKfac .C3 A 0 out.mNew ≤ calculateKfac .C3 A 0 outA.mNew := by
    simp only [calculateKfac_C3, kfacC3_def, kfacRatioC3_def, ← heaPlus_eq]
    exact kfacRatioC2_monotone hA (div_le_div_of_nonneg_right herQ1_le heaPlus.le)
  have hcost := (storageMonthlyProfit_nonneg_iff _ _).mp
    (alg1MonthlyProfitC3_nonneg_of_kfac_le lambdaPeak lambdaMidPeak lambdaOffPeak A
      hPeak hMid hOff hkfac)
  simp only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def, hmNom,
    alg1MonthlyCost_C3, storageMonthlyProfit_def]; linarith

/-- Closed-loop profit dominance under Contract C2: for $B \ge 0$, $h \ge 0$, $Q^i \ge 0$,
$E_a > 0$, and $E_a^{\mathrm{peak}} \ge 0$, enabling reactive compensation gives profit at least
as high as `uruguayStorageControlActiveOnly`. -/
theorem uruguayStorageControl_profit_ge_activeOnly_C2 {N : ℕ} {bp : BatteryParameters}
    (hh : 0 ≤ bp.h)
    (tOffPeak tPeak sMax b0 lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (period : Fin N → ToUPeriod) (p : Fin N → ℝ) {q : Fin N → ℝ}
    (hq : ∀ i : Fin N, 0 ≤ q i)
    (hea :
      0 < (uruguayStorageControl .C2 bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).mNew.ea)
    (hPeak_nonneg :
      0 ≤ (uruguayStorageControl .C2 bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).mNew.eaPeak) :
    (uruguayStorageControlActiveOnly .C2 bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).profit ≤
    (uruguayStorageControl .C2 bp tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).profit := by
  set out := uruguayStorageControl .C2 bp tOffPeak tPeak sMax b0
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
  set outA := uruguayStorageControlActiveOnly .C2 bp tOffPeak tPeak sMax b0
    lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
  rcases runUruguayStorageLoop_active_agree .C2 bp tOffPeak tPeak sMax b0 N period p q
    with ⟨_, _, _, hmNom, hPeak, hMid, hOff, her, _⟩
  have her_le : out.mNew.er ≤ outA.mNew.er := by
    have h1 := uruguayStorageControl_er_le_of_nonneg_reactive .C2 hh tOffPeak tPeak sMax b0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p hq
    simpa only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def,
      her] using h1
  have hea_eq : out.mNew.ea = outA.mNew.ea := by
    simp only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def,
      MonthlyEnergyTotals.ea_def, hPeak, hMid, hOff]
  have hkfac : calculateKfac .C2 0 B out.mNew ≤ calculateKfac .C2 0 B outA.mNew := by
    simp only [calculateKfac_C2, kfacC2_def, ← hea_eq]
    exact kfacRatioC2_monotone hB (div_le_div_of_nonneg_right her_le hea.le)
  have hPeak_nonneg' : 0 ≤ outA.mNew.eaPeak := by
    simpa only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def,
      ← hPeak] using hPeak_nonneg
  have hcost := (storageMonthlyProfit_nonneg_iff _ _).mp
    (alg1MonthlyProfitC2_nonneg_of_kfac_le lambdaPeak lambdaOffPeak B
      hPeak hMid hOff hPeak_nonneg' hkfac)
  simp only [out, outA, uruguayStorageControl_def, uruguayStorageControlActiveOnly_def, hmNom,
    alg1MonthlyCost_C2, storageMonthlyProfit_def]; linarith

/-- Converter active clamping acts as the identity on any valid step charge whenever
$\max(-P_B^{\min}, P_B^{\max}) \le S_B^{\max}$. -/
lemma clamp_batteryActivePower_of_valid {bp : BatteryParameters} (hbp : bp.IsValid)
    {sMax x : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax) (hx : bp.IsValidStepCharge x) :
    converterClampedActive (batteryActivePower bp x) sMax = batteryActivePower bp x := by
  have hmem := batteryActivePower_mem_Icc hbp hx
  exact converterClampedActive_eq_self (abs_le.mpr
    ⟨by linarith [le_max_left (-bp.pBMin) bp.pBMax, hmem.1],
     by linarith [le_max_right (-bp.pBMin) bp.pBMax, hmem.2]⟩)

private theorem runUruguayStorageLoopFrom_pB_eq_batteryActivePower (useReactiveComp : Bool)
    (c : ContractType) {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    {bInit : ℝ} (hbInit : bp.IsWithinCapacity bInit)
    (mNomInit mNewInit : MonthlyEnergyTotals) {N : ℕ}
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) (i : Fin N) :
    let res := runUruguayStorageLoopFrom useReactiveComp c bp tOffPeak tPeak sMax bInit
      mNomInit mNewInit N period p q
    res.2.1 i = batteryActivePower bp (res.1 i) := by
  have hfeas := (runUruguayStorageLoopFrom_bFinal_and_feasible useReactiveComp c hbp htOff htPeak
    sMax hbInit mNomInit mNewInit N period p q).2.2
  have hpB := (runUruguayStorageLoopFrom_pB_eq useReactiveComp c bp tOffPeak tPeak sMax bInit
    mNomInit mNewInit N period p q i).1
  exact hpB.trans (clamp_batteryActivePower_of_valid hbp hsMax
    (((isFeasibleArbitrageControl_iff bp bInit _).mp hfeas).1 i))

/-- Whenever $\max(-P_B^{\min}, P_B^{\max}) \le S_B^{\max}$, `uruguayStorageControl` never clips
active arbitrage power: `out.pB i = batteryActivePower bp (out.xStar i)`. -/
theorem uruguayStorageControl_pB_eq_batteryActivePower {N : ℕ} (c : ContractType)
    {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) (i : Fin N) :
    let out :=
      uruguayStorageControl c bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    out.pB i = batteryActivePower bp (out.xStar i) := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  exact runUruguayStorageLoopFrom_pB_eq_batteryActivePower true c hbp htOff htPeak hsMax hb0
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero period p q i

/-- Canonical `EnergyStorage.IsFeasible` guarantee for `bp.toEnergyStorageSchedule b0 out.xStar`.
-/
theorem uruguayStorageControl_toEnergyStorage_isFeasible {N : ℕ} (c : ContractType)
    {bp : BatteryParameters} (hbp : bp.IsValid)
    {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak) (htPeak : 0 < tPeak)
    (sMax : ℝ) {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) :
    let out :=
      uruguayStorageControl c bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    EnergyStorage.IsFeasible (bp.toEnergyStorageDevice b0) N
      (bp.toEnergyStorageSchedule b0 out.xStar) :=
  (isFeasibleArbitrageControl_iff_energyStorage hbp b0 _).mp
    (uruguayStorageControl_isFeasibleArbitrageControl c hbp htOff htPeak sMax hb0
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).2.2

private theorem abs_add_converterClampedActive_le {z s sMax : ℝ} (hsMax : 0 ≤ sMax)
    (h : |z + s| ≤ |z|) : |z + converterClampedActive s sMax| ≤ |z| := by
  set c := converterClampedActive s sMax
  have hbetween : (0 ≤ c ∧ c ≤ s) ∨ (s ≤ c ∧ c ≤ 0) := by
    dsimp [c]; rw [converterClampedActive_def]
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
      exact Or.inr ⟨by linarith [min_le_left (-s) sMax],
        by linarith [le_min (neg_pos.mpr hneg).le hsMax]⟩
    · simp
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
      exact Or.inl ⟨le_min hpos.le hsMax, min_le_left s sMax⟩
  rcases hbetween with ⟨hc0, hcs⟩ | ⟨hsc, hc0⟩
  · by_cases hzc : 0 ≤ z + c
    · rw [abs_of_nonneg hzc]; exact le_trans (by linarith) (le_trans (le_abs_self _) h)
    · rw [abs_of_neg (lt_of_not_ge hzc), abs_of_nonpos (by linarith : z ≤ 0)]; linarith
  · by_cases hzc : z + c ≤ 0
    · rw [abs_of_nonpos hzc]
      exact le_trans (by linarith : -(z + c) ≤ -(z + s)) (le_trans (neg_le_abs _) h)
    · rw [abs_of_pos (lt_of_not_ge hzc), abs_of_nonneg (by linarith : 0 ≤ z)]; linarith

private theorem runUruguayStorageLoopFrom_c1_selfConsumption (useReactiveComp : Bool)
    {bp : BatteryParameters} (hbp : bp.IsValid) (tOffPeak tPeak : ℝ)
    {sMax : ℝ} (hsMax : 0 ≤ sMax) {bInit : ℝ} (hbInit : bp.IsWithinCapacity bInit)
    (mNomInit mNewInit : MonthlyEnergyTotals) :
    ∀ (N : ℕ) (period : Fin N → ToUPeriod) (p q : Fin N → ℝ),
      let res := runUruguayStorageLoopFrom useReactiveComp .C1 bp tOffPeak tPeak sMax bInit
        mNomInit mNewInit N period p q
      bp.IsWithinCapacity res.2.2.2.1 ∧ ∀ i : Fin N, |p i + res.2.1 i| ≤ |p i|
  | 0, _, _, _ => ⟨hbInit, fun i ↦ Fin.elim0 i⟩
  | N + 1, period, p, q => by
    rcases runUruguayStorageLoopFrom_c1_selfConsumption useReactiveComp hbp tOffPeak tPeak hsMax
      hbInit mNomInit mNewInit N (period ∘ Fin.castSucc) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      with ⟨hbPrev, hlePrev⟩
    simp only [runUruguayStorageLoopFrom_succ, runStep_def, alg1StepCharge_C1]
    refine ⟨alg1StepChargeC1Scaled_withinCapacity hbp _ hbPrev, Fin.lastCases ?_ (fun j ↦ ?_)⟩
    · simp only [Fin.snoc_last]
      exact abs_add_converterClampedActive_le hsMax
        (abs_add_batteryActivePower_alg1StepChargeC1Scaled_le hbp _ hbPrev)
    · simp only [Fin.snoc_castSucc]; exact hlePrev j

/-- Under Contract C1 (even under converter saturation), `uruguayStorageControl` never increases
net active load magnitude: `|p i + out.pB i| ≤ |p i|`. -/
theorem uruguayStorageControl_c1_selfConsumption_abs_le {N : ℕ} {bp : BatteryParameters}
    (hbp : bp.IsValid) (tOffPeak tPeak : ℝ) {sMax : ℝ} (hsMax : 0 ≤ sMax)
    {b0 : ℝ} (hb0 : bp.IsWithinCapacity b0)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ) (i : Fin N) :
    let out :=
      uruguayStorageControl .C1 bp tOffPeak tPeak sMax b0
        lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q
    |p i + out.pB i| ≤ |p i| := by
  simp only [uruguayStorageControl_def, runUruguayStorageLoop_def]
  exact (runUruguayStorageLoopFrom_c1_selfConsumption true hbp tOffPeak tPeak hsMax hb0
    MonthlyEnergyTotals.zero MonthlyEnergyTotals.zero N period p q).2 i

private lemma abs_le_sqrt_sub_pB_sq {sMax q pB m : ℝ} (hpB : |pB| ≤ m)
    (hq : q ^ 2 + m ^ 2 ≤ sMax ^ 2) : |q| ≤ Real.sqrt (sMax ^ 2 - pB ^ 2) := by
  have hsq : pB ^ 2 ≤ m ^ 2 := by rw [← sq_abs pB]; exact pow_le_pow_left₀ (abs_nonneg _) hpB 2
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- Whenever $Q_i^2 + \max(-P_B^{\min}, P_B^{\max})^2 \le (S_B^{\max})^2$, reactive demand at
every step lies within the residual converter capacity of `uruguayStorageControl` started at
`bp.bMin`. -/
lemma uruguayStorageControl_abs_le_sqrt_sub_pB_sq {N : ℕ} (c : ContractType)
    {bp : BatteryParameters} (hbp : bp.IsValid) {tOffPeak tPeak : ℝ} (htOff : 0 < tOffPeak)
    (htPeak : 0 < tPeak) {sMax : ℝ} (hsMax : max (-bp.pBMin) bp.pBMax ≤ sMax)
    (lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B : ℝ)
    (period : Fin N → ToUPeriod) (p q : Fin N → ℝ)
    (hq : ∀ i : Fin N, (q i) ^ 2 + (max (-bp.pBMin) bp.pBMax) ^ 2 ≤ sMax ^ 2) (i : Fin N) :
    |q i| ≤ Real.sqrt (sMax ^ 2 - ((uruguayStorageControl c bp tOffPeak tPeak sMax bp.bMin
      lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B period p q).pB i) ^ 2) := by
  have hpB := uruguayStorageControl_pB_eq_batteryActivePower c hbp htOff htPeak hsMax
    (bp.bMin_isWithinCapacity hbp) lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B
    period p q i
  have hfeas := (uruguayStorageControl_isFeasibleArbitrageControl c hbp htOff htPeak sMax
    (bp.bMin_isWithinCapacity hbp) lambdaFixed lambdaPeak lambdaMidPeak lambdaOffPeak A B
    period p q).2.2
  have hmem := batteryActivePower_mem_Icc hbp
    (((isFeasibleArbitrageControl_iff bp bp.bMin _).mp hfeas).1 i)
  have habs : |(uruguayStorageControl c bp tOffPeak tPeak sMax bp.bMin lambdaFixed lambdaPeak
      lambdaMidPeak lambdaOffPeak A B period p q).pB i| ≤ max (-bp.pBMin) bp.pBMax := by
    rw [hpB]; exact abs_le.mpr ⟨by linarith [le_max_left (-bp.pBMin) bp.pBMax, hmem.1],
      by linarith [le_max_right (-bp.pBMin) bp.pBMax, hmem.2]⟩
  exact abs_le_sqrt_sub_pB_sq habs (hq i)

end Papers.arxiv_2002_04192

end

end
