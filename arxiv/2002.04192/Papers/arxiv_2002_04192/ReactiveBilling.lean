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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Tactic

/-!
# Reactive Energy Billing, Power Factor Thresholds, and Cost Decompositions

This module formalizes the monthly power factor formula, the piecewise-linear reactive energy
surcharge/bonus factor $K_{\mathrm{fac}}$ and reactive billing rules for Uruguayan residential
contracts C1, C2, and C3, and the total and variable consumption cost decompositions from
`arXiv:2002.04192v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_04192.monthlyPowerFactor`: Monthly power factor
  $\cos(\arctan(E_r / E_a))$, exact rational bounds at $r = 0.426$ and $r = 0.7$ justifying the
  $0.92$ and $0.82$ thresholds, and monotonicity equivalences.
* `Papers.arxiv_2002_04192.kfacRatioC1`, `Papers.arxiv_2002_04192.kfacC1`,
  `Papers.arxiv_2002_04192.kfacRatioC1Sym`, `Papers.arxiv_2002_04192.reactiveCostC1`, and
  `Papers.arxiv_2002_04192.reactiveCostC1Alg`: Contract C1 non-negative surcharge factor and
  divergence between $K_{\mathrm{fac}} \times E_r$ and $K_{\mathrm{fac}} \times E_a$.
* `Papers.arxiv_2002_04192.kfacRatioC2`, `Papers.arxiv_2002_04192.kfacC2`, and
  `Papers.arxiv_2002_04192.reactiveCostC2`: Contract C2 surcharge/rebate factor and billing,
  plus `unityPf_peakCostReduction_c2_lt_two_percent` refuting Section 4's "almost 13.6%" claim.
* `Papers.arxiv_2002_04192.c3VoltageCoeff`, `Papers.arxiv_2002_04192.kfacRatioC3Gen`,
  `Papers.arxiv_2002_04192.kfacRatioC3`, `Papers.arxiv_2002_04192.reactiveCostC3Total`, and
  `Papers.arxiv_2002_04192.reactiveCostC3Peak`: Contract C3 voltage coefficients, two-parameter
  vs. matched-parameter $K_{\mathrm{fac}}$, total- vs. peak-base divergence,
  `unityPf_peakCostReduction_c3_lt_two_percent`, and
  `unityPf_peakCostReduction_c3_all_voltages_lt_two_percent` refuting Section 4's "utmost 9.8%"
  claim across all C3 voltage tiers.
* `Papers.arxiv_2002_04192.totalConsumptionCost`,
  `Papers.arxiv_2002_04192.variableConsumptionCost`,
  `Papers.arxiv_2002_04192.variableCostTableC1`,
  `Papers.arxiv_2002_04192.variableCostTableC2`, and
  `Papers.arxiv_2002_04192.variableCostTableC3`: Total and variable monthly bill formulas.

## Source correspondence

Source: `arXiv:2002.04192v1` (`UruguayStorageApplication.tex`), Section 3.3 (Equations (5)–(14),
Table 6, Figures 2–4), Section 3.4 (Equations (15)–(16), Table 7), and Section 4 (unity-PF rebate
claims).

## Formalization notes

* Under Section 3.3, $K_{\mathrm{fac}}$ at unity power factor equals $-0.14484$ peso/kWh
  ($B = 34$) and $-0.15336$ peso/kWh ($B = 36$) under Contract C2, and $-0.09798$, $-0.07668$, and
  $-0.05112$ peso/kWh ($A \in \{23, 18, 12\}$) under Contract C3. Dividing by the peak rate
  $\lambda_{\mathrm{peak}} = 8.623$ peso/kWh yields fractional peak-energy cost reductions of
  $1.68\%$ ($B = 34$), $1.78\%$ ($B = 36$), and $1.14\% / 0.89\% / 0.59\%$ under C3 (all $< 2\%$),
  refuting Section 4's prose claims of "almost 13.6%" and "utmost 9.8%".
* Contract C1 reactive charge ($K_{\mathrm{fac}} \times E_r$ vs. $K_{\mathrm{fac}} \times E_a$),
  Contract C3 two-parameter vs. matched-parameter upper slope ($A \neq B$), and Contract C3
  energy base ($E_{a+}$ vs. $E_{a+}^{\mathrm{peak}}$) are explicitly distinguished.
-/

public section

noncomputable section

namespace Papers.arxiv_2002_04192

/-! ### Monthly power factor and threshold bounds -/

/-- Monthly power factor as a function of aggregate reactive energy $E_r$ and active energy $E_a$:
$\mathrm{pf}_{\mathrm{month}} = \cos(\arctan(E_r / E_a))$. -/
def monthlyPowerFactor (er ea : ℝ) : ℝ := Real.cos (Real.arctan (er / ea))

theorem monthlyPowerFactor_def (er ea : ℝ) :
    monthlyPowerFactor er ea = Real.cos (Real.arctan (er / ea)) := by rfl

/-- Closed-form algebraic expression for the monthly power factor:
$\cos(\arctan(E_r / E_a)) = 1 / \sqrt{1 + (E_r / E_a)^2}$. -/
theorem monthlyPowerFactor_eq_inv_sqrt (er ea : ℝ) :
    monthlyPowerFactor er ea = 1 / Real.sqrt (1 + (er / ea) ^ 2) := by
  simp [monthlyPowerFactor, Real.cos_arctan]

/-- For strictly positive active energy $E_a > 0$, the monthly power factor equals
$E_a / \sqrt{E_a^2 + E_r^2}$. -/
theorem monthlyPowerFactor_eq_div_sqrt {ea : ℝ} (hea : 0 < ea) (er : ℝ) :
    monthlyPowerFactor er ea = ea / Real.sqrt (ea ^ 2 + er ^ 2) := by
  rw [monthlyPowerFactor_eq_inv_sqrt]
  have hea_ne : ea ≠ 0 := ne_of_gt hea
  have hsq : 1 + (er / ea) ^ 2 = (ea ^ 2 + er ^ 2) / ea ^ 2 := by field_simp
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hea)]; field_simp

/-- For strictly positive active energy $E_a > 0$, the monthly power factor is positive. -/
theorem monthlyPowerFactor_pos {ea : ℝ} (hea : 0 < ea) (er : ℝ) :
    0 < monthlyPowerFactor er ea := by
  rw [monthlyPowerFactor_eq_div_sqrt hea]; exact div_pos hea (Real.sqrt_pos.mpr (by positivity))

/-- For strictly positive active energy $E_a > 0$, the monthly power factor never exceeds unity
($1$). -/
theorem monthlyPowerFactor_le_one {ea : ℝ} (hea : 0 < ea) (er : ℝ) :
    monthlyPowerFactor er ea ≤ 1 := by
  rw [monthlyPowerFactor_eq_div_sqrt hea]
  have hsq : ea ≤ Real.sqrt (ea ^ 2 + er ^ 2) :=
    calc ea = Real.sqrt (ea ^ 2) := (Real.sqrt_sq (le_of_lt hea)).symm
      _ ≤ Real.sqrt (ea ^ 2 + er ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg er))
  exact div_le_one_of_le₀ hsq (Real.sqrt_nonneg _)

/-- When aggregate reactive energy is zero and $E_a > 0$, the monthly power factor is unity
($1$). -/
theorem monthlyPowerFactor_zero_left {ea : ℝ} (hea : 0 < ea) : monthlyPowerFactor 0 ea = 1 := by
  rw [monthlyPowerFactor_eq_div_sqrt hea]; simp [Real.sqrt_sq (le_of_lt hea), ne_of_gt hea]

/-- The monthly power factor is symmetric in the sign of reactive energy $E_r$. -/
@[simp] theorem monthlyPowerFactor_neg_left (er ea : ℝ) :
    monthlyPowerFactor (-er) ea = monthlyPowerFactor er ea := by
  simp [monthlyPowerFactor_eq_inv_sqrt, neg_div]

/-- The monthly power factor depends on reactive energy $E_r$ only through $|E_r|$. -/
@[simp] theorem monthlyPowerFactor_abs_left (er ea : ℝ) :
    monthlyPowerFactor |er| ea = monthlyPowerFactor er ea := by
  rcases le_total 0 er with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, monthlyPowerFactor_neg_left]

/-- As the non-negative reactive-to-active ratio $r = E_r / E_a \ge 0$ increases, the power factor
$\cos(\arctan(r))$ strictly decreases. -/
theorem strictAntiOn_cos_arctan_Ici :
    StrictAntiOn (fun r : ℝ => Real.cos (Real.arctan r)) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [Set.mem_Ici] at hr₁ hr₂; dsimp only
  rw [Real.cos_arctan, Real.cos_arctan]
  have hsq : r₁ ^ 2 < r₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hr₁, abs_of_nonneg hr₂]; exact hlt)
  have hsqrt : Real.sqrt (1 + r₁ ^ 2) < Real.sqrt (1 + r₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt

private lemma monthlyPowerFactor_unit_bounds {r a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : 1 + r ^ 2 < (1 / a) ^ 2) (hhi : (1 / b) ^ 2 < 1 + r ^ 2) :
    a < monthlyPowerFactor r 1 ∧ monthlyPowerFactor r 1 < b := by
  rw [monthlyPowerFactor_eq_inv_sqrt, div_one]
  have hpos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt1 : Real.sqrt (1 + r ^ 2) < 1 / a := Real.sqrt_lt' (by positivity) |>.mpr hlo
  have hlt2 : 1 / b < Real.sqrt (1 + r ^ 2) := Real.lt_sqrt_of_sq_lt hhi
  exact ⟨by simpa using one_div_lt_one_div_of_lt hpos hlt1,
    by simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hb) hlt2⟩

/-- Exact threshold justification for the $0.92$ monthly power factor boundary: at $r = 0.426$,
$\mathrm{pf} = 1 / \sqrt{1 + 0.426^2} \in (0.9199, 0.9201)$. -/
theorem monthlyPowerFactor_0_426_bounds :
    0.9199 < monthlyPowerFactor 0.426 1 ∧ monthlyPowerFactor 0.426 1 < 0.9201 :=
  monthlyPowerFactor_unit_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact threshold justification for the $0.82$ monthly power factor boundary: at $r = 0.7$,
$\mathrm{pf} = 1 / \sqrt{1 + 0.7^2} \in (0.819, 0.820)$. -/
theorem monthlyPowerFactor_0_7_bounds :
    0.819 < monthlyPowerFactor 0.7 1 ∧ monthlyPowerFactor 0.7 1 < 0.820 :=
  monthlyPowerFactor_unit_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The monthly power factor depends on `(er, ea)` only through the normalized ratio `|er| / ea`:
$\mathrm{pf}_{\mathrm{month}}(E_r, E_a) = \mathrm{pf}_{\mathrm{month}}(|E_r| / E_a, 1)$. -/
theorem monthlyPowerFactor_eq_ratio (er ea : ℝ) :
    monthlyPowerFactor er ea = monthlyPowerFactor (|er| / ea) 1 := by
  rw [← monthlyPowerFactor_abs_left er ea, monthlyPowerFactor_def, monthlyPowerFactor_def, div_one]

private lemma monthlyPowerFactor_lt_unit_iff {er ea c : ℝ} (hea : 0 < ea) (hc : 0 ≤ c) :
    monthlyPowerFactor er ea < monthlyPowerFactor c 1 ↔ c < |er| / ea := by
  rw [monthlyPowerFactor_eq_ratio er ea, monthlyPowerFactor_def, monthlyPowerFactor_def,
    div_one, div_one]
  exact strictAntiOn_cos_arctan_Ici.lt_iff_gt (div_nonneg (abs_nonneg er) (le_of_lt hea)) hc

/-- For strictly positive active energy $E_a > 0$, the monthly power factor drops strictly below
the $0.426$-ratio ($\approx 0.92$ PF) threshold if and only if $|E_r| / E_a > 0.426$. -/
theorem monthlyPowerFactor_lt_threshold1_iff {er ea : ℝ} (hea : 0 < ea) :
    monthlyPowerFactor er ea < monthlyPowerFactor 0.426 1 ↔ 0.426 < |er| / ea :=
  monthlyPowerFactor_lt_unit_iff hea (by norm_num)

/-- For strictly positive active energy $E_a > 0$, the monthly power factor meets or exceeds the
$0.426$-ratio ($\approx 0.92$ PF) threshold if and only if $|E_r| / E_a \le 0.426$. -/
theorem threshold1_le_monthlyPowerFactor_iff {er ea : ℝ} (hea : 0 < ea) :
    monthlyPowerFactor 0.426 1 ≤ monthlyPowerFactor er ea ↔ |er| / ea ≤ 0.426 := by
  rw [← not_lt, ← not_lt, monthlyPowerFactor_lt_threshold1_iff hea]

/-- For strictly positive active energy $E_a > 0$, the monthly power factor drops strictly below
the $0.7$-ratio ($\approx 0.82$ PF) threshold if and only if $|E_r| / E_a > 0.7$. -/
theorem monthlyPowerFactor_lt_threshold2_iff {er ea : ℝ} (hea : 0 < ea) :
    monthlyPowerFactor er ea < monthlyPowerFactor 0.7 1 ↔ 0.7 < |er| / ea :=
  monthlyPowerFactor_lt_unit_iff hea (by norm_num)

/-! ### Reactive energy surcharge and bonus factor $K_{\mathrm{fac}}$ -/

/-- First reactive-to-active energy ratio threshold $0.426$, corresponding to a monthly power
factor of approximately $0.92$ ($\cos(\arctan(0.426)) \approx 0.9200$). -/
def kfacThreshold1 : ℝ := 0.426

theorem kfacThreshold1_def : kfacThreshold1 = 0.426 := by rfl

/-- Second reactive-to-active energy ratio threshold $0.7$, corresponding to a monthly power
factor of approximately $0.82$ ($\cos(\arctan(0.7)) \approx 0.8192$). -/
def kfacThreshold2 : ℝ := 0.7

theorem kfacThreshold2_def : kfacThreshold2 = 0.7 := by rfl

theorem kfacThreshold1_lt_kfacThreshold2 : kfacThreshold1 < kfacThreshold2 := by
  rw [kfacThreshold1_def, kfacThreshold2_def]; norm_num

/-! #### Contract C1 reactive power billing -/

/-- Reactive energy surcharge coefficient $K_{\mathrm{fac}}$ under contract C1 as a function of
the ratio $r = E_r / E_a$: $0$ for $r \le 0.426$, $0.4 (r - 0.426)$ for $r \in (0.426, 0.7]$, and
$0.4 (r - 0.426) + 0.6 (r - 0.7)$ for $r > 0.7$. -/
def kfacRatioC1 (r : ℝ) : ℝ :=
  if r ≤ 0.426 then 0
  else if r ≤ 0.7 then 0.4 * (r - 0.426)
  else 0.4 * (r - 0.426) + 0.6 * (r - 0.7)

theorem kfacRatioC1_def (r : ℝ) :
    kfacRatioC1 r = if r ≤ 0.426 then 0
      else if r ≤ 0.7 then 0.4 * (r - 0.426) else 0.4 * (r - 0.426) + 0.6 * (r - 0.7) := by rfl

/-- Reactive energy surcharge coefficient $K_{\mathrm{fac}}$ under contract C1 in terms of
reactive energy $E_r$ and active energy $E_a$. -/
def kfacC1 (er ea : ℝ) : ℝ := kfacRatioC1 (er / ea)

theorem kfacC1_def (er ea : ℝ) : kfacC1 er ea = kfacRatioC1 (er / ea) := by rfl

/-- Symmetric two-sided graphical form of $K_{\mathrm{fac}}$ under contract C1 depending on
$|E_r / E_a|$, with deadband $[-0.426, 0.426]$ and symmetric slopes $\pm \lambda_1 = \pm 0.4$ and
$\pm \lambda_2 = \pm 1$. -/
def kfacRatioC1Sym (r : ℝ) : ℝ := kfacRatioC1 |r|

theorem kfacRatioC1Sym_def (r : ℝ) : kfacRatioC1Sym r = kfacRatioC1 |r| := by rfl

@[simp] theorem kfacRatioC1Sym_neg (r : ℝ) : kfacRatioC1Sym (-r) = kfacRatioC1Sym r := by
  simp [kfacRatioC1Sym_def]

theorem kfacRatioC1Sym_of_nonneg {r : ℝ} (hr : 0 ≤ r) : kfacRatioC1Sym r = kfacRatioC1 r := by
  simp [kfacRatioC1Sym_def, abs_of_nonneg hr]

theorem kfacRatioC1_of_le_first {r : ℝ} (hr : r ≤ 0.426) : kfacRatioC1 r = 0 := by
  simp [kfacRatioC1_def, hr]

theorem kfacRatioC1_of_mid {r : ℝ} (hr1 : 0.426 < r) (hr2 : r ≤ 0.7) :
    kfacRatioC1 r = 0.4 * (r - 0.426) := by
  simp [kfacRatioC1_def, not_le.mpr hr1, hr2]

theorem kfacRatioC1_of_gt_second {r : ℝ} (hr : 0.7 < r) :
    kfacRatioC1 r = 0.4 * (r - 0.426) + 0.6 * (r - 0.7) := by
  have h1 : ¬r ≤ 0.426 := not_le.mpr (by linarith)
  simp [kfacRatioC1_def, h1, not_le.mpr hr]

/-- Above the second threshold $r > 0.7$, $K_{\mathrm{fac}}$ under C1 has unit marginal slope
$\lambda_2 = 0.4 + 0.6 = 1$. -/
theorem kfacRatioC1_gt_second_threshold {r : ℝ} (hr : 0.7 < r) :
    kfacRatioC1 r = r - 0.5904 := by rw [kfacRatioC1_of_gt_second hr]; ring

/-- Under contract C1, $K_{\mathrm{fac}}$ is never negative (no reactive bonus/incentive is paid
for high power factor). -/
theorem kfacRatioC1_nonneg (r : ℝ) : 0 ≤ kfacRatioC1 r := by
  rw [kfacRatioC1_def]; split_ifs with h1 h2
  · exact le_rfl
  · have : 0.426 < r := not_le.mp h1; linarith
  · have : 0.7 < r := not_le.mp h2; linarith

theorem kfacC1_nonneg (er ea : ℝ) : 0 ≤ kfacC1 er ea := kfacRatioC1_nonneg (er / ea)

/-- Under contract C1, $K_{\mathrm{fac}} = 0$ if and only if $r \le 0.426$. -/
theorem kfacRatioC1_eq_zero_iff (r : ℝ) : kfacRatioC1 r = 0 ↔ r ≤ 0.426 := by
  rw [kfacRatioC1_def]; split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · have : 0.426 < r := not_le.mp h1; constructor <;> intro h <;> linarith
  · have : 0.7 < r := not_le.mp h2; constructor <;> intro h <;> linarith

/-- Under contract C1, $K_{\mathrm{fac}} > 0$ if and only if $r > 0.426$. -/
theorem kfacRatioC1_pos_iff (r : ℝ) : 0 < kfacRatioC1 r ↔ 0.426 < r := by
  rw [← not_le]
  have hle : kfacRatioC1 r ≤ 0 ↔ kfacRatioC1 r = 0 :=
    (le_antisymm_iff.trans (and_iff_left (kfacRatioC1_nonneg r))).symm
  rw [hle, kfacRatioC1_eq_zero_iff, not_le]

/-- $K_{\mathrm{fac}}$ under contract C1 equals the maximum of the three piecewise linear
branches. -/
theorem kfacRatioC1_eq_max (r : ℝ) :
    kfacRatioC1 r =
      max 0 (max (0.4 * (r - 0.426)) (0.4 * (r - 0.426) + 0.6 * (r - 0.7))) := by
  rw [kfacRatioC1_def]; split_ifs with h1 h2
  · symm; rw [max_eq_left_iff, max_le_iff]; constructor <;> linarith
  · have h1' : 0.426 < r := not_le.mp h1
    have hmid : max (0.4 * (r - 0.426)) (0.4 * (r - 0.426) + 0.6 * (r - 0.7)) =
        0.4 * (r - 0.426) := max_eq_left (by linarith)
    rw [hmid, max_eq_right (by linarith)]
  · have h2' : 0.7 < r := not_le.mp h2
    have hhi : max (0.4 * (r - 0.426)) (0.4 * (r - 0.426) + 0.6 * (r - 0.7)) =
        0.4 * (r - 0.426) + 0.6 * (r - 0.7) := max_eq_right (by linarith)
    rw [hhi, max_eq_right (by linarith)]

/-- $K_{\mathrm{fac}}$ under contract C1 is monotonically non-decreasing in $r = E_r / E_a$. -/
theorem kfacRatioC1_monotone : Monotone kfacRatioC1 := by
  intro x y hxy; rw [kfacRatioC1_def, kfacRatioC1_def]; split_ifs <;> linarith

/-- $K_{\mathrm{fac}}$ under contract C1 is continuous on $\mathbb{R}$. -/
theorem kfacRatioC1_continuous : Continuous kfacRatioC1 := by
  have h : kfacRatioC1 = fun r =>
      max 0 (max (0.4 * (r - 0.426)) (0.4 * (r - 0.426) + 0.6 * (r - 0.7))) :=
    funext kfacRatioC1_eq_max
  rw [h]; refine continuous_const.max (Continuous.max ?_ ?_) <;> continuity

/-- Reactive power cost under contract C1 when applied to reactive energy $E_r$:
$C_{\mathrm{reactive}}^{C1} = K_{\mathrm{fac}} \times E_r$. -/
def reactiveCostC1 (er ea : ℝ) : ℝ := kfacC1 er ea * er

theorem reactiveCostC1_def (er ea : ℝ) : reactiveCostC1 er ea = kfacC1 er ea * er := by rfl

/-- Reactive power cost under contract C1 when applied to active energy $E_a$ as in the
simulation control algorithm: $K_{\mathrm{fac}} \times E_a$. -/
def reactiveCostC1Alg (er ea : ℝ) : ℝ := kfacC1 er ea * ea

theorem reactiveCostC1Alg_def (er ea : ℝ) : reactiveCostC1Alg er ea = kfacC1 er ea * ea := by rfl

theorem reactiveCostC1_nonneg {er : ℝ} (her : 0 ≤ er) (ea : ℝ) : 0 ≤ reactiveCostC1 er ea :=
  mul_nonneg (kfacC1_nonneg er ea) her

theorem reactiveCostC1_eq_zero_of_le_threshold {er ea : ℝ} (hea : 0 < ea)
    (h : er ≤ 0.426 * ea) : reactiveCostC1 er ea = 0 := by
  have hdiv : er / ea ≤ 0.426 := (div_le_iff₀ hea).mpr h
  simp [reactiveCostC1_def, kfacC1_def, kfacRatioC1_of_le_first hdiv]

/-- Concrete witness showing that $K_{\mathrm{fac}} \times E_r$ and $K_{\mathrm{fac}} \times E_a$
diverge under Contract C1 whenever $E_r > 0.426 E_a > 0$ and $E_r \ne E_a$ (here $E_a = 500$ kWh,
$E_r = 300$ kVARh). -/
theorem reactiveCostC1_ne_reactiveCostC1Alg_example :
    reactiveCostC1 300 500 ≠ reactiveCostC1Alg 300 500 := by
  rw [reactiveCostC1_def, reactiveCostC1Alg_def, kfacC1_def,
    kfacRatioC1_of_mid (by norm_num) (by norm_num)]
  norm_num

/-! #### Contract C2 reactive power billing -/

/-- Reactive energy surcharge/bonus coefficient $K_{\mathrm{fac}}$ under contract C2 with
parameter $B$ (typically $B = 36$ or $B = 34$) as a function of the ratio $r = E_r / E_a$:
$(B / 100)(r - 0.426)$ for $r \le 0.7$, and
$(B / 100)(r - 0.426) + ((100 - B) / 100)(r - 0.7)$ for $r > 0.7$. -/
def kfacRatioC2 (B r : ℝ) : ℝ :=
  if r ≤ 0.7 then (B / 100) * (r - 0.426)
  else (B / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7)

theorem kfacRatioC2_def (B r : ℝ) :
    kfacRatioC2 B r = if r ≤ 0.7 then (B / 100) * (r - 0.426)
      else (B / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7) := by rfl

/-- Reactive energy surcharge/bonus coefficient $K_{\mathrm{fac}}$ under contract C2 in terms of
parameter $B$, aggregate reactive energy $E_r$, and total active energy $E_a$. -/
def kfacC2 (B er ea : ℝ) : ℝ := kfacRatioC2 B (er / ea)

theorem kfacC2_def (B er ea : ℝ) : kfacC2 B er ea = kfacRatioC2 B (er / ea) := by rfl

theorem kfacRatioC2_of_le_second (B : ℝ) {r : ℝ} (hr : r ≤ 0.7) :
    kfacRatioC2 B r = (B / 100) * (r - 0.426) := by simp [kfacRatioC2_def, hr]

theorem kfacRatioC2_of_gt_second (B : ℝ) {r : ℝ} (hr : 0.7 < r) :
    kfacRatioC2 B r = (B / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7) := by
  simp [kfacRatioC2_def, not_le.mpr hr]

/-- Above the second threshold $r > 0.7$, $K_{\mathrm{fac}}$ under C2 has unit marginal slope
$\lambda_2 = B / 100 + (100 - B) / 100 = 1$. -/
theorem kfacRatioC2_slope_above_second (B : ℝ) {r : ℝ} (hr : 0.7 < r) :
    kfacRatioC2 B r = r - 0.7 + (B / 100) * (0.7 - 0.426) := by
  rw [kfacRatioC2_of_gt_second B hr]; ring

/-- At the threshold ratio $r = 0.426$, $K_{\mathrm{fac}}$ under C2 vanishes. -/
@[simp] theorem kfacRatioC2_at_threshold1 (B : ℝ) : kfacRatioC2 B 0.426 = 0 := by
  rw [kfacRatioC2_def]; norm_num

/-- Under contract C2 with $B > 0$, $K_{\mathrm{fac}} < 0$ (providing a negative reactive cost,
i.e. a rebate/incentive to the consumer) if and only if $r < 0.426$. -/
theorem kfacRatioC2_neg_iff {B : ℝ} (hB : 0 < B) {r : ℝ} :
    kfacRatioC2 B r < 0 ↔ r < 0.426 := by
  rw [kfacRatioC2_def]; split_ifs with h
  · constructor <;> intro _ <;> nlinarith
  · have h7 : 0.7 < r := not_le.mp h
    have hval : (B / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7) =
        r - 0.7 + (B / 100) * 0.274 := by ring
    rw [hval]; constructor <;> intro h' <;> linarith

/-- On $(-\infty, 0.7]$, $K_{\mathrm{fac}} \le 0$ under C2 with $B > 0$ if and only if
$r \le 0.426$. -/
theorem kfacRatioC2_nonpos_iff {B : ℝ} (hB : 0 < B) {r : ℝ} (hr : r ≤ 0.7) :
    kfacRatioC2 B r ≤ 0 ↔ r ≤ 0.426 := by
  rw [kfacRatioC2_of_le_second B hr]; constructor <;> intro _ <;> nlinarith

/-- Under contract C2 with $B > 0$, $K_{\mathrm{fac}} > 0$ (acting as a penalty) if and only if
$r > 0.426$. -/
theorem kfacRatioC2_pos_iff {B : ℝ} (hB : 0 < B) {r : ℝ} :
    0 < kfacRatioC2 B r ↔ 0.426 < r := by
  rw [kfacRatioC2_def]; split_ifs with h
  · constructor <;> intro _ <;> nlinarith
  · have h7 : 0.7 < r := not_le.mp h
    have hval : (B / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7) =
        r - 0.7 + (B / 100) * 0.274 := by ring
    rw [hval]; constructor <;> intro h' <;> linarith

/-- When $0 \le B$, $K_{\mathrm{fac}}$ under C2 is monotonically non-decreasing in $r$. -/
theorem kfacRatioC2_monotone {B : ℝ} (hB0 : 0 ≤ B) : Monotone (kfacRatioC2 B) := by
  intro x y hxy; rw [kfacRatioC2_def, kfacRatioC2_def]; split_ifs with hx hy hy
  · nlinarith [hB0]
  · have hy' : 0.7 < y := not_le.mp hy; nlinarith [hB0]
  · linarith
  · nlinarith [hB0]

/-- $K_{\mathrm{fac}}$ under contract C2 is continuous on $\mathbb{R}$. -/
theorem kfacRatioC2_continuous (B : ℝ) : Continuous (kfacRatioC2 B) := by
  have h : kfacRatioC2 B = fun r =>
      if r ≤ 0.7 then (B / 100) * (r - 0.426)
      else (B / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7) := funext (kfacRatioC2_def B)
  rw [h]
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const (fun r hr => by subst hr; ring) <;>
    continuity

/-- At unity power factor ($E_r = 0$) with $B = 34$, $K_{\mathrm{fac}} = -0.14484$ peso/kWh
applied to $E_a^{\mathrm{peak}}$ (a unit-rate rebate in peso/kWh, not a percentage; relative to
the Contract C2 peak rate $\lambda_{\mathrm{peak}} = 8.623$ peso/kWh, the fractional peak-cost
reduction is $0.14484 / 8.623 \approx 1.68\%$). -/
theorem kfacRatioC2_34_at_zero : kfacRatioC2 34 0 = -0.14484 := by rw [kfacRatioC2_def]; norm_num

/-- At unity power factor ($E_r = 0$) with $B = 36$, $K_{\mathrm{fac}} = -0.15336$ peso/kWh
applied to $E_a^{\mathrm{peak}}$ (relative to $\lambda_{\mathrm{peak}} = 8.623$ peso/kWh, the
fractional peak-cost reduction is $0.15336 / 8.623 \approx 1.78\%$). -/
theorem kfacRatioC2_36_at_zero : kfacRatioC2 36 0 = -0.15336 := by rw [kfacRatioC2_def]; norm_num

/-- Total monthly active energy under contract C2:
$E_a = E_a^{\mathrm{off-peak}} + E_a^{\mathrm{peak}}$. -/
def totalActiveEnergyC2 (eaOffPeak eaPeak : ℝ) : ℝ := eaOffPeak + eaPeak

@[simp] theorem totalActiveEnergyC2_def (eaOffPeak eaPeak : ℝ) :
    totalActiveEnergyC2 eaOffPeak eaPeak = eaOffPeak + eaPeak := by rfl

/-- Monthly reactive energy cost (or bonus) under contract C2:
$C_{\mathrm{reactive}}^{C2} = K_{\mathrm{fac}} \times E_a^{\mathrm{peak}}$. -/
def reactiveCostC2 (B er eaOffPeak eaPeak : ℝ) : ℝ :=
  kfacC2 B er (totalActiveEnergyC2 eaOffPeak eaPeak) * eaPeak

theorem reactiveCostC2_def (B er eaOffPeak eaPeak : ℝ) :
    reactiveCostC2 B er eaOffPeak eaPeak =
      kfacC2 B er (totalActiveEnergyC2 eaOffPeak eaPeak) * eaPeak := by rfl

/-- Under contract C2 with $B > 0$, strictly positive total active energy
$E_a^{\mathrm{off-peak}} + E_a^{\mathrm{peak}} > 0$, and strictly positive peak consumption
$E_a^{\mathrm{peak}} > 0$, the reactive energy charge is strictly negative (an incentive/bonus) if
and only if $E_r < 0.426 (E_a^{\mathrm{off-peak}} + E_a^{\mathrm{peak}})$. -/
theorem reactiveCostC2_neg_iff {B er eaOffPeak eaPeak : ℝ}
    (hB : 0 < B) (hTotal : 0 < eaOffPeak + eaPeak) (hPeak : 0 < eaPeak) :
    reactiveCostC2 B er eaOffPeak eaPeak < 0 ↔ er < 0.426 * (eaOffPeak + eaPeak) := by
  rw [reactiveCostC2_def, kfacC2_def, totalActiveEnergyC2_def, mul_neg_iff]
  have hPeak' : ¬eaPeak < 0 := not_lt_of_gt hPeak
  simp only [hPeak, hPeak', and_true, and_false, false_or]
  rw [kfacRatioC2_neg_iff hB, div_lt_iff₀ hTotal]

/-- Refutation of the Section 4 prose claim under Contract C2: for any consumer with positive
peak consumption $E_a^{\mathrm{peak}} > 0$ and positive total active consumption
$E_a^{\mathrm{off-peak}} + E_a^{\mathrm{peak}} > 0$ operating at unity power factor ($E_r = 0$),
the fractional reduction in peak active energy cost $-C_{\mathrm{reactive}}^{C2} /
(\lambda_{\mathrm{peak}} E_a^{\mathrm{peak}})$ equals $0.14484 / 8.623 \approx 1.68\%$ (for
$B = 34$) and $0.15336 / 8.623 \approx 1.78\%$ (for $B = 36$), both strictly below $2\%$ (and
far below the claimed "almost 13.6%"). -/
theorem unityPf_peakCostReduction_c2_lt_two_percent {eaOffPeak eaPeak : ℝ}
    (hPeak : 0 < eaPeak) (hTot : 0 < eaOffPeak + eaPeak) :
    -reactiveCostC2 34 0 eaOffPeak eaPeak / (c2PeakRate * eaPeak) < 0.02 ∧
      -reactiveCostC2 36 0 eaOffPeak eaPeak / (c2PeakRate * eaPeak) < 0.02 := by
  have hPeak_ne : eaPeak ≠ 0 := ne_of_gt hPeak
  have hzero : (0 : ℝ) / (eaOffPeak + eaPeak) = 0 :=
    (div_eq_iff (ne_of_gt hTot)).mpr (zero_mul _).symm
  rw [reactiveCostC2_def, reactiveCostC2_def, totalActiveEnergyC2_def, kfacC2_def, kfacC2_def,
    hzero, kfacRatioC2_34_at_zero, kfacRatioC2_36_at_zero, c2PeakRate_def]
  have h34 : -(-0.14484 * eaPeak) / (8.623 * eaPeak) = 0.14484 / 8.623 := by field_simp
  have h36 : -(-0.15336 * eaPeak) / (8.623 * eaPeak) = 0.15336 / 8.623 := by field_simp
  rw [h34, h36]; norm_num

/-! #### Contract C3 reactive power billing -/

/-- Voltage-dependent reactive billing parameter under contract C3 ($23$ for $230$–$400$ V,
$18$ for $6.4$–$22$ kV, and $12$ for $31.5$ kV). -/
def c3VoltageCoeff : C3VoltageLevel → ℝ
  | .lv230To400V => 23
  | .mv6_4To22kV => 18
  | .mv31_5kV => 12

theorem c3VoltageCoeff_def (v : C3VoltageLevel) :
    c3VoltageCoeff v = match v with
      | .lv230To400V => 23 | .mv6_4To22kV => 18 | .mv31_5kV => 12 := by rfl

@[simp] theorem c3VoltageCoeff_lv230To400V : c3VoltageCoeff .lv230To400V = 23 := by rfl
@[simp] theorem c3VoltageCoeff_mv6_4To22kV : c3VoltageCoeff .mv6_4To22kV = 18 := by rfl
@[simp] theorem c3VoltageCoeff_mv31_5kV : c3VoltageCoeff .mv31_5kV = 12 := by rfl

theorem c3VoltageCoeff_pos (v : C3VoltageLevel) : 0 < c3VoltageCoeff v := by cases v <;> simp

theorem c3VoltageCoeff_le_100 (v : C3VoltageLevel) : c3VoltageCoeff v ≤ 100 := by
  cases v <;> norm_num

/-- General two-parameter reactive surcharge/bonus coefficient $K_{\mathrm{fac}}$ under contract C3
with parameters $A$ and $B$ as a function of $r = E_{rQ1} / E_{a+}$. -/
def kfacRatioC3Gen (A B r : ℝ) : ℝ :=
  if r ≤ 0.7 then (A / 100) * (r - 0.426)
  else (A / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7)

theorem kfacRatioC3Gen_def (A B r : ℝ) :
    kfacRatioC3Gen A B r = if r ≤ 0.7 then (A / 100) * (r - 0.426)
      else (A / 100) * (r - 0.426) + ((100 - B) / 100) * (r - 0.7) := by rfl

/-- Above $r > 0.7$, `kfacRatioC3Gen A B` has unit marginal slope $\lambda_2 = 1$ if and only if
$A = B$; whenever $A \ne B$ and $0.7 < r_1 < r_2$, the increment differs from $r_2 - r_1$. -/
theorem kfacRatioC3Gen_slope_ne_one_of_ne {A B r₁ r₂ : ℝ} (hAB : A ≠ B)
    (hr₁ : 0.7 < r₁) (hr₂ : r₁ < r₂) :
    kfacRatioC3Gen A B r₂ - kfacRatioC3Gen A B r₁ ≠ r₂ - r₁ := by
  have h1 : ¬r₁ ≤ 0.7 := not_le.mpr hr₁
  have h2 : ¬r₂ ≤ 0.7 := not_le.mpr (lt_trans hr₁ hr₂)
  simp only [kfacRatioC3Gen_def, h1, h2, ↓reduceIte]
  intro heq
  have hdiff : (A - B) * (r₂ - r₁) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact hAB (sub_eq_zero.mp h0)
  · linarith

/-- Reactive surcharge/bonus coefficient $K_{\mathrm{fac}}$ under contract C3 with matched
parameter $A = B$ (first-segment slope $\lambda_1 = A / 100$, second-segment slope
$\lambda_2 = A / 100 + (100 - A) / 100 = 1$). -/
def kfacRatioC3 (A r : ℝ) : ℝ := kfacRatioC2 A r

theorem kfacRatioC3_def (A r : ℝ) : kfacRatioC3 A r = kfacRatioC2 A r := by rfl

@[simp] theorem kfacRatioC3Gen_same (A r : ℝ) : kfacRatioC3Gen A A r = kfacRatioC3 A r := by rfl

/-- Reactive surcharge/bonus coefficient $K_{\mathrm{fac}}$ under contract C3 in terms of
parameter $A$, Quadrant 1 reactive energy $E_{rQ1}$, and total absolute active energy $E_{a+}$. -/
def kfacC3 (A erQ1 eaPlus : ℝ) : ℝ := kfacRatioC3 A (erQ1 / eaPlus)

theorem kfacC3_def (A erQ1 eaPlus : ℝ) :
    kfacC3 A erQ1 eaPlus = kfacRatioC3 A (erQ1 / eaPlus) := by rfl

theorem kfacRatioC3_monotone (v : C3VoltageLevel) : Monotone (kfacRatioC3 (c3VoltageCoeff v)) :=
  kfacRatioC2_monotone (le_of_lt (c3VoltageCoeff_pos v))

theorem kfacRatioC3_neg_iff (v : C3VoltageLevel) {r : ℝ} :
    kfacRatioC3 (c3VoltageCoeff v) r < 0 ↔ r < 0.426 := kfacRatioC2_neg_iff (c3VoltageCoeff_pos v)

theorem kfacRatioC3_pos_iff (v : C3VoltageLevel) {r : ℝ} :
    0 < kfacRatioC3 (c3VoltageCoeff v) r ↔ 0.426 < r := kfacRatioC2_pos_iff (c3VoltageCoeff_pos v)

/-- For a low-voltage C3 consumer ($230$–$400$ V, $A = 23$) operating at unity power factor
($E_{rQ1} = 0$), the reactive bonus coefficient is $K_{\mathrm{fac}} = -0.09798$ peso/kWh applied
to $E_{a+}^{\mathrm{peak}}$ (a unit-rate rebate in peso/kWh, not a percentage; relative to the
Contract C3 peak rate $\lambda_{\mathrm{peak}} = 8.623$ peso/kWh, the fractional peak-cost
reduction is $0.09798 / 8.623 \approx 1.14\%$). -/
theorem kfacRatioC3_lv_at_zero : kfacRatioC3 (c3VoltageCoeff .lv230To400V) 0 = -0.09798 := by
  rw [kfacRatioC3_def, kfacRatioC2_def, c3VoltageCoeff_lv230To400V]; norm_num

/-- Total monthly absolute active energy under contract C3:
$E_{a+} = E_{a+}^{\mathrm{off-peak}} + E_{a+}^{\mathrm{mid-peak}} + E_{a+}^{\mathrm{peak}}$. -/
def totalActiveEnergyC3 (eaOffPeak eaMidPeak eaPeak : ℝ) : ℝ := eaOffPeak + eaMidPeak + eaPeak

@[simp] theorem totalActiveEnergyC3_def (eaOffPeak eaMidPeak eaPeak : ℝ) :
    totalActiveEnergyC3 eaOffPeak eaMidPeak eaPeak = eaOffPeak + eaMidPeak + eaPeak := by rfl

/-- Reactive energy cost under contract C3 when $K_{\mathrm{fac}}$ is multiplied by total active
energy $E_{a+}$: $C_{\mathrm{reactive}}^{C3} = K_{\mathrm{fac}} \times E_{a+}$. -/
def reactiveCostC3Total (A erQ1 eaPlus : ℝ) : ℝ := kfacC3 A erQ1 eaPlus * eaPlus

theorem reactiveCostC3Total_def (A erQ1 eaPlus : ℝ) :
    reactiveCostC3Total A erQ1 eaPlus = kfacC3 A erQ1 eaPlus * eaPlus := by rfl

/-- Reactive energy cost under contract C3 when $K_{\mathrm{fac}}$ is applied to peak active
energy $E_{a+}^{\mathrm{peak}}$:
$C_{\mathrm{reactive}}^{C3} = K_{\mathrm{fac}} \times E_{a+}^{\mathrm{peak}}$. -/
def reactiveCostC3Peak (A erQ1 eaPlus eaPlusPeak : ℝ) : ℝ := kfacC3 A erQ1 eaPlus * eaPlusPeak

theorem reactiveCostC3Peak_def (A erQ1 eaPlus eaPlusPeak : ℝ) :
    reactiveCostC3Peak A erQ1 eaPlus eaPlusPeak = kfacC3 A erQ1 eaPlus * eaPlusPeak := by rfl

/-- Concrete witness on the benchmark LV profile ($A = 23$, $E_{rQ1} = 600$ kVARh, $E_{a+} = 500$
kWh, $E_{a+}^{\mathrm{peak}} = 200$ kWh) showing that $K_{\mathrm{fac}} \times E_{a+}$ and
$K_{\mathrm{fac}} \times E_{a+}^{\mathrm{peak}}$ diverge whenever $K_{\mathrm{fac}} \ne 0$ and
$E_{a+} \ne E_{a+}^{\mathrm{peak}}$. -/
theorem reactiveCostC3Total_ne_reactiveCostC3Peak_example :
    reactiveCostC3Total 23 600 500 ≠ reactiveCostC3Peak 23 600 500 200 := by
  rw [reactiveCostC3Total_def, reactiveCostC3Peak_def, kfacC3_def, kfacRatioC3_def,
    kfacRatioC2_of_gt_second 23 (by norm_num)]; norm_num

/-- Refutation of the Section 4 prose claim under Contract C3: for any low-voltage C3 consumer
($230$–$400$ V, $A = 23$) with positive peak active energy $E_{a+}^{\mathrm{peak}} > 0$ and
positive total active energy $E_{a+} > 0$ operating at unity power factor ($E_{rQ1} = 0$), the
fractional reduction in peak active energy cost $-C_{\mathrm{reactive}}^{C3} /
(\lambda_{\mathrm{peak}} E_{a+}^{\mathrm{peak}})$ equals $0.09798 / 8.623 \approx 1.14\% < 2\%$
(strictly refuting the claimed "utmost 9.8%"). -/
theorem unityPf_peakCostReduction_c3_lt_two_percent {eaPlus eaPlusPeak : ℝ}
    (hPeak : 0 < eaPlusPeak) (hTot : 0 < eaPlus) :
    -reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 0 eaPlus eaPlusPeak /
        (c3PeakRate * eaPlusPeak) < 0.02 := by
  have hPeak_ne : eaPlusPeak ≠ 0 := ne_of_gt hPeak
  have hzero : (0 : ℝ) / eaPlus = 0 := (div_eq_iff (ne_of_gt hTot)).mpr (zero_mul _).symm
  rw [reactiveCostC3Peak_def, kfacC3_def, hzero, kfacRatioC3_lv_at_zero, c3PeakRate_def]
  have hval : -(-0.09798 * eaPlusPeak) / (8.623 * eaPlusPeak) = 0.09798 / 8.623 := by field_simp
  rw [hval]; norm_num

/-- Refutation of the claimed "utmost 9.8%" peak-cost reduction across all three Contract C3
voltage levels ($230$–$400$ V with $A = 23$, $6.4$–$22$ kV with $A = 18$, and $31.5$ kV with
$A = 12$): for any consumer with positive peak active energy $E_{a+}^{\mathrm{peak}} > 0$ and
positive total active energy $E_{a+} > 0$ operating at unity power factor ($E_{rQ1} = 0$), the
fractional reduction in peak active energy cost
$-C_{\mathrm{reactive}}^{C3} / (\lambda_{\mathrm{peak}} E_{a+}^{\mathrm{peak}})$ equals
$0.09798 / 8.623 \approx 1.14\%$ ($A = 23$), $0.07668 / 8.623 \approx 0.89\%$ ($A = 18$),
or $0.05112 / 8.623 \approx 0.59\%$ ($A = 12$), all strictly below $2\%$. -/
theorem unityPf_peakCostReduction_c3_all_voltages_lt_two_percent (v : C3VoltageLevel)
    {eaPlus eaPlusPeak : ℝ} (hPeak : 0 < eaPlusPeak) (hTot : 0 < eaPlus) :
    -reactiveCostC3Peak (c3VoltageCoeff v) 0 eaPlus eaPlusPeak /
        (c3PeakRate * eaPlusPeak) < 0.02 := by
  have hPeak_ne : eaPlusPeak ≠ 0 := ne_of_gt hPeak
  have hzero : (0 : ℝ) / eaPlus = 0 := (div_eq_iff (ne_of_gt hTot)).mpr (zero_mul _).symm
  rw [reactiveCostC3Peak_def, kfacC3_def, hzero, kfacRatioC3_def,
    kfacRatioC2_of_le_second _ (by norm_num), c3PeakRate_def]
  have hval : -((c3VoltageCoeff v / 100 * (0 - 0.426)) * eaPlusPeak) / (8.623 * eaPlusPeak) =
      -(c3VoltageCoeff v / 100 * (0 - 0.426)) / 8.623 := by field_simp
  rw [hval]
  cases v <;> simp <;> norm_num

/-- Joint non-vacuity witness showing that the standing positivity hypotheses of
`unityPf_peakCostReduction_c2_lt_two_percent` and `unityPf_peakCostReduction_c3_lt_two_percent`
hold on the benchmark residential profile ($E_a^{\mathrm{peak}} = 200$ kWh,
$E_a^{\mathrm{off\text{-}peak}} = 300$ kWh, $E_{a+} = 500$ kWh). -/
theorem unityPf_peakCostReduction_nonvacuous :
    -reactiveCostC2 34 0 300 200 / (c2PeakRate * 200) < 0.02 ∧
      -reactiveCostC2 36 0 300 200 / (c2PeakRate * 200) < 0.02 ∧
      -reactiveCostC3Peak (c3VoltageCoeff .lv230To400V) 0 500 200 / (c3PeakRate * 200) < 0.02 := by
  have hC2 := unityPf_peakCostReduction_c2_lt_two_percent (eaOffPeak := 300) (eaPeak := 200)
    (by norm_num) (by norm_num)
  exact ⟨hC2.1, hC2.2, unityPf_peakCostReduction_c3_lt_two_percent (eaPlus := 500)
    (eaPlusPeak := 200) (by norm_num) (by norm_num)⟩

/-! ### Total and variable cost of electricity consumption (Section 3.4) -/

/-- Total monthly electricity consumption cost under contract $Ci$:
$C_{\mathrm{Total}}^{Ci} = C_{\mathrm{fixed}}^{Ci} + C_{\mathrm{power}}^{Ci} +
C_{\mathrm{active}}^{Ci} + C_{\mathrm{reactive}}^{Ci}$. -/
def totalConsumptionCost (cFixed cPower cActive cReactive : ℝ) : ℝ :=
  cFixed + cPower + cActive + cReactive

@[simp] theorem totalConsumptionCost_def (cFixed cPower cActive cReactive : ℝ) :
    totalConsumptionCost cFixed cPower cActive cReactive =
      cFixed + cPower + cActive + cReactive := by rfl

/-- Variable monthly electricity consumption cost under contract $Ci$:
$C_{\mathrm{variable}}^{Ci} = C_{\mathrm{active}}^{Ci} + C_{\mathrm{reactive}}^{Ci}$. -/
def variableConsumptionCost (cActive cReactive : ℝ) : ℝ := cActive + cReactive

@[simp] theorem variableConsumptionCost_def (cActive cReactive : ℝ) :
    variableConsumptionCost cActive cReactive = cActive + cReactive := by rfl

/-- Total consumption cost decomposes into the sum of fixed cost, contracted power cost, and
variable consumption cost. -/
theorem totalConsumptionCost_eq_fixed_add_power_add_variable
    (cFixed cPower cActive cReactive : ℝ) :
    totalConsumptionCost cFixed cPower cActive cReactive =
      (cFixed + cPower) + variableConsumptionCost cActive cReactive := by
  rw [totalConsumptionCost_def, variableConsumptionCost_def]; ring

/-- Because $C_{\mathrm{fixed}}^{Ci} + C_{\mathrm{power}}^{Ci}$ is fixed prior to real-time
operation, the difference in total monthly cost between any two operating profiles (e.g. without
and with energy storage) equals the difference in their variable costs. -/
theorem totalConsumptionCost_sub_totalConsumptionCost_eq_variable_sub
    (cFixed cPower cActive₁ cReactive₁ cActive₂ cReactive₂ : ℝ) :
    totalConsumptionCost cFixed cPower cActive₁ cReactive₁ -
        totalConsumptionCost cFixed cPower cActive₂ cReactive₂ =
      variableConsumptionCost cActive₁ cReactive₁ -
        variableConsumptionCost cActive₂ cReactive₂ := by
  rw [totalConsumptionCost_def, totalConsumptionCost_def,
    variableConsumptionCost_def, variableConsumptionCost_def]; ring

/-- Explicit variable cost formula for contract C1:
$C_{\mathrm{variable}}^{C1} = \lambda_{\mathrm{fixed}} E_a + K_{\mathrm{fac}} \times E_r$. -/
def variableCostTableC1 (lambdaFixed ea er : ℝ) : ℝ :=
  variableConsumptionCost (activeCostC1 lambdaFixed ea) (reactiveCostC1 er ea)

@[simp] theorem variableCostTableC1_def (lambdaFixed ea er : ℝ) :
    variableCostTableC1 lambdaFixed ea er = lambdaFixed * ea + kfacC1 er ea * er := by
  rw [variableCostTableC1, variableConsumptionCost_def, activeCostC1_def, reactiveCostC1_def]

/-- Explicit variable cost formula for contract C2:
$C_{\mathrm{variable}}^{C2} = \lambda_{\mathrm{peak}} E_a^{\mathrm{peak}} +
\lambda_{\mathrm{off-peak}} E_a^{\mathrm{off-peak}} +
K_{\mathrm{fac}} \times E_a^{\mathrm{peak}}$. -/
def variableCostTableC2 (B lambdaPeak lambdaOffPeak eaPeak eaOffPeak er : ℝ) : ℝ :=
  variableConsumptionCost
    (activeCostC2 lambdaPeak lambdaOffPeak eaPeak eaOffPeak)
    (reactiveCostC2 B er eaOffPeak eaPeak)

@[simp] theorem variableCostTableC2_def (B lambdaPeak lambdaOffPeak eaPeak eaOffPeak er : ℝ) :
    variableCostTableC2 B lambdaPeak lambdaOffPeak eaPeak eaOffPeak er =
      (lambdaPeak * eaPeak + lambdaOffPeak * eaOffPeak) +
        kfacC2 B er (eaOffPeak + eaPeak) * eaPeak := by
  rw [variableCostTableC2, variableConsumptionCost_def, activeCostC2_def, reactiveCostC2_def,
    totalActiveEnergyC2_def]

/-- Factorized peak-term form of the variable cost under contract C2:
$C_{\mathrm{variable}}^{C2} = (\lambda_{\mathrm{peak}} + K_{\mathrm{fac}}) E_a^{\mathrm{peak}} +
\lambda_{\mathrm{off-peak}} E_a^{\mathrm{off-peak}}$. -/
theorem variableCostTableC2_eq_factored (B lambdaPeak lambdaOffPeak eaPeak eaOffPeak er : ℝ) :
    variableCostTableC2 B lambdaPeak lambdaOffPeak eaPeak eaOffPeak er =
      (lambdaPeak + kfacC2 B er (eaOffPeak + eaPeak)) * eaPeak + lambdaOffPeak * eaOffPeak := by
  rw [variableCostTableC2_def]; ring

/-- Explicit variable cost formula for contract C3:
$C_{\mathrm{variable}}^{C3} = \lambda_{\mathrm{peak}} E_a^{\mathrm{peak}} +
\lambda_{\mathrm{mid-peak}} E_a^{\mathrm{mid-peak}} +
\lambda_{\mathrm{off-peak}} E_a^{\mathrm{off-peak}} +
K_{\mathrm{fac}} \times E_{a+}^{\mathrm{peak}}$. -/
def variableCostTableC3
    (A lambdaPeak lambdaMidPeak lambdaOffPeak
      eaPeak eaMidPeak eaOffPeak erQ1 eaPlus eaPlusPeak : ℝ) : ℝ :=
  variableConsumptionCost
    (activeCostC3 lambdaPeak lambdaMidPeak lambdaOffPeak eaPeak eaMidPeak eaOffPeak)
    (reactiveCostC3Peak A erQ1 eaPlus eaPlusPeak)

@[simp] theorem variableCostTableC3_def
    (A lambdaPeak lambdaMidPeak lambdaOffPeak
      eaPeak eaMidPeak eaOffPeak erQ1 eaPlus eaPlusPeak : ℝ) :
    variableCostTableC3 A lambdaPeak lambdaMidPeak lambdaOffPeak
        eaPeak eaMidPeak eaOffPeak erQ1 eaPlus eaPlusPeak =
      (lambdaPeak * eaPeak + lambdaMidPeak * eaMidPeak + lambdaOffPeak * eaOffPeak) +
        kfacC3 A erQ1 eaPlus * eaPlusPeak := by
  rw [variableCostTableC3, variableConsumptionCost_def, activeCostC3_def, reactiveCostC3Peak_def]

end Papers.arxiv_2002_04192

end
