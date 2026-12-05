# Formalization of `arXiv:2005.08260v1`

Lean 4 formalization of the $n$-player open-loop differential game of pollution control, its cooperative TU-game and Shapley-value allocation, and the Eastern Siberia aluminum smelter case study from Gromova, Tur, and Barsuk (`arXiv:2005.08260v1`).

## Source & Attribution

- **Title**: *A Pollution Control Problem for the Aluminum Production in Eastern Siberia: Differential Game Approach*
- **Author(s)**: Ekaterina V. Gromova, Anna V. Tur, Polina I. Barsuk
- **Copyright**: Copyright © 2020 Ekaterina V. Gromova, Anna V. Tur, Polina I. Barsuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.08260 (`arXiv:2005.08260v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2005_08260/` are proved completely without `sorry` and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The Section 2 differential game model, Sections 2.1–2.2 Nash and cooperative optimality characterizations, and Section 3 / Conclusion Gromova–Marova cooperative game, Eastern Siberia calibration, Tables 1–6 (with full initial-stock $x_0$ dependence and both exact and reported values), and qualitative policy conclusions in `Gromova_Tur_Barsuk.tex` (`arXiv:2005.08260v1`) are formalized. Two reversed switching-time inequality signs in Sections 2.1 and 2.2 (with compiling disproofs and proved repairs), together with minor typographical and intermediate-rounding notes in Section 3 and Tables 1–6, are documented in [Formalization Notes](#formalization-notes).

## Module Map

- **`Papers.arxiv_2005_08260.ModelAndEquilibria`** ([`ModelAndEquilibria.lean`](Papers/arxiv_2005_08260/ModelAndEquilibria.lean)):
  Section 2 differential game model (`revenue`, `admissibleControlSet`, `stateTrajectory`, `playerPayoff`, `jointPayoff`), Section 2.1 open-loop Nash equilibrium (`nashAdjoint`, `nashControl`, `switchedNashControl`, `nashSwitchingTime`, `nashSwitchingTime_le`, `nashTrajectory`, `isNashEquilibriumOn_switchedNashControl`, `isNashEquilibriumOn_nashControl`, `isNashEquilibriumOn_nashControl_of_mul_le`, `isNashEquilibriumOn_nashControl_of_T_le`), and Section 2.2 cooperative solution (`coopControl`, `switchedCoopControl`, `coopSwitchingTime`, `coopSwitchingTime_le`, `coopTrajectory`, `jointPayoff_le_switchedCoopControl`, `jointPayoff_le_coopControl`, `jointPayoff_le_coopControl_of_mul_le`, `jointPayoff_le_coopControl_of_T_le`, `sum_coopControl_lt_sum_nashControl`, `coopTrajectory_lt_nashTrajectory`).
- **`Papers.arxiv_2005_08260.ErrataCounterexamples`** ([`ErrataCounterexamples.lean`](Papers/arxiv_2005_08260/ErrataCounterexamples.lean)):
  Formal counterexamples (`not_forall_nash_switching_time_ge`, `not_forall_coop_switching_time_ge`) refuting the two reversed switching-time inequality signs in Sections 2.1 and 2.2.
- **`Papers.arxiv_2005_08260.CoalitionShapley`** ([`CoalitionShapley.lean`](Papers/arxiv_2005_08260/CoalitionShapley.lean)):
  Section 3 affine-exponential payoff formula (`affineExpPayoff`, `playerPayoff_affineExpControl`), Gromova–Marova characteristic function (`gromovaMarovaValue`, eq. (12)) using `CooperativeGame.IsGrounded`, `CooperativeGame.IsSuperadditive`, and `CooperativeGame.shapleyValue` from [`CooperativeCore.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/CooperativeCore.lean) and [`ShapleyValue.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/ShapleyValue.lean), groundedness (`isGrounded_gromovaMarovaValue`), grand-coalition supremum (`gromovaMarovaValue_univ_eq_iSup_of_mul_le`, `gromovaMarovaValue_univ_eq_iSup`), superadditivity (`isSuperadditive_gromovaMarovaValue`), grand-coalition efficiency (`sum_shapleyValue_gromovaMarovaValue`), individual rationality (`gromovaMarovaValue_singleton_le_shapleyValue`), and explicit 3-player Shapley formulas (`shapleyValue_gromovaMarovaValue_fin_three_zero`, `_one`, `_two`).
- **`Papers.arxiv_2005_08260.SiberiaCaseStudy`** ([`SiberiaCaseStudy.lean`](Papers/arxiv_2005_08260/SiberiaCaseStudy.lean)):
  Section 3 parameter calibration for Krasnoyarsk (`KrAS`), Bratsk (`BrAS`), and Irkutsk (`IrAS`) aluminum smelters, verification of Tables 1–6 under adverse ($\delta = 0.02$) and normal ($\delta = 0.2$) meteorological regimes (`siberia_no_switching`, `siberia_nash_equilibrium`, `siberia_coop_optimal`, `siberia_nashControl_adverse`, `siberia_nashControl_normal`, `siberia_coopControl_adverse`, `siberia_coopControl_normal`, `siberia_total_emission_diff`, `siberia_terminal_stock_diff_exact`, `siberia_table2_nash_payoffs`, `siberia_table2_nash_payoffs_exact`, `siberia_table4_summary`, `siberia_table5_values`, `siberia_table5_values_exact`, `siberia_table6_shapley_values`, `siberia_table6_shapley_values_exact`, `siberia_table6_cooperation_gains`), and the three policy conclusions (`siberia_cooperation_beneficial_all`, `siberia_gain_ordered_by_fine`, `siberia_adverse_weather_amplification`).

## Formalization Notes

This note records two reversed switching-time inequality signs found while formalizing Ekaterina V. Gromova, Anna V. Tur, and Polina I. Barsuk, *"A Pollution Control Problem for the Aluminum Production in Eastern Siberia: Differential Game Approach"* (`arXiv:2005.08260v1`, `Gromova_Tur_Barsuk.tex`), together with minor typographical and numerical rounding notes in Section 3 and Tables 1–6.

### 1. Reversed Inequality Sign in the Non-Cooperative Switching-Time Bound (Section 2.1, line 264)

- **Source location**: `Gromova_Tur_Barsuk.tex`, Section 2.1, lines 263–267 (`arXiv:2005.08260v1`).
- **Source statement**: For $\delta < d_i / b_i$ and $\overline{t}_i = T + \frac{1}{\delta} \ln\bigl(1 - \frac{b_i \delta}{d_i}\bigr)$, the text states:
  $$\overline{t}_i = T + \frac{1}{\delta}\ln\left(1 - \frac{b_i \delta}{d_i}\right) \ge T - \frac{b_i}{d_i} \quad \text{for all } \delta > 0,$$
  and deduces that if $T \le t_0 + b_i / d_i$, then the optimal Nash equilibrium control has no switching points in $(t_0, T]$.
- **Discrepancy**: For $0 < x = b_i \delta / d_i < 1$, strict concavity of the logarithm gives $\ln(1 - x) < -x$, so dividing by $\delta > 0$ yields the strict **upper** bound
  $$\overline{t}_i = T + \frac{1}{\delta}\ln\left(1 - \frac{b_i \delta}{d_i}\right) < T - \frac{b_i}{d_i}.$$
  The inequality sign in line 264 is reversed; the upper bound $\overline{t}_i \le T - b_i / d_i$ is in fact what implies $\overline{t}_i \le t_0$ whenever $T \le t_0 + b_i / d_i$, ensuring the absence of interior switching points.
- **Formal counterexample and repair**:
  - Disproof: `Papers.arxiv_2005_08260.not_forall_nash_switching_time_ge` in [`ErrataCounterexamples.lean`](Papers/arxiv_2005_08260/ErrataCounterexamples.lean), instantiated at $(T, \delta, b_i, d_i) = (1, 1/2, 1, 1)$, where $1 + 2 \ln(1/2) < 0 = 1 - 1/1$.
  - Corrected bound and absence-of-switching theorems: `Papers.arxiv_2005_08260.nashSwitchingTime_le`, `Papers.arxiv_2005_08260.nashControl_nonneg_of_mul_le`, and `Papers.arxiv_2005_08260.nashControl_nonneg_of_T_le` in [`ModelAndEquilibria.lean`](Papers/arxiv_2005_08260/ModelAndEquilibria.lean).

### 2. Reversed Inequality Sign in the Cooperative Switching-Time Bound (Section 2.2, line 329)

- **Source location**: `Gromova_Tur_Barsuk.tex`, Section 2.2, lines 328–332 (`arXiv:2005.08260v1`).
- **Source statement**: For $\delta < d_N / b_i$ (where $d_N = \sum_{j=1}^n d_j$) and $\widetilde{t}_i = T + \frac{1}{\delta}\ln\bigl(1 - \frac{b_i \delta}{d_N}\bigr)$, the text similarly states:
  $$\widetilde{t}_i = T + \frac{1}{\delta}\ln\left(1 - \frac{b_i \delta}{d_N}\right) \ge T - \frac{b_i}{d_N} \quad \text{for all } \delta > 0,$$
  and concludes that $T \le t_0 + b_i / d_N$ rules out switching points in the cooperative control $u_i^*$.
- **Discrepancy**: As in Section 2.1, $\ln(1 - x) < -x$ for $x = b_i \delta / d_N \in (0, 1)$ implies the strict **upper** bound
  $$\widetilde{t}_i = T + \frac{1}{\delta}\ln\left(1 - \frac{b_i \delta}{d_N}\right) < T - \frac{b_i}{d_N},$$
  which is the inequality needed for $T \le t_0 + b_i / d_N$ to yield $\widetilde{t}_i \le t_0$.
- **Formal counterexample and repair**:
  - Disproof: `Papers.arxiv_2005_08260.not_forall_coop_switching_time_ge` in [`ErrataCounterexamples.lean`](Papers/arxiv_2005_08260/ErrataCounterexamples.lean), quantified under all standing assumptions ($b_j > 0$, $d_j \ge 0$, $d_N > 0$, $0 < \delta < d_N / b_i$) and instantiated with $n = 2$ players, $(T, \delta) = (1, 1/2)$, $b_0 = b_1 = 1$, and $d_0 = d_1 = 1/2$ ($d_N = 1$).
  - Corrected bound and absence-of-switching theorems: `Papers.arxiv_2005_08260.coopSwitchingTime_le`, `Papers.arxiv_2005_08260.coopControl_nonneg_of_mul_le`, and `Papers.arxiv_2005_08260.coopControl_nonneg_of_T_le` in [`ModelAndEquilibria.lean`](Papers/arxiv_2005_08260/ModelAndEquilibria.lean).

### 3. Minor Typographical Notes in Section 3 Calibration and Table 1 (lines 383, 389, and 401)

- **Source location**: `Gromova_Tur_Barsuk.tex`, Section 3, lines 381–390 and Table 1, line 401 (`arXiv:2005.08260v1`).
- **Notes**:
  1. On lines 381–383, the text writes $L_2 = 18830$ thousand rubles for Irkutsk Aluminum Smelter (which is player $i = 3$ in Table 1, line 403, so the intended subscript is $L_3 = 18830$), while line 389 reuses $L_2$ for Bratsk Aluminum Smelter.
  2. On line 389, the text writes $0.9 \cdot 65278 = 58780.2$ thousand rubles for Bratsk Aluminum Smelter's air-pollution payment (a digit transposition for $58750.2$) and repeats `58780,2` in Table 1 (line 401), whereas the table's calibrated fine parameter $d_2 = 351.64$ matches the exact product $10^3 \cdot 58750.2 / (57800 + 83578.707 + 25694.1) \approx 351.6443$ rather than $10^3 \cdot 58780.2 / 167072.807 \approx 351.8239$.
  - Both assignments are accurately reflected in [`SiberiaCaseStudy.lean`](Papers/arxiv_2005_08260/SiberiaCaseStudy.lean) (`smelterPayment`, `calibratedD_approx_siberiaD`).

### 4. Truncated Coefficient in Table 3 (Section 3, line 458)

- **Source location**: `Gromova_Tur_Barsuk.tex`, Section 3, Table 3, line 458 (`arXiv:2005.08260v1`).
- **Note**: For Irkutsk Aluminum Smelter under normal weather ($\delta = 0.2$), Table 3 prints $u_3^*(t) = 42959,67 + 4947,0 e^{0,2 t - 0,08}$, omitting the final digit of $d_N / \delta = 989.41 / 0.2 = 4947.05$ (which is printed in full as `4947,05` in the KrAS and BrAS rows on lines 453 and 455).
- **Formalization**: `Papers.arxiv_2005_08260.siberia_coopControl_normal` in [`SiberiaCaseStudy.lean`](Papers/arxiv_2005_08260/SiberiaCaseStudy.lean) certifies the exact value $42959.67 + 4947.05\,e^{0.2 t - 0.08}$.

### 5. Intermediate-Rounding Shifts in Tables 2, 4, 5, and 6 (Section 3, lines 437–441, 487–490, 537, 548–552)

- **Source location**: `Gromova_Tur_Barsuk.tex`, Section 3, Tables 2, 4, 5, and 6 (`arXiv:2005.08260v1`).
- **Notes**: Several reported aggregate payoffs, differences, and slopes in Tables 2–6 reflect arithmetic on previously rounded table entries or truncated decimals rather than full-precision evaluation of the closed-form integrals:
  - **Table 2** (`lines 437–441`): The printed constant terms under $\delta = 0.02$ (`691063605.8`, `250177865.6`, `457730701.9`) agree with unrounded exact evaluation (`691063606.10553`, `250177865.59602`, `457730701.61982`) within `0.31`, reflecting intermediate rounding of $e^{-\delta(T - t_0)}$.
  - **Table 4** (`lines 487–490`): In column 4 ($\delta = 0.02$), the slope is printed as `394.18` (the sum $209.19 + 140.09 + 44.9$ of Table 2's rounded slopes), whereas exact evaluation gives `394.18516` (rounding to `394.19`). In column 5 ($\sum K_i(u^*) - \sum K_i(u^{\mathrm{NE}})$), the printed values `14748.7` ($\delta = 0.02$) and `13979.5` ($\delta = 0.2$) equal the differences between Table 4 column 4 (`1398986922`, `1399250309`) and the sums of Table 2's printed constants (`1398972173.3`, `1399236329.5`), whereas exact unrounded evaluation yields `14748.3692` and `13979.1439` (within `0.36`). Both high-precision and reported values are verified in `siberia_table4_summary`.
  - **Table 5** (`line 537`): For coalition $\{2,3\}$ (players `{1, 2}` in `Fin 3`), under $\delta = 0.02$ the printed slope `184.99` sums the rounded single-player slopes `140.09 + 44.9` (exact `184.99902`); under $\delta = 0.2$ the constant term `708028338` truncates the exact value `708028338.59558` (differing by `0.60`, verified within `< 1 + 0.01 |x_0|` in `siberia_table5_values` and `< 0.01 + 0.0001 |x_0|` in `siberia_table5_values_exact`).
  - **Table 6** (`lines 548–552`): Columns 4–5 (counting the Company column as column 1; numeric columns 3–4) report $\mathrm{Sh}_i - K_i(u^{\mathrm{NE}})$ as `(8431.6, 5000.2, 1316.7)` ($\delta = 0.02$) and `(7991.9, 4739.5, 1248.2)` ($\delta = 0.2$), which equal the differences between Table 6's printed Shapley constants and Table 2's printed Nash constants. Exact unrounded evaluation yields `(8431.2987, 4999.9782, 1317.0923)` and `(7991.5506, 4739.1962, 1248.3972)` (each within `0.40` of the reported figure). Both exact (`< 0.05`) and reported (`< 0.5`) figures are certified in `siberia_table6_cooperation_gains`.
