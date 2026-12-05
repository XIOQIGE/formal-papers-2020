module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell Cairns, Luke Prendergast, "On ratio
   measures of population heterogeneity for meta-analyses", arXiv:2009.10332 (v1),
   https://arxiv.org/abs/2009.10332. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_10332.Measures
public import Papers.arxiv_2009_10332.PointEstimation
public import Papers.arxiv_2009_10332.ConfidenceIntervals
import Mathlib.Data.Fin.VecNotation

/-!
# Published Meta-Analysis Dataset Checks and Source Discrepancy Counterexamples

Formalizes Section 6 (Tables 3 and 5) of Cairns and Prendergast (`arXiv:2009.10332v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verifying monotone interval
conversion between $\mathrm{CV}_B$, $M_1$, and $M_2$, algebraic consistency of the reported
estimates and confidence intervals across the three meta-analysis datasets (Normand 1999,
Bangert-Drowns et al. 2004, Zhu et al. 2020), and explicit counterexamples for typographical and
algebraic discrepancies in the compiled LaTeX source.

## Main declarations

* `Papers.arxiv_2009_10332.cvBToM1`, `Papers.arxiv_2009_10332.cvBToM2`: monotone conversion
  maps from $\mathrm{CV}_B \in [0, \infty)$ to $M_1, M_2 \in [0, 1)$.
* `Papers.arxiv_2009_10332.normandSampleSizes`,
  `Papers.arxiv_2009_10332.bangertDrownsSampleSizes`,
  `Papers.arxiv_2009_10332.zhuWithinStudyVars`: published meta-analysis settings from Table 3.
* `Papers.arxiv_2009_10332.normand_table3_table5_consistency`,
  `Papers.arxiv_2009_10332.bangertDrowns_table3_table5_consistency`,
  `Papers.arxiv_2009_10332.zhu_table3_table5_consistency`: numerical consistency verification for
  Tables 3 and 5 and Section 6.
* `Papers.arxiv_2009_10332.erratum_cochranQ_printed_counterexample`,
  `Papers.arxiv_2009_10332.erratum_smallv_denominator_counterexample`,
  `Papers.arxiv_2009_10332.erratum_invLogit_line303_counterexample`: verified counterexamples for
  compiled source discrepancies documented in `README.md` (`## Formalization Notes`).

## Source correspondence

* `main.tex` Section 5.2 Table 3 (lines 439-464): `normandSampleSizes`,
  `bangertDrownsSampleSizes`, `zhuWithinStudyVars`.
* `main.tex` Section 6 Table 5 (lines 526-558): `cvBToM1`, `cvBToM2`,
  `normand_table3_table5_consistency`, `bangertDrowns_table3_table5_consistency`,
  `zhu_table3_table5_consistency`.
* `main.tex` Section 1.1 line 64, Section 3 lines 272 & 287 (Equations (11)-(12)), and
  Section 4.1 line 303: `erratum_cochranQ_printed_counterexample`,
  `erratum_smallv_denominator_counterexample`, `erratum_invLogit_line303_counterexample`.

## Formalization notes

* Verifies explicit counterexamples for three compiled formula discrepancies in `main.tex`
  (`arXiv:2009.10332v1`): the printed Cochran's $Q$ expansion on line 64, the omitted
  $(S_1 - S_2 / S_1)^2$ denominator in Equations (11)-(12) (lines 272 and 287), and the printed
  inverse-logit identity $\exp(\rho_i) / [1 + \exp(\rho_i)] = \rho_i$ on line 303.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_10332

open Finset Real Set

section ScaleConversion

/-- Monotone link map $c \mapsto c / (1 + c)$ converting $\mathrm{CV}_B$ to $M_1$. -/
def cvBToM1 (c : ℝ) : ℝ :=
  c / (1 + c)

lemma cvBToM1_def (c : ℝ) : cvBToM1 c = c / (1 + c) := by
  unfold cvBToM1; rfl

/-- Monotone link map $c \mapsto c^2 / (1 + c^2)$ converting $\mathrm{CV}_B$ to $M_2$. -/
def cvBToM2 (c : ℝ) : ℝ :=
  c ^ 2 / (1 + c ^ 2)

lemma cvBToM2_def (c : ℝ) : cvBToM2 c = c ^ 2 / (1 + c ^ 2) := by
  unfold cvBToM2; rfl

/-- `cvBToM1` is strictly increasing on $[0, \infty)$. -/
theorem cvBToM1_strictMonoOn : StrictMonoOn cvBToM1 (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
  have hda : 0 < 1 + a := by linarith
  have hdb : 0 < 1 + b := by linarith
  rw [cvBToM1_def, cvBToM1_def, div_lt_div_iff₀ hda hdb]
  nlinarith

/-- `cvBToM2` is strictly increasing on $[0, \infty)$. -/
theorem cvBToM2_strictMonoOn : StrictMonoOn cvBToM2 (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
  have hda : 0 < 1 + a ^ 2 := by positivity
  have hdb : 0 < 1 + b ^ 2 := by positivity
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  rw [cvBToM2_def, cvBToM2_def, div_lt_div_iff₀ hda hdb]
  nlinarith

/-- Converting a nonnegative confidence interval $[c_L, c_U]$ for $\mathrm{CV}_B$ via `cvBToM1`
produces an equivalent confidence interval for $M_1$. -/
theorem measureM1_mem_Icc_cvBToM1_iff {tau beta cL cU : ℝ}
    (htau : 0 ≤ tau) (hbeta : beta ≠ 0) (hcL : 0 ≤ cL) (hcU : 0 ≤ cU) :
    measureM1 tau beta ∈ Set.Icc (cvBToM1 cL) (cvBToM1 cU) ↔
      cvB tau beta ∈ Set.Icc cL cU := by
  have hcv : 0 ≤ cvB tau beta := by
    rw [cvB_def]
    exact div_nonneg htau (abs_nonneg beta)
  rw [measureM1_eq_cvB_div htau hbeta, ← cvBToM1_def, Set.mem_Icc, Set.mem_Icc,
    cvBToM1_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hcL) (Set.mem_Ici.mpr hcv),
    cvBToM1_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hcv) (Set.mem_Ici.mpr hcU)]

/-- Converting a nonnegative confidence interval $[c_L, c_U]$ for $\mathrm{CV}_B$ via `cvBToM2`
produces an equivalent confidence interval for $M_2$. -/
theorem measureM2_mem_Icc_cvBToM2_iff {tau beta cL cU : ℝ}
    (htau : 0 ≤ tau) (hbeta : beta ≠ 0) (hcL : 0 ≤ cL) (hcU : 0 ≤ cU) :
    measureM2 tau beta ∈ Set.Icc (cvBToM2 cL) (cvBToM2 cU) ↔
      cvB tau beta ∈ Set.Icc cL cU := by
  have hcv : 0 ≤ cvB tau beta := by
    rw [cvB_def]
    exact div_nonneg htau (abs_nonneg beta)
  rw [measureM2_eq_cvB_sq_div hbeta, ← cvBToM2_def, Set.mem_Icc, Set.mem_Icc,
    cvBToM2_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hcL) (Set.mem_Ici.mpr hcv),
    cvBToM2_strictMonoOn.le_iff_le (Set.mem_Ici.mpr hcv) (Set.mem_Ici.mpr hcU)]

end ScaleConversion

section PublishedDatasets

/-- Total sample sizes $N_1, \ldots, N_9$ for the 9 studies in the Hospital Stay of Stroke
Patients (HSSP) meta-analysis of Normand (1999). -/
def normandSampleSizes : Fin 9 → ℕ :=
  ![311, 63, 146, 36, 21, 109, 67, 293, 112]

/-- Total sample sizes $N_1, \ldots, N_{48}$ for the 48 studies in the Writing to Learn
Interventions (WLI) meta-analysis of Bangert-Drowns et al. (2004). -/
def bangertDrownsSampleSizes : Fin 48 → ℕ :=
  ![60, 34, 95, 209, 182, 462, 38, 542, 99, 77, 40, 190,
    113, 50, 47, 44, 24, 78, 46, 64, 57, 68, 40, 68,
    48, 107, 58, 225, 446, 77, 243, 39, 67, 91, 36, 177,
    20, 120, 16, 105, 195, 62, 289, 25, 250, 51, 46, 56]

/-- Within-study sampling variances $v_1, \ldots, v_{35}$ approximated from the 35-study COVID-19
meta-analysis of Zhu et al. (2020). -/
def zhuWithinStudyVars : Fin 35 → ℝ :=
  ![0.009, 0.023, 0.008, 0.008, 0.007, 0.034, 0.019, 0.032, 0.022,
    0.027, 0.030, 0.019, 0.032, 0.055, 0.001, 0.016, 0.025, 0.076,
    0.023, 0.013, 0.020, 0.036, 0.010, 0.007, 0.022, 0.028, 0.023,
    0.076, 0.076, 0.091, 0.008, 0.046, 0.063, 0.019, 0.011]

/-- Every within-study variance in `zhuWithinStudyVars` is strictly positive. -/
theorem zhuWithinStudyVars_pos (i : Fin 35) : 0 < zhuWithinStudyVars i := by
  fin_cases i <;> simp [zhuWithinStudyVars] <;> norm_num

/-- The inverse-variance weight sum $S_1$ for `zhuWithinStudyVars` is strictly positive. -/
theorem zhu_weightPowerSum_one_pos : 0 < weightPowerSum zhuWithinStudyVars 1 :=
  weightPowerSum_pos zhuWithinStudyVars_pos 1

/-- Consistency of Normand (1999) HSSP estimates and confidence intervals (`1.384` for
$\widehat{\mathrm{CV}}_B$, `0.581` for $\widehat{M}_1$, `0.657` for $\widehat{M}_2$, and
transformed $\alpha$-adjusted and PropImp endpoints within 3-decimal rounding `5e-4`). -/
theorem normand_table3_table5_consistency :
    |cvBToM1 1.384 - 0.581| < 5e-4 ∧
    |cvBToM2 1.384 - 0.657| < 5e-4 ∧
    |cvBToM1 0.733 - 0.423| < 5e-4 ∧
    |cvBToM1 8.358 - 0.893| < 5e-4 ∧
    |cvBToM1 0.624 - 0.384| < 5e-4 ∧
    |cvBToM1 57.574 - 0.983| < 5e-4 := by
  simp only [cvBToM1_def, cvBToM2_def]
  norm_num

/-- Consistency of Bangert-Drowns et al. (2004) WLI estimates and confidence intervals (`0.970` for
$\widehat{\mathrm{CV}}_B$, `0.492` for $\widehat{M}_1$, `0.485` for $\widehat{M}_2$, and
transformed $\alpha$-adjusted and PropImp endpoints within `5e-4`). -/
theorem bangertDrowns_table3_table5_consistency :
    |cvBToM1 0.970 - 0.492| < 5e-4 ∧
    |cvBToM2 0.970 - 0.485| < 5e-4 ∧
    |cvBToM1 0.685 - 0.407| < 5e-4 ∧
    |cvBToM1 2.223 - 0.690| < 5e-4 ∧
    |cvBToM1 0.624 - 0.384| < 5e-4 ∧
    |cvBToM1 2.665 - 0.727| < 5e-4 := by
  simp only [cvBToM1_def, cvBToM2_def]
  norm_num

/-- Consistency of Zhu et al. (2020) motivating-example estimates and confidence intervals
($\widehat{\tau}^2 = 0.255$, $\widehat{\beta} = 2.225$, $\widehat{\mathrm{CV}}_B = 0.227$,
$\widehat{M}_1 = 0.185$, $\widehat{M}_2 = 0.049$, and transformed $\alpha$-adjusted and PropImp
endpoints within `5e-4`). -/
theorem zhu_table3_table5_consistency :
    |cvB (Real.sqrt 0.255) 2.225 - 0.227| < 5e-4 ∧
    |cvBToM1 0.227 - 0.185| < 5e-4 ∧
    |cvBToM2 0.227 - 0.049| < 5e-4 ∧
    |cvBToM1 0.193 - 0.162| < 5e-4 ∧
    |cvBToM1 0.267 - 0.211| < 5e-4 ∧
    |cvBToM1 0.199 - 0.166| < 5e-4 ∧
    |cvBToM1 0.259 - 0.206| < 5e-4 ∧
    |cvBToM2 0.199 - 0.038| < 5e-4 ∧
    |cvBToM2 0.259 - 0.063| < 5e-4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cvB_def, abs_of_pos (by norm_num : (0 : ℝ) < 2.225), abs_lt]
    have hlo : (0.504 : ℝ) < Real.sqrt 0.255 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.255), Real.sqrt_nonneg 0.255]
    have hhi : Real.sqrt 0.255 < 0.505 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.255), Real.sqrt_nonneg 0.255]
    simp only [div_eq_mul_inv]
    constructor <;> linarith
  all_goals simp only [cvBToM1_def, cvBToM2_def]; norm_num

end PublishedDatasets

section SourceErrataCounterexamples

/-- Literal formula printed for Cochran's $Q$ in the source preprint:
$\sum_i W_i Y_i - S_1^{-1} \sum_i (W_i Y_i)^2$. -/
def printedCochranQ {ι : Type*} [Fintype ι] (v Y : ι → ℝ) : ℝ :=
  (∑ i : ι, ivwWeight v i * Y i) -
    (weightPowerSum v 1)⁻¹ * ∑ i : ι, (ivwWeight v i * Y i) ^ 2

lemma printedCochranQ_def {ι : Type*} [Fintype ι] (v Y : ι → ℝ) :
    printedCochranQ v Y =
      (∑ i : ι, ivwWeight v i * Y i) -
        (weightPowerSum v 1)⁻¹ * ∑ i : ι, (ivwWeight v i * Y i) ^ 2 := by
  unfold printedCochranQ; rfl

/-- Counterexample for the printed Cochran's $Q$ expansion: for $K = 2$ studies with positive
within-study variances $v_0 = v_1 = 1$ and effect estimates $Y_0 = 0, Y_1 = 4$, the literal
printed expression evaluates to $-4 < 0$, whereas Cochran's $Q$ equals $8$. -/
theorem erratum_cochranQ_printed_counterexample :
    let v : Fin 2 → ℝ := ![1, 1]
    let Y : Fin 2 → ℝ := ![0, 4]
    (∀ i, 0 < v i) ∧
    printedCochranQ v Y = -4 ∧
    printedCochranQ v Y < 0 ∧
    cochranQ v Y = 8 := by
  intro v Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [v]
  · simp [printedCochranQ_def, weightPowerSum_def, ivwWeight_def, Fin.sum_univ_two, v, Y]
    norm_num
  · simp [printedCochranQ_def, weightPowerSum_def, ivwWeight_def, Fin.sum_univ_two, v, Y]
    norm_num
  · simp [cochranQ_def, femEstimate_def, normWeight_def, weightPowerSum_def, ivwWeight_def,
      Fin.sum_univ_two, v, Y]
    norm_num

/-- Leading constant printed in the source preprint for the small-within-study-variance
($v_i \ll \tau^2$) approximation of $\mathrm{Var}[\mathrm{logit}(M_1)]$:
$\frac{1}{2}(S_2 - 2 S_3 / S_1 + S_2^2 / S_1^2)$. -/
def printedSmallVVarFactor {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  1 / 2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
    weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2)

lemma printedSmallVVarFactor_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    printedSmallVVarFactor v =
      1 / 2 * (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
        weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2) := by
  unfold printedSmallVVarFactor; rfl

/-- Exact large-$\tau^2$ asymptotic constant $\lim_{\tau^2 \to \infty}
\mathrm{Var}(T^2_{\mathrm{untrunc}}) / (4\tau^4)$ proved in `tendsto_dlTauSqUntruncVar_div_atTop`,
including the normalizing factor $(S_1 - S_2 / S_1)^2$ in the denominator. -/
def exactSmallVVarFactor {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  (1 / (2 * (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) ^ 2)) *
    (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
      weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2)

lemma exactSmallVVarFactor_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    exactSmallVVarFactor v =
      (1 / (2 * (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) ^ 2)) *
        (weightPowerSum v 2 - 2 * weightPowerSum v 3 / weightPowerSum v 1 +
          weightPowerSum v 2 ^ 2 / weightPowerSum v 1 ^ 2) := by
  unfold exactSmallVVarFactor; rfl

/-- Counterexample for the small-within-study-variance asymptotic factor: for $K = 2$ studies
with $v_0 = 1$ and $v_1 = 2$, we have $S_1 - S_2 / S_1 = 2/3$ and
$(S_1 - S_2 / S_1)^2 = 4/9 \neq 1$, so the printed factor `2/9` differs from the exact asymptotic
limit `1/2`. -/
theorem erratum_smallv_denominator_counterexample :
    let v : Fin 2 → ℝ := ![1, 2]
    (∀ i, 0 < v i) ∧
    weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1 = 2 / 3 ∧
    (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1) ^ 2 = 4 / 9 ∧
    printedSmallVVarFactor v = 2 / 9 ∧
    exactSmallVVarFactor v = 1 / 2 ∧
    printedSmallVVarFactor v ≠ exactSmallVVarFactor v := by
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [v]
  · simp [weightPowerSum_def, ivwWeight_def, Fin.sum_univ_two, v]; norm_num
  · simp [weightPowerSum_def, ivwWeight_def, Fin.sum_univ_two, v]; norm_num
  · simp [printedSmallVVarFactor_def, weightPowerSum_def, ivwWeight_def, Fin.sum_univ_two, v]
    norm_num
  · simp [exactSmallVVarFactor_def, weightPowerSum_def, ivwWeight_def, Fin.sum_univ_two, v]
    norm_num
  · simp [printedSmallVVarFactor_def, exactSmallVVarFactor_def, weightPowerSum_def,
      ivwWeight_def, Fin.sum_univ_two, v]
    norm_num

/-- Counterexample for the printed inverse-logit identity: at $\rho = 0$,
$\exp(0) / (1 + \exp(0)) = 1 / 2 \neq 0$, refuting $\exp(\rho_i) / [1 + \exp(\rho_i)] = \rho_i$. -/
theorem erratum_invLogit_line303_counterexample :
    Real.exp 0 / (1 + Real.exp 0) ≠ (0 : ℝ) := by
  norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2009_10332
