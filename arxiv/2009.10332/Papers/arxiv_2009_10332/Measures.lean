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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ratio Measures of Population Heterogeneity for Meta-Analyses

Defines the meta-analysis heterogeneity statistics and population heterogeneity ratio measures
introduced and compared in Sections 1 and 2 of Cairns and Prendergast (`arXiv:2009.10332v1`),
and establishes their algebraic bounds, reciprocal identities, logit-scale transformations, and
moderator dependence in meta-regression.

## Main declarations

* `Papers.arxiv_2009_10332.ivwWeight`, `Papers.arxiv_2009_10332.weightPowerSum`:
  inverse-variance weights $W_i = 1 / v_i$ and power sums $S_r = \sum_i W_i^r$.
* `Papers.arxiv_2009_10332.cochranQ`, `Papers.arxiv_2009_10332.dlTauSq`,
  `Papers.arxiv_2009_10332.iSq`: Cochran's $Q$, the DerSimonian-Laird variance estimator $T^2$,
  and the inconsistency statistic $I^2$.
* `Papers.arxiv_2009_10332.diamondRatio`, `Papers.arxiv_2009_10332.cvB`,
  `Papers.arxiv_2009_10332.measureRb`: the Diamond Ratio, the between-study coefficient of
  variation $\mathrm{CV}_B = \tau / |\beta|$, and Crippa et al.'s $R_b$.
* `Papers.arxiv_2009_10332.measureM1`, `Papers.arxiv_2009_10332.measureM2`: the $[0, 1]$-valued
  population heterogeneity measures $M_1 = \tau / (\tau + |\beta|)$ and
  $M_2 = \tau^2 / (\tau^2 + \beta^2)$.
* `Papers.arxiv_2009_10332.logit`, `Papers.arxiv_2009_10332.invLogit`: the logit link and its
  sigmoid inverse relating $M_1$ and $M_2$ to $\log(\mathrm{CV}_B)$.
* `Papers.arxiv_2009_10332.remark_regression_moderator_dependence`,
  `Papers.arxiv_2009_10332.remark_regression_diamondRatio_dependence`: formalization of Remark 1
  on moderator dependence of $\mathrm{CV}_B$, $\mathrm{DR}$, $M_1$, and $M_2$ in meta-regression.

## Source correspondence

* `main.tex` Section 1.1 (lines 58-82): `ivwWeight`, `weightPowerSum`, `femEstimate`,
  `remEstimate`, `remEstimateVar`, `cochranQ`, `dlTauSq` (Equation (3)), and `iSq` (Equation (4)).
* `main.tex` Sections 2.1-2.4 (lines 114-155): `diamondRatio` (Equation (5)), `cvB`
  (Equation (6)), `measureRb` (Equation (7)), `measureM1` and `measureM2` (Equation (8)),
  `measureM1_eq_cvB_div` (Equation (9)), and `logit_measureM1_eq` / `logit_measureM2_eq`
  (Equation (10)).
* `main.tex` Section 2.5 Remark 1 (lines 184-186): `remark_regression_moderator_dependence` and
  `remark_regression_diamondRatio_dependence`.

## Formalization notes

* In `main.tex` line 64, Cochran's $Q$ is printed with typographical misprints
  $Q = \sum_{i=1}^K W_i Y_i - S_1^{-1} \sum_{i=i}^K (W_i Y_i)^2$. `cochranQ` uses the standard
  definition $\sum_i W_i (Y_i - \widehat{\beta}_{\mathrm{FE}})^2$, proved equal to
  $\sum_i W_i Y_i^2 - S_1^{-1} (\sum_i W_i Y_i)^2$ in `cochranQ_eq_sum_sq_sub`.
* In `main.tex` line 306, $\log(\mathrm{CV}_B) = \mathrm{logit}(M_1) = \mathrm{logit}(M_1)/2$ is
  a misprint for $\mathrm{logit}(M_2)/2$ (cf. Equation (10) on line 153 and Section 3 on
  line 232); the corrected identity is proved in `logit_measureM2_eq_two_mul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_10332

open Finset Real

section Weights

/-- Inverse-variance weight $W_i = 1 / v_i$ for study $i$ with sampling variance $v_i$. -/
def ivwWeight {ι : Type*} (v : ι → ℝ) (i : ι) : ℝ :=
  (v i)⁻¹

lemma ivwWeight_def {ι : Type*} (v : ι → ℝ) (i : ι) : ivwWeight v i = (v i)⁻¹ := by
  unfold ivwWeight; rfl

@[simp]
lemma ivwWeight_pos_iff {ι : Type*} {v : ι → ℝ} {i : ι} : 0 < ivwWeight v i ↔ 0 < v i := by
  rw [ivwWeight_def]; exact inv_pos

/-- Random-effects inverse-variance weight $W_i^*(\tau^2) = 1 / (v_i + \tau^2)$. -/
def remWeight {ι : Type*} (v : ι → ℝ) (tauSq : ℝ) (i : ι) : ℝ :=
  (v i + tauSq)⁻¹

lemma remWeight_def {ι : Type*} (v : ι → ℝ) (tauSq : ℝ) (i : ι) :
    remWeight v tauSq i = (v i + tauSq)⁻¹ := by
  unfold remWeight; rfl

end Weights

section MetaAnalysisStatistics

variable {ι : Type*} [Fintype ι]

/-- Biggerstaff-Tweedie inverse-variance weight power sum $S_r = \sum_i W_i^r$. -/
def weightPowerSum (v : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ i : ι, (ivwWeight v i) ^ r

lemma weightPowerSum_def (v : ι → ℝ) (r : ℕ) :
    weightPowerSum v r = ∑ i : ι, (ivwWeight v i) ^ r := by
  unfold weightPowerSum; rfl

lemma weightPowerSum_pos {v : ι → ℝ} (hv : ∀ i, 0 < v i) [Nonempty ι] (r : ℕ) :
    0 < weightPowerSum v r := by
  rw [weightPowerSum_def]
  exact Finset.sum_pos (fun i _ ↦ pow_pos (ivwWeight_pos_iff.mpr (hv i)) r) Finset.univ_nonempty

/-- Normalized fixed-effect inverse-variance weight $w_i = W_i / S_1$. -/
def normWeight (v : ι → ℝ) (i : ι) : ℝ :=
  ivwWeight v i / weightPowerSum v 1

lemma normWeight_def (v : ι → ℝ) (i : ι) :
    normWeight v i = ivwWeight v i / weightPowerSum v 1 := by
  unfold normWeight; rfl

/-- Fixed-effect inverse-variance weighted estimator
$\widehat{\beta}_{\mathrm{FE}} = \sum_i w_i Y_i$. -/
def femEstimate (v Y : ι → ℝ) : ℝ :=
  ∑ i : ι, normWeight v i * Y i

lemma femEstimate_def (v Y : ι → ℝ) :
    femEstimate v Y = ∑ i : ι, normWeight v i * Y i := by
  unfold femEstimate; rfl

/-- When $S_1 \neq 0$, the normalized fixed-effect weights sum to $1$. -/
theorem sum_normWeight_eq_one {v : ι → ℝ} (hS₁ : weightPowerSum v 1 ≠ 0) :
    ∑ i : ι, normWeight v i = 1 := by
  simp only [normWeight_def, ← Finset.sum_div]
  have hS₁' : ∑ i : ι, ivwWeight v i = weightPowerSum v 1 := by
    simp only [weightPowerSum_def, pow_one]
  rw [hS₁']
  exact div_self hS₁

/-- Random-effects inverse-variance weighted effect estimator
$\widehat{\beta}_{\mathrm{RE}}(\tau^2) = (\sum_i W_i^* Y_i) / (\sum_i W_i^*)$. -/
def remEstimate (v Y : ι → ℝ) (tauSq : ℝ) : ℝ :=
  (∑ i : ι, remWeight v tauSq i * Y i) / ∑ i : ι, remWeight v tauSq i

lemma remEstimate_def (v Y : ι → ℝ) (tauSq : ℝ) :
    remEstimate v Y tauSq =
      (∑ i : ι, remWeight v tauSq i * Y i) / ∑ i : ι, remWeight v tauSq i := by
  unfold remEstimate; rfl

/-- Variance of the random-effects effect estimator $\mathrm{Var}(\widehat{\beta}_{\mathrm{RE}})
= \left(\sum_i (v_i + \tau^2)^{-1}\right)^{-1}$. -/
def remEstimateVar (v : ι → ℝ) (tauSq : ℝ) : ℝ :=
  (∑ i : ι, remWeight v tauSq i)⁻¹

lemma remEstimateVar_def (v : ι → ℝ) (tauSq : ℝ) :
    remEstimateVar v tauSq = (∑ i : ι, remWeight v tauSq i)⁻¹ := by
  unfold remEstimateVar; rfl

/-- Cochran's heterogeneity statistic $Q = \sum_i W_i (Y_i - \widehat{\beta}_{\mathrm{FE}})^2$. -/
def cochranQ (v Y : ι → ℝ) : ℝ :=
  ∑ i : ι, ivwWeight v i * (Y i - femEstimate v Y) ^ 2

lemma cochranQ_def (v Y : ι → ℝ) :
    cochranQ v Y = ∑ i : ι, ivwWeight v i * (Y i - femEstimate v Y) ^ 2 := by
  unfold cochranQ; rfl

/-- Algebraic expansion of Cochran's $Q$:
$Q = \sum_i W_i Y_i^2 - S_1^{-1} \left(\sum_i W_i Y_i\right)^2$. -/
theorem cochranQ_eq_sum_sq_sub {v Y : ι → ℝ} (hS₁ : weightPowerSum v 1 ≠ 0) :
    cochranQ v Y =
      (∑ i : ι, ivwWeight v i * Y i ^ 2) -
        (weightPowerSum v 1)⁻¹ * (∑ i : ι, ivwWeight v i * Y i) ^ 2 := by
  have hβ : femEstimate v Y = (∑ i : ι, ivwWeight v i * Y i) / weightPowerSum v 1 := by
    simp only [femEstimate_def, normWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
  have hS₁' : ∑ i : ι, ivwWeight v i = weightPowerSum v 1 := by
    simp only [weightPowerSum_def, pow_one]
  calc
    cochranQ v Y
        = ∑ i : ι, (ivwWeight v i * Y i ^ 2 - 2 * femEstimate v Y * (ivwWeight v i * Y i) +
            femEstimate v Y ^ 2 * ivwWeight v i) := by
          rw [cochranQ_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i : ι, ivwWeight v i * Y i ^ 2) -
          2 * femEstimate v Y * (∑ i : ι, ivwWeight v i * Y i) +
          femEstimate v Y ^ 2 * (∑ i : ι, ivwWeight v i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : ι, ivwWeight v i * Y i ^ 2) -
          (weightPowerSum v 1)⁻¹ * (∑ i : ι, ivwWeight v i * Y i) ^ 2 := by
          rw [hβ, hS₁']
          field_simp [hS₁]
          ring

/-- Cochran's $Q$ is nonnegative whenever all within-study variances are nonnegative. -/
theorem cochranQ_nonneg {v Y : ι → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ cochranQ v Y := by
  rw [cochranQ_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [ivwWeight_def]
  exact mul_nonneg (inv_nonneg.mpr (hv i)) (sq_nonneg _)

/-- DerSimonian-Laird between-study variance estimator
$T^2 = \max\{0, (Q - (K - 1)) / (S_1 - S_2 / S_1)\}$. -/
def dlTauSq (v Y : ι → ℝ) : ℝ :=
  max 0 ((cochranQ v Y - ((Fintype.card ι : ℝ) - 1)) /
    (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1))

lemma dlTauSq_def (v Y : ι → ℝ) :
    dlTauSq v Y = max 0 ((cochranQ v Y - ((Fintype.card ι : ℝ) - 1)) /
      (weightPowerSum v 1 - weightPowerSum v 2 / weightPowerSum v 1)) := by
  unfold dlTauSq; rfl

@[simp]
theorem dlTauSq_nonneg (v Y : ι → ℝ) : 0 ≤ dlTauSq v Y := by
  rw [dlTauSq_def]; exact le_max_left 0 _

end MetaAnalysisStatistics

section Inconsistency

/-- Higgins-Thompson inconsistency statistic $I^2 = \tau^2 / (\tau^2 + \sigma_Y^2)$. -/
def iSq (tauSq sigmaYSq : ℝ) : ℝ :=
  tauSq / (tauSq + sigmaYSq)

lemma iSq_def (tauSq sigmaYSq : ℝ) : iSq tauSq sigmaYSq = tauSq / (tauSq + sigmaYSq) := by
  unfold iSq; rfl

/-- $Q$-based estimator $\widehat{I}^2 = (Q - \mathrm{df}) / Q$ with $\mathrm{df} = K - 1$. -/
def iSqEst (Q : ℝ) (K : ℕ) : ℝ :=
  (Q - ((K : ℝ) - 1)) / Q

lemma iSqEst_def (Q : ℝ) (K : ℕ) : iSqEst Q K = (Q - ((K : ℝ) - 1)) / Q := by
  unfold iSqEst; rfl

/-- For $\tau^2 \ge 0$ and $\sigma_Y^2 > 0$, $I^2 \in [0, 1)$. -/
theorem iSq_mem_Ico {tauSq sigmaYSq : ℝ} (htau : 0 ≤ tauSq) (hsigma : 0 < sigmaYSq) :
    iSq tauSq sigmaYSq ∈ Set.Ico 0 1 := by
  have hden : 0 < tauSq + sigmaYSq := add_pos_of_nonneg_of_pos htau hsigma
  rw [iSq_def]
  refine ⟨div_nonneg htau hden.le, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Under Higgins and Thompson's typical within-study variance
$\sigma_Y^2 = (K - 1) / (S_1 - S_2 / S_1)$ and untruncated DerSimonian-Laird variance
$T^2_{\mathrm{untrunc}} = (Q - (K - 1)) / (S_1 - S_2 / S_1)$, $I^2$ simplifies to
$(Q - (K - 1)) / Q$. -/
theorem iSq_untrunc_dl_eq_iSqEst {Q denom : ℝ} {K : ℕ} (hQ : Q ≠ 0) (hdenom : denom ≠ 0) :
    iSq ((Q - ((K : ℝ) - 1)) / denom) (((K : ℝ) - 1) / denom) = iSqEst Q K := by
  simp only [iSq_def, iSqEst_def]
  field_simp [hQ, hdenom]
  ring

end Inconsistency

section RatioMeasures

/-- Diamond Ratio $\mathrm{DR} = \sqrt{V_{\mathrm{RE}}} / \sqrt{V_{\mathrm{FE}}}$. -/
def diamondRatio (vRE vFE : ℝ) : ℝ :=
  Real.sqrt vRE / Real.sqrt vFE

lemma diamondRatio_def (vRE vFE : ℝ) :
    diamondRatio vRE vFE = Real.sqrt vRE / Real.sqrt vFE := by
  unfold diamondRatio; rfl

/-- Between-study coefficient of variation $\mathrm{CV}_B = \tau / |\beta|$. -/
def cvB (tau beta : ℝ) : ℝ :=
  tau / |beta|

lemma cvB_def (tau beta : ℝ) : cvB tau beta = tau / |beta| := by
  unfold cvB; rfl

/-- Crippa et al.'s heterogeneity measure
$R_b = \frac{1}{K} \sum_{i=1}^K \frac{\tau^2}{v_i + \tau^2}$. -/
def measureRb {ι : Type*} [Fintype ι] (v : ι → ℝ) (tauSq : ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, tauSq / (v i + tauSq)

lemma measureRb_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (tauSq : ℝ) :
    measureRb v tauSq = (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, tauSq / (v i + tauSq) := by
  unfold measureRb; rfl

/-- Identity $R_b = \tau^2 / [K \cdot \mathrm{Var}(\widehat{\beta}_{\mathrm{RE}})]$. -/
theorem measureRb_eq_div_remEstimateVar {ι : Type*} [Fintype ι] (v : ι → ℝ) (tauSq : ℝ) :
    measureRb v tauSq = tauSq / ((Fintype.card ι : ℝ) * remEstimateVar v tauSq) := by
  simp only [measureRb_def, remEstimateVar_def, remWeight_def, div_eq_mul_inv,
    ← Finset.mul_sum, one_mul, mul_inv, inv_inv]
  ring

/-- For $v_i \ge 0$ and $\tau^2 \ge 0$ (with at least one study), $R_b \in [0, 1]$. -/
theorem measureRb_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ} {tauSq : ℝ}
    (hv : ∀ i, 0 ≤ v i) (htau : 0 ≤ tauSq) :
    measureRb v tauSq ∈ Set.Icc 0 1 := by
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, ?_⟩
  · rw [measureRb_def]
    refine mul_nonneg (one_div_nonneg.mpr hK.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact div_nonneg htau (add_nonneg (hv i) htau)
  · rw [measureRb_def, one_div, inv_mul_le_iff₀ hK, mul_one]
    have hsum : ∑ i : ι, tauSq / (v i + tauSq) ≤ ∑ _i : ι, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hzero : v i + tauSq = 0
      · simp [hzero]
      · have hpos : 0 < v i + tauSq := lt_of_le_of_ne (add_nonneg (hv i) htau) (Ne.symm hzero)
        rw [div_le_one hpos]
        linarith [hv i]
    simpa using hsum

/-- When all within-study variances are zero and $\tau^2 > 0$, $R_b = 1$. -/
theorem measureRb_eq_one_of_zero_var {ι : Type*} [Fintype ι] [Nonempty ι] {tauSq : ℝ}
    (htau : 0 < tauSq) :
    measureRb (fun _ : ι ↦ (0 : ℝ)) tauSq = 1 := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [measureRb_def, htau.ne', hK]

/-- First $[0, 1]$-scaled population heterogeneity measure
$M_1 = \tau / (\tau + |\beta|)$. -/
def measureM1 (tau beta : ℝ) : ℝ :=
  tau / (tau + |beta|)

lemma measureM1_def (tau beta : ℝ) : measureM1 tau beta = tau / (tau + |beta|) := by
  unfold measureM1; rfl

/-- Second $[0, 1]$-scaled population heterogeneity measure
$M_2 = \tau^2 / (\tau^2 + \beta^2)$. -/
def measureM2 (tau beta : ℝ) : ℝ :=
  tau ^ 2 / (tau ^ 2 + beta ^ 2)

lemma measureM2_def (tau beta : ℝ) : measureM2 tau beta = tau ^ 2 / (tau ^ 2 + beta ^ 2) := by
  unfold measureM2; rfl

/-- For $\tau \ge 0$, $M_1(\tau, \beta) \in [0, 1]$. -/
theorem measureM1_mem_Icc {tau : ℝ} (htau : 0 ≤ tau) (beta : ℝ) :
    measureM1 tau beta ∈ Set.Icc 0 1 := by
  have hden : 0 ≤ tau + |beta| := add_nonneg htau (abs_nonneg beta)
  rw [measureM1_def]
  refine ⟨div_nonneg htau hden, ?_⟩
  by_cases hzero : tau + |beta| = 0
  · simp [hzero]
  · rw [div_le_one (lt_of_le_of_ne hden (Ne.symm hzero))]
    linarith [abs_nonneg beta]

/-- For all $\tau, \beta \in \mathbb{R}$, $M_2(\tau, \beta) \in [0, 1]$. -/
theorem measureM2_mem_Icc (tau beta : ℝ) :
    measureM2 tau beta ∈ Set.Icc 0 1 := by
  have hden : 0 ≤ tau ^ 2 + beta ^ 2 := add_nonneg (sq_nonneg tau) (sq_nonneg beta)
  rw [measureM2_def]
  refine ⟨div_nonneg (sq_nonneg tau) hden, ?_⟩
  by_cases hzero : tau ^ 2 + beta ^ 2 = 0
  · simp [hzero]
  · rw [div_le_one (lt_of_le_of_ne hden (Ne.symm hzero))]
    linarith [sq_nonneg beta]

/-- For $\tau > 0$ and $\beta \neq 0$, $M_1(\tau, \beta) \in (0, 1)$. -/
theorem measureM1_mem_Ioo {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    measureM1 tau beta ∈ Set.Ioo 0 1 := by
  have habs : 0 < |beta| := abs_pos.mpr hbeta
  have hden : 0 < tau + |beta| := add_pos htau habs
  rw [measureM1_def]
  refine ⟨div_pos htau hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- For $\tau > 0$ and $\beta \neq 0$, $M_2(\tau, \beta) \in (0, 1)$. -/
theorem measureM2_mem_Ioo {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    measureM2 tau beta ∈ Set.Ioo 0 1 := by
  have htauSq : 0 < tau ^ 2 := sq_pos_of_pos htau
  have hbetaSq : 0 < beta ^ 2 := sq_pos_of_ne_zero hbeta
  have hden : 0 < tau ^ 2 + beta ^ 2 := add_pos htauSq hbetaSq
  rw [measureM2_def]
  refine ⟨div_pos htauSq hden, ?_⟩
  rw [div_lt_one hden]
  linarith

@[simp]
theorem measureM1_zero_left (beta : ℝ) : measureM1 0 beta = 0 := by
  simp [measureM1_def]

@[simp]
theorem measureM2_zero_left (beta : ℝ) : measureM2 0 beta = 0 := by
  simp [measureM2_def]

/-- When $\tau > 0$ and $\beta = 0$, $M_1(\tau, 0) = 1$. -/
theorem measureM1_zero_right {tau : ℝ} (htau : 0 < tau) : measureM1 tau 0 = 1 := by
  simp [measureM1_def, htau.ne']

/-- When $\tau > 0$ and $\beta = 0$, $M_2(\tau, 0) = 1$. -/
theorem measureM2_zero_right {tau : ℝ} (htau : 0 < tau) : measureM2 tau 0 = 1 := by
  simp [measureM2_def, htau.ne']

/-- Reciprocal identity $M_1^{-1} = 1 + 1 / \mathrm{CV}_B$ for $\tau > 0$ and $\beta \neq 0$. -/
theorem inv_measureM1_eq {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    (measureM1 tau beta)⁻¹ = 1 + (cvB tau beta)⁻¹ := by
  have habs : |beta| ≠ 0 := abs_ne_zero.mpr hbeta
  simp only [measureM1_def, cvB_def]
  field_simp [htau.ne', habs]

/-- Reciprocal identity $M_2^{-1} = 1 + 1 / \mathrm{CV}_B^2$ for $\tau > 0$ and $\beta \neq 0$. -/
theorem inv_measureM2_eq {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    (measureM2 tau beta)⁻¹ = 1 + (cvB tau beta ^ 2)⁻¹ := by
  have habs : |beta| ≠ 0 := abs_ne_zero.mpr hbeta
  simp only [measureM2_def, cvB_def]
  field_simp [htau.ne', habs, hbeta]
  rw [sq_abs]

/-- Link between $M_1$ and $\mathrm{CV}_B$: $M_1 = \mathrm{CV}_B / (1 + \mathrm{CV}_B)$. -/
theorem measureM1_eq_cvB_div {tau beta : ℝ} (htau : 0 ≤ tau) (hbeta : beta ≠ 0) :
    measureM1 tau beta = cvB tau beta / (1 + cvB tau beta) := by
  have habs : 0 < |beta| := abs_pos.mpr hbeta
  have hden1 : tau + |beta| ≠ 0 := (add_pos_of_nonneg_of_pos htau habs).ne'
  simp only [measureM1_def, cvB_def]
  field_simp [habs.ne', hden1]
  ring

/-- Link between $M_2$ and $\mathrm{CV}_B$: $M_2 = \mathrm{CV}_B^2 / (1 + \mathrm{CV}_B^2)$. -/
theorem measureM2_eq_cvB_sq_div {tau beta : ℝ} (hbeta : beta ≠ 0) :
    measureM2 tau beta = cvB tau beta ^ 2 / (1 + cvB tau beta ^ 2) := by
  have habs : |beta| ≠ 0 := abs_ne_zero.mpr hbeta
  have hden1 : tau ^ 2 + beta ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg tau) (sq_pos_of_ne_zero hbeta)).ne'
  simp only [measureM2_def, cvB_def]
  field_simp [habs, hbeta, hden1]
  rw [sq_abs]
  ring

/-- Ordering between $M_1$ and $M_2$: for $\tau \ge 0$, $M_2(\tau, \beta) \le M_1(\tau, \beta)$
whenever $\tau \le |\beta|$ (i.e. $\mathrm{CV}_B \le 1$). -/
theorem measureM2_le_measureM1_of_le_abs {tau beta : ℝ} (htau : 0 ≤ tau) (hle : tau ≤ |beta|) :
    measureM2 tau beta ≤ measureM1 tau beta := by
  by_cases hzero : tau = 0
  · simp [hzero]
  · have htau_pos : 0 < tau := lt_of_le_of_ne htau (Ne.symm hzero)
    have habs_pos : 0 < |beta| := lt_of_lt_of_le htau_pos hle
    have hd1 : 0 < tau + |beta| := add_pos htau_pos habs_pos
    have hd2 : 0 < tau ^ 2 + beta ^ 2 :=
      add_pos (sq_pos_of_pos htau_pos) (sq_pos_of_ne_zero (abs_pos.mp habs_pos))
    simp only [measureM2_def, measureM1_def]
    rw [div_le_div_iff₀ hd2 hd1]
    have hsq : beta ^ 2 = |beta| ^ 2 := (sq_abs beta).symm
    rw [hsq]
    nlinarith [mul_nonneg (mul_nonneg htau (abs_nonneg beta)) (sub_nonneg.mpr hle)]

/-- Ordering between $M_1$ and $M_2$: for $\tau \ge 0$, $M_1(\tau, \beta) \le M_2(\tau, \beta)$
whenever $|\beta| \le \tau$ (i.e. $\mathrm{CV}_B \ge 1$). -/
theorem measureM1_le_measureM2_of_abs_le {tau beta : ℝ} (htau : 0 ≤ tau) (hle : |beta| ≤ tau) :
    measureM1 tau beta ≤ measureM2 tau beta := by
  by_cases hzero : tau = 0
  · simp [hzero]
  · have htau_pos : 0 < tau := lt_of_le_of_ne htau (Ne.symm hzero)
    have hd1 : 0 < tau + |beta| := add_pos_of_pos_of_nonneg htau_pos (abs_nonneg beta)
    have hd2 : 0 < tau ^ 2 + beta ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos htau_pos) (sq_nonneg beta)
    simp only [measureM1_def, measureM2_def]
    rw [div_le_div_iff₀ hd1 hd2]
    have hsq : beta ^ 2 = |beta| ^ 2 := (sq_abs beta).symm
    rw [hsq]
    nlinarith [mul_nonneg (mul_nonneg htau (abs_nonneg beta)) (sub_nonneg.mpr hle)]

end RatioMeasures

section LogitTransform

/-- The logit transformation $\mathrm{logit}(u) = \log(u / (1 - u))$ on $(0, 1)$. -/
def logit (u : ℝ) : ℝ :=
  Real.log (u / (1 - u))

lemma logit_def (u : ℝ) : logit u = Real.log (u / (1 - u)) := by
  unfold logit; rfl

/-- The inverse logit transformation $\mathrm{logit}^{-1}(v) = \exp(v) / (1 + \exp(v))$,
defined via `Real.sigmoid`. -/
def invLogit (v : ℝ) : ℝ :=
  Real.sigmoid v

lemma invLogit_def (v : ℝ) : invLogit v = Real.sigmoid v := by
  unfold invLogit; rfl

/-- Explicit exponential-fraction form $\mathrm{logit}^{-1}(v) = \exp(v) / (1 + \exp(v))$. -/
theorem invLogit_eq_exp_div (v : ℝ) : invLogit v = Real.exp v / (1 + Real.exp v) := by
  rw [invLogit_def, Real.sigmoid_def]
  have h1 : Real.exp v * (1 + Real.exp (-v)) = 1 + Real.exp v := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  have hpos : 0 < 1 + Real.exp (-v) := by positivity
  rw [eq_div_iff (by positivity), inv_mul_eq_div, div_eq_iff hpos.ne']
  linarith

@[simp]
theorem invLogit_logit {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : invLogit (logit u) = u := by
  rw [invLogit_def, logit_def]; exact Real.sigmoid_log_div_one_sub h0 h1

@[simp]
theorem logit_invLogit (v : ℝ) : logit (invLogit v) = v := by
  rw [invLogit_def, logit_def]; exact Real.log_sigmoid_div_one_sub v

/-- Logit link for $M_1$: $\mathrm{logit}(M_1) = \log(\mathrm{CV}_B)$
for $\tau > 0$ and $\beta \neq 0$. -/
theorem logit_measureM1_eq {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    logit (measureM1 tau beta) = Real.log (cvB tau beta) := by
  have habs : 0 < |beta| := abs_pos.mpr hbeta
  have hden : 0 < tau + |beta| := add_pos htau habs
  have hratio : measureM1 tau beta / (1 - measureM1 tau beta) = cvB tau beta := by
    simp only [measureM1_def, cvB_def]
    field_simp [habs.ne', hden.ne']
    ring
  rw [logit_def, hratio]

/-- Logit link for $M_2$: $\mathrm{logit}(M_2) = 2 \log(\mathrm{CV}_B)$ for
$\tau > 0, \beta \neq 0$. -/
theorem logit_measureM2_eq {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    logit (measureM2 tau beta) = 2 * Real.log (cvB tau beta) := by
  have habs : 0 < |beta| := abs_pos.mpr hbeta
  have hden : 0 < tau ^ 2 + beta ^ 2 := add_pos (sq_pos_of_pos htau) (sq_pos_of_ne_zero hbeta)
  have hratio : measureM2 tau beta / (1 - measureM2 tau beta) = cvB tau beta ^ 2 := by
    simp only [measureM2_def, cvB_def]
    field_simp [habs.ne', hbeta, hden.ne']
    rw [sq_abs]
    ring
  rw [logit_def, hratio, Real.log_pow, Nat.cast_ofNat]

/-- Exact factor-of-two relationship $\mathrm{logit}(M_2) = 2\,\mathrm{logit}(M_1)$. -/
theorem logit_measureM2_eq_two_mul {tau beta : ℝ} (htau : 0 < tau) (hbeta : beta ≠ 0) :
    logit (measureM2 tau beta) = 2 * logit (measureM1 tau beta) := by
  rw [logit_measureM1_eq htau hbeta, logit_measureM2_eq htau hbeta]

/-- In a meta-regression with linear moderator effect $\beta(x) = \beta_0 + \beta_1 x$, whereas
$I^2$ and $R_b$ depend only on $\tau^2$ and the within-study variances, the ratio measures
$\mathrm{CV}_B$, $M_1$, and $M_2$ strictly vary with the moderator level $x$ whenever $\tau > 0$,
$\beta_1 \neq 0$, and $\beta(x_1), \beta(x_2) > 0$. -/
theorem remark_regression_moderator_dependence
    (tau beta0 beta1 x1 x2 : ℝ)
    (htau : 0 < tau) (hbeta1 : beta1 ≠ 0) (hx : x1 ≠ x2)
    (hpos1 : 0 < beta0 + beta1 * x1) (hpos2 : 0 < beta0 + beta1 * x2) :
    cvB tau (beta0 + beta1 * x1) ≠ cvB tau (beta0 + beta1 * x2) ∧
    measureM1 tau (beta0 + beta1 * x1) ≠ measureM1 tau (beta0 + beta1 * x2) ∧
    measureM2 tau (beta0 + beta1 * x1) ≠ measureM2 tau (beta0 + beta1 * x2) := by
  have hbne : beta0 + beta1 * x1 ≠ beta0 + beta1 * x2 := by
    intro h
    have hmul : beta1 * (x1 - x2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact hbeta1 h0
    · exact hx (sub_eq_zero.mp h0)
  have habs1 : |beta0 + beta1 * x1| = beta0 + beta1 * x1 := abs_of_pos hpos1
  have habs2 : |beta0 + beta1 * x2| = beta0 + beta1 * x2 := abs_of_pos hpos2
  refine ⟨?_, ?_, ?_⟩
  · simp only [cvB_def, habs1, habs2]
    intro h
    rw [div_eq_div_iff hpos1.ne' hpos2.ne'] at h
    exact hbne (mul_left_cancel₀ htau.ne' h).symm
  · simp only [measureM1_def, habs1, habs2]
    intro h
    have hd1 : tau + (beta0 + beta1 * x1) ≠ 0 := (add_pos htau hpos1).ne'
    have hd2 : tau + (beta0 + beta1 * x2) ≠ 0 := (add_pos htau hpos2).ne'
    rw [div_eq_div_iff hd1 hd2] at h
    exact hbne (mul_left_cancel₀ htau.ne' (by linarith))
  · simp only [measureM2_def]
    intro h
    have htauSq : 0 < tau ^ 2 := sq_pos_of_pos htau
    have hd1 : tau ^ 2 + (beta0 + beta1 * x1) ^ 2 ≠ 0 :=
      (add_pos htauSq (sq_pos_of_pos hpos1)).ne'
    have hd2 : tau ^ 2 + (beta0 + beta1 * x2) ^ 2 ≠ 0 :=
      (add_pos htauSq (sq_pos_of_pos hpos2)).ne'
    rw [div_eq_div_iff hd1 hd2] at h
    have hsq : (beta0 + beta1 * x1) ^ 2 = (beta0 + beta1 * x2) ^ 2 :=
      mul_left_cancel₀ htauSq.ne' (by linarith)
    exact hbne (by nlinarith)

/-- In a meta-regression where the random-effects and fixed-effect predicted variance ratio
$V_{\mathrm{RE}}(x) / V_{\mathrm{FE}}(x)$ differs at two moderator levels $x_1, x_2$, the
Diamond Ratio $\mathrm{DR}(x)$ strictly depends on the moderator level. -/
theorem remark_regression_diamondRatio_dependence
    {vRE1 vFE1 vRE2 vFE2 : ℝ}
    (hvRE1 : 0 ≤ vRE1) (hvFE1 : 0 < vFE1)
    (hvRE2 : 0 ≤ vRE2) (hvFE2 : 0 < vFE2)
    (hratio : vRE1 / vFE1 ≠ vRE2 / vFE2) :
    diamondRatio vRE1 vFE1 ≠ diamondRatio vRE2 vFE2 := by
  simp only [diamondRatio_def]
  intro h
  have hsq : (Real.sqrt vRE1 / Real.sqrt vFE1) ^ 2 = (Real.sqrt vRE2 / Real.sqrt vFE2) ^ 2 :=
    congrArg (· ^ 2) h
  rw [div_pow, div_pow, Real.sq_sqrt hvRE1, Real.sq_sqrt hvFE1.le,
    Real.sq_sqrt hvRE2, Real.sq_sqrt hvFE2.le] at hsq
  exact hratio hsq

end LogitTransform

end Papers.arxiv_2009_10332
