module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10298.OptimalityTracking

/-!
# Theorem 3.11 Thresholds and Step-Variance Linear Convergence Core

Core threshold definitions, branch equivalences, geometric-series estimates, and step-variance
inductive convergence proofs for Section 3.4 and Appendix H of *Convergence Analysis of
Homotopy-SGD for non-convex optimization*
(`arXiv:2011.10298v1`, `iclr2021_conference.tex`):

- `hsgdLinearConvConst`: piecewise threshold constant $C_{\tilde{\rho}}$
  (`iclr2021_conference.tex:351-356`), with `hsgdLinearConvConst_def` and logarithmic branch
  equivalence `branch_iff_ge_logb_sub`.
- `sum_range_geom_eq`: closed-form finite geometric series identity used across Theorem 3.11.
- `hsgd_linear_convergence_step_of_step`, `hsgd_linear_convergence_of_step`, and
  `hsgd_linear_convergence_of_branch_one_of_step`: step-variance inductive linear convergence
  lemmas assuming `HasStepBoundedVariance` and explicit trajectory integrability.

## Main declarations

- `Papers.arxiv_2011_10298.hsgdLinearConvConst`,
  `Papers.arxiv_2011_10298.hsgdLinearConvConst_def`,
  `Papers.arxiv_2011_10298.branch_iff_ge_logb_sub`,
  `Papers.arxiv_2011_10298.sum_range_geom_eq`.
- `Papers.arxiv_2011_10298.hsgd_linear_convergence_step_of_step`,
  `Papers.arxiv_2011_10298.hsgd_linear_convergence_of_step`,
  `Papers.arxiv_2011_10298.hsgd_linear_convergence_of_branch_one_of_step`.

## Source correspondence

- `\label{theorem_lin_conv}`, `\label{th:app_lc}` (`iclr2021_conference.tex:347-362, 818-911`):
  `hsgdLinearConvConst`, `branch_iff_ge_logb_sub`, `hsgd_linear_convergence_step_of_step`,
  `hsgd_linear_convergence_of_step`, `hsgd_linear_convergence_of_branch_one_of_step`.

## Formalization notes

See `Papers/arxiv_2011_10298/LinearConvergence.lean` and `## Formalization Notes` in
`Papers/arxiv_2011_10298/README.md` for the three statement discrepancies in Theorem 3.11 /
Theorem H.1. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section Theorem311Step

/-- Piecewise threshold constant $C_{\tilde{\rho}}$ from Theorem 3.11 / Theorem H.1
(`iclr2021_conference.tex:351-356, 903-908`):
$1$ if $k \ge \log_\rho(\tilde{\rho}) - \log_\rho(1 + \frac{\delta + \gamma}{\varepsilon_0})$,
and $\frac{\tilde{\rho} - \rho^k}{\rho^k} \frac{\varepsilon_0}{\delta + \gamma}$ otherwise.
(Here $\rho^k \le \frac{\tilde{\rho}}{1 + (\delta + \gamma) / \varepsilon_0}$ is equivalent to
$\frac{\tilde{\rho} - \rho^k}{\rho^k} \frac{\varepsilon_0}{\delta + \gamma} \ge 1$.) -/
def hsgdLinearConvConst (ρ ρTilde δ γ ε₀ : ℝ) (k : ℕ) : ℝ :=
  if ρ ^ k * (1 + (δ + γ) / ε₀) ≤ ρTilde then 1
  else ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ))

/-- Defining formula for `hsgdLinearConvConst`. -/
theorem hsgdLinearConvConst_def (ρ ρTilde δ γ ε₀ : ℝ) (k : ℕ) :
    hsgdLinearConvConst ρ ρTilde δ γ ε₀ k =
      if ρ ^ k * (1 + (δ + γ) / ε₀) ≤ ρTilde then 1
      else ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) := rfl

/-- When $0 < \rho < 1$, $\tilde{\rho} > 0$, $\delta + \gamma > 0$, and $\varepsilon_0 > 0$,
the branch condition $\rho^k (1 + \frac{\delta + \gamma}{\varepsilon_0}) \le \tilde{\rho}$
matches the paper's logarithmic inequality
$k \ge \log_\rho(\tilde{\rho}) - \log_\rho(1 + \frac{\delta + \gamma}{\varepsilon_0})$. -/
theorem branch_iff_ge_logb_sub {ρ ρTilde δ γ ε₀ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hρTilde : 0 < ρTilde) (hdg : 0 < δ + γ) (hε₀ : 0 < ε₀) (k : ℕ) :
    ρ ^ k * (1 + (δ + γ) / ε₀) ≤ ρTilde ↔
      Real.logb ρ ρTilde - Real.logb ρ (1 + (δ + γ) / ε₀) ≤ (k : ℝ) := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hpos_fac : 0 < 1 + (δ + γ) / ε₀ := by positivity
  have hdiv : Real.logb ρ ρTilde - Real.logb ρ (1 + (δ + γ) / ε₀) =
      Real.logb ρ (ρTilde / (1 + (δ + γ) / ε₀)) := by
    rw [Real.logb_div hρTilde.ne' hpos_fac.ne']
  rw [hdiv, Real.logb]
  constructor
  · intro hmul
    have hle_div : ρ ^ k ≤ ρTilde / (1 + (δ + γ) / ε₀) := (le_div_iff₀ hpos_fac).mpr hmul
    have hlog_le : Real.log (ρ ^ k) ≤ Real.log (ρTilde / (1 + (δ + γ) / ε₀)) :=
      Real.log_le_log (pow_pos hρ₀ k) hle_div
    rw [Real.log_pow] at hlog_le
    exact (div_le_iff_of_neg hlogρ_neg).mpr hlog_le
  · intro hk_ge
    have hlog_le : (k : ℝ) * Real.log ρ ≤ Real.log (ρTilde / (1 + (δ + γ) / ε₀)) := by
      have h := mul_le_mul_of_nonpos_right hk_ge hlogρ_neg.le
      have hc : (Real.log (ρTilde / (1 + (δ + γ) / ε₀)) / Real.log ρ) * Real.log ρ =
          Real.log (ρTilde / (1 + (δ + γ) / ε₀)) := div_mul_cancel₀ _ hlogρ_neg.ne
      linarith
    have hpow_le : ρ ^ k ≤ ρTilde / (1 + (δ + γ) / ε₀) := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      have hlhs : Real.exp ((k : ℝ) * Real.log ρ) = ρ ^ k := by
        rw [← Real.rpow_natCast ρ k, Real.rpow_def_of_pos hρ₀]; ring_nf
      rw [hlhs, Real.exp_log (div_pos hρTilde hpos_fac)] at hexp
      exact hexp
    exact (le_div_iff₀ hpos_fac).mp hpow_le

/-- Finite geometric series formula $\sum_{j=0}^{m-1} q^j = \frac{1 - q^m}{1 - q}$ for
$q \neq 1$. -/
theorem sum_range_geom_eq {q : ℝ} (hq : q ≠ 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j = (1 - q ^ m) / (1 - q) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq.symm)]
  have hdiff : ∀ j ∈ Finset.range m, q ^ j * (1 - q) = q ^ j - q ^ (j + 1) := by
    intro j _; ring
  rw [Finset.sum_mul, Finset.sum_congr rfl hdiff,
    Finset.sum_range_sub' (fun j ↦ q ^ j) m, pow_zero]

private lemma hsgdLinearConvConst_pos {ρ ρTilde δ γ ε₀ : ℝ} {k : ℕ}
    (hρ_pow_pos : 0 < ρ ^ k) (hρ_pow_le : ρ ^ k < ρTilde) (hdg : 0 < δ + γ) (hε₀ : 0 < ε₀) :
    0 < hsgdLinearConvConst ρ ρTilde δ γ ε₀ k := by
  rw [hsgdLinearConvConst_def]
  split_ifs
  · exact zero_lt_one
  · exact mul_pos (div_pos (sub_pos.mpr hρ_pow_le) hρ_pow_pos) (div_pos hε₀ hdg)

private lemma hsgdLinearConvConst_le_one {ρ ρTilde δ γ ε₀ : ℝ} {k : ℕ}
    (hρ_pow_pos : 0 < ρ ^ k) (hdg : 0 < δ + γ) (hε₀ : 0 < ε₀) :
    hsgdLinearConvConst ρ ρTilde δ γ ε₀ k ≤ 1 := by
  rw [hsgdLinearConvConst_def]
  split_ifs with hbr
  · exact le_rfl
  · have hlt : ρTilde < (1 + (δ + γ) / ε₀) * ρ ^ k := by
      linarith [lt_of_not_ge hbr]
    have hlt' : ρTilde / ρ ^ k < 1 + (δ + γ) / ε₀ := (div_lt_iff₀ hρ_pow_pos).mpr hlt
    have h1 : (ρTilde - ρ ^ k) / ρ ^ k < (δ + γ) / ε₀ := by
      have hid : (ρTilde - ρ ^ k) / ρ ^ k = ρTilde / ρ ^ k - 1 := by
        field_simp [hρ_pow_pos.ne']
      linarith
    calc ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ))
        ≤ ((δ + γ) / ε₀) * (ε₀ / (δ + γ)) :=
          mul_le_mul_of_nonneg_right h1.le (div_pos hε₀ hdg).le
      _ = 1 := by field_simp [hdg.ne', hε₀.ne']

private lemma hsgdLinearConvConst_le_ratio {ρ ρTilde δ γ ε₀ : ℝ} {k : ℕ}
    (hρ_pow_pos : 0 < ρ ^ k) (hdg : 0 < δ + γ) (hε₀ : 0 < ε₀) :
    hsgdLinearConvConst ρ ρTilde δ γ ε₀ k ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) := by
  rw [hsgdLinearConvConst_def]
  split_ifs with hbr
  · have h1 : 1 + (δ + γ) / ε₀ ≤ ρTilde / ρ ^ k :=
      (le_div_iff₀ hρ_pow_pos).mpr (by linarith)
    have h2 : (δ + γ) / ε₀ ≤ (ρTilde - ρ ^ k) / ρ ^ k := by
      have hid : ρTilde / ρ ^ k - 1 = (ρTilde - ρ ^ k) / ρ ^ k := by
        field_simp [hρ_pow_pos.ne']
      linarith
    calc (1 : ℝ) = ((δ + γ) / ε₀) * (ε₀ / (δ + γ)) := by
          field_simp [hdg.ne', hε₀.ne']
      _ ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) :=
          mul_le_mul_of_nonneg_right h2 (div_pos hε₀ hdg).le
  · exact le_rfl

private lemma exp_neg_mul_le_ratio_of_ge_one {ρ ρTilde δ γ ε₀ η : ℝ} {k i : ℕ}
    (hρ_pow_pos : 0 < ρ ^ k) (hρ_pow_le : ρ ^ k < ρTilde) (hdg : 0 < δ + γ) (hε₀ : 0 < ε₀)
    (hbr : ρ ^ k * (1 + (δ + γ) / ε₀) ≤ ρTilde)
    (hη : -Real.log (hsgdLinearConvConst ρ ρTilde δ γ ε₀ k * ρTilde) ≤ η) :
    Real.exp (-η * (i : ℝ)) ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) * ρTilde ^ i := by
  have hC_eq : hsgdLinearConvConst ρ ρTilde δ γ ε₀ k = 1 := by
    rw [hsgdLinearConvConst_def, ite_eq_left_iff]
    exact fun h ↦ absurd hbr h
  have hρTilde_pos : 0 < ρTilde := hρ_pow_pos.trans hρ_pow_le
  have hnegη : Real.exp (-η) ≤ ρTilde := by
    have h1 : -η ≤ Real.log ρTilde := by
      simpa only [hC_eq, one_mul] using neg_le.mp hη
    calc Real.exp (-η) ≤ Real.exp (Real.log ρTilde) := Real.exp_le_exp.mpr h1
      _ = ρTilde := Real.exp_log hρTilde_pos
  have hpow_exp : Real.exp (-η * (i : ℝ)) ≤ ρTilde ^ i := by
    have heq : Real.exp (-η * (i : ℝ)) = (Real.exp (-η)) ^ i := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hnegη i
  have hfac_ge : 1 ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) := by
    simpa only [hC_eq] using hsgdLinearConvConst_le_ratio (ρTilde := ρTilde) hρ_pow_pos hdg hε₀
  have hmul : ρTilde ^ i ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) * ρTilde ^ i := by
    calc ρTilde ^ i = 1 * ρTilde ^ i := (one_mul _).symm
      _ ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) * ρTilde ^ i :=
          mul_le_mul_of_nonneg_right hfac_ge (pow_nonneg hρTilde_pos.le i)
  exact hpow_exp.trans hmul

private lemma exp_neg_mul_succ_le_ratio {ρ ρTilde δ γ ε₀ η : ℝ} {k i : ℕ}
    (hρ_pow_pos : 0 < ρ ^ k) (hρ_pow_le : ρ ^ k < ρTilde) (hρTilde_lt : ρTilde < 1)
    (hdg : 0 < δ + γ) (hε₀ : 0 < ε₀)
    (hη : -Real.log (hsgdLinearConvConst ρ ρTilde δ γ ε₀ k * ρTilde) ≤ η) :
    Real.exp (-η * ((i + 1 : ℕ) : ℝ)) ≤
      ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) * ρTilde ^ i := by
  set C := hsgdLinearConvConst ρ ρTilde δ γ ε₀ k
  have hρTilde_pos : 0 < ρTilde := hρ_pow_pos.trans hρ_pow_le
  have hC_pos : 0 < C := hsgdLinearConvConst_pos hρ_pow_pos hρ_pow_le hdg hε₀
  have hC_le_one : C ≤ 1 := hsgdLinearConvConst_le_one hρ_pow_pos hdg hε₀
  have hC_le_rat : C ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) :=
    hsgdLinearConvConst_le_ratio hρ_pow_pos hdg hε₀
  have hCρ_pos : 0 < C * ρTilde := mul_pos hC_pos hρTilde_pos
  have hnegη : Real.exp (-η) ≤ C * ρTilde := by
    have h1 : -η ≤ Real.log (C * ρTilde) := neg_le.mp hη
    calc Real.exp (-η) ≤ Real.exp (Real.log (C * ρTilde)) := Real.exp_le_exp.mpr h1
      _ = C * ρTilde := Real.exp_log hCρ_pos
  have hpow_exp : Real.exp (-η * ((i + 1 : ℕ) : ℝ)) ≤ (C * ρTilde) ^ (i + 1) := by
    have heq : Real.exp (-η * ((i + 1 : ℕ) : ℝ)) = (Real.exp (-η)) ^ (i + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hnegη (i + 1)
  have hprod :
      (C * ρTilde) ^ (i + 1) ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) * ρTilde ^ i := by
    have hCi : C ^ (i + 1) ≤ C := by
      rw [pow_succ]
      calc C ^ i * C ≤ 1 * C :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hC_pos.le hC_le_one) hC_pos.le
        _ = C := one_mul C
    have hρi : ρTilde ^ (i + 1) ≤ ρTilde ^ i := by
      rw [pow_succ]
      calc ρTilde ^ i * ρTilde ≤ ρTilde ^ i * 1 :=
            mul_le_mul_of_nonneg_left hρTilde_lt.le (pow_nonneg hρTilde_pos.le i)
        _ = ρTilde ^ i := mul_one _
    rw [mul_pow]
    calc C ^ (i + 1) * ρTilde ^ (i + 1) ≤ C * ρTilde ^ (i + 1) :=
          mul_le_mul_of_nonneg_right hCi (pow_nonneg hρTilde_pos.le (i + 1))
      _ ≤ C * ρTilde ^ i := mul_le_mul_of_nonneg_left hρi hC_pos.le
      _ ≤ ((ρTilde - ρ ^ k) / ρ ^ k) * (ε₀ / (δ + γ)) * ρTilde ^ i :=
          mul_le_mul_of_nonneg_right hC_le_rat (pow_nonneg hρTilde_pos.le i)
  exact hpow_exp.trans hprod

private lemma geom_prefix_tail_le {ρTilde σSq μ ρ : ℝ} {k : ℕ}
    (hσ : 0 ≤ σSq) (hμ : 0 < μ) (hρTilde_pos : 0 < ρTilde) (hρk_le : ρ ^ k ≤ ρTilde) (i : ℕ) :
    ρ ^ k * ((σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j) + σSq / (2 * μ) ≤
      (σSq / (2 * μ)) * ∑ j ∈ Finset.range (i + 1), ρTilde ^ j := by
  have hsum_split : ∑ j ∈ Finset.range (i + 1), ρTilde ^ j =
      1 + ρTilde * ∑ j ∈ Finset.range i, ρTilde ^ j := by
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    have hcongr : ∑ x ∈ Finset.range i, ρTilde * ρTilde ^ x =
        ∑ x ∈ Finset.range i, ρTilde ^ (x + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    rw [hcongr]; ring
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range i, ρTilde ^ j :=
    Finset.sum_nonneg fun j _ ↦ pow_nonneg hρTilde_pos.le j
  have hdiff_nn :
      0 ≤ (σSq / (2 * μ)) * ((ρTilde - ρ ^ k) * ∑ j ∈ Finset.range i, ρTilde ^ j) :=
    mul_nonneg (div_nonneg hσ (mul_pos two_pos hμ).le)
      (mul_nonneg (sub_nonneg.mpr hρk_le) hsum_nn)
  have hid :
      (σSq / (2 * μ)) * ∑ j ∈ Finset.range (i + 1), ρTilde ^ j -
          (ρ ^ k * ((σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j) + σSq / (2 * μ)) =
        (σSq / (2 * μ)) * ((ρTilde - ρ ^ k) * ∑ j ∈ Finset.range i, ρTilde ^ j) := by
    rw [hsum_split]; ring
  linarith

section StepForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 3.11 / Theorem H.1 (step-variance form, Single Inductive Step)**:
at homotopy stage `i`, if $\phi_{w_i}(\lambda_i) \le \tilde{\rho}^i \varepsilon_0 +
\frac{\sigma^2}{2\mu} \sum_{j=0}^{i-1} \tilde{\rho}^j$ and $\phi_{w_i}(\lambda_i) \le r$
with $\varepsilon_0 = \phi_{w_0}(\lambda_0)$, $0 < \rho^k \le \tilde{\rho}$, and step bound
$\|\lambda_{i+1} - \lambda_i\| \le \min\bigl(\frac{\tilde{\rho} - \rho^k}{\rho^k}
\frac{\varepsilon_0}{\delta + \gamma} \tilde{\rho}^i,\, \epsilon_1\bigr)$, then
$$\phi_{w_{i+1}}(\lambda_{i+1}) \le \tilde{\rho}^{i+1} \varepsilon_0 +
\frac{\sigma^2}{2\mu} \sum_{j=0}^i \tilde{\rho}^j.$$ -/
theorem hsgd_linear_convergence_step_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ρTilde : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam_i : lam i ∈ EuclideanSpace.unitCube z)
    (hlam_next : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_le : (1 - α * μ) ^ k ≤ ρTilde) (hρTilde_pos : 0 < ρTilde)
    (hstep_eps₁ : ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ)
    (hstep_lin : ‖lam (i + 1) - lam i‖ ≤
      ((ρTilde - (1 - α * μ) ^ k) / (1 - α * μ) ^ k) *
        (expectedGap P f fStar w₀ (lam 0) / (δ + γ)) * ρTilde ^ i)
    (hint_i : Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_r : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r)
    (hgap_ih : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
      ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
        (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      ρTilde ^ (i + 1) * expectedGap P f fStar w₀ (lam 0) +
        (σSq / (2 * μ)) * ∑ j ∈ Finset.range (i + 1), ρTilde ^ j := by
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hdg_eps : (δ + γ) * ‖lam (i + 1) - lam i‖ ≤ B - r := by
    rw [trackingEps₁_def, le_div_iff₀ hdg] at hstep_eps₁
    linarith
  have hgap_shift_B :
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        B - (δ + γ) * ‖lam (i + 1) - lam i‖ := by
    linarith
  have hgap_next_B :
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B :=
    hsgd_sublevel_shift hreg₁ hreg₂ hlam_i hlam_next le_rfl hint_i hint_next hgap_shift_B
  have hconv :=
    hsgd_inner_linear_convergence_of_step hlam_next hsmooth hσ hμ hα₀ hαL hαμ_lt.le hbv hpl
      hgap_next_B
  simp only [hsgdInnerIter_at_k] at hconv
  have hshift := expectedGap_shift_le hreg₁ hreg₂ hlam_i hlam_next hint_i hint_next
  have hrho_pos : 0 < (1 - α * μ) ^ k := pow_pos (sub_pos.mpr hαμ_lt) k
  have hupper :
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
        (1 - α * μ) ^ k * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) +
          (1 - α * μ) ^ k * (δ + γ) * ‖lam (i + 1) - lam i‖ + σSq / (2 * μ) := by
    have hmul := mul_le_mul_of_nonneg_left hshift hrho_pos.le
    linarith
  have hih_mul :
      (1 - α * μ) ^ k * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        (1 - α * μ) ^ k * (ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j) :=
    mul_le_mul_of_nonneg_left hgap_ih hrho_pos.le
  have hlam_bound :
      (1 - α * μ) ^ k * (δ + γ) * ‖lam (i + 1) - lam i‖ ≤
        (ρTilde - (1 - α * μ) ^ k) * expectedGap P f fStar w₀ (lam 0) * ρTilde ^ i := by
    have hmul := mul_le_mul_of_nonneg_left hstep_lin (mul_pos hrho_pos hdg).le
    have hid :
        (1 - α * μ) ^ k * (δ + γ) *
            (((ρTilde - (1 - α * μ) ^ k) / (1 - α * μ) ^ k) *
              (expectedGap P f fStar w₀ (lam 0) / (δ + γ)) * ρTilde ^ i) =
          (ρTilde - (1 - α * μ) ^ k) * expectedGap P f fStar w₀ (lam 0) * ρTilde ^ i := by
      field_simp [hrho_pos.ne', hdg.ne']
    linarith
  have htail_ident := geom_prefix_tail_le hσ hμ hρTilde_pos hρ_pow_le i
  have hsum_ident :
      (1 - α * μ) ^ k * (ρTilde ^ i * expectedGap P f fStar w₀ (lam 0)) +
          (ρTilde - (1 - α * μ) ^ k) * expectedGap P f fStar w₀ (lam 0) * ρTilde ^ i =
        ρTilde ^ (i + 1) * expectedGap P f fStar w₀ (lam 0) := by
    rw [pow_succ']
    ring
  linarith

private lemma hsgd_linear_convergence_of_ratio_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ρTilde : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ * (1 - ρTilde)) ≤ r)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_le : (1 - α * μ) ^ k ≤ ρTilde) (hρTilde_pos : 0 < ρTilde) (hρTilde_lt : ρTilde < 1)
    (hdist_eps₁ : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ)
    (hdist_ratio : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤
      ((ρTilde - (1 - α * μ) ^ k) / (1 - α * μ) ^ k) *
        (expectedGap P f fStar w₀ (lam 0) / (δ + γ)) * ρTilde ^ i)
    (hint_diag : ∀ i ≤ n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : ∀ i < n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r ∧
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j := by
  have hgeom_r : ∀ m : ℕ,
      ρTilde ^ m * expectedGap P f fStar w₀ (lam 0) +
        (σSq / (2 * μ)) * ∑ j ∈ Finset.range m, ρTilde ^ j ≤ r := by
    intro m
    have hsum_le := sum_range_geom_eq hρTilde_lt.ne m
    have hmul_ε : ρTilde ^ m * expectedGap P f fStar w₀ (lam 0) ≤ ρTilde ^ m * r :=
      mul_le_mul_of_nonneg_left hgap₀ (pow_nonneg hρTilde_pos.le m)
    have h1mρ : 0 < 1 - ρTilde := sub_pos.mpr hρTilde_lt
    have hσ_r : σSq / (2 * μ) ≤ r * (1 - ρTilde) := by
      have h1 : σSq ≤ r * (2 * μ * (1 - ρTilde)) :=
        (div_le_iff₀ (mul_pos (mul_pos two_pos hμ) h1mρ)).mp hr_low
      have h2 : σSq / (2 * μ) * (2 * μ) = σSq := div_mul_cancel₀ _ (mul_pos two_pos hμ).ne'
      nlinarith [mul_pos two_pos hμ]
    have htail_r : (σSq / (2 * μ)) * ∑ j ∈ Finset.range m, ρTilde ^ j ≤ (1 - ρTilde ^ m) * r := by
      rw [hsum_le]
      calc (σSq / (2 * μ)) * ((1 - ρTilde ^ m) / (1 - ρTilde))
          = ((σSq / (2 * μ)) / (1 - ρTilde)) * (1 - ρTilde ^ m) := by ring
        _ ≤ r * (1 - ρTilde ^ m) := by
            have hpow_le : ρTilde ^ m ≤ 1 := pow_le_one₀ hρTilde_pos.le hρTilde_lt.le
            have hdiv : (σSq / (2 * μ)) / (1 - ρTilde) ≤ r := (div_le_iff₀ h1mρ).mpr hσ_r
            exact mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hpow_le)
        _ = (1 - ρTilde ^ m) * r := mul_comm _ _
    linarith
  intro i hi
  induction i with
  | zero =>
    simp only [hsgdIter_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero]
    exact ⟨hgap₀, le_rfl⟩
  | succ i ih =>
    have hi_lt : i < n := hi
    obtain ⟨ih_r, ih_lin⟩ := ih hi_lt.le
    have hnext := hsgd_linear_convergence_step_of_step (hlam i hi_lt.le) (hlam (i + 1) hi) hreg₁
      hreg₂ hsmooth hσ hμ hα₀ hαL hαμ_lt hρ_pow_le hρTilde_pos (hdist_eps₁ i hi_lt)
      (hdist_ratio i hi_lt) (hint_diag i hi_lt.le) (hint_next i hi_lt) (hbv i hi_lt)
      (hpl i hi_lt) ih_r ih_lin
    exact ⟨hnext.trans (hgeom_r (i + 1)), hnext⟩

/-- **Theorem 3.11 / Theorem H.1 (step-variance form, Shifted Decay Induction)**:
for step-variance inputs `HasStepBoundedVariance` and explicit objective integrability
along the trajectory, proves $\phi_{w_i}(\lambda_i) \le r$ and
$\phi_{w_i}(\lambda_i) \le \tilde{\rho}^i \varepsilon_0 +
\frac{\sigma^2}{2\mu}\sum_{j=0}^{i-1}\tilde{\rho}^j$ for all $i \le n$. -/
theorem hsgd_linear_convergence_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ρTilde η : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ * (1 - ρTilde)) ≤ r)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_lt : (1 - α * μ) ^ k < ρTilde) (hρTilde_lt : ρTilde < 1)
    (hε₀_pos : 0 < expectedGap P f fStar w₀ (lam 0))
    (hη : -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P f fStar w₀ (lam 0)) k * ρTilde) ≤ η)
    (hdist_eps₁ : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ)
    (hdist_exp : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ Real.exp (-η * ((i + 1 : ℕ) : ℝ)))
    (hint_diag : ∀ i ≤ n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : ∀ i < n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r ∧
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j := by
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hρ_pow_pos : 0 < (1 - α * μ) ^ k := pow_pos (sub_pos.mpr hαμ_lt) k
  have hρTilde_pos : 0 < ρTilde := hρ_pow_pos.trans hρ_pow_lt
  refine hsgd_linear_convergence_of_ratio_of_step hlam hreg₁ hreg₂ hsmooth hσ hμ hr_low hα₀ hαL
    hαμ_lt hρ_pow_lt.le hρTilde_pos hρTilde_lt hdist_eps₁ (fun i hi ↦ ?_) hint_diag hint_next
    hbv hpl hgap₀
  exact (hdist_exp i hi).trans
    (exp_neg_mul_succ_le_ratio hρ_pow_pos hρ_pow_lt hρTilde_lt hdg hε₀_pos hη)

/-- **Theorem 3.11 / Theorem H.1 (step-variance form, Unshifted `e^{-\eta i}` Form for
$C_{\tilde{\rho}} = 1$)**: step-variance helper for the first branch $C_{\tilde{\rho}} = 1$. -/
theorem hsgd_linear_convergence_of_branch_one_of_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ρTilde η : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ * (1 - ρTilde)) ≤ r)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_lt : (1 - α * μ) ^ k < ρTilde) (hρTilde_lt : ρTilde < 1)
    (hε₀_pos : 0 < expectedGap P f fStar w₀ (lam 0))
    (hbr : Real.logb (1 - α * μ) ρTilde -
      Real.logb (1 - α * μ) (1 + (δ + γ) / expectedGap P f fStar w₀ (lam 0)) ≤ (k : ℝ))
    (hη : -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P f fStar w₀ (lam 0)) k * ρTilde) ≤ η)
    (hdist_eps₁ : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ)
    (hdist_exp : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ Real.exp (-η * (i : ℝ)))
    (hint_diag : ∀ i ≤ n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam i)) P)
    (hint_next : ∀ i < n, Integrable (fun ω ↦ f (hsgdIter g α k lam w₀ ξ i ω) (lam (i + 1))) P)
    (hbv : ∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r ∧
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j := by
  have hρ₀ : 0 < 1 - α * μ := sub_pos.mpr hαμ_lt
  have hρ₁ : 1 - α * μ < 1 := sub_lt_self 1 (mul_pos hα₀ hμ)
  have hρ_pow_pos : 0 < (1 - α * μ) ^ k := pow_pos hρ₀ k
  have hρTilde_pos : 0 < ρTilde := hρ_pow_pos.trans hρ_pow_lt
  have hdg : 0 < δ + γ := add_pos hreg₁.1 hreg₂.1
  have hbr' : (1 - α * μ) ^ k * (1 + (δ + γ) / expectedGap P f fStar w₀ (lam 0)) ≤ ρTilde :=
    (branch_iff_ge_logb_sub hρ₀ hρ₁ hρTilde_pos hdg hε₀_pos k).mpr hbr
  refine hsgd_linear_convergence_of_ratio_of_step hlam hreg₁ hreg₂ hsmooth hσ hμ hr_low hα₀ hαL
    hαμ_lt hρ_pow_lt.le hρTilde_pos hρTilde_lt hdist_eps₁ (fun i hi ↦ ?_) hint_diag hint_next
    hbv hpl hgap₀
  exact (hdist_exp i hi).trans
    (exp_neg_mul_le_ratio_of_ge_one hρ_pow_pos hρ_pow_lt hdg hε₀_pos hbr' hη)

end StepForm

end Theorem311Step

end Papers.arxiv_2011_10298

end
