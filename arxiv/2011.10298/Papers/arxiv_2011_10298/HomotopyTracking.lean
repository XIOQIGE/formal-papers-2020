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

public import Papers.arxiv_2011_10298.SGDConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Gap Transfer Across Homotopy Increments and Lemma 3.9

Formalization of Inequality and Lemma 3.9 / Lemma F.1 from Section 3.3 and Appendix F of
*Convergence Analysis of Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`,
`iclr2021_conference.tex`), deriving step bounded variance directly from Assumption 3.5
(`HasBoundedGradVariance`), noise independence (`IndepFun` / `iIndepFun`), and
$L$-smoothness (`HasParamLipschitzGrad`):

1. **Gap transfer across homotopy increments (Inequality `\label{eq:ineq_1}`, Appendix F/G)**:
   - `abs_expectedGap_shift_le` and `expectedGap_shift_le`: using Regularity 1
     (`IsParamLipschitz`) and Regularity 2 (`IsOptValLipschitz`), together with the
     Jensen and triangle inequalities, $|\phi_v(\lambda_2)| \le |\phi_v(\lambda_1)| +
     (\delta + \gamma)\|\lambda_2 - \lambda_1\|$ and $\phi_v(\lambda_2) \le
     \phi_v(\lambda_1) + (\delta + \gamma)\|\lambda_2 - \lambda_1\|$.
2. **Lemma 3.9 / Lemma F.1**:
   - `hsgd_sublevel_shift`: if $\phi_v(\lambda_1) \le B - (\delta + \gamma)\epsilon$ with
     $\|\lambda_2 - \lambda_1\| \le \epsilon$, then $\phi_v(\lambda_2) \le B$.
   - `hsgd_sublevel_contraction` and `hsgd_sublevel_contraction_of_logb` (with `*_of_step`
     helpers): with $k_{\max} = \lceil \log_\rho(1 - \frac{2\mu(\delta+\gamma)\epsilon +
     \sigma^2}{2\mu B}) \rceil$ for $0 < \rho < 1$ (or directly $(1 - \alpha\mu)^k B +
     \frac{\sigma^2}{2\mu} \le B - (\delta + \gamma)\epsilon$, covering also $\rho = 0$ with
     $k \ge 1$), if $\phi_{w_i}(\lambda_{i+1}) \le B$, then $\phi_{w_{i+1}}(\lambda_{i+1}) \le
     B - (\delta + \gamma)\epsilon$.

## Main declarations

- `Papers.arxiv_2011_10298.abs_expectedGap_shift_le`,
  `Papers.arxiv_2011_10298.expectedGap_shift_le`.
- `Papers.arxiv_2011_10298.hsgd_sublevel_shift`,
  `Papers.arxiv_2011_10298.hsgd_sublevel_contraction`,
  `Papers.arxiv_2011_10298.hsgd_sublevel_contraction_of_logb`.

## Source correspondence

- `\label{eq:ineq_1}`, `\label{app_lemma_1}`
  (`iclr2021_conference.tex:316-323, 687-722`): `abs_expectedGap_shift_le`,
  `expectedGap_shift_le`, `hsgd_sublevel_shift`, `hsgd_sublevel_contraction`,
  `hsgd_sublevel_contraction_of_logb`.

## Formalization Notes

None in this module. (Routine formalization hypotheses — $\alpha\mu \le 1$ when Assumption 3.6
is asserted only along iterates, and $k \ge 1$ at the deterministic boundary $\rho = 0$ via the
general contraction form — are stated explicitly in the theorem signatures.) -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section Lemma39

section GapShift

variable {Ω E : Type*} {m : MeasurableSpace Ω} {z : ℕ}

/-- **Triangle and Jensen inequality gap shift (Inequality `\label{eq:ineq_1}`, Appendix F/G)**:
for any random vector $v : \Omega \to E$ such that $w \mapsto f(v(\omega), \lambda)$ is integrable
at $\lambda_1, \lambda_2 \in [0, 1]^z$, under `IsParamLipschitz f δ` and
`IsOptValLipschitz fStar γ`,
$$|\phi_v(\lambda_2)| \le |\phi_v(\lambda_1)| + (\delta + \gamma) \|\lambda_2 - \lambda_1\|.$$ -/
theorem abs_expectedGap_shift_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {δ γ : ℝ} (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    {v : Ω → E} {lam₁ lam₂ : EuclideanSpace ℝ (Fin z)}
    (h₁ : lam₁ ∈ EuclideanSpace.unitCube z) (h₂ : lam₂ ∈ EuclideanSpace.unitCube z)
    (hint₁ : Integrable (fun ω ↦ f (v ω) lam₁) P)
    (hint₂ : Integrable (fun ω ↦ f (v ω) lam₂) P) :
    |expectedGap P f fStar v lam₂| ≤
      |expectedGap P f fStar v lam₁| + (δ + γ) * ‖lam₂ - lam₁‖ := by
  have hdiff_int : Integrable (fun ω ↦ f (v ω) lam₂ - f (v ω) lam₁) P := hint₂.sub hint₁
  have hjensen : |∫ ω, f (v ω) lam₂ - f (v ω) lam₁ ∂P| ≤
      ∫ ω, |f (v ω) lam₂ - f (v ω) lam₁| ∂P :=
    abs_integral_le_integral_abs
  have hpt : ∀ ω : Ω, |f (v ω) lam₂ - f (v ω) lam₁| ≤ δ * ‖lam₂ - lam₁‖ :=
    fun ω ↦ hreg₁.2 (v ω) lam₂ h₂ lam₁ h₁
  have hbound : ∫ ω, |f (v ω) lam₂ - f (v ω) lam₁| ∂P ≤ δ * ‖lam₂ - lam₁‖ := by
    calc ∫ ω, |f (v ω) lam₂ - f (v ω) lam₁| ∂P
        ≤ ∫ _ : Ω, δ * ‖lam₂ - lam₁‖ ∂P :=
          integral_mono hdiff_int.abs (integrable_const _) hpt
      _ = δ * ‖lam₂ - lam₁‖ := by rw [integral_const, probReal_univ, one_smul]
  have hf_diff : |(∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P)| ≤ δ * ‖lam₂ - lam₁‖ := by
    rw [← integral_sub hint₂ hint₁]
    exact hjensen.trans hbound
  have hfStar_diff : |fStar lam₁ - fStar lam₂| ≤ γ * ‖lam₂ - lam₁‖ := by
    simpa only [norm_sub_rev] using hreg₂.2 lam₁ h₁ lam₂ h₂
  have hdecomp : expectedGap P f fStar v lam₂ =
      expectedGap P f fStar v lam₁ +
        ((∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P)) +
        (fStar lam₁ - fStar lam₂) := by
    simp only [expectedGap_apply]; ring
  rw [hdecomp]
  have htri₁ : |expectedGap P f fStar v lam₁ +
        ((∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P)) + (fStar lam₁ - fStar lam₂)| ≤
      |expectedGap P f fStar v lam₁ + ((∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P))| +
        |fStar lam₁ - fStar lam₂| :=
    abs_add_le _ _
  have htri₂ : |expectedGap P f fStar v lam₁ +
        ((∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P))| ≤
      |expectedGap P f fStar v lam₁| +
        |(∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P)| :=
    abs_add_le _ _
  linarith

/-- Direct one-sided homotopy gap shift (`iclr2021_conference.tex:691-707`):
$$\phi_v(\lambda_2) \le \phi_v(\lambda_1) + (\delta + \gamma)\|\lambda_2 - \lambda_1\|.$$
In particular, this holds without assuming nonnegativity of $\phi_v(\lambda_1)$. -/
theorem expectedGap_shift_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {δ γ : ℝ} (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    {v : Ω → E} {lam₁ lam₂ : EuclideanSpace ℝ (Fin z)}
    (h₁ : lam₁ ∈ EuclideanSpace.unitCube z) (h₂ : lam₂ ∈ EuclideanSpace.unitCube z)
    (hint₁ : Integrable (fun ω ↦ f (v ω) lam₁) P)
    (hint₂ : Integrable (fun ω ↦ f (v ω) lam₂) P) :
    expectedGap P f fStar v lam₂ ≤
      expectedGap P f fStar v lam₁ + (δ + γ) * ‖lam₂ - lam₁‖ := by
  have hdiff_int : Integrable (fun ω ↦ f (v ω) lam₂ - f (v ω) lam₁) P := hint₂.sub hint₁
  have hpt : ∀ ω : Ω, f (v ω) lam₂ - f (v ω) lam₁ ≤ δ * ‖lam₂ - lam₁‖ :=
    fun ω ↦ (abs_le.mp (hreg₁.2 (v ω) lam₂ h₂ lam₁ h₁)).2
  have hbound : (∫ ω, f (v ω) lam₂ ∂P) - (∫ ω, f (v ω) lam₁ ∂P) ≤ δ * ‖lam₂ - lam₁‖ := by
    rw [← integral_sub hint₂ hint₁]
    calc ∫ ω, f (v ω) lam₂ - f (v ω) lam₁ ∂P
        ≤ ∫ _ : Ω, δ * ‖lam₂ - lam₁‖ ∂P :=
          integral_mono hdiff_int (integrable_const _) hpt
      _ = δ * ‖lam₂ - lam₁‖ := by rw [integral_const, probReal_univ, one_smul]
  have hfStar_diff : fStar lam₁ - fStar lam₂ ≤ γ * ‖lam₂ - lam₁‖ := by
    have h := (abs_le.mp (hreg₂.2 lam₁ h₁ lam₂ h₂)).2
    simpa only [norm_sub_rev] using h
  simp only [expectedGap_apply]
  linarith

/-- **Lemma 3.9 (`\label{lemma:initial_conditions}`, Part 1, `iclr2021_conference.tex:317`)**:
if $\|\lambda_2 - \lambda_1\| \le \epsilon$ and
$\phi_v(\lambda_1) \le B - (\delta + \gamma)\epsilon$, then
$\phi_v(\lambda_2) \le B$. -/
theorem hsgd_sublevel_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {δ γ B ε : ℝ} (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    {v : Ω → E} {lam₁ lam₂ : EuclideanSpace ℝ (Fin z)}
    (h₁ : lam₁ ∈ EuclideanSpace.unitCube z) (h₂ : lam₂ ∈ EuclideanSpace.unitCube z)
    (hdist : ‖lam₂ - lam₁‖ ≤ ε)
    (hint₁ : Integrable (fun ω ↦ f (v ω) lam₁) P)
    (hint₂ : Integrable (fun ω ↦ f (v ω) lam₂) P)
    (hgap : expectedGap P f fStar v lam₁ ≤ B - (δ + γ) * ε) :
    expectedGap P f fStar v lam₂ ≤ B := by
  have hshift := expectedGap_shift_le hreg₁ hreg₂ h₁ h₂ hint₁ hint₂
  have hdg : 0 ≤ δ + γ := (add_pos hreg₁.1 hreg₂.1).le
  have hmul : (δ + γ) * ‖lam₂ - lam₁‖ ≤ (δ + γ) * ε :=
    mul_le_mul_of_nonneg_left hdist hdg
  linarith

end GapShift

/-- Logarithmic contraction bound: for $0 < \rho < 1$ and $y > 0$,
$\lceil \log_\rho y \rceil \le k$ implies $\rho^k \le y$. -/
private lemma pow_le_of_ceil_logb_le {ρ y : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hy₀ : 0 < y) {k : ℕ} (hk : Nat.ceil (Real.logb ρ y) ≤ k) :
    ρ ^ k ≤ y := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hceil_le : Real.logb ρ y ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hlog_mul : (k : ℝ) * Real.log ρ ≤ Real.log y := by
    have h1 := mul_le_mul_of_nonpos_right hceil_le hlogρ_neg.le
    have hlogb : Real.logb ρ y * Real.log ρ = Real.log y := by
      rw [Real.logb, div_mul_cancel₀ _ hlogρ_neg.ne]
    linarith
  calc ρ ^ k = Real.exp ((k : ℝ) * Real.log ρ) := by
        rw [← Real.rpow_natCast ρ k, Real.rpow_def_of_pos hρ₀]
        ring_nf
    _ ≤ Real.exp (Real.log y) := Real.exp_le_exp.mpr hlog_mul
    _ = y := Real.exp_log hy₀

section StepForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3.9 (`\label{lemma:initial_conditions}`, Part 2, step-variance contraction form)**:
with $\rho = 1 - \alpha \mu \in [0, 1)$, if $\phi_{w_i}(\lambda_{i+1}) \le B$ and
$\rho^k B + \frac{\sigma^2}{2\mu} \le B - (\delta + \gamma)\epsilon$, then
$\phi_{w_{i+1}}(\lambda_{i+1}) \le B - (\delta + \gamma)\epsilon$. -/
theorem hsgd_sublevel_contraction_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ} (hlam : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hbv : ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B)
    (hpow : (1 - α * μ) ^ k * B + σSq / (2 * μ) ≤ B - (δ + γ) * ε) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      B - (δ + γ) * ε := by
  have hconv := hsgd_inner_linear_convergence_of_step hlam hsmooth hσ hμ hα₀ hαL hαμ hbv hpl hgap_i
  have hrho_nn : 0 ≤ (1 - α * μ) ^ k := pow_nonneg (sub_nonneg.mpr hαμ) k
  have hmul : (1 - α * μ) ^ k * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤
      (1 - α * μ) ^ k * B :=
    mul_le_mul_of_nonneg_left hgap_i hrho_nn
  simp only [hsgdInnerIter_at_k] at hconv
  linarith

/-- **Lemma 3.9 (`\label{lemma:initial_conditions}`, Part 2, step-variance logarithmic $k_{\max}$
form)**: for $0 < \rho = 1 - \alpha \mu < 1$, $\epsilon < \frac{1}{\delta + \gamma}
\left(B - \frac{\sigma^2}{2\mu}\right)$, and $k \ge k_{\max}$,
if $\phi_{w_i}(\lambda_{i+1}) \le B$, then
$\phi_{w_{i+1}}(\lambda_{i+1}) \le B - (\delta + \gamma)\epsilon$. -/
theorem hsgd_sublevel_contraction_of_logb_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ} (hlam : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hδγ : 0 < δ + γ) (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hB : σSq / (2 * μ) < B) (hε₁ : ε < (B - σSq / (2 * μ)) / (δ + γ))
    (hk : Nat.ceil (Real.logb (1 - α * μ)
      (1 - (2 * μ * (δ + γ) * ε + σSq) / (2 * μ * B))) ≤ k)
    (hbv : ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      B - (δ + γ) * ε := by
  have hB_pos : 0 < B := lt_of_le_of_lt (div_nonneg hσ (mul_pos two_pos hμ).le) hB
  have htarget_lt : (δ + γ) * ε < B - σSq / (2 * μ) := by
    have hmul := (lt_div_iff₀ hδγ).mp hε₁
    linarith
  have harg_pos : 0 < 1 - (2 * μ * (δ + γ) * ε + σSq) / (2 * μ * B) := by
    have h1 : (2 * μ * (δ + γ) * ε + σSq) / (2 * μ * B) < 1 := by
      rw [div_lt_one (mul_pos (mul_pos two_pos hμ) hB_pos)]
      have h2 : σSq / (2 * μ) * (2 * μ) = σSq := div_mul_cancel₀ _ (mul_pos two_pos hμ).ne'
      have h3 : 2 * μ * (δ + γ) * ε < 2 * μ * B - σSq := by
        nlinarith [mul_pos two_pos hμ]
      linarith
    linarith
  have hρ₀ : 0 < 1 - α * μ := sub_pos.mpr hαμ_lt
  have hρ₁ : 1 - α * μ < 1 := sub_lt_self 1 (mul_pos hα₀ hμ)
  have hpow_le := pow_le_of_ceil_logb_le hρ₀ hρ₁ harg_pos hk
  have hpow_mul : (1 - α * μ) ^ k * B + σSq / (2 * μ) ≤ B - (δ + γ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le hB_pos.le
    have hid : (1 - (2 * μ * (δ + γ) * ε + σSq) / (2 * μ * B)) * B =
        B - (δ + γ) * ε - σSq / (2 * μ) := by
      field_simp [hμ.ne', hB_pos.ne']; ring
    linarith
  exact hsgd_sublevel_contraction_of_step hlam hsmooth hσ hμ hα₀ hαL hαμ_lt.le hbv hpl hgap_i
    hpow_mul

end StepForm

section OracleForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Lemma 3.9 (`\label{lemma:initial_conditions}`, Part 2, Contraction Form)**:
with $\rho = 1 - \alpha \mu \in [0, 1)$, under `HasParamLipschitzGrad`, Assumption 3.5
(`HasBoundedGradVariance`), noise independence, and `HasExpectedPL`, if
$\phi_{w_i}(\lambda_{i+1}) \le B$ and $\rho^k B + \frac{\sigma^2}{2\mu} \le
B - (\delta + \gamma)\epsilon$, then
$\phi_{w_{i+1}}(\lambda_{i+1}) \le B - (\delta + \gamma)\epsilon$. -/
theorem hsgd_sublevel_contraction {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ} (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B)
    (hpow : (1 - α * μ) ^ k * B + σSq / (2 * μ) ≤ B - (δ + γ) * ε) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      B - (δ + γ) * ε :=
  hsgd_sublevel_contraction_of_step (hlam (i + 1) le_rfl) hsmooth hσ hμ hα₀ hαL hαμ
    ((hsgdIter_memLp_and_stepBoundedVariance α k (i + 1) hlam hsmooth hw₀_meas hw₀_L2
      (fun j hj s hs ↦ hξ_meas j (Nat.lt_succ_iff.mp hj) s hs)
      (fun j hj ↦ hg_meas j (Nat.lt_succ_iff.mp hj))
      hξ_indep hw₀_indep (fun j hj s hs ↦ hbv j (Nat.lt_succ_iff.mp hj) s hs)).2.2.1
      i (Nat.lt_succ_self i))
    hpl hgap_i hpow

/-- **Lemma 3.9 (`\label{lemma:initial_conditions}`, Part 2, Logarithmic $k_{\max}$ Form)**:
for $0 < \rho = 1 - \alpha \mu < 1$, $\epsilon < \frac{1}{\delta + \gamma}
\left(B - \frac{\sigma^2}{2\mu}\right)$, and
$k \ge \left\lceil \log_\rho\!\left(1 - \frac{2\mu(\delta + \gamma)\epsilon + \sigma^2}
{2\mu B}\right)\right\rceil$,
under `HasParamLipschitzGrad`, `HasBoundedGradVariance`, noise independence, and
`HasExpectedPL`, if $\phi_{w_i}(\lambda_{i+1}) \le B$, then
$\phi_{w_{i+1}}(\lambda_{i+1}) \le B - (\delta + \gamma)\epsilon$. -/
theorem hsgd_sublevel_contraction_of_logb {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ ε : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ} (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hδγ : 0 < δ + γ) (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hB : σSq / (2 * μ) < B) (hε₁ : ε < (B - σSq / (2 * μ)) / (δ + γ))
    (hk : Nat.ceil (Real.logb (1 - α * μ)
      (1 - (2 * μ * (δ + γ) * ε + σSq) / (2 * μ * B))) ≤ k)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      B - (δ + γ) * ε :=
  hsgd_sublevel_contraction_of_logb_of_step (hlam (i + 1) le_rfl) hsmooth hσ hμ hδγ hα₀ hαL
    hαμ_lt hB hε₁ hk
    ((hsgdIter_memLp_and_stepBoundedVariance α k (i + 1) hlam hsmooth hw₀_meas hw₀_L2
      (fun j hj s hs ↦ hξ_meas j (Nat.lt_succ_iff.mp hj) s hs)
      (fun j hj ↦ hg_meas j (Nat.lt_succ_iff.mp hj))
      hξ_indep hw₀_indep (fun j hj s hs ↦ hbv j (Nat.lt_succ_iff.mp hj) s hs)).2.2.1
      i (Nat.lt_succ_self i))
    hpl hgap_i

end OracleForm

end Lemma39

end Papers.arxiv_2011_10298

end
