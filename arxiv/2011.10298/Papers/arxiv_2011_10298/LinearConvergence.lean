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

public import Papers.arxiv_2011_10298.LinearConvergenceStep

/-!
# Theorem 3.11: Global Linear Convergence Rate of Homotopy-SGD

Formalization of Section 3.4 and Appendix H of
*Convergence Analysis of Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`,
`iclr2021_conference.tex`), deriving step bounded variance and objective integrability directly
from Assumption 3.5 (`HasBoundedGradVariance`), noise independence (`IndepFun` /
`iIndepFun`), and $L$-smoothness (`HasParamLipschitzGrad`):

- `hsgd_linear_convergence_step`, `hsgd_linear_convergence`,
  `hsgd_linear_convergence_schedule`, and `hsgd_linear_convergence_of_branch_one`: inductive global
  linear convergence bound $\phi_{w_i}(\lambda_i) \le \tilde{\rho}^i \varepsilon_0 +
  \frac{\sigma^2}{2\mu} \sum_{j=0}^{i-1} \tilde{\rho}^j$ under the corrected upper bound
  $\tilde{\rho} \le 1 - \frac{\sigma^2}{2\mu B}$ (derived at Appendix H line 898; see
  `## Formalization Notes` in `README.md` for the open-interval reversal
  $\tilde{\rho} \in (1 - \frac{\sigma^2}{2\mu B}, 1)$ in the theorem statement) and
  $\eta \ge -\ln(C_{\tilde{\rho}} \tilde{\rho})$.
- `hsgd_linear_convergence_geometric_limit`: corollary showing
  $\phi_{w_n}(\lambda_n) \le \tilde{\rho}^n \varepsilon_0 +
  \frac{\sigma^2}{2\mu(1 - \tilde{\rho})} \le r$ and $\tilde{\rho} \le 1 - \frac{\sigma^2}{2\mu B}$.

## Main declarations

- `Papers.arxiv_2011_10298.hsgd_linear_convergence_step`,
  `Papers.arxiv_2011_10298.hsgd_linear_convergence`,
  `Papers.arxiv_2011_10298.hsgd_linear_convergence_schedule`,
  `Papers.arxiv_2011_10298.hsgd_linear_convergence_of_branch_one`,
  `Papers.arxiv_2011_10298.hsgd_linear_convergence_geometric_limit`.

## Source correspondence

- `\label{theorem_lin_conv}`, `\label{th:app_lc}` (`iclr2021_conference.tex:347-362, 818-911`):
  `hsgd_linear_convergence_step`, `hsgd_linear_convergence`,
  `hsgd_linear_convergence_schedule`, `hsgd_linear_convergence_of_branch_one`,
  `hsgd_linear_convergence_geometric_limit`.

## Formalization notes

Theorem 3.11 / Theorem H.1 contains typographical reversals and an indexing mismatch in its
statement (compare `iclr2021_conference.tex:348, 358` with the proof at lines 878, 898, 909):
(i) the interval $\tilde{\rho} \in (1 - \frac{\sigma^2}{2\mu B}, 1)$ contradicts the derived bound
$\tilde{\rho} \le 1 - \frac{\sigma^2}{2\mu B}$ whenever $\sigma^2 > 0$; (ii) the decay exponent
condition $\eta \ge \ln(C_{\tilde{\rho}}\tilde{\rho})$ omits a minus sign (line 909 proves
$\eta \ge -\ln(C_{\tilde{\rho}}\tilde{\rho})$); (iii) in the second branch of $C_{\tilde{\rho}}$
where $C_{\tilde{\rho}} < 1$, $\Delta\lambda_{i+1} \le e^{-\eta i}$ fails at $i = 0$ (where
$e^0 = 1 > C_{\tilde{\rho}}$), whereas shifting to $e^{-\eta(i+1)}$ (or staying in the first
branch $C_{\tilde{\rho}} = 1$) covers all $i \ge 0$. Compiling counterexamples live in
`Papers/arxiv_2011_10298/Counterexamples.lean` and are documented under `## Formalization Notes`
in `Papers/arxiv_2011_10298/README.md`. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section Theorem311

section OracleForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Theorem 3.11 / Theorem H.1 (`\label{theorem_lin_conv}`,
Single Inductive Step)**:
under `HasParamLipschitzGrad`, `HasBoundedGradVariance` with independent $w_0 \in L^2(P)$
and $(\xi_s^j)$, and `HasExpectedPL`, if $\phi_{w_i}(\lambda_i) \le \tilde{\rho}^i
\varepsilon_0 + \frac{\sigma^2}{2\mu}\sum_{j=0}^{i-1}\tilde{\rho}^j$ and
$\phi_{w_i}(\lambda_i) \le r$, then $\phi_{w_{i+1}}(\lambda_{i+1}) \le \tilde{\rho}^{i+1}
\varepsilon_0 + \frac{\sigma^2}{2\mu}\sum_{j=0}^i\tilde{\rho}^j$. -/
theorem hsgd_linear_convergence_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ρTilde : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_le : (1 - α * μ) ^ k ≤ ρTilde) (hρTilde_pos : 0 < ρTilde)
    (hstep_eps₁ : ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ)
    (hstep_lin : ‖lam (i + 1) - lam i‖ ≤
      ((ρTilde - (1 - α * μ) ^ k) / (1 - α * μ) ^ k) *
        (expectedGap P f fStar w₀ (lam 0) / (δ + γ)) * ρTilde ^ i)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_r : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r)
    (hgap_ih : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
      ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
        (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      ρTilde ^ (i + 1) * expectedGap P f fStar w₀ (lam 0) +
        (σSq / (2 * μ)) * ∑ j ∈ Finset.range (i + 1), ρTilde ^ j := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k (i + 1) hlam hsmooth hw₀_meas hw₀_L2
    (fun j hj s hs ↦ hξ_meas j (Nat.lt_succ_iff.mp hj) s hs)
    (fun j hj ↦ hg_meas j (Nat.lt_succ_iff.mp hj))
    hξ_indep hw₀_indep (fun j hj s hs ↦ hbv j (Nat.lt_succ_iff.mp hj) s hs)
  exact hsgd_linear_convergence_step_of_step (hlam i (Nat.le_succ i)) (hlam (i + 1) le_rfl)
    hreg₁ hreg₂ hsmooth hσ hμ hα₀ hαL hαμ_lt hρ_pow_le hρTilde_pos hstep_eps₁ hstep_lin
    (hbridge.2.2.2.1 i (Nat.le_succ i)) (hbridge.2.2.2.2 i (Nat.lt_succ_self i))
    (hbridge.2.2.1 i (Nat.lt_succ_self i)) hpl hgap_r hgap_ih

/-- **Theorem 3.11 / Theorem H.1 (`\label{theorem_lin_conv}`, Shifted Decay Induction)**:
under `IsParamLipschitz`, `IsOptValLipschitz`, `HasParamLipschitzGrad`,
`HasBoundedGradVariance` with independent $w_0 \in L^2(P)$ and $(\xi_s^i)$, and
`HasExpectedPL`, assuming $\frac{\sigma^2}{2\mu(1 - \tilde{\rho})} \le r$ (with
$r \le B$ automatically implied whenever $n \ge 1$ by `0 ≤ ‖λ₁ - λ₀‖ ≤ ε₁`, yielding
$\tilde{\rho} \le 1 - \frac{\sigma^2}{2\mu B}$; see `hsgd_linear_convergence_geometric_limit`),
for $0 < \rho < 1$, $\rho^k < \tilde{\rho} < 1$, $\varepsilon_0 = \phi_{w_0}(\lambda_0) > 0$,
$\eta \ge -\ln(C_{\tilde{\rho}} \tilde{\rho})$, and $\|\lambda_{i+1} - \lambda_i\| \le
\min(e^{-\eta(i+1)}, \epsilon_1)$, every stage $i \le n$ satisfies $\phi_{w_i}(\lambda_i) \le r$
and
$$\phi_{w_i}(\lambda_i) \le \tilde{\rho}^i \varepsilon_0 +
\frac{\sigma^2}{2\mu} \sum_{j=0}^{i-1} \tilde{\rho}^j.$$ -/
theorem hsgd_linear_convergence {P : Measure Ω} [IsProbabilityMeasure P]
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
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r ∧
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k n hlam hsmooth hw₀_meas hw₀_L2
    hξ_meas hg_meas hξ_indep hw₀_indep hbv
  exact hsgd_linear_convergence_of_step hlam hreg₁ hreg₂ hsmooth hσ hμ hr_low hα₀ hαL hαμ_lt
    hρ_pow_lt hρTilde_lt hε₀_pos hη hdist_eps₁ hdist_exp hbridge.2.2.2.1 hbridge.2.2.2.2
    hbridge.2.2.1 hpl hgap₀

/-- **Theorem 3.11 / Theorem H.1 (Algorithm 1 `IsHomotopySchedule` Specialization)**:
under a valid homotopy schedule `IsHomotopySchedule n h` with step increments obeying
$h(m) \le \min(e^{-\eta m}, \epsilon_1)$ for all $m \in \{1, \dots, n\}$,
`HasBoundedGradVariance`, and independent $w_0 \in L^2(P)$ and $(\xi_s^i)$, H-SGD along
`homotopyScalarSeq h` attains the global linear convergence rate to the $\sigma^2/(2\mu)$
neighborhood up to $\lambda_n = 1$. -/
theorem hsgd_linear_convergence_schedule {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin 1) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin 1) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin 1) → E} {fStar : EuclideanSpace ℝ (Fin 1) → ℝ}
    {L σSq B μ α δ γ r ρTilde η : ℝ} {h : ℕ → ℝ} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hsched : IsHomotopySchedule n h)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ * (1 - ρTilde)) ≤ r)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_lt : (1 - α * μ) ^ k < ρTilde) (hρTilde_lt : ρTilde < 1)
    (hε₀_pos : 0 < expectedGap P f fStar w₀ 0)
    (hη : -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P f fStar w₀ 0) k * ρTilde) ≤ η)
    (hstep_eps₁ : ∀ m ∈ Finset.Icc 1 n, h m ≤ trackingEps₁ B r δ γ)
    (hstep_exp : ∀ m ∈ Finset.Icc 1 n, h m ≤ Real.exp (-η * (m : ℝ)))
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n,
      StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (homotopyScalarSeq h (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k,
      HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k (homotopyScalarSeq h) w₀ ξ i s) (homotopyScalarSeq h (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ 0 ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k (homotopyScalarSeq h) w₀ ξ i)
        (homotopyScalarSeq h i) ≤ r ∧
      expectedGap P f fStar (hsgdIter g α k (homotopyScalarSeq h) w₀ ξ i)
        (homotopyScalarSeq h i) ≤
        ρTilde ^ i * expectedGap P f fStar w₀ 0 +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j := by
  have hε₀' : 0 < expectedGap P f fStar w₀ (homotopyScalarSeq h 0) := by
    simpa only [homotopyScalarSeq_zero] using hε₀_pos
  have hη' : -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P f fStar w₀ (homotopyScalarSeq h 0)) k * ρTilde) ≤ η := by
    simpa only [homotopyScalarSeq_zero] using hη
  have hgap₀' : expectedGap P f fStar w₀ (homotopyScalarSeq h 0) ≤ r := by
    simpa only [homotopyScalarSeq_zero] using hgap₀
  simpa only [homotopyScalarSeq_zero] using
    hsgd_linear_convergence (fun _ hi ↦ homotopyScalarSeq_mem_unitCube hsched hi) hreg₁ hreg₂
      hsmooth hσ hμ hr_low hα₀ hαL hαμ_lt hρ_pow_lt hρTilde_lt hε₀' hη'
      (fun i hi ↦ (norm_homotopyScalarSeq_succ_sub hsched hi).symm ▸
        hstep_eps₁ (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi⟩))
      (fun i hi ↦ by
        rw [norm_homotopyScalarSeq_succ_sub hsched hi]
        exact hstep_exp (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi⟩))
      hw₀_meas hw₀_L2 hξ_meas hg_meas hξ_indep hw₀_indep hbv hpl hgap₀'

/-- **Theorem 3.11 / Theorem H.1 (`\label{theorem_lin_conv}`, Unshifted `e^{-\eta i}` Form
for $C_{\tilde{\rho}} = 1$)**:
when $k$ satisfies the first branch $k \ge \log_\rho(\tilde{\rho}) - \log_\rho(1 +
\frac{\delta+\gamma}{\varepsilon_0})$, $C_{\tilde{\rho}} = 1$ and the paper schedule
$\|\lambda_{i+1} - \lambda_i\| \le \min(e^{-\eta i}, \epsilon_1)$ with
$\eta \ge -\ln(\tilde{\rho})$ yields the linear convergence bound for all $i \le n$ (including
$i = 0$). As in `hsgd_linear_convergence`, $r \le B$ is implied automatically whenever $n \ge 1$
via `0 ≤ ‖λ₁ - λ₀‖ ≤ ε₁`. -/
theorem hsgd_linear_convergence_of_branch_one {P : Measure Ω} [IsProbabilityMeasure P]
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
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ∀ i ≤ n,
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r ∧
      expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
        ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k n hlam hsmooth hw₀_meas hw₀_L2
    hξ_meas hg_meas hξ_indep hw₀_indep hbv
  exact hsgd_linear_convergence_of_branch_one_of_step hlam hreg₁ hreg₂ hsmooth hσ hμ hr_low hα₀
    hαL hαμ_lt hρ_pow_lt hρTilde_lt hε₀_pos hbr hη hdist_eps₁ hdist_exp hbridge.2.2.2.1
    hbridge.2.2.2.2 hbridge.2.2.1 hpl hgap₀

/-- **Theorem 3.11 / Theorem H.1 (`\label{theorem_lin_conv}`, Geometric Neighborhood Limit
Corollary, `iclr2021_conference.tex:887-899`)**:
under the hypotheses of `hsgd_linear_convergence` together with $r \le B$, the geometric series
bound also implies the uniform asymptotic neighborhood bound
$\phi_{w_i}(\lambda_i) \le \tilde{\rho}^i \varepsilon_0 + \frac{\sigma^2}{2\mu(1-\tilde{\rho})}
\le r$ for all $i \le n$, showing in particular that
$\tilde{\rho} \le 1 - \frac{\sigma^2}{2\mu B}$. -/
theorem hsgd_linear_convergence_geometric_limit {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α δ γ r ρTilde η : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k n : ℕ}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube z)
    (hreg₁ : IsParamLipschitz f δ) (hreg₂ : IsOptValLipschitz fStar γ)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hr_low : σSq / (2 * μ * (1 - ρTilde)) ≤ r) (hrB : r ≤ B)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ_lt : α * μ < 1)
    (hρ_pow_lt : (1 - α * μ) ^ k < ρTilde) (hρTilde_lt : ρTilde < 1)
    (hε₀_pos : 0 < expectedGap P f fStar w₀ (lam 0))
    (hη : -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P f fStar w₀ (lam 0)) k * ρTilde) ≤ η)
    (hdist_eps₁ : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ)
    (hdist_exp : ∀ i < n, ‖lam (i + 1) - lam i‖ ≤ Real.exp (-η * ((i + 1 : ℕ) : ℝ)))
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s))
    (hg_meas : ∀ i < n, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (i + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq)
    (hpl : ∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap₀ : expectedGap P f fStar w₀ (lam 0) ≤ r) :
    ρTilde ≤ 1 - σSq / (2 * μ * B) ∧
    ∀ i ≤ n, expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
      ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) + σSq / (2 * μ * (1 - ρTilde)) := by
  have hconv := hsgd_linear_convergence hlam hreg₁ hreg₂ hsmooth hσ hμ hr_low hα₀ hαL hαμ_lt
    hρ_pow_lt hρTilde_lt hε₀_pos hη hdist_eps₁ hdist_exp hw₀_meas hw₀_L2 hξ_meas hg_meas
    hξ_indep hw₀_indep hbv hpl hgap₀
  have h1mρ : 0 < 1 - ρTilde := sub_pos.mpr hρTilde_lt
  have hρTilde_pos : 0 < ρTilde := (pow_pos (sub_pos.mpr hαμ_lt) k).trans hρ_pow_lt
  have hB_pos : 0 < B := hε₀_pos.trans_le (hgap₀.trans hrB)
  have hrate : ρTilde ≤ 1 - σSq / (2 * μ * B) := by
    have hσB : σSq / (2 * μ * (1 - ρTilde)) ≤ B := hr_low.trans hrB
    have hmul : σSq ≤ B * (2 * μ * (1 - ρTilde)) :=
      (div_le_iff₀ (mul_pos (mul_pos two_pos hμ) h1mρ)).mp hσB
    have hdiv : σSq / (2 * μ * B) ≤ 1 - ρTilde := by
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos hμ) hB_pos)]
      linarith
    linarith
  refine ⟨hrate, fun i hi ↦ ?_⟩
  have hi_le := (hconv i hi).2
  have hsum_le : ∑ j ∈ Finset.range i, ρTilde ^ j ≤ 1 / (1 - ρTilde) := by
    rw [sum_range_geom_eq hρTilde_lt.ne i]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρTilde_pos.le i]) h1mρ.le
  have htail : (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j ≤
      σSq / (2 * μ * (1 - ρTilde)) := by
    calc (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j
        ≤ (σSq / (2 * μ)) * (1 / (1 - ρTilde)) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hσ (mul_pos two_pos hμ).le)
      _ = σSq / (2 * μ * (1 - ρTilde)) := by field_simp [hμ.ne', h1mρ.ne']
  linarith

end OracleForm

end Theorem311

end Papers.arxiv_2011_10298

end
