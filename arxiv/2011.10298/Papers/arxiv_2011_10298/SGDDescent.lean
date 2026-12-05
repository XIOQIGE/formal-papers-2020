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

public import Papers.arxiv_2011_10298.StochasticOracle

/-!
# One-Step Smooth SGD Descent and Proposition 3.7 (Invariant Sublevel Sets)

Formalization of one-step smooth stochastic gradient descent bounds and Proposition 3.7 /
Proposition D.1 from Section 3.2 and Appendix D of
*Convergence Analysis of Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`,
`iclr2021_conference.tex`), deriving step expectation bounds directly from Assumption 3.5
(`HasBoundedGradVariance`), noise independence (`IndepFun` / `iIndepFun`), and
$L$-smoothness (`HasParamLipschitzGrad`) via `Papers.arxiv_2011_10298.StochasticOracle`:

1. **One-step smooth stochastic descent**:
   - `sgdStep_expected_decrease_le` (and step helper `sgdStep_expected_decrease_le_of_step`):
     under $L$-smoothness, Assumption 3.5 (`HasBoundedGradVariance`), and $w \perp_P \xi$,
     a single SGD step with $0 \le \alpha \le 1 / L$ satisfies
     $\mathbb{E}[f(w_{t+1}, \lambda)] \le \mathbb{E}[f(w_t, \lambda)] -
     \frac{\alpha}{2} \mathbb{E}[\|\nabla_w f(w_t, \lambda)\|^2] + \frac{L \alpha^2 \sigma^2}{2}$.
   - `sgdStep_expectedGap_decrease_le` (and `sgdStep_expectedGap_decrease_le_of_step`):
     combining with `HasExpectedPL`, when $\phi_{w_t}(\lambda) \le B$ and
     $0 \le \alpha \le 1 / L$,
     $\phi_{w_{t+1}}(\lambda) \le (1 - \alpha \mu)\phi_{w_t}(\lambda) +
     \frac{L \alpha^2 \sigma^2}{2}$.
   - `mu_le_L_of_expectedPL`: whenever $f^*(\lambda) \le f(w, \lambda)$ everywhere and
     $0 < \phi_v(\lambda) \le B$, $L$-smoothness and `HasExpectedPL` imply $\mu \le L$.
2. **Proposition 3.7 / Proposition D.1**:
   - `sgd_invariant_sublevel_step`, `sgd_invariant_sublevel_step_of_gap_pos`,
     `sgd_invariant_sublevel_iter`, and `hsgd_inner_invariant_sublevel` (with `*_of_step`
     helpers): invariant sublevel preservation $\phi_{w_t}(\lambda) \le B \implies
     \phi_{w_{t+1}}(\lambda) \le B$ under $0 < \alpha \le 1 / L$ and $\alpha \mu \le 1$.

## Main declarations

- `Papers.arxiv_2011_10298.sgdStep_expected_decrease_le`,
  `Papers.arxiv_2011_10298.sgdStep_expectedGap_decrease_le`,
  `Papers.arxiv_2011_10298.mu_le_L_of_expectedPL`.
- `Papers.arxiv_2011_10298.sgd_invariant_sublevel_step`,
  `Papers.arxiv_2011_10298.sgd_invariant_sublevel_step_of_gap_pos`,
  `Papers.arxiv_2011_10298.sgd_invariant_sublevel_iter`,
  `Papers.arxiv_2011_10298.hsgd_inner_invariant_sublevel`.

## Source correspondence

- `\label{eq:ineq_PL}`, `\label{app_prop_1}`
  (`iclr2021_conference.tex:291-293, 604-631`): `sgdStep_expected_decrease_le`,
  `sgdStep_expectedGap_decrease_le`, `sgd_invariant_sublevel_step`,
  `sgd_invariant_sublevel_iter`, `hsgd_inner_invariant_sublevel`.

## Formalization notes

Literal Proposition 3.7 / Proposition D.1 (`\label{prop_1}`,
`iclr2021_conference.tex:291-293, 604-630`) omits the condition $\alpha \mu \le 1$: when
Assumption 3.6 (`HasExpectedPL`) holds only along the iterate trajectory and the initial gap
vanishes ($\phi_{w_0}(\lambda_i) = 0$, i.e., `expectedGap = 0`), $\mu > L$ is permitted,
violating sublevel invariance after one noisy step (disproved by
`Papers.arxiv_2011_10298.erratum_prop37_missing_alpha_mu_le_one` in
`Papers/arxiv_2011_10298/Counterexamples.lean`; see `## Formalization Notes` in
`Papers/arxiv_2011_10298/README.md`). In this module, `sgd_invariant_sublevel_step`,
`sgd_invariant_sublevel_iter`, and `hsgd_inner_invariant_sublevel` include the repaired hypothesis
$\alpha \mu \le 1$, while `sgd_invariant_sublevel_step_of_gap_pos` derives $\alpha \mu \le 1$
automatically when $f^*(\lambda) \le f(w, \lambda)$ globally and $0 < \phi_w(\lambda) \le B$. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section OneStepSGD

section StepForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-step expected smoothness descent (step-variance form, Appendices D–E)**:
under `HasParamLipschitzGrad` and `HasStepBoundedVariance` at parameter
$\lambda \in [0, 1]^z$, for any step-size $0 \le \alpha \le \frac{1}{L}$,
$$\mathbb{E}[f(w - \alpha g(w, \xi, \lambda), \lambda)] \le
\mathbb{E}[f(w, \lambda)] - \frac{\alpha}{2}\mathbb{E}[\|\nabla_w f(w, \lambda)\|^2] +
\frac{L \alpha^2 \sigma^2}{2}.$$ -/
theorem sgdStep_expected_decrease_le_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {L σSq α : ℝ}
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 ≤ α) (hαL : α ≤ 1 / L)
    {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasStepBoundedVariance P f gradF g α lam w ξ σSq) :
    ∫ ω, f (sgdStep g α lam (w ω) (ξ ω)) lam ∂P ≤
      (∫ ω, f (w ω) lam ∂P) - (α / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) +
        L * α ^ 2 * σSq / 2 := by
  have hLip := hsmooth.2 lam hlam
  obtain ⟨hσ, hf_int, hf1_int, hgg_int, hgrad_sq_int, hg_sq_int, hinner_eq, hnorm_sq_le⟩ := hbv
  let rhs : Ω → ℝ := fun ω ↦
    f (w ω) lam - α * ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫ +
      (L * α ^ 2 / 2) * ‖g (w ω) (ξ ω) lam‖ ^ 2
  have hrhs_int : Integrable rhs P :=
    (hf_int.sub (hgg_int.const_mul α)).add (hg_sq_int.const_mul (L * α ^ 2 / 2))
  have hpt : ∀ ω : Ω, f (sgdStep g α lam (w ω) (ξ ω)) lam ≤ rhs ω := by
    intro ω
    have hdesc := hLip.apply_le_add_inner_add_div_norm_sq (w ω) (sgdStep g α lam (w ω) (ξ ω))
    have hdiff : sgdStep g α lam (w ω) (ξ ω) - w ω = -(α • g (w ω) (ξ ω) lam) := by
      simp [sgdStep_apply, sub_sub_cancel_left]
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hα₀, mul_pow] at hdesc
    dsimp only [rhs]
    linarith
  have hint_mono : ∫ ω, f (sgdStep g α lam (w ω) (ξ ω)) lam ∂P ≤ ∫ ω, rhs ω ∂P :=
    integral_mono hf1_int hrhs_int hpt
  have hrhs_eq : ∫ ω, rhs ω ∂P =
      (∫ ω, f (w ω) lam ∂P) - α * (∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫ ∂P) +
        (L * α ^ 2 / 2) * (∫ ω, ‖g (w ω) (ξ ω) lam‖ ^ 2 ∂P) := by
    dsimp only [rhs]
    rw [integral_add
        (f := fun ω ↦ f (w ω) lam - α * ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫)
        (g := fun ω ↦ (L * α ^ 2 / 2) * ‖g (w ω) (ξ ω) lam‖ ^ 2)
        (hf_int.sub (hgg_int.const_mul α)) (hg_sq_int.const_mul (L * α ^ 2 / 2)),
      integral_sub (f := fun ω ↦ f (w ω) lam)
        (g := fun ω ↦ α * ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫)
        hf_int (hgg_int.const_mul α),
      integral_const_mul, integral_const_mul]
  rw [hrhs_eq, hinner_eq] at hint_mono
  have hcoeff_nn : 0 ≤ L * α ^ 2 / 2 := mul_nonneg (mul_nonneg hsmooth.1.le (sq_nonneg α))
    (by norm_num)
  have hquad_le : (L * α ^ 2 / 2) * (∫ ω, ‖g (w ω) (ξ ω) lam‖ ^ 2 ∂P) ≤
      (L * α ^ 2 / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) + L * α ^ 2 * σSq / 2 := by
    nlinarith
  have hgrad_nn : 0 ≤ ∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P :=
    integral_nonneg (fun ω ↦ sq_nonneg _)
  have hLα : L * α ≤ 1 := by
    calc L * α ≤ L * (1 / L) := mul_le_mul_of_nonneg_left hαL hsmooth.1.le
      _ = 1 := mul_one_div_cancel hsmooth.1.ne'
  have hquad_coeff : -α + L * α ^ 2 / 2 ≤ -(α / 2) := by
    have h1 : L * α ^ 2 ≤ α := by
      calc L * α ^ 2 = (L * α) * α := by ring
        _ ≤ 1 * α := mul_le_mul_of_nonneg_right hLα hα₀
        _ = α := one_mul α
    linarith
  calc ∫ ω, f (sgdStep g α lam (w ω) (ξ ω)) lam ∂P
      ≤ (∫ ω, f (w ω) lam ∂P) - α * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) +
          ((L * α ^ 2 / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) + L * α ^ 2 * σSq / 2) := by
        linarith
    _ = (∫ ω, f (w ω) lam ∂P) + (-α + L * α ^ 2 / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) +
          L * α ^ 2 * σSq / 2 := by ring
    _ ≤ (∫ ω, f (w ω) lam ∂P) + (-(α / 2)) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) +
          L * α ^ 2 * σSq / 2 := by
        linarith [mul_le_mul_of_nonneg_right hquad_coeff hgrad_nn]
    _ = (∫ ω, f (w ω) lam ∂P) - (α / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) +
          L * α ^ 2 * σSq / 2 := by ring

/-- **One-step expected optimality gap descent (step-variance form)**:
under `HasParamLipschitzGrad`, `HasStepBoundedVariance`, and `HasExpectedPL`, if
$\phi_{w}(\lambda) \le B$ and $0 \le \alpha \le 1 / L$, then
$$\phi_{w'}(\lambda) \le (1 - \alpha \mu)\phi_w(\lambda) + \frac{L \alpha^2 \sigma^2}{2}.$$ -/
theorem sgdStep_expectedGap_decrease_le_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 ≤ α) (hαL : α ≤ 1 / L)
    {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasStepBoundedVariance P f gradF g α lam w ξ σSq)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq w lam)
    (hgap : expectedGap P f fStar w lam ≤ B) :
    expectedGap P f fStar (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) lam ≤
      (1 - α * μ) * expectedGap P f fStar w lam + L * α ^ 2 * σSq / 2 := by
  have hdec := sgdStep_expected_decrease_le_of_step hlam hsmooth hα₀ hαL hbv
  have hgrad_ge := hpl.2.2 hgap
  have hmul : (α / 2) * (2 * μ * expectedGap P f fStar w lam) ≤
      (α / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) :=
    mul_le_mul_of_nonneg_left hgrad_ge (div_nonneg hα₀ zero_le_two)
  simp only [expectedGap_apply] at hmul ⊢
  linarith

/-- **Automatic PL–smoothness compatibility ($\mu \le L$)**:
if $w \mapsto f(w, \lambda)$ has $L$-Lipschitz gradient and is globally bounded below by
$f^*(\lambda)$ (`∀ w, fStar lam ≤ f w lam`), then any distribution $v$ satisfying
`HasExpectedPL` with strictly positive expected gap $0 < \phi_v(\lambda) \le B$ forces
$\mu \le L$. -/
theorem mu_le_L_of_expectedPL {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {fStar : EuclideanSpace ℝ (Fin z) → ℝ} {L σSq B μ : ℝ}
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L)
    (hmin : ∀ w : E, fStar lam ≤ f w lam)
    {v : Ω → E} (hf_int : Integrable (fun ω ↦ f (v ω) lam) P)
    (hgrad_int : Integrable (fun ω ↦ ‖gradF (v ω) lam‖ ^ 2) P)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq v lam)
    (hgap_pos : 0 < expectedGap P f fStar v lam)
    (hgap_le : expectedGap P f fStar v lam ≤ B) :
    μ ≤ L := by
  have hLip := hsmooth.2 lam hlam
  have hpt : ∀ ω : Ω, ‖gradF (v ω) lam‖ ^ 2 ≤ 2 * L * (f (v ω) lam - fStar lam) := by
    intro ω
    have hdesc := hLip.apply_le_add_inner_add_div_norm_sq (v ω)
      (v ω - (1 / L) • gradF (v ω) lam)
    have hdiff : (v ω - (1 / L) • gradF (v ω) lam) - v ω = -((1 / L) • gradF (v ω) lam) := by
      abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hsmooth.1.le)] at hdesc
    have hfstar : fStar lam ≤ f (v ω - (1 / L) • gradF (v ω) lam) lam := hmin _
    have hsimp : -(1 / L * ‖gradF (v ω) lam‖ ^ 2) +
        L / 2 * (1 / L * ‖gradF (v ω) lam‖) ^ 2 =
        -(1 / (2 * L)) * ‖gradF (v ω) lam‖ ^ 2 := by
      field_simp [hsmooth.1.ne']
      ring
    have hsub : 1 / (2 * L) * ‖gradF (v ω) lam‖ ^ 2 ≤ f (v ω) lam - fStar lam := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (mul_nonneg zero_le_two hsmooth.1.le)
    calc ‖gradF (v ω) lam‖ ^ 2
        = (2 * L) * (1 / (2 * L) * ‖gradF (v ω) lam‖ ^ 2) := by
          field_simp [hsmooth.1.ne']
      _ ≤ 2 * L * (f (v ω) lam - fStar lam) := hmul
  have hint : ∫ ω, ‖gradF (v ω) lam‖ ^ 2 ∂P ≤
      ∫ ω, 2 * L * (f (v ω) lam - fStar lam) ∂P :=
    integral_mono hgrad_int ((hf_int.sub (integrable_const (fStar lam))).const_mul (2 * L)) hpt
  rw [integral_const_mul, integral_sub hf_int (integrable_const (fStar lam)),
    integral_const, probReal_univ, one_smul] at hint
  have hpl_ge := hpl.2.2 hgap_le
  simp only [expectedGap_apply] at hgap_pos hpl_ge
  nlinarith

end StepForm

section OracleForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **One-step expected smoothness descent (Appendices D–E, `iclr2021_conference.tex:612-621`)**:
under `HasParamLipschitzGrad`, Assumption 3.5 (`HasBoundedGradVariance`) on the law of
$\xi$, and independence $w \perp_P \xi$ with $w \in L^2(P)$, for any $0 \le \alpha \le \frac{1}{L}$,
$$\mathbb{E}[f(w - \alpha g(w, \xi, \lambda), \lambda)] \le
\mathbb{E}[f(w, \lambda)] - \frac{\alpha}{2}\mathbb{E}[\|\nabla_w f(w, \lambda)\|^2] +
\frac{L \alpha^2 \sigma^2}{2}.$$ -/
theorem sgdStep_expected_decrease_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {L σSq α : ℝ}
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 ≤ α) (hαL : α ≤ 1 / L)
    {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hw_L2 : MemLp w 2 P) (hξ_aem : AEMeasurable ξ P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ)))
    (hindep : w ⟂ᵢ[P] ξ) :
    ∫ ω, f (sgdStep g α lam (w ω) (ξ ω)) lam ∂P ≤
      (∫ ω, f (w ω) lam ∂P) - (α / 2) * (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) +
        L * α ^ 2 * σSq / 2 :=
  sgdStep_expected_decrease_le_of_step hlam hsmooth hα₀ hαL
    (hasStepBoundedVariance_of_indepFun α hlam (hsmooth.2 lam hlam) hbv
      hw_L2 hξ_aem hg_aesm hindep)

/-- **One-step expected optimality gap descent (Inequality `\label{eq:ineq_PL}`, Appendix D/E)**:
under `HasParamLipschitzGrad`, Assumption 3.5 (`HasBoundedGradVariance`) with
$w \perp_P \xi$ and $w \in L^2(P)$, and `HasExpectedPL`, if $\phi_w(\lambda) \le B$ and
$0 \le \alpha \le 1 / L$, then
$$\phi_{w'}(\lambda) \le (1 - \alpha \mu)\phi_w(\lambda) + \frac{L \alpha^2 \sigma^2}{2}.$$ -/
theorem sgdStep_expectedGap_decrease_le {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 ≤ α) (hαL : α ≤ 1 / L)
    {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hw_L2 : MemLp w 2 P) (hξ_aem : AEMeasurable ξ P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ)))
    (hindep : w ⟂ᵢ[P] ξ)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq w lam)
    (hgap : expectedGap P f fStar w lam ≤ B) :
    expectedGap P f fStar (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) lam ≤
      (1 - α * μ) * expectedGap P f fStar w lam + L * α ^ 2 * σSq / 2 :=
  sgdStep_expectedGap_decrease_le_of_step hlam hsmooth hα₀ hαL
    (hasStepBoundedVariance_of_indepFun α hlam (hsmooth.2 lam hlam) hbv
      hw_L2 hξ_aem hg_aesm hindep)
    hpl hgap

end OracleForm

end OneStepSGD

section Proposition37

section StepForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 3.7 (step-variance form)**:
one-step invariance of the sublevel set $\phi_w(\lambda) \le B$ under SGD with step-size
$0 < \alpha \le \frac{1}{L}$ and $\alpha \mu \le 1$. -/
theorem sgd_invariant_sublevel_step_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 < α) (hαL : α ≤ 1 / L)
    (hαμ : α * μ ≤ 1) {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasStepBoundedVariance P f gradF g α lam w ξ σSq)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq w lam)
    (hgap : expectedGap P f fStar w lam ≤ B) :
    expectedGap P f fStar (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) lam ≤ B := by
  have hdec := sgdStep_expectedGap_decrease_le_of_step hlam hsmooth hα₀.le hαL hbv hpl hgap
  have hμ : 0 < μ := hpl.1
  have hB : σSq / (2 * μ) < B := hpl.2.1
  have hσ : 0 ≤ σSq := hbv.1
  have hLα : L * α ≤ 1 := by
    calc L * α ≤ L * (1 / L) := mul_le_mul_of_nonneg_left hαL hsmooth.1.le
      _ = 1 := mul_one_div_cancel hsmooth.1.ne'
  have hnoise : L * α ^ 2 * σSq / 2 ≤ α * σSq / 2 := by
    have h1 : L * α ^ 2 ≤ α := by
      calc L * α ^ 2 = (L * α) * α := by ring
        _ ≤ 1 * α := mul_le_mul_of_nonneg_right hLα hα₀.le
        _ = α := one_mul α
    have h2 : L * α ^ 2 * σSq ≤ α * σSq := mul_le_mul_of_nonneg_right h1 hσ
    linarith
  by_cases hge : σSq / (2 * μ) ≤ expectedGap P f fStar w lam
  · have hstep_le : -(α * μ) * expectedGap P f fStar w lam + α * σSq / 2 ≤ 0 := by
      have hmul : α * μ * (σSq / (2 * μ)) ≤ α * μ * expectedGap P f fStar w lam :=
        mul_le_mul_of_nonneg_left hge (mul_nonneg hα₀.le hμ.le)
      have hsimp : α * μ * (σSq / (2 * μ)) = α * σSq / 2 := by
        field_simp [hμ.ne']
      linarith
    have hle_prev : expectedGap P f fStar (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) lam ≤
        expectedGap P f fStar w lam := by
      linarith
    exact hle_prev.trans hgap
  · have hlt : expectedGap P f fStar w lam < σSq / (2 * μ) := lt_of_not_ge hge
    have hrho_nn : 0 ≤ 1 - α * μ := sub_nonneg.mpr hαμ
    have hbound : (1 - α * μ) * expectedGap P f fStar w lam + α * σSq / 2 ≤ σSq / (2 * μ) := by
      have hmul : (1 - α * μ) * expectedGap P f fStar w lam ≤ (1 - α * μ) * (σSq / (2 * μ)) :=
        mul_le_mul_of_nonneg_left hlt.le hrho_nn
      have hident : (1 - α * μ) * (σSq / (2 * μ)) + α * σSq / 2 = σSq / (2 * μ) := by
        field_simp [hμ.ne']; ring
      linarith
    linarith

/-- Multi-step sublevel invariance along `sgdIter` (step-variance form): if
$\phi_{w_0}(\lambda) \le B$ and every step $s < t$ satisfies `HasStepBoundedVariance` and
`HasExpectedPL` with $0 < \alpha \le 1 / L$ and $\alpha \mu \le 1$, then
$\phi_{w_s}(\lambda) \le B$ for all $s \le t$. -/
theorem sgd_invariant_sublevel_iter_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 < α) (hαL : α ≤ 1 / L)
    (hαμ : α * μ ≤ 1) {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (hbv : ∀ s < t, HasStepBoundedVariance P f gradF g α lam
      (sgdIter g α lam w₀ ξ s) (ξ s) σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (sgdIter g α lam w₀ ξ s) lam)
    (hgap₀ : expectedGap P f fStar w₀ lam ≤ B) :
    ∀ s ≤ t, expectedGap P f fStar (sgdIter g α lam w₀ ξ s) lam ≤ B := by
  intro s hs
  induction s with
  | zero => exact hgap₀
  | succ s ih =>
    have hs_lt : s < t := hs
    have ih_s := ih hs_lt.le
    exact sgd_invariant_sublevel_step_of_step hlam hsmooth hα₀ hαL hαμ (hbv s hs_lt)
      (hpl s hs_lt) ih_s

/-- **Proposition 3.7 (step-variance form) on H-SGD inner iterates**:
at homotopy stage `i + 1` with $\lambda_{i+1} \in [0, 1]^z$, if $\phi_{w_{i, t}}(\lambda_{i+1})
\le B$, then $\phi_{w_{i, t+1}}(\lambda_{i+1}) \le B$. -/
theorem hsgd_inner_invariant_sublevel_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i t : ℕ} (hlam : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 < α) (hαL : α ≤ 1 / L)
    (hαμ : α * μ ≤ 1)
    (hbv : HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i t) (ξ i t) σSq)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i t) (lam (i + 1)))
    (hgap : expectedGap P f fStar (hsgdInnerIter g α k lam w₀ ξ i t) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdInnerIter g α k lam w₀ ξ i (t + 1)) (lam (i + 1)) ≤ B :=
  sgd_invariant_sublevel_step_of_step hlam hsmooth hα₀ hαL hαμ hbv hpl hgap

end StepForm

section OracleForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Proposition 3.7 / Proposition D.1**:
one-step invariance of the sublevel set $\phi_w(\lambda) \le B$ under SGD with step-size
$0 < \alpha \le \frac{1}{L}$, $\alpha \mu \le 1$, Assumption 3.5 (`HasBoundedGradVariance`),
and independence $w \perp_P \xi$ with $w \in L^2(P)$. -/
theorem sgd_invariant_sublevel_step {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 < α) (hαL : α ≤ 1 / L)
    (hαμ : α * μ ≤ 1) {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hw_L2 : MemLp w 2 P) (hξ_aem : AEMeasurable ξ P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ)))
    (hindep : w ⟂ᵢ[P] ξ)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq w lam)
    (hgap : expectedGap P f fStar w lam ≤ B) :
    expectedGap P f fStar (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) lam ≤ B :=
  sgd_invariant_sublevel_step_of_step hlam hsmooth hα₀ hαL hαμ
    (hasStepBoundedVariance_of_indepFun α hlam (hsmooth.2 lam hlam) hbv
      hw_L2 hξ_aem hg_aesm hindep)
    hpl hgap

/-- **Proposition 3.7 (strictly positive gap version without extra $\alpha\mu \le 1$)**:
when $f^*(\lambda) \le f(w, \lambda)$ globally and $0 < \phi_w(\lambda) \le B$,
`mu_le_L_of_expectedPL` automatically yields $\mu \le L$ and hence $\alpha \mu \le 1$, so sublevel
invariance holds directly under `0 < α ≤ 1 / L` and `HasBoundedGradVariance`. -/
theorem sgd_invariant_sublevel_step_of_gap_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hmin : ∀ w : E, fStar lam ≤ f w lam)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) {w : Ω → E} {ξ : Ω → Ξ}
    (hbv : HasBoundedGradVariance (P.map ξ) g gradF σSq)
    (hw_L2 : MemLp w 2 P) (hξ_aem : AEMeasurable ξ P)
    (hg_aesm : AEStronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam)
      ((P.map w).prod (P.map ξ)))
    (hindep : w ⟂ᵢ[P] ξ)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq w lam)
    (hgap_pos : 0 < expectedGap P f fStar w lam)
    (hgap_le : expectedGap P f fStar w lam ≤ B) :
    expectedGap P f fStar (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) lam ≤ B := by
  have hLip := hsmooth.2 lam hlam
  have hf_int := integrable_of_hasLipschitzGrad hLip hw_L2
  have hgrad_int := (memLp_grad_of_hasLipschitzGrad hLip hw_L2).integrable_norm_pow (by norm_num)
  have hμL : μ ≤ L :=
    mu_le_L_of_expectedPL hlam hsmooth hmin hf_int hgrad_int hpl hgap_pos hgap_le
  have hαμ : α * μ ≤ 1 := by
    calc α * μ ≤ (1 / L) * L := mul_le_mul hαL hμL hpl.1.le (div_nonneg zero_le_one hsmooth.1.le)
      _ = 1 := one_div_mul_cancel hsmooth.1.ne'
  exact sgd_invariant_sublevel_step hlam hsmooth hα₀ hαL hαμ hbv hw_L2 hξ_aem hg_aesm hindep
    hpl hgap_le

/-- Multi-step sublevel invariance along `sgdIter`: if $\phi_{w_0}(\lambda) \le B$, $w_0 \in L^2(P)$
is independent of the mutually independent noise variables $(\xi_s)_{s < t}$, each $\xi_s$ obeys
Assumption 3.5 (`HasBoundedGradVariance`), and every step $s < t$ obeys
`HasExpectedPL` with $0 < \alpha \le 1 / L$ and $\alpha \mu \le 1$, then
$\phi_{w_s}(\lambda) \le B$ for all $s \le t$. -/
theorem sgd_invariant_sublevel_iter {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 < α) (hαL : α ≤ 1 / L)
    (hαμ : α * μ ≤ 1) {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ s < t, Measurable (ξ s))
    (hg_meas : StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun s : Fin t ↦ ξ s) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin t) ↦ ξ s ω) P)
    (hbv : ∀ s < t, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (sgdIter g α lam w₀ ξ s) lam)
    (hgap₀ : expectedGap P f fStar w₀ lam ≤ B) :
    ∀ s ≤ t, expectedGap P f fStar (sgdIter g α lam w₀ ξ s) lam ≤ B :=
  sgd_invariant_sublevel_iter_of_step hlam hsmooth hα₀ hαL hαμ
    (sgdIter_memLp_and_stepBoundedVariance α hlam hsmooth hw₀_meas hw₀_L2 hξ_meas hg_meas
      hξ_indep hw₀_indep hbv).2
    hpl hgap₀

/-- **Proposition 3.7 on H-SGD inner iterates**:
at homotopy stage `i + 1` with $(\lambda_j)_{j \le i+1} \subseteq [0, 1]^z$, if $t < k$ and
$\phi_{w_{i, t}}(\lambda_{i+1}) \le B$, then under `HasParamLipschitzGrad`, Assumption 3.5
(`HasBoundedGradVariance`), noise independence, and `HasExpectedPL`,
$\phi_{w_{i, t+1}}(\lambda_{i+1}) \le B$. -/
theorem hsgd_inner_invariant_sublevel {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i t : ℕ}
    (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hα₀ : 0 < α) (hαL : α ≤ 1 / L)
    (hαμ : α * μ ≤ 1) (ht : t < k)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i t) (lam (i + 1)))
    (hgap : expectedGap P f fStar (hsgdInnerIter g α k lam w₀ ξ i t) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdInnerIter g α k lam w₀ ξ i (t + 1)) (lam (i + 1)) ≤ B := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k (i + 1) hlam hsmooth hw₀_meas hw₀_L2
    (fun j hj s hs ↦ hξ_meas j (Nat.lt_succ_iff.mp hj) s hs)
    (fun j hj ↦ hg_meas j (Nat.lt_succ_iff.mp hj))
    hξ_indep hw₀_indep (fun j hj s hs ↦ hbv j (Nat.lt_succ_iff.mp hj) s hs)
  exact hsgd_inner_invariant_sublevel_of_step (hlam (i + 1) le_rfl) hsmooth hα₀ hαL hαμ
    (hbridge.2.2.1 i (Nat.lt_succ_self i) t ht) hpl hgap

end OracleForm

end Proposition37

end Papers.arxiv_2011_10298

end
