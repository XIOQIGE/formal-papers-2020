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

public import Papers.arxiv_2011_10298.SGDDescent

/-!
# Theorem 3.8: Inner-Loop SGD Linear Neighborhood Convergence

Formalization of Theorem 3.8 / Theorem E.1 from Section 3.2 and Appendix E of *Convergence
Analysis of
Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`, `iclr2021_conference.tex`),
deriving step expectation bounds and $L^2$/$L^1$ integrability directly from Assumption 3.5
(`HasBoundedGradVariance`), noise independence (`IndepFun` / `iIndepFun`), and
$L$-smoothness (`HasParamLipschitzGrad`) via `Papers.arxiv_2011_10298.StochasticOracle`:

- `sgd_linear_convergence`, `sgd_linear_convergence_step_invL`,
  `sgd_linear_convergence_of_gap_pos`, `hsgd_inner_linear_convergence`, and
  `hsgd_inner_linear_convergence_at_k` (with `*_of_step` helpers): for
  $0 < \alpha \le 1 / L$ and $\alpha \mu \le 1$, with $\rho = 1 - \alpha \mu$,
  $\phi_{w_t}(\lambda) \le \rho^t \phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu}$ for all
  $t \le k$.

## Main declarations

- `Papers.arxiv_2011_10298.sgd_linear_convergence`,
  `Papers.arxiv_2011_10298.sgd_linear_convergence_step_invL`,
  `Papers.arxiv_2011_10298.sgd_linear_convergence_of_gap_pos`,
  `Papers.arxiv_2011_10298.hsgd_inner_linear_convergence`,
  `Papers.arxiv_2011_10298.hsgd_inner_linear_convergence_at_k`.

## Source correspondence

- `\label{theorem_SGD}`, `\label{eq:convergence_SGD}`
  (`iclr2021_conference.tex:298-305, 633-685`): `sgd_linear_convergence`,
  `sgd_linear_convergence_step_invL`, `hsgd_inner_linear_convergence`,
  `hsgd_inner_linear_convergence_at_k`.

## Formalization notes

Literal Theorem 3.8 / Theorem E.1 (`\label{theorem_SGD}`, `iclr2021_conference.tex:298-305,
634-683`) omits the condition
$\alpha \mu \le 1$ (equivalently $\mu \le L$ at $\alpha = 1 / L$): when Assumption 3.6
(`HasExpectedPL`) holds only along the iterate trajectory and the initial gap vanishes
($\phi_{w_0}(\lambda_i) = 0$, i.e., `expectedGap = 0`), $\mu > L$ is permitted, violating the
convergence bound already at $t = 1$ (disproved by
`Papers.arxiv_2011_10298.erratum_thm38_missing_alpha_mu_le_one` in
`Papers/arxiv_2011_10298/Counterexamples.lean`; see `## Formalization Notes` in
`Papers/arxiv_2011_10298/README.md`). In this module, `sgd_linear_convergence`,
`hsgd_inner_linear_convergence`, and `hsgd_inner_linear_convergence_at_k` include
$\alpha \mu \le 1$ (and `sgd_linear_convergence_step_invL` includes $\mu \le L$), while
`sgd_linear_convergence_of_gap_pos` derives $\alpha \mu \le 1$ automatically when
$f^*(\lambda) \le f(w, \lambda)$ globally, $1 \le t$, and $0 < \phi_{w_0}(\lambda) \le B$. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section Theorem38

private lemma sum_geom_le_inv_one_sub {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, ρ ^ j ≤ 1 / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hid : (1 - ρ) * ∑ j ∈ Finset.range t, ρ ^ j = 1 - ρ ^ t := by
    rw [mul_sum]
    have hdiff : ∀ j ∈ Finset.range t, (1 - ρ) * ρ ^ j = ρ ^ j - ρ ^ (j + 1) := by
      intro j _; ring
    rw [Finset.sum_congr rfl hdiff, Finset.sum_range_sub' (fun j ↦ ρ ^ j) t, pow_zero]
  have hle : (1 - ρ) * ∑ j ∈ Finset.range t, ρ ^ j ≤ 1 := by
    rw [hid]; linarith [pow_nonneg hρ₀ t]
  rw [le_div_iff₀ h1mρ]
  linarith

section StepForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 3.8 / Theorem E.1 (step-variance form)**:
for $\lambda \in [0, 1]^z$, constant step-size $0 < \alpha \le \frac{1}{L}$, contraction rate
$\rho = 1 - \alpha \mu$ with $\alpha \mu \le 1$, $\sigma^2 \ge 0$, $\mu > 0$, initial gap
$\phi_{w_0}(\lambda) \le B$, and $t$ steps of SGD,
$$\phi_{w_t}(\lambda) \le (1 - \alpha \mu)^t \phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu}.$$ -/
theorem sgd_linear_convergence_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (hbv : ∀ s < t, HasStepBoundedVariance P f gradF g α lam
      (sgdIter g α lam w₀ ξ s) (ξ s) σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (sgdIter g α lam w₀ ξ s) lam)
    (hgap₀ : expectedGap P f fStar w₀ lam ≤ B) :
    expectedGap P f fStar (sgdIter g α lam w₀ ξ t) lam ≤
      (1 - α * μ) ^ t * expectedGap P f fStar w₀ lam + σSq / (2 * μ) := by
  have hρ₀ : 0 ≤ 1 - α * μ := sub_nonneg.mpr hαμ
  have hρ₁ : 1 - α * μ < 1 := sub_lt_self 1 (mul_pos hα₀ hμ)
  have hrec : ∀ s ≤ t, expectedGap P f fStar (sgdIter g α lam w₀ ξ s) lam ≤
      (1 - α * μ) ^ s * expectedGap P f fStar w₀ lam +
        (L * α ^ 2 * σSq / 2) * ∑ j ∈ Finset.range s, (1 - α * μ) ^ j := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have hs_lt : s < t := hs
      have hinv := sgd_invariant_sublevel_iter_of_step hlam hsmooth hα₀ hαL hαμ hbv hpl hgap₀ s
        hs_lt.le
      have hstep : expectedGap P f fStar (sgdIter g α lam w₀ ξ (s + 1)) lam ≤
          (1 - α * μ) * expectedGap P f fStar (sgdIter g α lam w₀ ξ s) lam +
            L * α ^ 2 * σSq / 2 :=
        sgdStep_expectedGap_decrease_le_of_step hlam hsmooth hα₀.le hαL (hbv s hs_lt)
          (hpl s hs_lt) hinv
      have ih_s := ih hs_lt.le
      have hmul : (1 - α * μ) * expectedGap P f fStar (sgdIter g α lam w₀ ξ s) lam ≤
          (1 - α * μ) * ((1 - α * μ) ^ s * expectedGap P f fStar w₀ lam +
            (L * α ^ 2 * σSq / 2) * ∑ j ∈ Finset.range s, (1 - α * μ) ^ j) :=
        mul_le_mul_of_nonneg_left ih_s hρ₀
      have hgeom : (1 - α * μ) * ∑ j ∈ Finset.range s, (1 - α * μ) ^ j + 1 =
          ∑ j ∈ Finset.range (s + 1), (1 - α * μ) ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
      have hcalc : (1 - α * μ) * ((1 - α * μ) ^ s * expectedGap P f fStar w₀ lam +
            (L * α ^ 2 * σSq / 2) * ∑ j ∈ Finset.range s, (1 - α * μ) ^ j) +
            L * α ^ 2 * σSq / 2 =
          (1 - α * μ) ^ (s + 1) * expectedGap P f fStar w₀ lam +
            (L * α ^ 2 * σSq / 2) * ∑ j ∈ Finset.range (s + 1), (1 - α * μ) ^ j := by
        rw [← hgeom, pow_succ']
        ring
      linarith
  have hgeom_le := sum_geom_le_inv_one_sub hρ₀ hρ₁ t
  have hcoeff_nn : 0 ≤ L * α ^ 2 * σSq / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hsmooth.1.le (sq_nonneg α)) hσ) zero_le_two
  have hLα : L * α ≤ 1 := by
    calc L * α ≤ L * (1 / L) := mul_le_mul_of_nonneg_left hαL hsmooth.1.le
      _ = 1 := mul_one_div_cancel hsmooth.1.ne'
  have htail : (L * α ^ 2 * σSq / 2) * ∑ j ∈ Finset.range t, (1 - α * μ) ^ j ≤
      σSq / (2 * μ) := by
    calc (L * α ^ 2 * σSq / 2) * ∑ j ∈ Finset.range t, (1 - α * μ) ^ j
        ≤ (L * α ^ 2 * σSq / 2) * (1 / (1 - (1 - α * μ))) :=
          mul_le_mul_of_nonneg_left hgeom_le hcoeff_nn
      _ = (L * α) * (σSq / (2 * μ)) := by
          rw [sub_sub_cancel]
          field_simp [hα₀.ne', hμ.ne']
      _ ≤ 1 * (σSq / (2 * μ)) :=
          mul_le_mul_of_nonneg_right hLα (div_nonneg hσ (mul_pos two_pos hμ).le)
      _ = σSq / (2 * μ) := one_mul _
  linarith [hrec t le_rfl]

/-- **Theorem 3.8 (step-variance form) on H-SGD inner iterates**:
at homotopy stage $i + 1$ with $\lambda_{i+1} \in [0, 1]^z$, running $t$ inner SGD steps from
$w_i$ yields
$\phi_{w_{i, t}}(\lambda_{i+1}) \le (1 - \alpha \mu)^t \phi_{w_i}(\lambda_{i+1}) +
\frac{\sigma^2}{2\mu}$. -/
theorem hsgd_inner_linear_convergence_of_step {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i t : ℕ} (hlam : lam (i + 1) ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    (hbv : ∀ s < t, HasStepBoundedVariance P f gradF g α (lam (i + 1))
      (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdInnerIter g α k lam w₀ ξ i t) (lam (i + 1)) ≤
      (1 - α * μ) ^ t * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) +
        σSq / (2 * μ) := by
  simpa only [hsgdInnerIter_def] using
    sgd_linear_convergence_of_step hlam hsmooth hσ hμ hα₀ hαL hαμ hbv hpl hgap_i

end StepForm

section OracleForm

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- **Theorem 3.8 / Theorem E.1**:
for $\lambda \in [0, 1]^z$, constant step-size $0 < \alpha \le \frac{1}{L}$, contraction rate
$\rho = 1 - \alpha \mu$ with $\alpha \mu \le 1$, $\sigma^2 \ge 0$, $\mu > 0$, initial gap
$\phi_{w_0}(\lambda) \le B$, Assumption 3.5 (`HasBoundedGradVariance`), and independent
$w_0 \in L^2(P)$ and $(\xi_s)_{s < t}$, after $t$ steps of SGD,
$$\phi_{w_t}(\lambda) \le (1 - \alpha \mu)^t \phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu}.$$ -/
theorem sgd_linear_convergence {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1)
    {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ s < t, Measurable (ξ s))
    (hg_meas : StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun s : Fin t ↦ ξ s) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin t) ↦ ξ s ω) P)
    (hbv : ∀ s < t, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (sgdIter g α lam w₀ ξ s) lam)
    (hgap₀ : expectedGap P f fStar w₀ lam ≤ B) :
    expectedGap P f fStar (sgdIter g α lam w₀ ξ t) lam ≤
      (1 - α * μ) ^ t * expectedGap P f fStar w₀ lam + σSq / (2 * μ) :=
  sgd_linear_convergence_of_step hlam hsmooth hσ hμ hα₀ hαL hαμ
    (sgdIter_memLp_and_stepBoundedVariance α hlam hsmooth hw₀_meas hw₀_L2 hξ_meas hg_meas
      hξ_indep hw₀_indep hbv).2
    hpl hgap₀

/-- **Theorem 3.8 with $\alpha = 1 / L$**:
when $\alpha = \frac{1}{L}$, the contraction factor is $\rho = 1 - \frac{\mu}{L}$. -/
theorem sgd_linear_convergence_step_invL {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ) (hμL : μ ≤ L)
    {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ s < t, Measurable (ξ s))
    (hg_meas : StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun s : Fin t ↦ ξ s) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin t) ↦ ξ s ω) P)
    (hbv : ∀ s < t, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (sgdIter g (1 / L) lam w₀ ξ s) lam)
    (hgap₀ : expectedGap P f fStar w₀ lam ≤ B) :
    expectedGap P f fStar (sgdIter g (1 / L) lam w₀ ξ t) lam ≤
      (1 - μ / L) ^ t * expectedGap P f fStar w₀ lam + σSq / (2 * μ) := by
  have hα₀ : 0 < (1 / L : ℝ) := div_pos zero_lt_one hsmooth.1
  have hαμ : (1 / L) * μ ≤ 1 := by
    calc (1 / L) * μ ≤ (1 / L) * L := mul_le_mul_of_nonneg_left hμL hα₀.le
      _ = 1 := one_div_mul_cancel hsmooth.1.ne'
  have hconv := sgd_linear_convergence hlam hsmooth hσ hμ hα₀ le_rfl hαμ
    hw₀_meas hw₀_L2 hξ_meas hg_meas hξ_indep hw₀_indep hbv hpl hgap₀
  simpa only [one_div, inv_mul_eq_div] using hconv

/-- **Theorem 3.8 (strictly positive initial gap version)**:
when $f^*(\lambda) \le f(w, \lambda)$ globally and $0 < \phi_{w_0}(\lambda) \le B$,
`mu_le_L_of_expectedPL` automatically implies $\mu \le L$ and $\alpha \mu \le 1$, so
`sgd_linear_convergence` applies for any $0 < \alpha \le 1 / L$ whenever $t \ge 1$. -/
theorem sgd_linear_convergence_of_gap_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hmin : ∀ w : E, fStar lam ≤ f w lam)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) {w₀ : Ω → E} {ξ : ℕ → Ω → Ξ} {t : ℕ}
    (ht : 1 ≤ t)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ s < t, Measurable (ξ s))
    (hg_meas : StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 lam))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun s : Fin t ↦ ξ s) P)
    (hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin t) ↦ ξ s ω) P)
    (hbv : ∀ s < t, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (sgdIter g α lam w₀ ξ s) lam)
    (hgap₀_pos : 0 < expectedGap P f fStar w₀ lam)
    (hgap₀_le : expectedGap P f fStar w₀ lam ≤ B) :
    expectedGap P f fStar (sgdIter g α lam w₀ ξ t) lam ≤
      (1 - α * μ) ^ t * expectedGap P f fStar w₀ lam + σSq / (2 * μ) := by
  have ht0 : 0 < t := ht
  have hσ : 0 ≤ σSq := (hbv 0 ht0).1
  have hμ : 0 < μ := (hpl 0 ht0).1
  have hLip := hsmooth.2 lam hlam
  have hf_int := integrable_of_hasLipschitzGrad hLip hw₀_L2
  have hgrad_int := (memLp_grad_of_hasLipschitzGrad hLip hw₀_L2).integrable_norm_pow (by norm_num)
  have hμL : μ ≤ L := mu_le_L_of_expectedPL hlam hsmooth hmin hf_int hgrad_int
    (hpl 0 ht0) hgap₀_pos hgap₀_le
  have hαμ : α * μ ≤ 1 := by
    calc α * μ ≤ (1 / L) * L := mul_le_mul hαL hμL hμ.le (div_nonneg zero_le_one hsmooth.1.le)
      _ = 1 := one_div_mul_cancel hsmooth.1.ne'
  exact sgd_linear_convergence hlam hsmooth hσ hμ hα₀ hαL hαμ hw₀_meas hw₀_L2 hξ_meas hg_meas
    hξ_indep hw₀_indep hbv hpl hgap₀_le

/-- **Theorem 3.8 on H-SGD inner iterates ($t \le k$)**:
at homotopy stage $i + 1$ with $(\lambda_j)_{j \le i+1} \subseteq [0, 1]^z$, running $t \le k$
steps of SGD from $w_i$ yields
$\phi_{w_{i, t}}(\lambda_{i+1}) \le (1 - \alpha \mu)^t \phi_{w_i}(\lambda_{i+1}) +
\frac{\sigma^2}{2\mu}$. -/
theorem hsgd_inner_linear_convergence {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i t : ℕ}
    (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
    (hsmooth : HasParamLipschitzGrad f gradF L) (hσ : 0 ≤ σSq) (hμ : 0 < μ)
    (hα₀ : 0 < α) (hαL : α ≤ 1 / L) (hαμ : α * μ ≤ 1) (ht : t ≤ k)
    (hw₀_meas : StronglyMeasurable w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hξ_meas : ∀ j ≤ i, ∀ s < k, Measurable (ξ j s))
    (hg_meas : ∀ j ≤ i, StronglyMeasurable (fun p : E × Ξ ↦ g p.1 p.2 (lam (j + 1))))
    (hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin (i + 1) × Fin k ↦ ξ p.1 p.2) P)
    (hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin (i + 1) × Fin k) ↦ ξ p.1 p.2 ω) P)
    (hbv : ∀ j ≤ i, ∀ s < k, HasBoundedGradVariance (P.map (ξ j s)) g gradF σSq)
    (hpl : ∀ s < t, HasExpectedPL P f gradF fStar B μ σSq
      (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1)))
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdInnerIter g α k lam w₀ ξ i t) (lam (i + 1)) ≤
      (1 - α * μ) ^ t * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) +
        σSq / (2 * μ) := by
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α k (i + 1) hlam hsmooth hw₀_meas hw₀_L2
    (fun j hj s hs ↦ hξ_meas j (Nat.lt_succ_iff.mp hj) s hs)
    (fun j hj ↦ hg_meas j (Nat.lt_succ_iff.mp hj))
    hξ_indep hw₀_indep (fun j hj s hs ↦ hbv j (Nat.lt_succ_iff.mp hj) s hs)
  exact hsgd_inner_linear_convergence_of_step (hlam (i + 1) le_rfl) hsmooth hσ hμ hα₀ hαL hαμ
    (fun s hs ↦ hbridge.2.2.1 i (Nat.lt_succ_self i) s (hs.trans_le ht)) hpl hgap_i

/-- **Theorem 3.8 on H-SGD outer iterates ($t = k$)**:
at homotopy stage $i + 1$, running $k$ inner steps of SGD from $w_i$ yields
$\phi_{w_{i+1}}(\lambda_{i+1}) \le (1 - \alpha \mu)^k \phi_{w_i}(\lambda_{i+1}) +
\frac{\sigma^2}{2\mu}$. -/
theorem hsgd_inner_linear_convergence_at_k {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {L σSq B μ α : ℝ} {lam : ℕ → EuclideanSpace ℝ (Fin z)} {w₀ : Ω → E}
    {ξ : ℕ → ℕ → Ω → Ξ} {k i : ℕ}
    (hlam : ∀ j ≤ i + 1, lam j ∈ EuclideanSpace.unitCube z)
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
    (hgap_i : expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) ≤ B) :
    expectedGap P f fStar (hsgdIter g α k lam w₀ ξ (i + 1)) (lam (i + 1)) ≤
      (1 - α * μ) ^ k * expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam (i + 1)) +
        σSq / (2 * μ) := by
  simpa only [hsgdInnerIter_at_k] using
    hsgd_inner_linear_convergence hlam hsmooth hσ hμ hα₀ hαL hαμ le_rfl
      hw₀_meas hw₀_L2 hξ_meas hg_meas hξ_indep hw₀_indep hbv hpl hgap_i

end OracleForm

end Theorem38

end Papers.arxiv_2011_10298

end
