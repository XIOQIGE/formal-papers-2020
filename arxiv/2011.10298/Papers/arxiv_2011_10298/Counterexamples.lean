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

public import Papers.arxiv_2011_10298.NonVacuityWitness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Statement-Discrepancy Counterexamples for Prop. 3.7, Thm. 3.8, and Thm. 3.11
  (`arXiv:2011.10298v1`)

Compiling counterexamples refuting five verbatim statement discrepancies across Proposition 3.7 /
Proposition D.1, Theorem 3.8 / Theorem E.1, and Theorem 3.11 / Theorem H.1 of
*Convergence Analysis of Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`,
`iclr2021_conference.tex`) under both the `HasBoundedGradVariance`/independence formulation and
the `HasStepBoundedVariance` formulation:

1. `erratum_prop37_missing_alpha_mu_le_one`: on the globally minimal quadratic $f(w, \lambda) =
   w^2 / 2$ ($f^*(\lambda) = 0$) over the continuous Gaussian space $\Omega = \mathrm{Fin}\; 1 \to
   \mathbb{R}$ with $g(w, \xi, \lambda) = w + \xi$, $\xi \sim \mathcal{N}(0, 1)$ ($\sigma^2 = 1$),
   $L = 1$, $\alpha = 1 / L = 1$, $\mu = 10$, $B = 1 / 10 > \frac{\sigma^2}{2\mu} = 1 / 20$,
   $k = 1$, and $w_0 = 0$, all of Assumptions 3.1–3.6 hold for all $s \le k$ and
   $\phi_{w_0}(\lambda) = 0 \le B$, yet without $\alpha \mu \le 1$,
   $\phi_{w_1}(\lambda) = 1 / 2 > 1 / 10 = B$.
2. `erratum_thm38_missing_alpha_mu_le_one`: on the same globally minimal continuous Gaussian model,
   all of Assumptions 3.1–3.6 hold for all $s \le k = 1$ with $\alpha = 1 / L = 1$, yet without
   $\alpha \mu \le 1$ (equivalently $\mu \le L$ at $\alpha = 1 / L$), at $t = 1$,
   $\phi_{w_1}(\lambda) = 1 / 2 > 1 / 20 = (1 - \alpha\mu)^1 \phi_{w_0}(\lambda) +
   \frac{\sigma^2}{2\mu} = (1 - \mu / L)^1 \phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu}$.
3. `erratum_thm311_reversed_rhotilde_interval`: on the globally smooth, Polyak–Łojasiewicz,
   bounded-variance 2-component finite-sum model `sinPerturbObj` with $\mu = 1/2$, $\sigma^2 = 1$
   (additive standard Gaussian noise $\mathcal{N}(0, 1)$), and $B = 2$
   ($1 - \frac{\sigma^2}{2\mu B} = 1/2$), all of Assumptions 3.1–3.6 hold, yet any $\tilde{\rho}$
   in the stated open interval $(1 - \frac{\sigma^2}{2\mu B}, 1)$ contradicts
   $\frac{\sigma^2}{2\mu(1 - \tilde{\rho})} \le r \le B$.
4. `erratum_thm311_missing_minus_in_eta`: on `sinPerturbObj` over the continuous product Gaussian
   probability space $\Omega = (\mathrm{Fin}\; 16 \times \mathrm{Fin}\; 2) \to \mathbb{R}$ in the
   first branch $C_{\tilde{\rho}} = 1$ with $\sigma^2 = 0$, $\tilde{\rho} = 1/2$, $k = 2$, $w_0 = 2$
   ($\varepsilon_0 = 2$), choosing $\eta = \ln(1/2) < 0$ satisfies
   $\eta \ge \ln(C_{\tilde{\rho}}\tilde{\rho})$ while the strictly positive Algorithm 1 schedule
   $h(i) = 1/16000$ ($1 \le i \le 15$), $h(16) = 15985/16000$ (`IsHomotopySchedule 16 h`) violates
   $\phi_{w_{16}}(\lambda_{16}) \le \tilde{\rho}^{16} \varepsilon_0$.
5. `erratum_thm311_else_branch_i_zero_mismatch`: on `sinPerturbObj` over
   $\Omega = (\mathrm{Fin}\; 1 \times \mathrm{Fin}\; 2) \to \mathbb{R}$ with $w_0 = 1/100$
   ($\varepsilon_0 = 1/20000$, placing $C_{\tilde{\rho}} < 1$ in the `else` branch) and the
   sign-corrected exponent $\eta = -\ln(C_{\tilde{\rho}}\tilde{\rho}) > 0$, the unshifted $i = 0$
   schedule bound $\|\lambda_1 - \lambda_0\| \le \min(e^{-\eta \cdot 0}, \epsilon_1) = 1$ allows
   $h(1) = 1$ (`IsHomotopySchedule 1 h`), violating $\phi_{w_1}(\lambda_1) \le
   \tilde{\rho}\varepsilon_0$.

## Main declarations

- `Papers.arxiv_2011_10298.erratum_prop37_missing_alpha_mu_le_one`.
- `Papers.arxiv_2011_10298.erratum_thm38_missing_alpha_mu_le_one`.
- `Papers.arxiv_2011_10298.erratum_thm311_reversed_rhotilde_interval`.
- `Papers.arxiv_2011_10298.erratum_thm311_missing_minus_in_eta`.
- `Papers.arxiv_2011_10298.erratum_thm311_else_branch_i_zero_mismatch`.

## Source correspondence

- `\label{prop_1}`, `\label{app_prop_1}` (`iclr2021_conference.tex:291-293, 604-630`):
  `erratum_prop37_missing_alpha_mu_le_one`.
- `\label{theorem_SGD}`, `\label{eq:convergence_SGD}`
  (`iclr2021_conference.tex:298-305, 634-683`): `erratum_thm38_missing_alpha_mu_le_one`.
- `\label{theorem_lin_conv}`, `\label{th:app_lc}` (`iclr2021_conference.tex:347-362, 818-911`):
  `erratum_thm311_reversed_rhotilde_interval`, `erratum_thm311_missing_minus_in_eta`,
  `erratum_thm311_else_branch_i_zero_mismatch`.

## Formalization notes

All five counterexample witnesses target verbatim discrepancies in Proposition 3.7 / D.1,
Theorem 3.8 / E.1, and Theorem 3.11 / H.1 of `arXiv:2011.10298v1` and are documented under
`## Formalization Notes` in `Papers/arxiv_2011_10298/README.md`. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section ErrataCounterexamples

private lemma sinPerturbObj_target_gap_lower {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 2 / 25) :
    (3 / 50000 : ℝ) ≤
      sinPerturbObj w (targetParam 1) -
        sinPerturbObj (sinPerturbSolTrack (targetParam 1)) (targetParam 1) := by
  have hlt : w < (19 / 200 : ℝ) := by linarith
  have hs := sinPerturbObj_hasLipschitzGrad (targetParam_mem_unitCube 1)
  have hmvt := exists_hasDerivAt_eq_slope (fun x ↦ sinPerturbObj x (targetParam 1))
    (fun x ↦ sinPerturbGrad x (targetParam 1)) hlt
    (fun x _ ↦ hs.continuous.continuousWithinAt)
    (fun x _ ↦ by
      have hf := (hs.hasFDerivAt x).hasDerivAt
      simpa using hf)
  rcases hmvt with ⟨c, hc, hslope⟩
  have hc₀ : 0 ≤ c := hw₀.trans hc.1.le
  have hc₁ : c ≤ 19 / 200 := hc.2.le
  have hcos_lb : 1 - c ^ 2 / 2 ≤ Real.cos c := Real.one_sub_sq_div_two_le_cos
  have hc_sq : c ^ 2 ≤ (19 / 200 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) hc₁
  have hgrad_ub : sinPerturbGrad c (targetParam 1) ≤ -(9 / 2000 : ℝ) := by
    rw [sinPerturbGrad_eq, targetParam_apply]
    linarith
  have hsub_ge : (3 / 200 : ℝ) ≤ 19 / 200 - w := by linarith
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  have hdiff_ge : (27 / 400000 : ℝ) ≤
      sinPerturbObj w (targetParam 1) - sinPerturbObj (19 / 200) (targetParam 1) := by
    have hmul : sinPerturbGrad c (targetParam 1) * (19 / 200 - w) ≤
        -(9 / 2000 : ℝ) * (3 / 200) := by
      have h1 : sinPerturbGrad c (targetParam 1) * (19 / 200 - w) ≤
          -(9 / 2000 : ℝ) * (19 / 200 - w) :=
        mul_le_mul_of_nonneg_right hgrad_ub (sub_pos.mpr hlt).le
      have h2 : -(9 / 2000 : ℝ) * (19 / 200 - w) ≤ -(9 / 2000 : ℝ) * (3 / 200) := by
        linarith
      exact h1.trans h2
    linarith
  have hmin : sinPerturbObj (sinPerturbSolTrack (targetParam 1)) (targetParam 1) ≤
      sinPerturbObj (19 / 200) (targetParam 1) :=
    sinPerturbSolTrack_isMinOn (targetParam_mem_unitCube 1) (Set.mem_univ _)
  linarith

private lemma sinPerturbDetStep (w ξ₀ : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    sgdStep (fun x (_ : ℝ) l ↦ sinPerturbGrad x l) (1 / 2) lam w ξ₀ =
      w / 2 + (1 / 20) * lam 0 * Real.cos w := by
  rw [sgdStep_apply, sinPerturbGrad_eq]
  ring

private lemma sgdIter_const_of_exact {Ω Ξ E : Type*} {z : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (ξ : ℕ → Ω → Ξ) :
    ∀ (s : ℕ) {w₁ w₂ : E} (_ : w₁ = w₂) (ω₁ ω₂ : Ω),
      sgdIter (fun w _ l ↦ gradF w l) α lam (fun _ ↦ w₁) ξ s ω₁ =
        sgdIter (fun w _ l ↦ gradF w l) α lam (fun _ ↦ w₂) ξ s ω₂
  | 0, _, _, hw, _, _ => hw
  | s + 1, w₁, w₂, hw, ω₁, ω₂ => by
    simp only [sgdIter_succ, sgdStep_apply]
    rw [sgdIter_const_of_exact gradF α lam ξ s hw ω₁ ω₂]

private lemma hsgdIter_const_of_exact {Ω Ξ E : Type*} {z : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (c₀ : E) (ξ : ℕ → ℕ → Ω → Ξ) :
    ∀ (i : ℕ) (ω₁ ω₂ : Ω),
      hsgdIter (fun w _ l ↦ gradF w l) α k lam (fun _ ↦ c₀) ξ i ω₁ =
        hsgdIter (fun w _ l ↦ gradF w l) α k lam (fun _ ↦ c₀) ξ i ω₂
  | 0, _, _ => rfl
  | i + 1, ω₁, ω₂ => by
    simp only [hsgdIter_succ]
    have hfun : hsgdIter (fun w _ l ↦ gradF w l) α k lam (fun _ ↦ c₀) ξ i =
        fun _ ↦ hsgdIter (fun w _ l ↦ gradF w l) α k lam (fun _ ↦ c₀) ξ i ω₁ :=
      funext fun ω ↦ hsgdIter_const_of_exact gradF α k lam c₀ ξ i ω ω₁
    rw [hfun]
    exact sgdIter_const_of_exact gradF α (lam (i + 1)) (ξ i) k rfl ω₁ ω₂

private lemma gaussian_pi_exact_setup {n k : ℕ} {lam : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hlam : ∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube 1) (c₀ : ℝ) :
    let Ω := Fin n × Fin k → ℝ
    let P : Measure Ω := Measure.pi (fun _ : Fin n × Fin k ↦ ProbabilityTheory.gaussianReal 0 1)
    let g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun w _ l ↦ sinPerturbGrad w l
    let w₀ : Ω → ℝ := fun _ ↦ c₀
    let ξ : ℕ → ℕ → Ω → ℝ := fun i s ω ↦
      if h : i < n ∧ s < k then ω (⟨i, h.1⟩, ⟨s, h.2⟩) else 0
    HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g sinPerturbGrad 0 ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ i < n, ∀ s < k, Measurable (ξ i s)) ∧
      (∀ i < n, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lam (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P ∧
      (∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g sinPerturbGrad 0) ∧
      (∀ α : ℝ, ∀ i < n, ∀ s < k, HasStepBoundedVariance P sinPerturbObj sinPerturbGrad g α
        (lam (i + 1)) (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) 0) := by
  intro Ω P g w₀ ξ
  have hbv : HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g sinPerturbGrad 0 :=
    hasBoundedGradVariance_exact (ProbabilityTheory.gaussianReal 0 1) sinPerturbGrad le_rfl
  have hw₀_meas : StronglyMeasurable w₀ := stronglyMeasurable_const
  have hw₀_L2 : MemLp w₀ 2 P := memLp_const _
  have hξ_eq : ∀ i (hi : i < n) s (hs : s < k),
      ξ i s = fun ω ↦ ω (⟨i, hi⟩, ⟨s, hs⟩) := fun i hi s hs ↦ by
    ext ω
    simp [ξ, hi, hs]
  have hξ_meas : ∀ i < n, ∀ s < k, Measurable (ξ i s) := fun i hi s hs ↦ by
    rw [hξ_eq i hi s hs]
    exact measurable_pi_apply _
  have hg_meas : ∀ i < n, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lam (i + 1))) := by
    intro i _
    have hfun : (fun p : ℝ × ℝ ↦ g p.1 p.2 (lam (i + 1))) =
        fun p ↦ p.1 - (1 / 10) * lam (i + 1) 0 * Real.cos p.1 := by
      ext p; exact sinPerturbGrad_eq p.1 (lam (i + 1))
    rw [hfun]
    exact Continuous.stronglyMeasurable (by fun_prop)
  have hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P := by
    have hfun : (fun p : Fin n × Fin k ↦ ξ p.1 p.2) = fun p ω ↦ ω p := by
      ext p ω
      simp [ξ, p.1.isLt, p.2.isLt]
    rw [hfun]
    exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hw₀_indep :
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P :=
    ProbabilityTheory.indepFun_const_left _ _
  have hbv_map :
      ∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g sinPerturbGrad 0 := by
    intro i hi s hs
    rw [hξ_eq i hi s hs,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n × Fin k ↦ ProbabilityTheory.gaussianReal 0 1)
        (⟨i, hi⟩, ⟨s, hs⟩)).map_eq]
    exact hbv
  refine ⟨hbv, hw₀_meas, hw₀_L2, hξ_meas, hg_meas, hξ_indep, hw₀_indep, hbv_map, fun α ↦ ?_⟩
  have hsmooth : HasParamLipschitzGrad sinPerturbObj sinPerturbGrad 2 :=
    ⟨by norm_num, fun _ hl ↦ sinPerturbObj_hasLipschitzGrad hl⟩
  exact (hsgdIter_memLp_and_stepBoundedVariance α k n hlam hsmooth hw₀_meas hw₀_L2 hξ_meas hg_meas
    hξ_indep hw₀_indep hbv_map).2.2.1

/-- **Theorem 3.11 / H.1 Erratum 1 (`iclr2021_conference.tex:348, 820`)**:
on the globally regular, $L$-smooth, pointwise PL finite-sum model `sinPerturbObj` equipped with
additive standard Gaussian gradient noise $\xi \sim \mathcal{N}(0, 1)$ ($\sigma^2 = 1$), $\mu =
1/2$, and $B = 2$ (satisfying all of Assumptions 3.1–3.6, $B > \frac{\sigma^2}{2\mu} = 1$, and
$1 - \frac{\sigma^2}{2\mu B} = 1/2$), **no** parameter $\tilde{\rho}$ in the stated open interval
$(1 - \frac{\sigma^2}{2\mu B}, 1)$ can simultaneously satisfy the theorem's own bound
$\frac{\sigma^2}{2\mu(1 - \tilde{\rho})} \le r \le B$; rather, as proved in Appendix H
(`iclr2021_conference.tex:898`), $\tilde{\rho}$ must satisfy
$\tilde{\rho} \le 1 - \frac{\sigma^2}{2\mu B}$. -/
theorem erratum_thm311_reversed_rhotilde_interval :
    ∃ (Ξ : Type) (_mΞ : MeasurableSpace Ξ) (μ_ξ : Measure Ξ) (_ : IsProbabilityMeasure μ_ξ)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → Ξ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (fStar : EuclideanSpace ℝ (Fin 1) → ℝ) (S : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
      (δ γ L σSq μ B : ℝ),
      σSq > 0 ∧ B > σSq / (2 * μ) ∧
      HasRegularSolLoc S f fStar ∧
      IsParamLipschitz f δ ∧
      IsOptValLipschitz fStar γ ∧
      HasParamLipschitzGrad f gradF L ∧
      HasBoundedGradVariance μ_ξ g gradF σSq ∧
      (∀ lam ∈ EuclideanSpace.unitCube 1,
        TauCeti.IsPolyakLojasiewicz μ (fStar lam) (fun w ↦ f w lam) (fun w ↦ gradF w lam)) ∧
      ∀ ρTilde r : ℝ,
        1 - σSq / (2 * μ * B) < ρTilde → ρTilde < 1 →
        ¬ (σSq / (2 * μ * (1 - ρTilde)) ≤ r ∧ r ≤ B) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ EuclideanSpace.unitCube 1
  let fStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦ sinPerturbObj (sinPerturbSolTrack lam) lam
  have hreg0 : HasRegularSolLoc S sinPerturbObj fStar := sinPerturbObj_regularity0
  have hbv : HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1)
      (fun w ξ lam ↦ sinPerturbGrad w lam + ξ) sinPerturbGrad 1 := by
    simpa using hasBoundedGradVariance_gaussianReal sinPerturbGrad 1
  refine ⟨ℝ, inferInstance, ProbabilityTheory.gaussianReal 0 1, inferInstance,
    sinPerturbObj, sinPerturbGrad, fun w ξ lam ↦ sinPerturbGrad w lam + ξ,
    fStar, S, 1 / 10, 1 / 10, 2, 1, 1 / 2, 2,
    by norm_num, by norm_num, hreg0, sinPerturbObj_regularity1,
    sinPerturbObj_regularity2, ⟨by norm_num, fun _ h ↦ sinPerturbObj_hasLipschitzGrad h⟩,
    hbv, fun _ h ↦ sinPerturbObj_isPolyakLojasiewicz h, ?_⟩
  intro ρTilde r hlt1 hlt2 ⟨hr_low, hrB⟩
  have h1mρ : 0 < 1 - ρTilde := sub_pos.mpr hlt2
  have hden_pos : 0 < 2 * (1 / 2 : ℝ) * (1 - ρTilde) := by linarith
  have hσB : (1 : ℝ) / (2 * (1 / 2) * (1 - ρTilde)) ≤ 2 := hr_low.trans hrB
  rw [div_le_iff₀ hden_pos] at hσB
  linarith

/-- **Theorem 3.11 / H.1 Erratum 2 (`iclr2021_conference.tex:358, 831`)**:
in Theorem 3.11 / H.1 as stated verbatim, the decay exponent condition
$\eta \ge \ln(C_{\tilde{\rho}}\tilde{\rho})$ omits the minus sign derived in Appendix H line 909
($\eta \ge -\ln(C_{\tilde{\rho}}\tilde{\rho})$). Even on a globally regular, $2$-smooth,
$\frac{7}{10}$-PL finite-sum model (`sinPerturbObj`) over the continuous product Gaussian
probability space $\Omega = (\mathrm{Fin}\; 16 \times \mathrm{Fin}\; 2) \to \mathbb{R}$ inside the
first branch $C_{\tilde{\rho}} = 1$ with $\sigma^2 = 0$, $\tilde{\rho} = 1/2$, $k = 2$, $w_0 = 2$
($\varepsilon_0 = 2$), choosing $\eta = \ln(1/2) < 0$ obeys every verbatim assumption of
Theorem 3.11 (under both the `HasBoundedGradVariance`/independence and `HasStepBoundedVariance`
formulations) along the strictly positive Algorithm 1 schedule $h(i) = 1/16000$ ($1 \le i \le 15$),
$h(16) = 15985/16000$ (`IsHomotopySchedule 16 h`), yet at $i = 16$ the expected optimality gap
strictly exceeds $\tilde{\rho}^{16} \varepsilon_0$. -/
theorem erratum_thm311_missing_minus_in_eta :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (fStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Set (ℝ × EuclideanSpace ℝ (Fin 1))) (h : ℕ → ℝ)
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (w₀ : Ω → ℝ) (ξ : ℕ → ℕ → Ω → ℝ)
      (δ γ L σSq B μ α r ρTilde η : ℝ) (k n : ℕ),
      HasRegularSolLoc S f fStar ∧
      IsParamLipschitz f δ ∧
      IsOptValLipschitz fStar γ ∧
      HasParamLipschitzGrad f gradF L ∧
      HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g gradF σSq ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ i < n, ∀ s < k, Measurable (ξ i s)) ∧
      (∀ i < n, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lam (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P ∧
      (∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq) ∧
      IsHomotopySchedule n h ∧
      (∀ i, lam i = homotopyScalarSeq h i) ∧
      (∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube 1) ∧
      lam 0 = 0 ∧ lam n = targetParam 1 ∧
      0 < α ∧ α ≤ 1 / L ∧ α * μ ≤ 1 ∧
      σSq / (2 * μ * (1 - ρTilde)) ≤ r ∧ r ≤ B ∧
      (1 - α * μ) ^ k < ρTilde ∧ ρTilde < 1 ∧
      Real.logb (1 - α * μ) ρTilde -
        Real.logb (1 - α * μ) (1 + (δ + γ) / expectedGap P f fStar w₀ (lam 0)) ≤ (k : ℝ) ∧
      hsgdLinearConvConst (1 - α * μ) ρTilde δ γ (expectedGap P f fStar w₀ (lam 0)) k = 1 ∧
      Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
        (expectedGap P f fStar w₀ (lam 0)) k * ρTilde) ≤ η ∧
      (∀ i < n,
        ‖lam (i + 1) - lam i‖ ≤ min (Real.exp (-η * (i : ℝ))) (trackingEps₁ B r δ γ)) ∧
      (∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
        (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq) ∧
      (∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1))) ∧
      expectedGap P f fStar w₀ (lam 0) ≤ r ∧
      ¬ (expectedGap P f fStar (hsgdIter g α k lam w₀ ξ n) (lam n) ≤
        ρTilde ^ n * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range n, ρTilde ^ j) := by
  let Ω := Fin 16 × Fin 2 → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.pi (fun _ : Fin 16 × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ EuclideanSpace.unitCube 1
  let fStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦ sinPerturbObj (sinPerturbSolTrack lam) lam
  let g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun w _ lam ↦ sinPerturbGrad w lam
  let h : ℕ → ℝ := fun i ↦
    if i = 16 then 15985 / 16000 else if 1 ≤ i ∧ i ≤ 15 then 1 / 16000 else 0
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := homotopyScalarSeq h
  let w₀ : Ω → ℝ := fun _ ↦ 2
  let ξ : ℕ → ℕ → Ω → ℝ := fun i s ω ↦
    if h : i < 16 ∧ s < 2 then ω (⟨i, h.1⟩, ⟨s, h.2⟩) else 0
  let ω₀ : Ω := 0
  let δ : ℝ := 1 / 10
  let γ : ℝ := 1 / 10
  let L : ℝ := 2
  let σSq : ℝ := 0
  let B : ℝ := 3
  let μ : ℝ := 7 / 10
  let α : ℝ := 1 / 2
  let r : ℝ := 2
  let ρTilde : ℝ := 1 / 2
  let η : ℝ := Real.log (1 / 2)
  have hsched : IsHomotopySchedule 16 h := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      by_cases h16 : i = 16
      · subst h16; simp [h]; norm_num
      · have hle15 : 1 ≤ i ∧ i ≤ 15 := ⟨hi1, by omega⟩
        simp [h, h16, hle15]
        norm_num
    · have hsplit : Finset.Icc 1 16 = insert 16 (Finset.Icc 1 15) := by decide
      have hnot : (16 : ℕ) ∉ Finset.Icc 1 15 := by decide
      have hcongr : ∑ m ∈ Finset.Icc 1 15, h m = ∑ _ ∈ Finset.Icc 1 15, (1 / 16000 : ℝ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hm16 : m ≠ 16 := by omega
        simp [h, hm16, hm1, hm2]
      rw [hsplit, Finset.sum_insert hnot, hcongr]
      have h16_val : h 16 = 15985 / 16000 := by simp [h]
      rw [h16_val, Finset.sum_const, Nat.card_Icc]
      norm_num
  have hlam_mem : ∀ i ≤ 16, lam i ∈ EuclideanSpace.unitCube 1 := fun i hi ↦
    homotopyScalarSeq_mem_unitCube hsched hi
  have hlam0 : lam 0 = 0 := homotopyScalarSeq_zero h
  have hlam16 : lam 16 = targetParam 1 := homotopyScalarSeq_at_n hsched
  have hfstar0 : fStar 0 = 0 := by
    have h0 : sinPerturbSolTrack 0 = 0 := by
      refine (sinPerturbSolTrack_eq_of_grad_eq_zero (EuclideanSpace.zero_mem_unitCube 1) ?_).symm
      simp [sinPerturbGrad_eq]
    dsimp only [fStar]
    rw [h0]
    simp [sinPerturbObj_eq]
  have hgap0 : expectedGap P sinPerturbObj fStar w₀ (lam 0) = 2 := by
    rw [show w₀ = fun _ ↦ (2 : ℝ) from rfl, expectedGap_const, hlam0, hfstar0]
    simp [sinPerturbObj_eq]
    norm_num
  have hbr_mul : (1 - α * μ) ^ 2 * (1 + (δ + γ) / (2 : ℝ)) ≤ ρTilde := by
    norm_num [α, μ, δ, γ, ρTilde]
  have hC1 : hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P sinPerturbObj fStar w₀ (lam 0)) 2 = 1 := by
    rw [hgap0, hsgdLinearConvConst_def, ite_eq_left_iff]
    exact fun h ↦ absurd hbr_mul h
  have hbr_logb : Real.logb (1 - α * μ) ρTilde -
      Real.logb (1 - α * μ) (1 + (δ + γ) / expectedGap P sinPerturbObj fStar w₀ (lam 0)) ≤
      ((2 : ℕ) : ℝ) := by
    rw [hgap0]
    exact (branch_iff_ge_logb_sub (by norm_num [α, μ]) (by norm_num [α, μ])
      (by norm_num [ρTilde]) (by norm_num [δ, γ]) (by norm_num) 2).mp hbr_mul
  have hdist : ∀ i < 16,
      ‖lam (i + 1) - lam i‖ ≤ min (Real.exp (-η * (i : ℝ))) (trackingEps₁ B r δ γ) := by
    intro i hi
    have h_exp : 1 ≤ Real.exp (-η * (i : ℝ)) := by
      have hneg_log : 0 ≤ -Real.log (1 / 2) := by
        have : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
        linarith
      exact Real.one_le_exp (mul_nonneg hneg_log (Nat.cast_nonneg i))
    have h_eps₁ : (1 : ℝ) ≤ trackingEps₁ B r δ γ := by
      rw [trackingEps₁_def]
      norm_num [B, r, δ, γ]
    have hstep_le : ‖lam (i + 1) - lam i‖ ≤ 1 := by
      rw [norm_homotopyScalarSeq_succ_sub hsched hi]
      exact (hsched.1 (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi⟩)).2
    exact hstep_le.trans (le_min h_exp h_eps₁)
  obtain ⟨hbv_orc, hw₀_meas, hw₀_L2, hξ_meas, hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_all⟩ :=
    gaussian_pi_exact_setup (n := 16) (k := 2) hlam_mem 2
  have hpl : ∀ i < 16, ∀ s < 2, HasExpectedPL P sinPerturbObj sinPerturbGrad fStar B μ σSq
      (hsgdInnerIter g α 2 lam w₀ ξ i s) (lam (i + 1)) := by
    intro i hi s hs
    exact hasExpectedPL_of_isPolyakLojasiewicz
      (sinPerturbObj_isPolyakLojasiewicz_sevenTenths (hlam_mem (i + 1) (by omega)))
      (by norm_num [σSq, μ, B]) (hbv_all α i hi s hs).2.1 (hbv_all α i hi s hs).2.2.2.2.1
  have hlam_15_bd : ∀ i ≤ 15, 0 ≤ lam i 0 ∧ lam i 0 ≤ 15 / 16000 := by
    intro i hi
    simp only [lam, homotopyScalarSeq_apply]
    have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 15 := fun m hm ↦ by
      simp only [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans hi⟩
    have hcongr : ∑ m ∈ Finset.Icc 1 15, h m = 15 / 16000 := by
      have hc : ∑ m ∈ Finset.Icc 1 15, h m = ∑ _ ∈ Finset.Icc 1 15, (1 / 16000 : ℝ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hm16 : m ≠ 16 := by omega
        simp [h, hm16, hm1, hm2]
      rw [hc, Finset.sum_const, Nat.card_Icc]
      norm_num
    refine ⟨Finset.sum_nonneg fun m hm ↦ (hsched.1 m (Finset.Icc_subset_Icc_right (by omega)
      (hsub hm))).1.le, ?_⟩
    calc ∑ m ∈ Finset.Icc 1 i, h m
        ≤ ∑ m ∈ Finset.Icc 1 15, h m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦
            (hsched.1 m (Finset.Icc_subset_Icc_right (by omega) hm)).1.le
      _ = 15 / 16000 := hcongr
  have hstep_bd : ∀ (i : ℕ), i ≤ 15 → ∀ w ξval : ℝ,
      |sgdStep g α (lam i) w ξval| ≤ |w| / 2 + 3 / 64000 := by
    intro i hi w ξval
    dsimp only [α, g]
    rw [sinPerturbDetStep]
    obtain ⟨hl0, hl15⟩ := hlam_15_bd i hi
    have hlam_abs : |lam i 0| ≤ 15 / 16000 := by rw [abs_of_nonneg hl0]; exact hl15
    have hpert : |(1 / 20 : ℝ) * lam i 0 * Real.cos w| ≤ 3 / 64000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      calc (1 / 20 : ℝ) * |lam i 0| * |Real.cos w|
          ≤ (1 / 20) * (15 / 16000) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam_abs (by norm_num)) (Real.abs_cos_le_one w)
              (abs_nonneg _) (by norm_num)
        _ = 3 / 64000 := by norm_num
    have hhalf : |w / 2| = |w| / 2 := by rw [abs_div, abs_two]
    linarith [abs_add_le (w / 2) ((1 / 20 : ℝ) * lam i 0 * Real.cos w)]
  have hw_seq : ∀ i ≤ 15, |hsgdIter g α 2 lam w₀ ξ i ω₀| ≤ 2 / (4 : ℝ) ^ i + 3 / 32000 := by
    intro i hi
    induction i with
    | zero =>
      simp only [hsgdIter_zero, pow_zero, div_one, w₀]
      norm_num
    | succ i ih =>
      have hi15 : i ≤ 15 := by omega
      rw [hsgdIter_succ]
      simp only [sgdIter_succ, sgdIter_zero]
      have hb2 := hstep_bd (i + 1) hi
        (sgdStep g α (lam (i + 1)) (hsgdIter g α 2 lam w₀ ξ i ω₀) (ξ i 0 ω₀)) (ξ i 1 ω₀)
      have hb1 := hstep_bd (i + 1) hi (hsgdIter g α 2 lam w₀ ξ i ω₀) (ξ i 0 ω₀)
      have ih_i := ih hi15
      have hdiv : (2 / (4 : ℝ) ^ i) / 4 = 2 / ((4 : ℝ) ^ i * 4) := by ring
      rw [pow_succ]
      linarith
  have hw15_abs : |hsgdIter g α 2 lam w₀ ξ 15 ω₀| ≤ 1 / 10000 := by
    have h15 := hw_seq 15 le_rfl
    have hpow15 : (2 / (4 : ℝ) ^ 15 : ℝ) ≤ 1 / 160000 := by norm_num
    linarith
  have hw15_bd : -(1 / 10000 : ℝ) ≤ hsgdIter g α 2 lam w₀ ξ 15 ω₀ ∧
      hsgdIter g α 2 lam w₀ ξ 15 ω₀ ≤ 1 / 10000 :=
    abs_le.mp hw15_abs
  have hu1 : 0 ≤ sgdStep g α (targetParam 1) (hsgdIter g α 2 lam w₀ ξ 15 ω₀) (ξ 15 0 ω₀) ∧
      sgdStep g α (targetParam 1) (hsgdIter g α 2 lam w₀ ξ 15 ω₀) (ξ 15 0 ω₀) ≤ (11 / 200 : ℝ) := by
    dsimp only [α, g]
    rw [sinPerturbDetStep, targetParam_apply, mul_one]
    set w15 := hsgdIter (fun w _ lam ↦ sinPerturbGrad w lam) (1 / 2) 2 lam w₀ ξ 15 ω₀
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos w15 := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := w15)
      have h2 : w15 ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := sq_le_sq' hw15_bd.1 hw15_bd.2
      linarith
    have hcos_ub : Real.cos w15 ≤ 1 := Real.cos_le_one _
    constructor <;> linarith [hw15_bd.1, hw15_bd.2]
  have hw16_eq : hsgdIter g α 2 lam w₀ ξ 16 ω₀ =
      sgdStep g α (targetParam 1)
        (sgdStep g α (targetParam 1) (hsgdIter g α 2 lam w₀ ξ 15 ω₀) (ξ 15 0 ω₀))
        (ξ 15 1 ω₀) := by
    rw [hsgdIter_succ, show lam 16 = targetParam 1 from hlam16]
    simp [sgdIter_succ, sgdIter_zero]
  have hw16_bd : 0 ≤ hsgdIter g α 2 lam w₀ ξ 16 ω₀ ∧
      hsgdIter g α 2 lam w₀ ξ 16 ω₀ ≤ (2 / 25 : ℝ) := by
    rw [hw16_eq]
    dsimp only [α, g]
    rw [sinPerturbDetStep, targetParam_apply, mul_one]
    set u := sgdStep (fun w _ lam ↦ sinPerturbGrad w lam) (1 / 2) (targetParam 1)
      (hsgdIter (fun w _ lam ↦ sinPerturbGrad w lam) (1 / 2) 2 lam w₀ ξ 15 ω₀) (ξ 15 0 ω₀)
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos u := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
      have h2 : u ^ 2 ≤ (11 / 200 : ℝ) ^ 2 := sq_le_sq' (by linarith [hu1.1]) hu1.2
      linarith
    have hcos_ub : Real.cos u ≤ 1 := Real.cos_le_one _
    constructor <;> linarith [hu1.1, hu1.2]
  have hgap16_ge : (3 / 50000 : ℝ) ≤
      expectedGap P sinPerturbObj fStar (hsgdIter g α 2 lam w₀ ξ 16) (lam 16) := by
    have hconst : hsgdIter g α 2 lam w₀ ξ 16 = fun _ ↦ hsgdIter g α 2 lam w₀ ξ 16 ω₀ :=
      funext fun ω ↦ hsgdIter_const_of_exact sinPerturbGrad α 2 lam 2 ξ 16 ω ω₀
    rw [hconst, expectedGap_const, hlam16]
    exact sinPerturbObj_target_gap_lower hw16_bd.1 hw16_bd.2
  have hreg0 : HasRegularSolLoc S sinPerturbObj fStar := sinPerturbObj_regularity0
  refine ⟨Ω, mΩ, P, hP, sinPerturbObj, sinPerturbGrad, g, fStar, S, h, lam, w₀, ξ,
    δ, γ, L, σSq, B, μ, α, r, ρTilde, η, 2, 16,
    hreg0, sinPerturbObj_regularity1, sinPerturbObj_regularity2,
    ⟨by norm_num [L], fun _ h ↦ sinPerturbObj_hasLipschitzGrad h⟩, hbv_orc,
    hw₀_meas, hw₀_L2, hξ_meas, hg_meas, hξ_indep, hw₀_indep, hbv_map,
    hsched, fun _ ↦ rfl, hlam_mem, hlam0, hlam16,
    by norm_num [α], by norm_num [α, L], by norm_num [α, μ],
    by norm_num [σSq, μ, ρTilde, r], by norm_num [r, B], by norm_num [α, μ, ρTilde],
    by norm_num [ρTilde], hbr_logb, hC1, by rw [hC1, one_mul], hdist, hbv_all α, hpl,
    (by rw [hgap0]), ?_⟩
  intro hle
  rw [hgap0] at hle
  have hrhs : ρTilde ^ 16 * 2 + σSq / (2 * μ) * ∑ j ∈ Finset.range 16, ρTilde ^ j <
      (3 / 50000 : ℝ) := by
    norm_num [ρTilde, σSq]
  linarith

/-- **Theorem 3.11 / H.1 Erratum 3 (`iclr2021_conference.tex:358, 831, 909`)**:
in the second branch of $C_{\tilde{\rho}}$ (where $C_{\tilde{\rho}} < 1$), even with the
sign-corrected exponent $\eta = -\ln(C_{\tilde{\rho}}\tilde{\rho}) > 0$, the theorem's unshifted
schedule condition $\|\lambda_{i+1} - \lambda_i\| \le \min(e^{-\eta i}, \epsilon_1)$ allows at
$i = 0$ any step of length $\min(1, \epsilon_1)$ (exceeding $C_{\tilde{\rho}}$ by the factor
$C_{\tilde{\rho}}^{-1}$). On the same globally compliant `sinPerturbObj` model over the continuous
product Gaussian probability space $\Omega = (\mathrm{Fin}\; 1 \times \mathrm{Fin}\; 2) \to
\mathbb{R}$ with $w_0 = 1/100$ ($\varepsilon_0 = 1/20000$), under both the
`HasBoundedGradVariance`/independence and `HasStepBoundedVariance` formulations, the 1-step
Algorithm 1 schedule $h(1) = 1$ (`IsHomotopySchedule 1 h`, $\lambda_0 = 0, \lambda_1 = 1$)
satisfies $\|\lambda_1 - \lambda_0\| = 1 \le \min(e^{-\eta \cdot 0}, \epsilon_1)$, yet
$\phi_{w_1}(\lambda_1) > \tilde{\rho}\varepsilon_0$. -/
theorem erratum_thm311_else_branch_i_zero_mismatch :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (fStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Set (ℝ × EuclideanSpace ℝ (Fin 1))) (h : ℕ → ℝ)
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (w₀ : Ω → ℝ) (ξ : ℕ → ℕ → Ω → ℝ)
      (δ γ L σSq B μ α r ρTilde η : ℝ) (k n : ℕ),
      HasRegularSolLoc S f fStar ∧
      IsParamLipschitz f δ ∧
      IsOptValLipschitz fStar γ ∧
      HasParamLipschitzGrad f gradF L ∧
      HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g gradF σSq ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ i < n, ∀ s < k, Measurable (ξ i s)) ∧
      (∀ i < n, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lam (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P ∧
      (∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq) ∧
      IsHomotopySchedule n h ∧
      (∀ i, lam i = homotopyScalarSeq h i) ∧
      (∀ i ≤ n, lam i ∈ EuclideanSpace.unitCube 1) ∧
      lam 0 = 0 ∧ lam n = targetParam 1 ∧
      0 < α ∧ α ≤ 1 / L ∧ α * μ ≤ 1 ∧
      σSq / (2 * μ * (1 - ρTilde)) ≤ r ∧ r ≤ B ∧
      (1 - α * μ) ^ k < ρTilde ∧ ρTilde < 1 ∧
      (k : ℝ) < Real.logb (1 - α * μ) ρTilde -
        Real.logb (1 - α * μ) (1 + (δ + γ) / expectedGap P f fStar w₀ (lam 0)) ∧
      hsgdLinearConvConst (1 - α * μ) ρTilde δ γ (expectedGap P f fStar w₀ (lam 0)) k < 1 ∧
      -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
        (expectedGap P f fStar w₀ (lam 0)) k * ρTilde) ≤ η ∧
      (∀ i < n,
        ‖lam (i + 1) - lam i‖ ≤ min (Real.exp (-η * (i : ℝ))) (trackingEps₁ B r δ γ)) ∧
      (∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
        (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq) ∧
      (∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1))) ∧
      expectedGap P f fStar w₀ (lam 0) ≤ r ∧
      ¬ (expectedGap P f fStar (hsgdIter g α k lam w₀ ξ n) (lam n) ≤
        ρTilde ^ n * expectedGap P f fStar w₀ (lam 0) +
          (σSq / (2 * μ)) * ∑ j ∈ Finset.range n, ρTilde ^ j) := by
  let Ω := Fin 1 × Fin 2 → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.pi (fun _ : Fin 1 × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ EuclideanSpace.unitCube 1
  let fStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦ sinPerturbObj (sinPerturbSolTrack lam) lam
  let g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun w _ lam ↦ sinPerturbGrad w lam
  let h : ℕ → ℝ := fun _ ↦ 1
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := homotopyScalarSeq h
  let w₀ : Ω → ℝ := fun _ ↦ 1 / 100
  let ξ : ℕ → ℕ → Ω → ℝ := fun i s ω ↦
    if h : i < 1 ∧ s < 2 then ω (⟨i, h.1⟩, ⟨s, h.2⟩) else 0
  let ω₀ : Ω := 0
  let δ : ℝ := 1 / 10
  let γ : ℝ := 1 / 10
  let L : ℝ := 2
  let σSq : ℝ := 0
  let B : ℝ := 3
  let μ : ℝ := 7 / 10
  let α : ℝ := 1 / 2
  let r : ℝ := 2
  let ρTilde : ℝ := 1 / 2
  have hsched : IsHomotopySchedule 1 h := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      interval_cases i
      exact ⟨zero_lt_one, le_rfl⟩
    · have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_singleton]
  have hlam_mem : ∀ i ≤ 1, lam i ∈ EuclideanSpace.unitCube 1 := fun i hi ↦
    homotopyScalarSeq_mem_unitCube hsched hi
  have hlam0 : lam 0 = 0 := homotopyScalarSeq_zero h
  have hlam1 : lam 1 = targetParam 1 := homotopyScalarSeq_at_n hsched
  have hfstar0 : fStar 0 = 0 := by
    have h0 : sinPerturbSolTrack 0 = 0 := by
      refine (sinPerturbSolTrack_eq_of_grad_eq_zero (EuclideanSpace.zero_mem_unitCube 1) ?_).symm
      simp [sinPerturbGrad_eq]
    dsimp only [fStar]
    rw [h0]
    simp [sinPerturbObj_eq]
  have hgap0 : expectedGap P sinPerturbObj fStar w₀ (lam 0) = 1 / 20000 := by
    rw [show w₀ = fun _ ↦ (1 / 100 : ℝ) from rfl, expectedGap_const, hlam0, hfstar0]
    simp [sinPerturbObj_eq]
    norm_num
  let C : ℝ := hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
    (expectedGap P sinPerturbObj fStar w₀ (lam 0)) 2
  let η : ℝ := -Real.log (C * ρTilde)
  have hnot_br : ¬ ((1 - α * μ) ^ 2 * (1 + (δ + γ) / (1 / 20000 : ℝ)) ≤ ρTilde) := by
    norm_num [α, μ, δ, γ, ρTilde]
  have hbr_lt : ((2 : ℕ) : ℝ) < Real.logb (1 - α * μ) ρTilde -
      Real.logb (1 - α * μ) (1 + (δ + γ) / expectedGap P sinPerturbObj fStar w₀ (lam 0)) := by
    rw [hgap0]
    by_contra hge
    push Not at hge
    exact hnot_br ((branch_iff_ge_logb_sub (by norm_num [α, μ]) (by norm_num [α, μ])
      (by norm_num [ρTilde]) (by norm_num [δ, γ]) (by norm_num) 2).mpr hge)
  have hC_lt_one : C < 1 := by
    dsimp only [C]
    rw [hgap0, hsgdLinearConvConst_def, ite_eq_right hnot_br]
    norm_num [α, μ, δ, γ, ρTilde]
  have hdist : ∀ i < 1,
      ‖lam (i + 1) - lam i‖ ≤ min (Real.exp (-η * (i : ℝ))) (trackingEps₁ B r δ γ) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hstep_le : ‖lam 1 - lam 0‖ ≤ 1 := by
      rw [hlam1, hlam0, ← scalarParam_zero, ← scalarParam_one, norm_scalarParam_sub]
      norm_num
    have h_exp : (1 : ℝ) ≤ Real.exp (-η * ((0 : ℕ) : ℝ)) := by simp
    have h_eps₁ : (1 : ℝ) ≤ trackingEps₁ B r δ γ := by
      rw [trackingEps₁_def]
      norm_num [B, r, δ, γ]
    exact hstep_le.trans (le_min h_exp h_eps₁)
  obtain ⟨hbv_orc, hw₀_meas, hw₀_L2, hξ_meas, hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_all⟩ :=
    gaussian_pi_exact_setup (n := 1) (k := 2) hlam_mem (1 / 100)
  have hpl : ∀ i < 1, ∀ s < 2, HasExpectedPL P sinPerturbObj sinPerturbGrad fStar B μ σSq
      (hsgdInnerIter g α 2 lam w₀ ξ i s) (lam (i + 1)) := by
    intro i hi s hs
    exact hasExpectedPL_of_isPolyakLojasiewicz
      (sinPerturbObj_isPolyakLojasiewicz_sevenTenths (hlam_mem (i + 1) (by omega)))
      (by norm_num [σSq, μ, B]) (hbv_all α i hi s hs).2.1 (hbv_all α i hi s hs).2.2.2.2.1
  have hu1 : 0 ≤ sgdStep g α (targetParam 1) (w₀ ω₀) (ξ 0 0 ω₀) ∧
      sgdStep g α (targetParam 1) (w₀ ω₀) (ξ 0 0 ω₀) ≤ (11 / 200 : ℝ) := by
    dsimp only [α, g]
    rw [sinPerturbDetStep, targetParam_apply, mul_one]
    dsimp only [w₀]
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (1 / 100 : ℝ) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 100 : ℝ))
      linarith
    have hcos_ub : Real.cos (1 / 100 : ℝ) ≤ 1 := Real.cos_le_one _
    constructor <;> linarith
  have hw1_eq : hsgdIter g α 2 lam w₀ ξ 1 ω₀ =
      sgdStep g α (targetParam 1)
        (sgdStep g α (targetParam 1) (w₀ ω₀) (ξ 0 0 ω₀)) (ξ 0 1 ω₀) := by
    rw [hsgdIter_succ, hsgdIter_zero, show lam 1 = targetParam 1 from hlam1]
    simp [sgdIter_succ, sgdIter_zero]
  have hw1_bd : 0 ≤ hsgdIter g α 2 lam w₀ ξ 1 ω₀ ∧
      hsgdIter g α 2 lam w₀ ξ 1 ω₀ ≤ (2 / 25 : ℝ) := by
    rw [hw1_eq]
    dsimp only [α, g]
    rw [sinPerturbDetStep, targetParam_apply, mul_one]
    set u := sgdStep (fun w _ lam ↦ sinPerturbGrad w lam) (1 / 2) (targetParam 1) (w₀ ω₀) (ξ 0 0 ω₀)
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos u := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
      have h2 : u ^ 2 ≤ (11 / 200 : ℝ) ^ 2 := sq_le_sq' (by linarith [hu1.1]) hu1.2
      linarith
    have hcos_ub : Real.cos u ≤ 1 := Real.cos_le_one _
    constructor <;> linarith [hu1.1, hu1.2]
  have hgap1_ge : (3 / 50000 : ℝ) ≤
      expectedGap P sinPerturbObj fStar (hsgdIter g α 2 lam w₀ ξ 1) (lam 1) := by
    have hconst : hsgdIter g α 2 lam w₀ ξ 1 = fun _ ↦ hsgdIter g α 2 lam w₀ ξ 1 ω₀ :=
      funext fun ω ↦ hsgdIter_const_of_exact sinPerturbGrad α 2 lam (1 / 100) ξ 1 ω ω₀
    rw [hconst, expectedGap_const, hlam1]
    exact sinPerturbObj_target_gap_lower hw1_bd.1 hw1_bd.2
  have hreg0 : HasRegularSolLoc S sinPerturbObj fStar := sinPerturbObj_regularity0
  refine ⟨Ω, mΩ, P, hP, sinPerturbObj, sinPerturbGrad, g, fStar, S, h, lam, w₀, ξ,
    δ, γ, L, σSq, B, μ, α, r, ρTilde, η, 2, 1,
    hreg0, sinPerturbObj_regularity1, sinPerturbObj_regularity2,
    ⟨by norm_num [L], fun _ h ↦ sinPerturbObj_hasLipschitzGrad h⟩, hbv_orc,
    hw₀_meas, hw₀_L2, hξ_meas, hg_meas, hξ_indep, hw₀_indep, hbv_map,
    hsched, fun _ ↦ rfl, hlam_mem, hlam0, hlam1,
    by norm_num [α], by norm_num [α, L], by norm_num [α, μ],
    by norm_num [σSq, μ, ρTilde, r], by norm_num [r, B], by norm_num [α, μ, ρTilde],
    by norm_num [ρTilde], hbr_lt, hC_lt_one, le_rfl, hdist, hbv_all α, hpl,
    by rw [hgap0]; norm_num [r], ?_⟩
  intro hle
  rw [hgap0] at hle
  have hrhs : ρTilde ^ 1 * (1 / 20000 : ℝ) + σSq / (2 * μ) * ∑ j ∈ Finset.range 1, ρTilde ^ j <
      (3 / 50000 : ℝ) := by
    norm_num [ρTilde, σSq]
  linarith

private abbrev quadCEObj (w : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := w ^ 2 / 2
private abbrev quadCEGrad (w : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := w
private abbrev quadCEStochGrad (w ξ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := w + ξ
private abbrev quadCEFStar (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 0
private abbrev quadCES : Set (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  ({0} : Set ℝ) ×ˢ EuclideanSpace.unitCube 1
private abbrev quadCEH (_ : ℕ) : ℝ := 1
private abbrev quadCEXi (s : ℕ) (ω : Fin 1 → ℝ) : ℝ := if h : s < 1 then ω ⟨s, h⟩ else 0

private lemma quad_gaussian_counterexample_setup :
    let Ω := Fin 1 → ℝ
    let P : Measure Ω := Measure.pi (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1)
    let lamSeq : ℕ → EuclideanSpace ℝ (Fin 1) := homotopyScalarSeq quadCEH
    let lam : EuclideanSpace ℝ (Fin 1) := targetParam 1
    let w₀ : Ω → ℝ := fun _ ↦ 0
    let ξ_h : ℕ → ℕ → Ω → ℝ := fun _ ↦ quadCEXi
    HasRegularSolLoc quadCES quadCEObj quadCEFStar ∧
      IsParamLipschitz quadCEObj 1 ∧
      IsOptValLipschitz quadCEFStar 1 ∧
      HasParamLipschitzGrad quadCEObj quadCEGrad 1 ∧
      (∀ l ∈ EuclideanSpace.unitCube 1, ∀ w : ℝ, quadCEFStar l ≤ quadCEObj w l) ∧
      HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) quadCEStochGrad quadCEGrad 1 ∧
      lam ∈ EuclideanSpace.unitCube 1 ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ s < 1, Measurable (quadCEXi s)) ∧
      StronglyMeasurable (fun p : ℝ × ℝ ↦ quadCEStochGrad p.1 p.2 lam) ∧
      ProbabilityTheory.iIndepFun (fun s : Fin 1 ↦ quadCEXi s) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin 1) ↦ quadCEXi s ω) P ∧
      (∀ s < 1, HasBoundedGradVariance (P.map (quadCEXi s)) quadCEStochGrad quadCEGrad 1) ∧
      (∀ s < 1, HasStepBoundedVariance P quadCEObj quadCEGrad quadCEStochGrad 1 lam
        (sgdIter quadCEStochGrad 1 lam w₀ quadCEXi s) (quadCEXi s) 1) ∧
      (∀ s ≤ 1, HasExpectedPL P quadCEObj quadCEGrad quadCEFStar (1 / 10) 10 1
        (sgdIter quadCEStochGrad 1 lam w₀ quadCEXi s) lam) ∧
      IsHomotopySchedule 1 quadCEH ∧
      (∀ i, lamSeq i = homotopyScalarSeq quadCEH i) ∧
      (∀ i ≤ 1, lamSeq i ∈ EuclideanSpace.unitCube 1) ∧
      lamSeq 0 = 0 ∧ lamSeq 1 = targetParam 1 ∧ lam = lamSeq 1 ∧
      (∀ i < 1, ∀ s < 1, Measurable (ξ_h i s)) ∧
      (∀ i < 1, StronglyMeasurable (fun p : ℝ × ℝ ↦ quadCEStochGrad p.1 p.2 (lamSeq (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin 1 × Fin 1 ↦ ξ_h p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin 1 × Fin 1) ↦ ξ_h p.1 p.2 ω) P ∧
      (∀ i < 1, ∀ s < 1, HasBoundedGradVariance (P.map (ξ_h i s)) quadCEStochGrad quadCEGrad 1) ∧
      (∀ i < 1, ∀ s < 1, HasStepBoundedVariance P quadCEObj quadCEGrad quadCEStochGrad 1
        (lamSeq (i + 1)) (hsgdInnerIter quadCEStochGrad 1 1 lamSeq w₀ ξ_h i s) (ξ_h i s) 1) ∧
      (∀ i < 1, ∀ s ≤ 1, HasExpectedPL P quadCEObj quadCEGrad quadCEFStar (1 / 10) 10 1
        (hsgdInnerIter quadCEStochGrad 1 1 lamSeq w₀ ξ_h i s) (lamSeq (i + 1))) ∧
      expectedGap P quadCEObj quadCEFStar w₀ lam = 0 ∧
      expectedGap P quadCEObj quadCEFStar (sgdIter quadCEStochGrad 1 lam w₀ quadCEXi 1) lam =
        1 / 2 := by
  intro Ω P lamSeq lam w₀ ξ_h
  let f := quadCEObj
  let gradF := quadCEGrad
  let g := quadCEStochGrad
  let fStar := quadCEFStar
  let S := quadCES
  let h := quadCEH
  let ξ := quadCEXi
  have hP : IsProbabilityMeasure P := inferInstance
  have hslice : ∀ l ∈ EuclideanSpace.unitCube 1, localizedSolSet S f l = {0} := by
    intro l hl
    ext y
    simp only [mem_localizedSolSet_iff, S, quadCES, Set.mem_singleton_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hy, _⟩, _⟩ ↦ hy, fun hy ↦ ?_⟩
    subst hy
    refine ⟨⟨rfl, hl⟩, IsMinOn.isLocalMin (fun w _ ↦ ?_) Filter.univ_mem⟩
    dsimp only [f, quadCEObj]
    norm_num
    positivity
  have hgraph : solutionGraph S f = ({0} : Set ℝ) ×ˢ EuclideanSpace.unitCube 1 := by
    ext p
    simp only [mem_solutionGraph_iff, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp2, hp1⟩
      rw [hslice p.2 hp2, mem_singleton_iff] at hp1
      exact ⟨hp1, hp2⟩
    · rintro ⟨hp1, hp2⟩
      refine ⟨hp2, ?_⟩
      rw [hslice p.2 hp2, mem_singleton_iff]
      exact hp1
  have hreg0 : HasRegularSolLoc S f fStar := by
    refine ⟨Set.prod_mono (Set.subset_univ _) Subset.rfl, fun l hl ↦ ?_, ?_, fun l hl y hy ↦ ?_⟩
    · rw [hslice l hl]
      exact isConnected_singleton
    · rw [hgraph]
      exact isConnected_singleton.prod (isConnected_unitCube 1)
    · rw [hslice l hl, mem_singleton_iff] at hy
      subst hy
      simp [f, fStar, quadCEObj, quadCEFStar]
  have hreg1 : IsParamLipschitz f 1 := ⟨zero_lt_one, fun _ _ _ _ _ ↦ by
    simp only [f, quadCEObj, sub_self, abs_zero]
    positivity⟩
  have hreg2 : IsOptValLipschitz fStar 1 := ⟨zero_lt_one, fun _ _ _ _ ↦ by
    simp only [fStar, quadCEFStar, sub_self, abs_zero]
    positivity⟩
  have hsmooth : HasParamLipschitzGrad f gradF 1 := by
    refine ⟨zero_lt_one, fun _ _ ↦ ?_⟩
    simpa [f, gradF, quadCEObj, quadCEGrad, Real.norm_eq_abs, sq_abs] using
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  have hmin : ∀ l ∈ EuclideanSpace.unitCube 1, ∀ w : ℝ, fStar l ≤ f w l := by
    intro _ _ w
    dsimp only [f, fStar, quadCEObj, quadCEFStar]
    positivity
  have hbv_orc : HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g gradF 1 := by
    simpa [g, gradF, quadCEStochGrad, quadCEGrad] using hasBoundedGradVariance_gaussianReal gradF 1
  have hlam_mem : lam ∈ EuclideanSpace.unitCube 1 := targetParam_mem_unitCube 1
  have hw₀_meas : StronglyMeasurable w₀ := stronglyMeasurable_const
  have hw₀_L2 : MemLp w₀ 2 P := memLp_const _
  have hξ_meas : ∀ s < 1, Measurable (ξ s) := fun s hs ↦ by
    rw [show ξ s = fun ω ↦ ω ⟨s, hs⟩ from by
      ext ω; dsimp only [ξ, quadCEXi]; split_ifs; rfl]
    exact measurable_pi_apply _
  have hg_meas : StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 lam) :=
    Continuous.stronglyMeasurable (continuous_fst.add continuous_snd)
  have hξ_indep : ProbabilityTheory.iIndepFun (fun s : Fin 1 ↦ ξ s) P := by
    have hfun : (fun s : Fin 1 ↦ ξ s) = fun s ω ↦ ω s := by
      ext s ω
      dsimp only [ξ, quadCEXi]
      split_ifs with hlt
      · rfl
      · exact absurd s.isLt hlt
    rw [hfun]
    exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin 1) ↦ ξ s ω) P :=
    ProbabilityTheory.indepFun_const_left _ _
  have hbv_map : ∀ s < 1, HasBoundedGradVariance (P.map (ξ s)) g gradF 1 := by
    intro s hs
    have hmap : P.map (ξ s) = ProbabilityTheory.gaussianReal 0 1 := by
      rw [show ξ s = fun ω ↦ ω ⟨s, hs⟩ from by
        ext ω; dsimp only [ξ, quadCEXi]; split_ifs; rfl]
      exact (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) ⟨s, hs⟩).map_eq
    rw [hmap]
    exact hbv_orc
  have hbv_step :
      ∀ s < 1, HasStepBoundedVariance P f gradF g 1 lam (sgdIter g 1 lam w₀ ξ s) (ξ s) 1 :=
    (sgdIter_memLp_and_stepBoundedVariance 1 hlam_mem hsmooth hw₀_meas hw₀_L2
      hξ_meas hg_meas hξ_indep hw₀_indep hbv_map).2
  have hgap0 : expectedGap P f fStar w₀ lam = 0 := by
    rw [show w₀ = fun _ ↦ (0 : ℝ) from rfl, expectedGap_const]
    simp [f, fStar, quadCEObj, quadCEFStar]
  have hstep1_eq :
      (fun ω ↦ f (sgdIter g 1 lam w₀ ξ 1 ω) lam) = fun ω ↦ (1 / 2 : ℝ) * (ω 0) ^ 2 := by
    ext ω
    simp only [sgdIter_succ, sgdIter_zero, sgdStep_apply, w₀, f, g, ξ,
      quadCEObj, quadCEStochGrad, quadCEXi]
    norm_num
    ring
  have hint_sq : ∫ ω : Ω, (ω 0) ^ 2 ∂P = 1 := by
    have hmap0 : Measure.map (fun ω : Ω ↦ ω 0) P = ProbabilityTheory.gaussianReal 0 1 :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) 0).map_eq
    have hcomp : ∫ ω : Ω, (ω 0) ^ 2 ∂P =
        ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) := by
      rw [← hmap0]
      exact (MeasureTheory.integral_map (φ := fun ω : Ω ↦ ω 0) (measurable_pi_apply 0).aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    norm_num
  have hgap1 : expectedGap P f fStar (sgdIter g 1 lam w₀ ξ 1) lam = 1 / 2 := by
    rw [expectedGap_apply, hstep1_eq, integral_const_mul, hint_sq]
    simp [fStar, quadCEFStar]
  have hpl : ∀ s ≤ 1, HasExpectedPL P f gradF fStar (1 / 10) 10 1 (sgdIter g 1 lam w₀ ξ s) lam := by
    intro s hs
    interval_cases s
    · refine ⟨by norm_num, by norm_num, fun _ ↦ ?_⟩
      rw [sgdIter_zero, hgap0]
      simp [gradF, quadCEGrad, w₀]
    · refine ⟨by norm_num, by norm_num, fun hle ↦ ?_⟩
      rw [hgap1] at hle
      exfalso
      norm_num at hle
  have hsched : IsHomotopySchedule 1 h := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      interval_cases i
      exact ⟨zero_lt_one, le_rfl⟩
    · have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_singleton]
  have hlamSeq_mem : ∀ i ≤ 1, lamSeq i ∈ EuclideanSpace.unitCube 1 := fun i hi ↦
    homotopyScalarSeq_mem_unitCube hsched hi
  have hlamSeq0 : lamSeq 0 = 0 := homotopyScalarSeq_zero h
  have hlamSeq1 : lamSeq 1 = targetParam 1 := homotopyScalarSeq_at_n hsched
  have hlam_eq : lam = lamSeq 1 := hlamSeq1.symm
  have hξh_meas : ∀ i < 1, ∀ s < 1, Measurable (ξ_h i s) := fun _ _ s hs ↦ hξ_meas s hs
  have hgh_meas : ∀ i < 1, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lamSeq (i + 1))) :=
    fun _ _ ↦ hg_meas
  have hξh_indep : ProbabilityTheory.iIndepFun (fun p : Fin 1 × Fin 1 ↦ ξ_h p.1 p.2) P := by
    have hfun : (fun p : Fin 1 × Fin 1 ↦ ξ_h p.1 p.2) = fun p ω ↦ ω p.2 := by
      ext p ω
      dsimp only [ξ_h, ξ, quadCEXi]
      split_ifs with hlt
      · simp [Fin.eq_zero p.2]
      · exact absurd p.2.isLt hlt
    rw [hfun]
    exact (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)).precomp
      (β := fun _ : Fin 1 ↦ ℝ) (fun p₁ p₂ hp ↦ Prod.ext (Subsingleton.elim _ _) hp)
  have hw₀h_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin 1 × Fin 1) ↦ ξ_h p.1 p.2 ω) P :=
    ProbabilityTheory.indepFun_const_left _ _
  have hbvh_map : ∀ i < 1, ∀ s < 1, HasBoundedGradVariance (P.map (ξ_h i s)) g gradF 1 :=
    fun _ _ s hs ↦ hbv_map s hs
  have hbvh_step : ∀ i < 1, ∀ s < 1, HasStepBoundedVariance P f gradF g 1 (lamSeq (i + 1))
      (hsgdInnerIter g 1 1 lamSeq w₀ ξ_h i s) (ξ_h i s) 1 :=
    (hsgdIter_memLp_and_stepBoundedVariance 1 1 1 hlamSeq_mem hsmooth hw₀_meas hw₀_L2
      hξh_meas hgh_meas hξh_indep hw₀h_indep hbvh_map).2.2.1
  have hplh : ∀ i < 1, ∀ s ≤ 1, HasExpectedPL P f gradF fStar (1 / 10) 10 1
      (hsgdInnerIter g 1 1 lamSeq w₀ ξ_h i s) (lamSeq (i + 1)) := by
    intro i hi s hs
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [hsgdInnerIter_def, hsgdIter_zero, hlam_eq] using hpl s hs
  exact ⟨hreg0, hreg1, hreg2, hsmooth, hmin, hbv_orc, hlam_mem, hw₀_meas, hw₀_L2, hξ_meas,
    hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_step, hpl, hsched, fun _ ↦ rfl, hlamSeq_mem,
    hlamSeq0, hlamSeq1, hlam_eq, hξh_meas, hgh_meas, hξh_indep, hw₀h_indep, hbvh_map, hbvh_step,
    hplh, hgap0, hgap1⟩

/-- **Proposition 3.7 / D.1 Erratum (`iclr2021_conference.tex:291-293, 604-630`)**: omitting
$\alpha \mu \le 1$ in Proposition 3.7 / Proposition D.1 invalidates
sublevel invariance $\phi_{w_t}(\lambda) \le B \implies \phi_{w_{t+1}}(\lambda) \le B$. On the
globally regular, $1$-smooth quadratic $f(w, \lambda) = w^2 / 2$ ($f^*(\lambda) = 0$) over the
continuous Gaussian space $\Omega = \mathrm{Fin}\; 1 \to \mathbb{R}$ with $g(w, \xi, \lambda) = w +
\xi$, $\xi \sim \mathcal{N}(0, 1)$ ($\sigma^2 = 1$), $\alpha = 1/L = 1$, $\mu = 10$, $B = 1/10 >
\frac{\sigma^2}{2\mu} = 1/20$, $k = 1$, and $w_0 = 0$, every standing and local hypothesis
(Assumptions 3.1–3.6 along the entire trajectory $s \le k$, independence, `HasStepBoundedVariance`,
and $\phi_{w_0}(\lambda) = 0 \le B$) holds, yet $\phi_{w_1}(\lambda) = 1/2 > 1/10 = B$. -/
theorem erratum_prop37_missing_alpha_mu_le_one :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (fStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
      (lam : EuclideanSpace ℝ (Fin 1)) (w₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ)
      (h : ℕ → ℝ) (lamSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (ξ_h : ℕ → ℕ → Ω → ℝ)
      (δ γ L σSq B μ α : ℝ) (k : ℕ),
      HasRegularSolLoc S f fStar ∧
      IsParamLipschitz f δ ∧
      IsOptValLipschitz fStar γ ∧
      HasParamLipschitzGrad f gradF L ∧
      (∀ l ∈ EuclideanSpace.unitCube 1, ∀ w : ℝ, fStar l ≤ f w l) ∧
      HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g gradF σSq ∧
      lam ∈ EuclideanSpace.unitCube 1 ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ s < k, Measurable (ξ s)) ∧
      StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 lam) ∧
      ProbabilityTheory.iIndepFun (fun s : Fin k ↦ ξ s) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin k) ↦ ξ s ω) P ∧
      (∀ s < k, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq) ∧
      (∀ s < k, HasStepBoundedVariance P f gradF g α lam (sgdIter g α lam w₀ ξ s) (ξ s) σSq) ∧
      (∀ s ≤ k, HasExpectedPL P f gradF fStar B μ σSq (sgdIter g α lam w₀ ξ s) lam) ∧
      IsHomotopySchedule 1 h ∧
      (∀ i, lamSeq i = homotopyScalarSeq h i) ∧
      (∀ i ≤ 1, lamSeq i ∈ EuclideanSpace.unitCube 1) ∧
      lamSeq 0 = 0 ∧ lamSeq 1 = targetParam 1 ∧ lam = lamSeq 1 ∧
      (∀ i < 1, ∀ s < k, Measurable (ξ_h i s)) ∧
      (∀ i < 1, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lamSeq (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin 1 × Fin k ↦ ξ_h p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin 1 × Fin k) ↦ ξ_h p.1 p.2 ω) P ∧
      (∀ i < 1, ∀ s < k, HasBoundedGradVariance (P.map (ξ_h i s)) g gradF σSq) ∧
      (∀ i < 1, ∀ s < k, HasStepBoundedVariance P f gradF g α (lamSeq (i + 1))
        (hsgdInnerIter g α k lamSeq w₀ ξ_h i s) (ξ_h i s) σSq) ∧
      (∀ i < 1, ∀ s ≤ k, HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k lamSeq w₀ ξ_h i s) (lamSeq (i + 1))) ∧
      k = 1 ∧ 0 < σSq ∧ 0 < α ∧ α = 1 / L ∧ α ≤ 1 / L ∧
      expectedGap P f fStar w₀ lam ≤ B ∧
      ¬ (expectedGap P f fStar (sgdIter g α lam w₀ ξ 1) lam ≤ B) ∧
      ¬ (expectedGap P f fStar (hsgdInnerIter g α k lamSeq w₀ ξ_h 0 1) (lamSeq 1) ≤ B) := by
  let Ω := Fin 1 → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.pi (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 1) := homotopyScalarSeq quadCEH
  let lam : EuclideanSpace ℝ (Fin 1) := targetParam 1
  let w₀ : Ω → ℝ := fun _ ↦ 0
  let ξ_h : ℕ → ℕ → Ω → ℝ := fun _ ↦ quadCEXi
  obtain ⟨hreg0, hreg1, hreg2, hsmooth, hmin, hbv_orc, hlam_mem, hw₀_meas, hw₀_L2, hξ_meas,
    hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_step, hpl, hsched, hlamSeq_def, hlamSeq_mem,
    hlamSeq0, hlamSeq1, hlam_eq, hξh_meas, hgh_meas, hξh_indep, hw₀h_indep, hbvh_map, hbvh_step,
    hplh, hgap0, hgap1⟩ := quad_gaussian_counterexample_setup
  refine ⟨Ω, mΩ, P, hP, quadCEObj, quadCEGrad, quadCEStochGrad, quadCEFStar, quadCES, lam, w₀,
    quadCEXi, quadCEH, lamSeq, ξ_h,
    1, 1, 1, 1, 1 / 10, 10, 1, 1,
    hreg0, hreg1, hreg2, hsmooth, hmin, hbv_orc, hlam_mem, hw₀_meas, hw₀_L2, hξ_meas,
    hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_step, hpl, hsched, hlamSeq_def, hlamSeq_mem,
    hlamSeq0, hlamSeq1, hlam_eq, hξh_meas, hgh_meas, hξh_indep, hw₀h_indep, hbvh_map, hbvh_step,
    hplh, rfl, zero_lt_one, zero_lt_one, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hgap0]
    norm_num
  · rw [hgap1]
    norm_num
  · dsimp only [lamSeq]
    rw [hsgdInnerIter_def, hsgdIter_zero, ← hlam_eq, hgap1]
    norm_num

/-- **Theorem 3.8 / E.1 Erratum (`iclr2021_conference.tex:298-305, 634-683`)**: omitting $\alpha
\mu \le 1$ (equivalently $\mu \le L$ at
$\alpha = 1 / L$) in Theorem 3.8 / Theorem E.1 invalidates the convergence bound
$\phi_{w_t}(\lambda) \le (1 - \alpha\mu)^t \phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu}$ already
at $t = 1$. On the same globally regular, $1$-smooth quadratic $f(w, \lambda) = w^2 / 2$
($f^*(\lambda) = 0$) over the continuous Gaussian space $\Omega = \mathrm{Fin}\; 1 \to \mathbb{R}$
with $g(w, \xi, \lambda) = w + \xi$, $\xi \sim \mathcal{N}(0, 1)$ ($\sigma^2 = 1$), $\alpha = 1/L
= 1$, $\mu = 10$, $B = 1/10 > \frac{\sigma^2}{2\mu} = 1/20$, $k = 1$, and $w_0 = 0$, all
standing and local hypotheses hold for all $s \le k$, yet $\phi_{w_1}(\lambda) = 1/2 > 1/20 =
(1 - \alpha\mu)^1 \phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu} = (1 - \mu / L)^1
\phi_{w_0}(\lambda) + \frac{\sigma^2}{2\mu}$. -/
theorem erratum_thm38_missing_alpha_mu_le_one :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (fStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
      (lam : EuclideanSpace ℝ (Fin 1)) (w₀ : Ω → ℝ) (ξ : ℕ → Ω → ℝ)
      (h : ℕ → ℝ) (lamSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (ξ_h : ℕ → ℕ → Ω → ℝ)
      (δ γ L σSq B μ α : ℝ) (k : ℕ),
      HasRegularSolLoc S f fStar ∧
      IsParamLipschitz f δ ∧
      IsOptValLipschitz fStar γ ∧
      HasParamLipschitzGrad f gradF L ∧
      (∀ l ∈ EuclideanSpace.unitCube 1, ∀ w : ℝ, fStar l ≤ f w l) ∧
      HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 1) g gradF σSq ∧
      lam ∈ EuclideanSpace.unitCube 1 ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ s < k, Measurable (ξ s)) ∧
      StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 lam) ∧
      ProbabilityTheory.iIndepFun (fun s : Fin k ↦ ξ s) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (s : Fin k) ↦ ξ s ω) P ∧
      (∀ s < k, HasBoundedGradVariance (P.map (ξ s)) g gradF σSq) ∧
      (∀ s < k, HasStepBoundedVariance P f gradF g α lam (sgdIter g α lam w₀ ξ s) (ξ s) σSq) ∧
      (∀ s ≤ k, HasExpectedPL P f gradF fStar B μ σSq (sgdIter g α lam w₀ ξ s) lam) ∧
      IsHomotopySchedule 1 h ∧
      (∀ i, lamSeq i = homotopyScalarSeq h i) ∧
      (∀ i ≤ 1, lamSeq i ∈ EuclideanSpace.unitCube 1) ∧
      lamSeq 0 = 0 ∧ lamSeq 1 = targetParam 1 ∧ lam = lamSeq 1 ∧
      (∀ i < 1, ∀ s < k, Measurable (ξ_h i s)) ∧
      (∀ i < 1, StronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2 (lamSeq (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin 1 × Fin k ↦ ξ_h p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin 1 × Fin k) ↦ ξ_h p.1 p.2 ω) P ∧
      (∀ i < 1, ∀ s < k, HasBoundedGradVariance (P.map (ξ_h i s)) g gradF σSq) ∧
      (∀ i < 1, ∀ s < k, HasStepBoundedVariance P f gradF g α (lamSeq (i + 1))
        (hsgdInnerIter g α k lamSeq w₀ ξ_h i s) (ξ_h i s) σSq) ∧
      (∀ i < 1, ∀ s ≤ k, HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k lamSeq w₀ ξ_h i s) (lamSeq (i + 1))) ∧
      k = 1 ∧ 0 < σSq ∧ 0 < α ∧ α = 1 / L ∧ α ≤ 1 / L ∧
      expectedGap P f fStar w₀ lam ≤ B ∧
      ¬ (expectedGap P f fStar (sgdIter g α lam w₀ ξ 1) lam ≤
        (1 - α * μ) ^ 1 * expectedGap P f fStar w₀ lam + σSq / (2 * μ)) ∧
      ¬ (expectedGap P f fStar (sgdIter g α lam w₀ ξ 1) lam ≤
        (1 - μ / L) ^ 1 * expectedGap P f fStar w₀ lam + σSq / (2 * μ)) ∧
      ¬ (expectedGap P f fStar (hsgdInnerIter g α k lamSeq w₀ ξ_h 0 1) (lamSeq 1) ≤
        (1 - α * μ) ^ 1 * expectedGap P f fStar (hsgdIter g α k lamSeq w₀ ξ_h 0) (lamSeq 1) +
          σSq / (2 * μ)) := by
  let Ω := Fin 1 → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.pi (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 1) := homotopyScalarSeq quadCEH
  let lam : EuclideanSpace ℝ (Fin 1) := targetParam 1
  let w₀ : Ω → ℝ := fun _ ↦ 0
  let ξ_h : ℕ → ℕ → Ω → ℝ := fun _ ↦ quadCEXi
  obtain ⟨hreg0, hreg1, hreg2, hsmooth, hmin, hbv_orc, hlam_mem, hw₀_meas, hw₀_L2, hξ_meas,
    hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_step, hpl, hsched, hlamSeq_def, hlamSeq_mem,
    hlamSeq0, hlamSeq1, hlam_eq, hξh_meas, hgh_meas, hξh_indep, hw₀h_indep, hbvh_map, hbvh_step,
    hplh, hgap0, hgap1⟩ := quad_gaussian_counterexample_setup
  refine ⟨Ω, mΩ, P, hP, quadCEObj, quadCEGrad, quadCEStochGrad, quadCEFStar, quadCES, lam, w₀,
    quadCEXi, quadCEH, lamSeq, ξ_h,
    1, 1, 1, 1, 1 / 10, 10, 1, 1,
    hreg0, hreg1, hreg2, hsmooth, hmin, hbv_orc, hlam_mem, hw₀_meas, hw₀_L2, hξ_meas,
    hg_meas, hξ_indep, hw₀_indep, hbv_map, hbv_step, hpl, hsched, hlamSeq_def, hlamSeq_mem,
    hlamSeq0, hlamSeq1, hlam_eq, hξh_meas, hgh_meas, hξh_indep, hw₀h_indep, hbvh_map, hbvh_step,
    hplh, rfl, zero_lt_one, zero_lt_one, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hgap0]
    norm_num
  · rw [hgap0, hgap1]
    norm_num
  · rw [hgap0, hgap1]
    norm_num
  · dsimp only [lamSeq]
    rw [hsgdInnerIter_def, hsgdIter_zero, ← hlam_eq, hgap0, hgap1]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2011_10298

end
