module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Pesquet, Audrey Repetti,
   Matthieu Terris, Yves Wiaux, "Learning Maximally Monotone Operators for Image Recovery",
   arXiv:2012.13247v2, https://arxiv.org/abs/2012.13247. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13247.ForwardBackwardPnP
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Jacobian Regularization, Exterior Penalty Training, and Residual Ratio Monotonicity

This module formalizes Sections 3.2 and 4.2 of Jean-Christophe Pesquet, Audrey Repetti, Matthieu
Terris, and Yves Wiaux, *Learning Maximally Monotone Operators for Image Recovery*
(`arXiv:2012.13247v2`):

- **Jacobian characterization of nonexpansiveness (Eq. (3.7))**: equivalence
  between global $1$-Lipschitz continuity of a differentiable operator $Q : H \to H$ and the
  pointwise operator-norm bound $\|\mathrm{D}Q(x)\| \le 1$
  (`lipschitzWith_one_iff_opNorm_fderiv_le_one`).
- **Exterior penalty training (Eqs. (3.8)–(3.10))**: convex interpolation point `xTilde`,
  per-sample penalty loss `penaltyLossEll`, total Jacobian-penalized training objective
  `trainingPenaltyObjective`, the repaired convergence and finite-threshold feasibility theorem
  (`exterior_penalty_convergence`), a differentiable `FeedforwardNet` counterexample
  (`exterior_penalty_raw_limit_counterexample`) showing why the raw unclipped Jacobian norm squared
  need not admit a limit without `limsup` or clipping, and a differentiable `FeedforwardNet`
  counterexample (`exterior_penalty_infeasible_counterexample`) showing that the feasibility
  hypothesis cannot be omitted.
- **Residual ratio monotonicity (Eq. (4.4))**: antitonicity of unnormalized successive
  residuals $\|x_n - x_{n-1}\|$ (`antitone_norm_sub_succ`) and of the normalized ratio
  $c_n = \|x_n - x_{n-1}\| / \|x_0\|$ for nonzero $x_0$ (`residualRatio`,
  `antitone_residualRatio`, `antitone_residualRatio_pnpForwardBackwardSeq`).

## Main declarations

- `Papers.arxiv_2012_13247.lipschitzWith_one_iff_opNorm_fderiv_le_one`
- `Papers.arxiv_2012_13247.xTilde`,
  `Papers.arxiv_2012_13247.penaltyLossEll`,
  `Papers.arxiv_2012_13247.trainingPenaltyObjective`,
  `Papers.arxiv_2012_13247.exterior_penalty_convergence`,
  `Papers.arxiv_2012_13247.exterior_penalty_raw_limit_counterexample`,
  `Papers.arxiv_2012_13247.exterior_penalty_infeasible_counterexample`
- `Papers.arxiv_2012_13247.residualRatio`,
  `Papers.arxiv_2012_13247.antitone_norm_sub_succ`,
  `Papers.arxiv_2012_13247.antitone_residualRatio`,
  `Papers.arxiv_2012_13247.antitone_residualRatio_pnpForwardBackwardSeq`

## Source correspondence

- Eq. (3.7) (Section 3.2): `lipschitzWith_one_iff_opNorm_fderiv_le_one`.
- Eqs. (3.8)–(3.10) (Section 3.2): `xTilde`, `penaltyLossEll`, `trainingPenaltyObjective`,
  `exterior_penalty_convergence`, `exterior_penalty_raw_limit_counterexample`,
  `exterior_penalty_infeasible_counterexample`.
- Eq. (4.4) (Section 4.2): `residualRatio`, `antitone_norm_sub_succ`,
  `antitone_residualRatio`, `antitone_residualRatio_pnpForwardBackwardSeq`.

## Formalization notes

- In Section 3.2 (Eqs. (3.9)–(3.10)), the paper states
  that for global minimizers $\widehat{\theta}_\lambda$ ($\lambda > 0$),
  $\lim_{\lambda \to +\infty} \|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2
  \le 1 - \varepsilon$ and consequently
  $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\| \le 1$ for sufficiently large
  $\lambda$. Two standard qualifications are required:
  (1) because all parameters in the sublevel set
  $\|\mathrm{D}Q_\theta(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$ incur the identical penalty
  $\lambda(1 - \varepsilon)$, the raw limit
  $\lim_{\lambda \to +\infty} \|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2$
  need not exist even when the constraint set is nonempty and all data-fit terms vanish at
  optimal parameters (`exterior_penalty_raw_limit_counterexample`); and
  (2) nonemptiness of the feasible set ($\exists \theta_0$,
  $\|\mathrm{D}Q_{\theta_0}(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$ for all $\ell$, standard
  in exterior penalty convergence) is needed so that the parameterized network family can realize
  Jacobian norm at most $\sqrt{1 - \varepsilon}$ (`exterior_penalty_infeasible_counterexample`).
  Both counterexamples and the sharp repaired statement (`exterior_penalty_convergence`) are
  formalized below.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2012_13247

/-! ### Jacobian Characterization and Exterior Penalty Training -/

section JacobianAndPenalty

/-- **Jacobian characterization of nonexpansiveness**: a differentiable map $Q : H \to H$ on a
real inner product space is $1$-Lipschitz if and only if $\|\mathrm{D}Q(x)\| \le 1$ for every
$x \in H$. -/
theorem lipschitzWith_one_iff_opNorm_fderiv_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : H → H} (hQ_diff : Differentiable ℝ Q) :
    LipschitzWith 1 Q ↔ ∀ x : H, ‖fderiv ℝ Q x‖ ≤ 1 := by
  constructor
  · intro hQ _
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ hQ
  · intro hbound
    exact lipschitzWith_of_nnNorm_fderiv_le hQ_diff
      (fun x ↦ show ‖fderiv ℝ Q x‖₊ ≤ (1 : ℝ≥0) from hbound x)

/-- Convex interpolation point $\widetilde{x}_\ell = \varrho_\ell \overline{x}_\ell +
(1 - \varrho_\ell) \widetilde{J}(y_\ell)$ between ground truth $\overline{x}_\ell$ and
denoised estimate $\widetilde{J}(y_\ell)$. -/
def xTilde {H : Type*} [AddCommGroup H] [Module ℝ H]
    (xBar y : H) (ϱ : ℝ) (Jtilde : H → H) : H :=
  ϱ • xBar + (1 - ϱ) • Jtilde y

/-- Definitional unfolding of `xTilde`. -/
theorem xTilde_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (xBar y : H) (ϱ : ℝ) (Jtilde : H → H) :
    xTilde xBar y ϱ Jtilde = ϱ • xBar + (1 - ϱ) • Jtilde y := rfl

/-- Evaluation formula for `xTilde`. -/
@[simp, grind =]
theorem xTilde_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (xBar y : H) (ϱ : ℝ) (Jtilde : H → H) :
    xTilde xBar y ϱ Jtilde = ϱ • xBar + (1 - ϱ) • Jtilde y := rfl

/-- Per-sample Jacobian-penalized training loss
$\Phi_\ell(\theta) = \|\widetilde{J}(y_\ell) - \overline{x}_\ell\|^2 +
\lambda \max\{\|\mathrm{D}Q(\widetilde{x}_\ell)\|^2, 1 - \varepsilon\}$. -/
noncomputable def penaltyLossEll {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Jtilde Q : H → H) (xBar y : H) (ϱ lam ε : ℝ) : ℝ :=
  ‖Jtilde y - xBar‖ ^ 2 + lam * max (‖fderiv ℝ Q (xTilde xBar y ϱ Jtilde)‖ ^ 2) (1 - ε)

/-- Definitional unfolding of `penaltyLossEll`. -/
theorem penaltyLossEll_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Jtilde Q : H → H) (xBar y : H) (ϱ lam ε : ℝ) :
    penaltyLossEll Jtilde Q xBar y ϱ lam ε =
      ‖Jtilde y - xBar‖ ^ 2 + lam * max (‖fderiv ℝ Q (xTilde xBar y ϱ Jtilde)‖ ^ 2) (1 - ε) := rfl

/-- Evaluation formula for `penaltyLossEll`. -/
@[simp, grind =]
theorem penaltyLossEll_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Jtilde Q : H → H) (xBar y : H) (ϱ lam ε : ℝ) :
    penaltyLossEll Jtilde Q xBar y ϱ lam ε =
      ‖Jtilde y - xBar‖ ^ 2 + lam * max (‖fderiv ℝ Q (xTilde xBar y ϱ Jtilde)‖ ^ 2) (1 - ε) := rfl

/-- Total Jacobian-penalized training objective $\sum_{\ell=1}^L \Phi_\ell(\theta)$. -/
noncomputable def trainingPenaltyObjective {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : ℕ} (Jtilde Q : H → H) (xBar y : Fin L → H) (ϱ : Fin L → ℝ) (lam ε : ℝ) : ℝ :=
  ∑ ℓ : Fin L, penaltyLossEll Jtilde Q (xBar ℓ) (y ℓ) (ϱ ℓ) lam ε

/-- Definitional unfolding of `trainingPenaltyObjective`. -/
theorem trainingPenaltyObjective_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : ℕ} (Jtilde Q : H → H) (xBar y : Fin L → H) (ϱ : Fin L → ℝ) (lam ε : ℝ) :
    trainingPenaltyObjective Jtilde Q xBar y ϱ lam ε =
      ∑ ℓ : Fin L, penaltyLossEll Jtilde Q (xBar ℓ) (y ℓ) (ϱ ℓ) lam ε := rfl

/-- Evaluation formula for `trainingPenaltyObjective`. -/
@[simp, grind =]
theorem trainingPenaltyObjective_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : ℕ} (Jtilde Q : H → H) (xBar y : Fin L → H) (ϱ : Fin L → ℝ) (lam ε : ℝ) :
    trainingPenaltyObjective Jtilde Q xBar y ϱ lam ε =
      ∑ ℓ : Fin L, penaltyLossEll Jtilde Q (xBar ℓ) (y ℓ) (ϱ ℓ) lam ε := rfl

private lemma norm_le_of_sq_le_one {a : ℝ} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  nlinarith [sq_nonneg (a - 1)]

/-- **Repaired exterior penalty convergence and finite-threshold feasibility**: under feasibility
of $\|\mathrm{D}Q_{\theta_0}(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$ for some parameter
$\theta_0$ and $\varepsilon \in (0, 1)$, any family of global minimizers $\widehat{\theta}_\lambda$
($\lambda > 0$) of the Jacobian-penalized training objective satisfies:
1. $\max\{\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2, 1 - \varepsilon\}
   \to 1 - \varepsilon$ as $\lambda \to +\infty$ for every $\ell$;
2. $\limsup_{\lambda \to +\infty}
   \|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$
   for every $\ell$;
3. There exists $\overline{\lambda} > 0$ such that for all $\lambda \ge \overline{\lambda}$ and
   all $\ell$, $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\| \le 1$. -/
theorem exterior_penalty_convergence {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {L P : ℕ}
    (Q : EuclideanSpace ℝ (Fin P) → H → H)
    (xBar y : Fin L → H) (ϱ : Fin L → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas :
      let Jtilde : EuclideanSpace ℝ (Fin P) → H → H :=
        fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
      ∃ θ₀ : EuclideanSpace ℝ (Fin P), ∀ ℓ : Fin L,
        ‖fderiv ℝ (Q θ₀) (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde θ₀))‖ ^ 2 ≤ 1 - ε)
    (θHat : ℝ → EuclideanSpace ℝ (Fin P))
    (hmin :
      let Jtilde : EuclideanSpace ℝ (Fin P) → H → H :=
        fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
      ∀ lam : ℝ, 0 < lam →
        IsMinOn (fun θ ↦ trainingPenaltyObjective (Jtilde θ) (Q θ) xBar y ϱ lam ε)
          Set.univ (θHat lam)) :
    let Jtilde : EuclideanSpace ℝ (Fin P) → H → H :=
      fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
    (∀ ℓ : Fin L,
      Tendsto (fun lam : ℝ ↦
        max (‖fderiv ℝ (Q (θHat lam))
          (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2) (1 - ε))
        atTop (𝓝 (1 - ε))) ∧
    (∀ ℓ : Fin L,
      atTop.IsBoundedUnder (· ≤ ·) (fun lam : ℝ ↦
        ‖fderiv ℝ (Q (θHat lam))
          (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (fun lam : ℝ ↦
        ‖fderiv ℝ (Q (θHat lam))
          (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2) ∧
      Filter.limsup (fun lam : ℝ ↦
        ‖fderiv ℝ (Q (θHat lam))
          (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2)
        atTop ≤ 1 - ε) ∧
    (∃ lambdabar : ℝ, 0 < lambdabar ∧ ∀ lam : ℝ, lambdabar ≤ lam → ∀ ℓ : Fin L,
      ‖fderiv ℝ (Q (θHat lam))
        (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ≤ 1) := by
  dsimp only
  let Jtilde : EuclideanSpace ℝ (Fin P) → H → H := fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
  obtain ⟨θ₀, hθ₀⟩ := hfeas
  let D : EuclideanSpace ℝ (Fin P) → ℝ :=
    fun θ ↦ ∑ ℓ : Fin L, ‖Jtilde θ (y ℓ) - xBar ℓ‖ ^ 2
  let M : EuclideanSpace ℝ (Fin P) → Fin L → ℝ :=
    fun θ ℓ ↦ max (‖fderiv ℝ (Q θ) (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde θ))‖ ^ 2) (1 - ε)
  have hD_nn : ∀ θ, 0 ≤ D θ := fun θ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hobj_eq : ∀ θ lam,
      trainingPenaltyObjective (Jtilde θ) (Q θ) xBar y ϱ lam ε =
        D θ + lam * ∑ ℓ : Fin L, M θ ℓ := by
    intro θ lam
    simp only [trainingPenaltyObjective_apply, penaltyLossEll_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, D, M]
  have hM_θ₀ : ∀ ℓ : Fin L, M θ₀ ℓ = 1 - ε := fun ℓ ↦ max_eq_right (hθ₀ ℓ)
  have hupper : ∀ lam : ℝ, 0 < lam → ∀ ℓ : Fin L, M (θHat lam) ℓ ≤ (1 - ε) + D θ₀ / lam := by
    intro lam hlam ℓ
    have hle_min : trainingPenaltyObjective (Jtilde (θHat lam)) (Q (θHat lam)) xBar y ϱ lam ε ≤
        trainingPenaltyObjective (Jtilde θ₀) (Q θ₀) xBar y ϱ lam ε :=
      hmin lam hlam (Set.mem_univ θ₀)
    rw [hobj_eq, hobj_eq] at hle_min
    have hsum_θ₀ : ∑ ℓ' : Fin L, M θ₀ ℓ' = ∑ _ : Fin L, (1 - ε) :=
      Finset.sum_congr rfl fun ℓ' _ ↦ hM_θ₀ ℓ'
    have hdiff_nn : ∀ ℓ' : Fin L, 0 ≤ M (θHat lam) ℓ' - (1 - ε) :=
      fun ℓ' ↦ sub_nonneg.mpr (le_max_right _ _)
    have hsingle : M (θHat lam) ℓ - (1 - ε) ≤ ∑ ℓ' : Fin L, (M (θHat lam) ℓ' - (1 - ε)) :=
      Finset.single_le_sum (fun ℓ' _ ↦ hdiff_nn ℓ') (Finset.mem_univ ℓ)
    have hsum_diff : (∑ ℓ' : Fin L, (M (θHat lam) ℓ' - (1 - ε))) =
        (∑ ℓ' : Fin L, M (θHat lam) ℓ') - ∑ _ : Fin L, (1 - ε) := by
      simp only [Finset.sum_sub_distrib]
    have hmul_le : lam * ((∑ ℓ' : Fin L, M (θHat lam) ℓ') - ∑ _ : Fin L, (1 - ε)) ≤ D θ₀ := by
      have h0 := hD_nn (θHat lam)
      rw [hsum_θ₀] at hle_min
      nlinarith
    have hdiv_le : (∑ ℓ' : Fin L, M (θHat lam) ℓ') - ∑ _ : Fin L, (1 - ε) ≤ D θ₀ / lam :=
      (le_div_iff₀' hlam).mpr hmul_le
    linarith
  have hconc1 : ∀ ℓ : Fin L, Tendsto (fun lam : ℝ ↦ M (θHat lam) ℓ) atTop (𝓝 (1 - ε)) := by
    intro ℓ
    have hdiv_zero : Tendsto (fun lam : ℝ ↦ D θ₀ / lam) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim_up : Tendsto (fun lam : ℝ ↦ (1 - ε) + D θ₀ / lam) atTop (𝓝 (1 - ε)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up
      (Eventually.of_forall fun _ ↦ le_max_right _ _) ?_
    exact eventually_atTop.mpr ⟨1, fun lam hlam ↦ hupper lam (by linarith) ℓ⟩
  refine ⟨hconc1, fun ℓ ↦ ?_, ?_⟩
  · let u : ℝ → ℝ :=
      fun lam ↦ ‖fderiv ℝ (Q (θHat lam)) (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2
    have hbdd : atTop.IsBoundedUnder (· ≤ ·) u := by
      refine ⟨(1 - ε) + 1, ?_⟩
      rw [eventually_map]
      filter_upwards [(tendsto_order.mp (hconc1 ℓ)).2 ((1 - ε) + 1) (by linarith)] with lam hlam
      exact (le_max_left _ _).trans hlam.le
    have hcobdd : atTop.IsCoboundedUnder (· ≤ ·) u :=
      isCoboundedUnder_le_of_le atTop (x := 0) (fun _ ↦ sq_nonneg _)
    refine ⟨hbdd, hcobdd, le_of_forall_pos_lt_add fun η hη ↦ ?_⟩
    have hev : ∀ᶠ lam : ℝ in atTop, u lam ≤ (1 - ε) + η / 2 := by
      filter_upwards [(tendsto_order.mp (hconc1 ℓ)).2 ((1 - ε) + η / 2) (by linarith)] with
        lam hlam
      exact (le_max_left _ _).trans hlam.le
    exact (limsup_le_of_le hcobdd hev).trans_lt (by linarith)
  · refine ⟨(D θ₀ + 1) / ε, div_pos (by linarith [hD_nn θ₀]) hε.1, fun lam hlam ℓ ↦ ?_⟩
    have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (by linarith [hD_nn θ₀]) hε.1) hlam
    have hdiv_lt : D θ₀ / lam < ε := by
      rw [div_lt_iff₀ hlam_pos]
      have hmul : (D θ₀ + 1) / ε * ε ≤ lam * ε :=
        mul_le_mul_of_nonneg_right hlam hε.1.le
      rw [div_mul_cancel₀ _ hε.1.ne'] at hmul
      linarith
    have hsq_le :
        ‖fderiv ℝ (Q (θHat lam)) (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2 ≤ 1 := by
      have hm := hupper lam hlam_pos ℓ
      have hle_m :
          ‖fderiv ℝ (Q (θHat lam)) (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ^ 2 ≤
            M (θHat lam) ℓ :=
        le_max_left _ _
      linarith
    exact norm_le_of_sq_le_one hsq_le

/-- **Counterexample to raw unclipped Jacobian limit**: on $H = \mathbb{R}^1$ with $P = L = 1$,
$\overline{x}_0 = 0$, noisy observation $y_0 = 1 \neq \overline{x}_0$, interpolation weight
$\varrho_0 = 1/2 \in (0, 1)$, $\varepsilon = 1/2 \in (0, 1)$, and the differentiable $1$-layer
affine feedforward neural network family $Q_\theta(x) = \theta_0 (x - 1) - 1$, feasibility holds
and there exists an oscillating family of global minimizers $\widehat{\theta}_\lambda$
($\lambda > 0$) such that $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_0)\|^2$
alternates between $0$ and $1/2$ and therefore admits no limit as $\lambda \to +\infty$. -/
theorem exterior_penalty_raw_limit_counterexample :
    ∃ (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xBar y : Fin 1 → EuclideanSpace ℝ (Fin 1)) (ϱ : Fin 1 → ℝ) (ε : ℝ),
      (∃ net : EuclideanSpace ℝ (Fin 1) → FeedforwardNet (EuclideanSpace ℝ (Fin 1)) 1,
        ∀ θ, Q θ = (net θ).eval) ∧
      (∀ θ, Differentiable ℝ (Q θ)) ∧
      y 0 ≠ xBar 0 ∧
      ϱ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (let Jtilde :
          EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
        fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
      ∃ θ₀ : EuclideanSpace ℝ (Fin 1), ∀ ℓ : Fin 1,
        ‖fderiv ℝ (Q θ₀) (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde θ₀))‖ ^ 2 ≤ 1 - ε) ∧
      ∃ θHat : ℝ → EuclideanSpace ℝ (Fin 1),
        (let Jtilde :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
          fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
        ∀ lam : ℝ, 0 < lam →
          IsMinOn (fun θ ↦ trainingPenaltyObjective (Jtilde θ) (Q θ) xBar y ϱ lam ε)
            Set.univ (θHat lam)) ∧
        (let Jtilde :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
          fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
        ¬ ∃ c : ℝ, c ≤ 1 - ε ∧
          Tendsto (fun lam : ℝ ↦
            ‖fderiv ℝ (Q (θHat lam))
              (xTilde (xBar 0) (y 0) (ϱ 0) (Jtilde (θHat lam)))‖ ^ 2)
            atTop (𝓝 c)) := by
  let H₁ := EuclideanSpace ℝ (Fin 1)
  let x₁ : H₁ := WithLp.toLp 2 ![1]
  let Q : H₁ → H₁ → H₁ := fun θ x ↦ (θ 0) • (x - x₁) - x₁
  let xBar : Fin 1 → H₁ := fun _ ↦ 0
  let y : Fin 1 → H₁ := fun _ ↦ x₁
  let ϱ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ε : ℝ := 1 / 2
  let Lθ : H₁ → H₁ →L[ℝ] H₁ := fun θ ↦ (θ 0) • ContinuousLinearMap.id ℝ H₁
  have hQ_eq : ∀ θ : H₁, Q θ = fun x ↦ Lθ θ x - ((θ 0) • x₁ + x₁) := fun θ ↦ by
    funext x
    simp only [Q, Lθ, smul_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  let net : H₁ → FeedforwardNet H₁ 1 := fun θ ↦
    FeedforwardNet.ofSameSpace H₁ 1
      ⟨fun _ ↦ { weight := Lθ θ, bias := -((θ 0) • x₁ + x₁), activation := id }⟩
  have hQ_net : ∀ θ : H₁, Q θ = (net θ).eval := fun θ ↦ by
    funext x
    rw [hQ_eq θ, FeedforwardNet.eval_ofSameSpace, NeuralNetwork.HilbertNN.eval_def,
      NeuralNetwork.HilbertNN.evalUpTo_succ, NeuralNetwork.HilbertNN.evalUpTo_zero,
      NeuralNetwork.HilbertNNLayer.eval_apply]
    dsimp only [id_eq]
    abel
  have hQ_diff : ∀ θ : H₁, Differentiable ℝ (Q θ) := fun θ ↦ by
    rw [hQ_eq θ]
    exact (Lθ θ).differentiable.sub_const _
  have hy_ne : y 0 ≠ xBar 0 := by
    intro h
    have h0 : (y 0) 0 = (xBar 0) 0 := congrArg (fun v : H₁ ↦ v 0) h
    have hy0 : (y 0) 0 = 1 := rfl
    have hx0 : (xBar 0) 0 = 0 := rfl
    linarith
  have hfderiv_sq : ∀ (θ z : H₁), ‖fderiv ℝ (Q θ) z‖ ^ 2 = (θ 0) ^ 2 := by
    intro θ z
    have hfd : fderiv ℝ (Q θ) z = Lθ θ := by
      rw [hQ_eq θ]
      exact ((Lθ θ).hasFDerivAt.sub_const _).fderiv
    rw [hfd]
    have hnorm : ‖Lθ θ‖ = |θ 0| := by
      dsimp only [Lθ]
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    rw [hnorm, sq_abs]
  have hobj_val : ∀ (θ : H₁) (lam : ℝ),
      trainingPenaltyObjective (fun x ↦ (1 / 2 : ℝ) • (x + Q θ x)) (Q θ) xBar y ϱ lam ε =
        lam * max ((θ 0) ^ 2) (1 / 2) := by
    intro θ lam
    have hQy : Q θ (y 0) = -x₁ := by
      simp [Q, y]
    have hJy : (1 / 2 : ℝ) • (y 0 + Q θ (y 0)) = xBar 0 := by
      rw [hQy]
      simp [y, xBar]
    simp only [trainingPenaltyObjective_apply, Fin.sum_univ_one, penaltyLossEll_apply]
    rw [hJy, sub_self, norm_zero, zero_pow (by norm_num), zero_add, hfderiv_sq]
    norm_num [ε]
  refine ⟨Q, xBar, y, ϱ, ε, ⟨net, hQ_net⟩, hQ_diff, hy_ne, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨0, fun ℓ ↦ ?_⟩, ?_⟩
  · fin_cases ℓ
    rw [hfderiv_sq]
    norm_num [ε]
  · let θHat : ℝ → H₁ := fun lam ↦
      if Even (Nat.floor (max lam 0)) then 0 else WithLp.toLp 2 ![Real.sqrt (1 / 2)]
    have hθHat_sq : ∀ lam : ℝ, (θHat lam 0) ^ 2 ≤ 1 / 2 := by
      intro lam
      dsimp only [θHat]
      split_ifs
      · norm_num
      · simp only [Matrix.cons_val_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), le_rfl]
    refine ⟨θHat, fun lam hlam θ _ ↦ ?_, ?_⟩
    · change trainingPenaltyObjective (fun x ↦ (1 / 2 : ℝ) • (x + Q (θHat lam) x))
          (Q (θHat lam)) xBar y ϱ lam ε ≤
        trainingPenaltyObjective (fun x ↦ (1 / 2 : ℝ) • (x + Q θ x)) (Q θ) xBar y ϱ lam ε
      rw [hobj_val (θHat lam) lam, hobj_val θ lam, max_eq_right (hθHat_sq lam)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hlam.le
    · dsimp only
      rintro ⟨c, -, hc⟩
      have heven : ∀ n : ℕ,
          ‖fderiv ℝ (Q (θHat (2 * n : ℝ)))
            (xTilde (xBar 0) (y 0) (ϱ 0)
              (fun x ↦ (1 / 2 : ℝ) • (x + Q (θHat (2 * n : ℝ)) x)))‖ ^ 2 = 0 := by
        intro n
        rw [hfderiv_sq]
        have hfl : Nat.floor (max ((2 * n : ℝ)) 0) = 2 * n := by
          rw [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
            show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        have hev : Even (Nat.floor (max ((2 * n : ℝ)) 0)) := hfl ▸ even_two_mul n
        have hθ0 : θHat (2 * n : ℝ) = 0 := by
          dsimp only [θHat]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hev h
        simp [hθ0]
      have hodd : ∀ n : ℕ,
          ‖fderiv ℝ (Q (θHat (2 * n + 1 : ℝ)))
            (xTilde (xBar 0) (y 0) (ϱ 0)
              (fun x ↦ (1 / 2 : ℝ) • (x + Q (θHat (2 * n + 1 : ℝ)) x)))‖ ^ 2 = 1 / 2 := by
        intro n
        rw [hfderiv_sq]
        have hfl : Nat.floor (max ((2 * n + 1 : ℝ)) 0) = 2 * n + 1 := by
          rw [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1),
            show (2 : ℝ) * (n : ℝ) + 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
            Nat.floor_natCast]
        have hn_ev : ¬ Even (Nat.floor (max ((2 * n + 1 : ℝ)) 0)) :=
          hfl ▸ Nat.not_even_two_mul_add_one n
        have hθ1 : θHat (2 * n + 1 : ℝ) = WithLp.toLp 2 ![Real.sqrt (1 / 2)] := by
          dsimp only [θHat]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hn_ev
        rw [hθ1]
        change (Real.sqrt (1 / 2)) ^ 2 = 1 / 2
        exact Real.sq_sqrt (by norm_num)
      have ht_even : Tendsto (fun n : ℕ ↦ (2 * n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
      have ht_odd : Tendsto (fun n : ℕ ↦ (2 * n + 1 : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 ht_even
      have hc0_tend : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 c) :=
        (hc.comp ht_even).congr (fun n ↦ heven n)
      have hc1_tend : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 c) :=
        (hc.comp ht_odd).congr (fun n ↦ hodd n)
      have hc0 : (0 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hc0_tend
      have hc1 : (1 / 2 : ℝ) = c := tendsto_nhds_unique tendsto_const_nhds hc1_tend
      linarith

/-- **Counterexample without nonempty feasibility**: on $H = \mathbb{R}^1$ with $P = L = 1$,
$\overline{x}_0 = 0$, $y_0 = 1 \neq \overline{x}_0$, $\varrho_0 = 1/2 \in (0, 1)$,
$\varepsilon = 1/2 \in (0, 1)$, and the differentiable $1$-layer feedforward neural network family
$Q_\theta(x) = 2x + \theta$ (with fixed expansive weight $2 \cdot \mathrm{Id}$ and learnable bias
$\theta$), global minimizers $\widehat{\theta}_\lambda$ exist for every $\lambda > 0$, yet
$\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_0)\| = 2 > 1$ for all $\lambda$, so
$\limsup_{\lambda \to +\infty}
\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_0)\|^2 = 4 > 1 - \varepsilon$ and no
threshold $\overline{\lambda} > 0$ enforces
$\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_0)\| \le 1$. -/
theorem exterior_penalty_infeasible_counterexample :
    ∃ (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xBar y : Fin 1 → EuclideanSpace ℝ (Fin 1)) (ϱ : Fin 1 → ℝ) (ε : ℝ),
      (∃ net : EuclideanSpace ℝ (Fin 1) → FeedforwardNet (EuclideanSpace ℝ (Fin 1)) 1,
        ∀ θ, Q θ = (net θ).eval) ∧
      (∀ θ, Differentiable ℝ (Q θ)) ∧
      y 0 ≠ xBar 0 ∧
      ϱ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ θHat : ℝ → EuclideanSpace ℝ (Fin 1),
        (let Jtilde :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
          fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
        ∀ lam : ℝ, 0 < lam →
          IsMinOn (fun θ ↦ trainingPenaltyObjective (Jtilde θ) (Q θ) xBar y ϱ lam ε)
            Set.univ (θHat lam)) ∧
        (let Jtilde :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
          fun θ x ↦ (1 / 2 : ℝ) • (x + Q θ x)
        Filter.limsup (fun lam : ℝ ↦
          ‖fderiv ℝ (Q (θHat lam))
            (xTilde (xBar 0) (y 0) (ϱ 0) (Jtilde (θHat lam)))‖ ^ 2) atTop = 4 ∧
        ¬ (Filter.limsup (fun lam : ℝ ↦
          ‖fderiv ℝ (Q (θHat lam))
            (xTilde (xBar 0) (y 0) (ϱ 0) (Jtilde (θHat lam)))‖ ^ 2) atTop ≤ 1 - ε) ∧
        ¬ (∃ lambdabar : ℝ, 0 < lambdabar ∧ ∀ lam : ℝ, lambdabar ≤ lam → ∀ ℓ : Fin 1,
          ‖fderiv ℝ (Q (θHat lam))
            (xTilde (xBar ℓ) (y ℓ) (ϱ ℓ) (Jtilde (θHat lam)))‖ ≤ 1)) := by
  let H₁ := EuclideanSpace ℝ (Fin 1)
  let L₂ : H₁ →L[ℝ] H₁ := (2 : ℝ) • ContinuousLinearMap.id ℝ H₁
  let Q : H₁ → H₁ → H₁ := fun θ x ↦ (2 : ℝ) • x + θ
  let xBar : Fin 1 → H₁ := fun _ ↦ 0
  let y : Fin 1 → H₁ := fun _ ↦ WithLp.toLp 2 ![1]
  let ϱ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ε : ℝ := 1 / 2
  have hQ_eq : ∀ θ : H₁, Q θ = fun x ↦ L₂ x + θ := fun θ ↦ by
    funext x
    simp [Q, L₂]
  let net : H₁ → FeedforwardNet H₁ 1 := fun θ ↦
    FeedforwardNet.ofSameSpace H₁ 1
      ⟨fun _ ↦ { weight := L₂, bias := θ, activation := id }⟩
  have hQ_net : ∀ θ : H₁, Q θ = (net θ).eval := fun θ ↦ by
    funext x
    rw [hQ_eq θ, FeedforwardNet.eval_ofSameSpace, NeuralNetwork.HilbertNN.eval_def,
      NeuralNetwork.HilbertNN.evalUpTo_succ, NeuralNetwork.HilbertNN.evalUpTo_zero,
      NeuralNetwork.HilbertNNLayer.eval_apply]
    rfl
  have hQ_diff : ∀ θ : H₁, Differentiable ℝ (Q θ) := fun θ ↦ by
    rw [hQ_eq θ]
    exact L₂.differentiable.add_const θ
  have hy_ne : y 0 ≠ xBar 0 := by
    intro h
    have h0 : (y 0) 0 = (xBar 0) 0 := congrArg (fun v : H₁ ↦ v 0) h
    have hy0 : (y 0) 0 = 1 := rfl
    have hx0 : (xBar 0) 0 = 0 := rfl
    linarith
  have hfderiv_norm : ∀ (θ z : H₁), ‖fderiv ℝ (Q θ) z‖ = 2 := by
    intro θ z
    have hfd : fderiv ℝ (Q θ) z = L₂ := by
      rw [hQ_eq θ]
      exact (L₂.hasFDerivAt.add_const θ).fderiv
    rw [hfd]
    dsimp only [L₂]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg zero_le_two]
  have hfderiv_sq : ∀ (θ z : H₁), ‖fderiv ℝ (Q θ) z‖ ^ 2 = 4 := fun θ z ↦ by
    rw [hfderiv_norm]
    norm_num
  let θOpt : H₁ := (2 : ℝ) • xBar 0 - (3 : ℝ) • y 0
  let θHat : ℝ → H₁ := fun _ ↦ θOpt
  refine ⟨Q, xBar, y, ϱ, ε, ⟨net, hQ_net⟩, hQ_diff, hy_ne, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, θHat, fun lam _ θ _ ↦ ?_, ?_⟩
  · change trainingPenaltyObjective (fun x ↦ (1 / 2 : ℝ) • (x + Q (θHat lam) x))
        (Q (θHat lam)) xBar y ϱ lam ε ≤
      trainingPenaltyObjective (fun x ↦ (1 / 2 : ℝ) • (x + Q θ x)) (Q θ) xBar y ϱ lam ε
    simp only [trainingPenaltyObjective_apply, Fin.sum_univ_one, penaltyLossEll_apply, hfderiv_sq]
    have hJopt : (1 / 2 : ℝ) • (y 0 + Q (θHat lam) (y 0)) - xBar 0 = 0 := by
      dsimp only [θHat, θOpt, Q]
      have hsum : y 0 + ((2 : ℝ) • y 0 + ((2 : ℝ) • xBar 0 - (3 : ℝ) • y 0)) =
          (2 : ℝ) • xBar 0 := by
        module
      rw [hsum, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, sub_self]
    rw [hJopt, norm_zero, zero_pow (by norm_num), zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · dsimp only
    have hlimsup : Filter.limsup (fun lam : ℝ ↦
        ‖fderiv ℝ (Q (θHat lam))
          (xTilde (xBar 0) (y 0) (ϱ 0)
            (fun x ↦ (1 / 2 : ℝ) • (x + Q (θHat lam) x)))‖ ^ 2) atTop = 4 := by
      simp_rw [hfderiv_sq]
      exact Filter.limsup_const (4 : ℝ)
    refine ⟨hlimsup, ?_, ?_⟩
    · rw [hlimsup]
      norm_num [ε]
    · rintro ⟨lambdabar, _, hbound⟩
      have hle := hbound lambdabar le_rfl 0
      rw [hfderiv_norm] at hle
      linarith

end JacobianAndPenalty

/-! ### Residual Ratio Monotonicity -/

section ResidualRatio

/-- Normalized successive iterate residual $c_n = \|x_n - x_{n-1}\| / \|x_0\|$. -/
noncomputable def residualRatio {H : Type*} [NormedAddCommGroup H] (x : ℕ → H) (n : ℕ) : ℝ :=
  ‖x n - x (n - 1)‖ / ‖x 0‖

/-- Definitional unfolding of `residualRatio`. -/
theorem residualRatio_def {H : Type*} [NormedAddCommGroup H] (x : ℕ → H) (n : ℕ) :
    residualRatio x n = ‖x n - x (n - 1)‖ / ‖x 0‖ := rfl

/-- Evaluation formula for `residualRatio`. -/
@[simp, grind =]
theorem residualRatio_apply {H : Type*} [NormedAddCommGroup H] (x : ℕ → H) (n : ℕ) :
    residualRatio x n = ‖x n - x (n - 1)‖ / ‖x 0‖ := rfl

/-- **Successive residual norm monotonicity**: for any $1$-Lipschitz operator $T : H \to H$, the
unnormalized residual norms $\|x_n - x_{n-1}\|$ generated by $x_{n+1} = T(x_n)$ are antitone on
$n \ge 1$ for every initial point $x_0 \in H$. -/
theorem antitone_norm_sub_succ {H : Type*} [NormedAddCommGroup H]
    {T : H → H} (hT : LipschitzWith 1 T) {x : ℕ → H} (hstep : ∀ n : ℕ, x (n + 1) = T (x n)) :
    ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ‖x n - x (n - 1)‖ ≤ ‖x m - x (m - 1)‖ := by
  have hsucc : ∀ k : ℕ, 1 ≤ k → ‖x (k + 1) - x k‖ ≤ ‖x k - x (k - 1)‖ := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    have hlip : ‖T (x (j + 1)) - T (x j)‖ ≤ ‖x (j + 1) - x j‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul (x (j + 1)) (x j)
    simpa only [hstep (j + 1), hstep j] using hlip
  intro m n hm hmn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      rw [Nat.add_sub_cancel]
      exact (hsucc k (hm.trans hmk)).trans (ih hmk)

/-- **Residual ratio monotonicity**: for any $1$-Lipschitz operator $T : H \to H$ (in particular
$T(x) = \widetilde{J}(x - \gamma \nabla f(x))$ under the hypotheses of `proposition_3_1`), if
$x_0 \neq 0$, then the normalized residual sequence $c_n = \|x_n - x_{n-1}\| / \|x_0\|$ generated
by $x_{n+1} = T(x_n)$ is antitone on $n \ge 1$. -/
theorem antitone_residualRatio {H : Type*} [NormedAddCommGroup H]
    {T : H → H} (hT : LipschitzWith 1 T) {x : ℕ → H} (hstep : ∀ n : ℕ, x (n + 1) = T (x n))
    (hx₀ : x 0 ≠ 0) :
    ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → residualRatio x n ≤ residualRatio x m := by
  have hx₀_pos : 0 < ‖x 0‖ := norm_pos_iff.mpr hx₀
  intro m n hm hmn
  simp only [residualRatio_apply]
  exact (div_le_div_iff_of_pos_right hx₀_pos).mpr (antitone_norm_sub_succ hT hstep hm hmn)

/-- Corollary for `pnpForwardBackwardSeq`: under the assumptions of `proposition_3_1`, for every
nonzero initial iterate $x_0 \neq 0$, the normalized residual ratio
$c_n = \|x_n - x_{n-1}\| / \|x_0\|$ is antitone on $n \ge 1$. -/
theorem antitone_residualRatio_pnpForwardBackwardSeq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ γ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ) (hγ : γ < 2 / μ) {f : H → ℝ} {gradF : H → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad μ f gradF)
    {Q : H → H} (hQ : LipschitzWith 1 Q) (x₀ : H) (hx₀ : x₀ ≠ 0) :
    let Jtilde : H → H := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
    ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n →
      residualRatio (pnpForwardBackwardSeq Jtilde gradF γ x₀) n ≤
        residualRatio (pnpForwardBackwardSeq Jtilde gradF γ x₀) m := by
  dsimp only
  let Jtilde : H → H := fun x ↦ (1 / 2 : ℝ) • (x + Q x)
  have hG_lip : LipschitzWith 1 (fun x ↦ x - γ • gradF x) :=
    (isAveraged_sub_smul_grad hμ hγ0 hγ hf_conv hf_smooth).lipschitzWith_one
  have hJ_firm : IsFirmlyNonexpansive Jtilde := by
    rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    rwa [show (fun x : H ↦ (2 : ℝ) • Jtilde x - x) = Q from funext fun x ↦ by
      simp only [Jtilde, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        add_sub_cancel_left]]
  have hT_lip : LipschitzWith 1 (fun x ↦ Jtilde (x - γ • gradF x)) := by
    simpa only [one_mul, Function.comp_def] using hJ_firm.lipschitzWith_one.comp hG_lip
  exact antitone_residualRatio hT_lip (fun _ ↦ rfl) hx₀

end ResidualRatio

end Papers.arxiv_2012_13247
