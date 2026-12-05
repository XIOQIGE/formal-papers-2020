module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riad Akrour, Asma Atamna, Jan Peters,
   "Convex Optimization with an Interpolation-based Projection and its Application to Deep
   Learning", arXiv:2011.07016 (v1), https://arxiv.org/abs/2011.07016v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07016.InterpolationProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Convergence Analysis of Interpolation-Projected Gradient Descent

This module formalizes Section 4 and the best-iterate evaluation guarantee from
Appendix A of Riad Akrour, Asma Atamna, and Jan Peters, *Convex Optimization with an
Interpolation-based Projection and its Application to Deep Learning* (`arXiv:2011.07016v1`).

## Main declarations

* `Papers.arxiv_2011_07016.convexOn_add_inner_sub_le`,
  `Papers.arxiv_2011_07016.add_inner_sub_nonpos_of_mem_feasibleSet`,
  `Papers.arxiv_2011_07016.subgradient_div_anchor_ge_of_mem_feasibleSet`,
  `Papers.arxiv_2011_07016.subgradient_div_anchor_nonneg_of_mem_feasibleSet`,
  `Papers.arxiv_2011_07016.norm_grad_le_of_lipschitz`,
  `Papers.arxiv_2011_07016.hasGradientAt_rescaledConstraint`, and
  `Papers.arxiv_2011_07016.lipschitz_rescaledConstraint`:
  First-order convexity inequality $h(x) + \langle \nabla h(x), y - x \rangle \le h(y)$ and gradient
  norm bound $\|\nabla h(x)\| \le H$ derived directly from Assumption A2 (`ConvexOn ℝ Set.univ h`,
  `HasGradientAt h (gradH x) x`, and $H$-Lipschitzness of $h$).
* `Papers.arxiv_2011_07016.inner_interpProj_unrescaledAlgStep_of_le`,
  `Papers.arxiv_2011_07016.inner_interpProj_algStep_of_le`,
  `Papers.arxiv_2011_07016.inner_interpProj_unrescaledAlgStep_of_gt`,
  `Papers.arxiv_2011_07016.inner_interpProj_algStep_of_gt`,
  `Papers.arxiv_2011_07016.lemma_neg_unrescaled`,
  `Papers.arxiv_2011_07016.lemma_neg_unrescaled_of_le_inv`,
  `Papers.arxiv_2011_07016.lemma_neg`,
  `Papers.arxiv_2011_07016.lemma_neg_of_le_inv`,
  `Papers.arxiv_2011_07016.lemma_neg_linear_obj`,
  `Papers.arxiv_2011_07016.lemma_neg_euclidean`,
  `Papers.arxiv_2011_07016.lemma_neg_differentiable`, and
  `Papers.arxiv_2011_07016.lemma_neg_euclidean_differentiable`:
  Inductive step expansions and full proof of Lemma 4.1 under the rescaled
  step-size condition $\beta \le 1/(L H_0)$.
* `Papers.arxiv_2011_07016.norm_unrescaledAlgStep_sub_sq_eq_1th1`,
  `Papers.arxiv_2011_07016.norm_algStep_sub_sq_eq_1th1`,
  `Papers.arxiv_2011_07016.inner_sub_opt_eq_inner_interpProj_sub_opt`,
  `Papers.arxiv_2011_07016.norm_unrescaledAlgStep_sub_sq_eq_1th2`,
  `Papers.arxiv_2011_07016.norm_algStep_sub_sq_eq_1th2_raw`,
  `Papers.arxiv_2011_07016.norm_algStep_sub_sq_eq_1th2`,
  `Papers.arxiv_2011_07016.norm_algStep_sub_sq_le_1th3`,
  `Papers.arxiv_2011_07016.norm_algIter_succ_sub_sq_le_1th3`,
  `Papers.arxiv_2011_07016.norm_algStepSize_smul_compGrad_sq_eq`,
  `Papers.arxiv_2011_07016.abs_inner_interpProj_sub_anchor_le`,
  `Papers.arxiv_2011_07016.norm_algStepSize_smul_compGrad_sq_le_1th_norm`,
  `Papers.arxiv_2011_07016.norm_algIter_succ_sub_sq_le_1th_out`,
  `Papers.arxiv_2011_07016.norm_algStep_sub_sq_le_1th4`,
  `Papers.arxiv_2011_07016.norm_algIter_succ_sub_sq_le_1th4`,
  `Papers.arxiv_2011_07016.norm_algIter_succ_sub_sq_le_unified`,
  `Papers.arxiv_2011_07016.sum_inner_interpProj_sub_opt_le_telescoping`,
  `Papers.arxiv_2011_07016.inner_algReturnedAverage_sub_opt_eq`,
  `Papers.arxiv_2011_07016.algReturnedAverage_sub_opt_le_telescoping`,
  `Papers.arxiv_2011_07016.algReturnedAverage_sub_opt_le_of_beta`,
  `Papers.arxiv_2011_07016.algOptimalBeta_le_inv_iff_condK`, and
  `Papers.arxiv_2011_07016.algOptimalBeta_mul_le_one_of_condK`:
  All intermediate equations and inequalities `\eqref{eq:1th1}`–`\eqref{eq:condK}` in the proof of
  Theorem 4.2.
* `Papers.arxiv_2011_07016.algReturnedAverage_convergence_bound`,
  `Papers.arxiv_2011_07016.algReturnedAverage_convergence_bound_of_nontrivial`,
  `Papers.arxiv_2011_07016.algReturnedAverage_convergence_bound_euclidean`,
  `Papers.arxiv_2011_07016.algReturnedAverage_convergence_bound_differentiable`, and
  `Papers.arxiv_2011_07016.algReturnedAverage_convergence_bound_euclidean_differentiable`:
  Theorem 4.2, proving the $\mathcal{O}(1/\sqrt{K})$ convergence bound
  $f\left(\frac{1}{K}\sum_{k=0}^{K-1} g(x_k)\right) - f(x^*) \le \frac{RL(1 + H_0 R)}{\sqrt{K}}$
  for $K \ge \frac{R^2 H_0^2}{(1 + H_0 R)^2}$ and $\beta = \frac{R}{L(1 + H_0 R)\sqrt{K}}$.
* `Papers.arxiv_2011_07016.algBestIterateValue`,
  `Papers.arxiv_2011_07016.algBestIterateValue_le_algReturnedAverage`,
  `Papers.arxiv_2011_07016.algBestIterateValue_convergence_bound`, and
  `Papers.arxiv_2011_07016.exists_feasible_iterate_convergence_bound`:
  Best-iterate $\min_{0 \le k < K} f(g(x_k))$ evaluation metric from Appendix A and its matching
  $\frac{RL(1 + H_0 R)}{\sqrt{K}}$ suboptimality bound.

## Source correspondence

* `arXiv:2011.07016v1`, Section 4:
  Assumptions A1–A4,
  Lemma 4.1 (, `lemma_neg_unrescaled`, `lemma_neg`, `lemma_neg_of_le_inv`,
  `lemma_neg_linear_obj`, `lemma_neg_euclidean`, `lemma_neg_differentiable`,
  `lemma_neg_euclidean_differentiable`), Equations `\eqref{eq:1th1}`
  (`norm_algStep_sub_sq_eq_1th1`), `\eqref{eq:1th2}` (`norm_algStep_sub_sq_eq_1th2`),
  `\eqref{eq:1th3}` (`norm_algIter_succ_sub_sq_le_1th3`), `\eqref{eq:1th_norm}`
  (`norm_algStepSize_smul_compGrad_sq_le_1th_norm`), `\eqref{eq:1th_out}`
  (`norm_algIter_succ_sub_sq_le_1th_out`), `\eqref{eq:1th4}`
  (`norm_algIter_succ_sub_sq_le_1th4`), `\eqref{eq:boundnoh}` and `\eqref{eq:condK}`
  (`algReturnedAverage_sub_opt_le_of_beta`, `algOptimalBeta_le_inv_iff_condK`), and Theorem 4.2
  (, `algReturnedAverage_convergence_bound`,
  `algReturnedAverage_convergence_bound_euclidean`,
  `algReturnedAverage_convergence_bound_differentiable`,
  `algReturnedAverage_convergence_bound_euclidean_differentiable`).
* `arXiv:2011.07016v1`, Appendix A (Performance metrics):
  Best-iterate criterion $\min_{k} f(g(x_k))$ (`algBestIterateValue`,
  `algBestIterateValue_le_algReturnedAverage`, `algBestIterateValue_convergence_bound`).

## Formalization Notes

* Section 4, Lemma 4.1 (, lines 233–264): The statement writes $\beta \le
  \frac{1}{LH}$ using the unrescaled Lipschitz constant $H$ of $h$, omitting the Line 2
  normalization $H_0 = H / |h(x_0)|$ (unlike Theorem 4.2, line 277). When $|h(x_0)| < 1$, the
  required step-size bound is $\beta \le \frac{1}{L H_0} = \frac{|h(x_0)|}{LH}$, as demonstrated
  by `lemma_neg_unrescaled_bound_counterexample` in `BenchmarkProblems.lean`.
-/

public section

open scoped RealInnerProductSpace Topology BigOperators
open Set Filter InnerProductSpace

namespace Papers.arxiv_2011_07016

/-! ### First-Order Convexity Inequality and Gradient Bounds from Assumption A2 -/

private lemma convexOn_line_slice {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (x y : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ h (x + t • (y - x))) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : x + (a * t₁ + b * t₂) • (y - x) =
      a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by
    calc x + (a * t₁ + b * t₂) • (y - x)
      _ = (a + b) • x + (a * t₁ + b * t₂) • (y - x) := by rw [hab, one_smul]
      _ = a • (x + t₁ • (y - x)) + b • (x + t₂ • (y - x)) := by module
  simpa only [smul_eq_mul, hlin] using hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma hasDerivAt_line_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {gradHx x : E}
    (hgrad : HasGradientAt h gradHx x) (y : E) :
    HasDerivAt (fun t : ℝ ↦ h (x + t • (y - x))) ⟪gradHx, y - x⟫_ℝ 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • (y - x)) (y - x) 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    have hadd := (hasDerivAt_const (0 : ℝ) x).add hsmul
    have hfn : ((fun _ : ℝ ↦ x) + fun t : ℝ ↦ t • (y - x)) = fun t : ℝ ↦ x + t • (y - x) := rfl
    simpa only [hfn, zero_add] using hadd
  have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  simpa only [Function.comp_def, toDual_apply_apply] using hcomp

/-- First-order characterization of convexity: if $h : E \to \mathbb{R}$ is convex and has gradient
`gradHx` at $x$, then $h(x) + \langle \mathrm{gradHx}, y - x \rangle \le h(y)$ for all $y \in E$. -/
theorem convexOn_add_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {gradHx x : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x) (y : E) :
    h x + ⟪gradHx, y - x⟫_ℝ ≤ h y := by
  let φ : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hle := (convexOn_line_slice hconv x y).le_slope_of_hasDerivAt
    (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one (hasDerivAt_line_slice hgrad y)
  have hslope : slope φ 0 1 = h y - h x := by simp [φ, slope_def_field]
  linarith

private lemma inner_sub_le_sub_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {gradHx x : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x) (y : E) :
    ⟪gradHx, y - x⟫_ℝ ≤ h y - h x := by
  linarith [convexOn_add_inner_sub_le hconv hgrad y]

/-- If $h$ is convex and has gradient `gradHx` at $x$, then for any feasible point
$y \in \mathcal{C}$, $h(x) + \langle \mathrm{gradHx}, y - x \rangle \le 0$. -/
theorem add_inner_sub_nonpos_of_mem_feasibleSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {gradHx x y : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hy : y ∈ feasibleSet h) : h x + ⟪gradHx, y - x⟫_ℝ ≤ 0 :=
  (convexOn_add_inner_sub_le hconv hgrad y).trans ((mem_feasibleSet_iff h y).mp hy)

/-- When $h(x_0) < 0$ and $y \in \mathcal{C}$, the convex lower bound divided by $h(x_0)$ satisfies
$\frac{h(x) + \langle \nabla h(x), y - x \rangle}{h(x_0)} \ge \frac{h(y)}{h(x_0)} \ge 0$. -/
theorem subgradient_div_anchor_ge_of_mem_feasibleSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x y : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hx₀ : h x₀ < 0) (hy : y ∈ feasibleSet h) :
    0 ≤ h y / h x₀ ∧ h y / h x₀ ≤ (h x + ⟪gradHx, y - x⟫_ℝ) / h x₀ :=
  ⟨div_nonneg_of_nonpos ((mem_feasibleSet_iff h y).mp hy) hx₀.le,
    div_le_div_of_nonpos_of_le hx₀.le (convexOn_add_inner_sub_le hconv hgrad y)⟩

/-- Under convexity and differentiability of $h$, $h(x_0) < 0$, and $y \in \mathcal{C}$,
$0 \le \frac{h(x) + \langle \nabla h(x), y - x \rangle}{h(x_0)}$. -/
theorem subgradient_div_anchor_nonneg_of_mem_feasibleSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x y : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hx₀ : h x₀ < 0) (hy : y ∈ feasibleSet h) : 0 ≤ (h x + ⟪gradHx, y - x⟫_ℝ) / h x₀ := by
  have hpair := subgradient_div_anchor_ge_of_mem_feasibleSet hconv hgrad hx₀ hy
  exact hpair.1.trans hpair.2

private lemma lipschitz_const_nonneg_of_ne {E : Type*} [NormedAddCommGroup E] {h : E → ℝ} {H : ℝ}
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) {u v : E} (huv : u ≠ v) : 0 ≤ H :=
  nonneg_of_mul_nonneg_left ((abs_nonneg (h u - h v)).trans (hH u v)) (norm_sub_pos_iff.mpr huv)

private lemma lipschitz_const_nonneg_of_nontrivial {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    {h : E → ℝ} {H : ℝ} (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) : 0 ≤ H := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne E
  exact lipschitz_const_nonneg_of_ne hH huv

private lemma lipschitz_const_pos_of_lt {E : Type*} [NormedAddCommGroup E] {h : E → ℝ} {H : ℝ}
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) {u v : E} (huv : h u < h v) : 0 < H := by
  have hne : v ≠ u := by rintro rfl; exact huv.false
  have hlt : 0 < H * ‖v - u‖ :=
    ((sub_pos.mpr huv).trans_le (le_abs_self (h v - h u))).trans_le (hH v u)
  exact pos_of_mul_pos_left hlt (norm_sub_pos_iff.mpr hne).le

private lemma lipschitz_const_nonneg_of_lt {E : Type*} [NormedAddCommGroup E] {h : E → ℝ} {H : ℝ}
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) {u v : E} (huv : h u < h v) : 0 ≤ H :=
  (lipschitz_const_pos_of_lt hH huv).le

private lemma norm_grad_sq_le_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {gradHx x : E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) : ‖gradHx‖ ^ 2 ≤ H * ‖gradHx‖ := by
  have h1 := inner_sub_le_sub_of_convexOn hconv hgrad (x + gradHx)
  have hsub : (x + gradHx) - x = gradHx := add_sub_cancel_left x gradHx
  rw [hsub, real_inner_self_eq_norm_sq] at h1
  have h2 : h (x + gradHx) - h x ≤ H * ‖gradHx‖ := by
    calc h (x + gradHx) - h x
      _ ≤ |h (x + gradHx) - h x| := le_abs_self _
      _ ≤ H * ‖(x + gradHx) - x‖ := hH (x + gradHx) x
      _ = H * ‖gradHx‖ := by rw [hsub]
  exact h1.trans h2

private lemma norm_grad_le_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {gradHx x : E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) (hne : gradHx ≠ 0) : ‖gradHx‖ ≤ H := by
  have hsq := norm_grad_sq_le_mul_norm hconv hgrad hH
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hne)

/-- If $h$ is convex, differentiable at $x$, and $H$-Lipschitz with $0 \le H$, then
$\|\nabla h(x)\| \le H$. -/
theorem norm_grad_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {gradHx x : E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) (hH_nonneg : 0 ≤ H) : ‖gradHx‖ ≤ H := by
  by_cases hzero : gradHx = 0
  · simp [hzero, hH_nonneg]
  · exact norm_grad_le_of_ne_zero hconv hgrad hH hzero

private lemma norm_grad_le_of_anchor_neg_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x : E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ‖gradHx‖ ≤ H :=
  norm_grad_le_of_lipschitz hconv hgrad hH (lipschitz_const_nonneg_of_lt hH (hx₀.trans hx))

private lemma abs_inner_grad_le_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {c gradHx x : E} {L H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) (hL : ‖c‖ ≤ L) (hH_nonneg : 0 ≤ H) :
    |⟪c, gradHx⟫_ℝ| ≤ L * H :=
  (abs_real_inner_le_norm c gradHx).trans
    (mul_le_mul hL (norm_grad_le_of_lipschitz hconv hgrad hH hH_nonneg)
      (norm_nonneg gradHx) ((norm_nonneg c).trans hL))

private lemma abs_inner_grad_le_mul_of_anchor_neg_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {x₀ c gradHx x : E} {L H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h gradHx x)
    (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) (hL : ‖c‖ ≤ L)
    (hx₀ : h x₀ < 0) (hx : 0 < h x) : |⟪c, gradHx⟫_ℝ| ≤ L * H :=
  abs_inner_grad_le_mul hconv hgrad hH hL (lipschitz_const_nonneg_of_lt hH (hx₀.trans hx))

/-- Gradient of the normalized constraint $\tilde{h}(x) = h(x) / |h(x_0)|$. -/
theorem hasGradientAt_rescaledConstraint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x₀ gradHx x : E} (hgrad : HasGradientAt h gradHx x) :
    HasGradientAt (rescaledConstraint h x₀) (|h x₀|⁻¹ • gradHx) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have hfun : rescaledConstraint h x₀ = fun y ↦ |h x₀|⁻¹ • h y := by
    ext y; rw [rescaledConstraint_def, smul_eq_mul, div_eq_inv_mul]
  rw [hfun]
  exact hgrad.hasFDerivAt.const_smul |h x₀|⁻¹

/-- If $h$ is $H$-Lipschitz, then $\tilde{h}(x) = h(x) / |h(x_0)|$ is $(H / |h(x_0)|)$-Lipschitz. -/
theorem lipschitz_rescaledConstraint {E : Type*} [NormedAddCommGroup E]
    {h : E → ℝ} {x₀ : E} {H : ℝ} (hH : ∀ u v : E, |h u - h v| ≤ H * ‖u - v‖) (u v : E) :
    |rescaledConstraint h x₀ u - rescaledConstraint h x₀ v| ≤ (H / |h x₀|) * ‖u - v‖ := by
  rw [rescaledConstraint_def, rescaledConstraint_def, ← sub_div, abs_div, abs_abs,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hH u v) (abs_nonneg (h x₀))

/-! ### Section 4, Lemma 4.1: Non-Positivity of $\langle \nabla f(g(x_k)), g(x_k) - x_0 \rangle$ -/

/-- Base case $k = 0$ at the anchor $x_0$ ($h(x_0) < 0$): $\langle c, g(x_0) - x_0 \rangle = 0$. -/
@[simp, grind =]
theorem inner_interpProj_anchor_sub_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {x₀ : E} (hx₀ : h x₀ < 0) (c : E) : ⟪c, interpProj h x₀ x₀ - x₀⟫_ℝ = 0 := by
  rw [interpProj_anchor hx₀.le, sub_self, inner_zero_right]

/-- Inductive expansion of $\langle c, g(x_{k+1}) - x_0 \rangle$ when $h(x_k) \le 0$ for the
unrescaled step. -/
theorem inner_interpProj_unrescaledAlgStep_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx : h x ≤ 0) :
    ⟪c, interpProj h x₀ (unrescaledAlgStep c h gradH x₀ β x) - x₀⟫_ℝ =
      effInterpWeight h x₀ (unrescaledAlgStep c h gradH x₀ β x) *
        (-β * ⟪c, c⟫_ℝ + ⟪c, x - x₀⟫_ℝ) := by
  rw [interpProj_sub_anchor, inner_smul_right, unrescaledAlgStep_of_le hx]
  have hsub : x - β • c - x₀ = (-β) • c + (x - x₀) := by module
  rw [hsub, inner_add_right, inner_smul_right]

/-- Inductive expansion of $\langle c, g(x_{k+1}) - x_0 \rangle$ when $h(x_k) \le 0$ for the
rescaled step `algStep`. -/
theorem inner_interpProj_algStep_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx : h x ≤ 0) :
    ⟪c, interpProj h x₀ (algStep c h gradH x₀ β x) - x₀⟫_ℝ =
      effInterpWeight h x₀ (algStep c h gradH x₀ β x) * (-β * ⟪c, c⟫_ℝ + ⟪c, x - x₀⟫_ℝ) := by
  rw [interpProj_sub_anchor, inner_smul_right, algStep_of_le hx]
  have hsub : x - β • c - x₀ = (-β) • c + (x - x₀) := by module
  rw [hsub, inner_add_right, inner_smul_right]

/-- Inductive step in the feasible case $h(x_k) \le 0$: if $h(x_0) < 0$, $\beta \ge 0$, and
$\langle c, g(x_k) - x_0 \rangle \le 0$, then $\langle c, g(x_{k+1}) - x_0 \rangle \le 0$. -/
theorem inner_interpProj_unrescaledAlgStep_nonpos_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx₀ : h x₀ < 0) (hx : h x ≤ 0) (hβ₀ : 0 ≤ β)
    (hind : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) :
    ⟪c, interpProj h x₀ (unrescaledAlgStep c h gradH x₀ β x) - x₀⟫_ℝ ≤ 0 := by
  rw [interpProj_of_le hx] at hind
  rw [inner_interpProj_unrescaledAlgStep_of_le hx]
  have heff := effInterpWeight_nonneg hx₀ (unrescaledAlgStep c h gradH x₀ β x)
  have hcc : 0 ≤ ⟪c, c⟫_ℝ := real_inner_self_nonneg
  exact mul_nonpos_of_nonneg_of_nonpos heff (by nlinarith)

/-- Inductive expansion of $\langle c, g(x_{k+1}) - x_0 \rangle$ when $h(x_k) > 0$ for
`unrescaledAlgStep`. -/
theorem inner_interpProj_unrescaledAlgStep_of_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ⟪c, interpProj h x₀ (unrescaledAlgStep c h gradH x₀ β x) - x₀⟫_ℝ =
      effInterpWeight h x₀ (unrescaledAlgStep c h gradH x₀ β x) *
        (-unrescaledStepSize h x₀ β x * interpWeight h x₀ x * ⟪c, c⟫_ℝ +
          ⟪c, x - x₀⟫_ℝ *
            (1 - (unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)) *
              ⟪c, gradH x⟫_ℝ)) := by
  rw [interpProj_sub_anchor, inner_smul_right, unrescaledAlgStep_of_gt hx,
    ← compGradJacobianForm_eq_compGradMixingForm hx₀ hx, compGradJacobianForm_def]
  have hsub :
      x - unrescaledStepSize h x₀ β x •
          (interpWeight h x₀ x • (c + (⟪c, x - x₀⟫_ℝ / (h x₀ - h x)) • gradH x)) - x₀ =
        (x - x₀) - (unrescaledStepSize h x₀ β x * interpWeight h x₀ x) • c -
          (unrescaledStepSize h x₀ β x * interpWeight h x₀ x *
            (⟪c, x - x₀⟫_ℝ / (h x₀ - h x))) • gradH x := by module
  rw [hsub]
  simp only [inner_sub_right, inner_smul_right]
  ring

/-- Inductive expansion of $\langle c, g(x_{k+1}) - x_0 \rangle$ when $h(x_k) > 0$ for the
normalized step `algStep` (where $\alpha_k \eta_k = \beta$). -/
theorem inner_interpProj_algStep_of_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ : E} {β : ℝ} {x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ⟪c, interpProj h x₀ (algStep c h gradH x₀ β x) - x₀⟫_ℝ =
      effInterpWeight h x₀ (algStep c h gradH x₀ β x) *
        (-β * ⟪c, c⟫_ℝ +
          ⟪c, x - x₀⟫_ℝ * (1 + β * interpWeight h x₀ x * (⟪c, gradH x⟫_ℝ / |h x₀|))) := by
  rw [interpProj_sub_anchor, inner_smul_right, algStep_of_gt_eq hx₀ hx,
    interpProj_sub_anchor_of_gt hx]
  have hsub :
      x - β • (c + (⟪c, interpWeight h x₀ x • (x - x₀)⟫_ℝ / h x₀) • gradH x) - x₀ =
        (x - x₀) - β • c -
          (β * (⟪c, interpWeight h x₀ x • (x - x₀)⟫_ℝ / h x₀)) • gradH x := by module
  rw [hsub]
  simp only [inner_sub_right, inner_smul_right, abs_of_neg hx₀]
  have hx₀_ne : h x₀ ≠ 0 := hx₀.ne
  field_simp
  ring

/-- Upper bound on $\frac{\alpha_k \eta_k}{h(x_0) - h(x_k)} \langle c, \nabla h(x_k) \rangle$ when
$h(x_0) < 0 < h(x_k)$ and $\beta \ge 0$. -/
theorem unrescaled_step_coeff_inner_grad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ x : E} (hx₀ : h x₀ < 0) (hx : 0 < h x) {β : ℝ} (hβ₀ : 0 ≤ β) :
    (unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)) * ⟪c, gradH x⟫_ℝ ≤
      β * L * H := by
  have hL_nonneg : 0 ≤ L := (norm_nonneg c).trans hL
  have hH_nonneg : 0 ≤ H := lipschitz_const_nonneg_of_lt hH (hx₀.trans hx)
  calc (unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)) * ⟪c, gradH x⟫_ℝ
    _ ≤ |(unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)) * ⟪c, gradH x⟫_ℝ| :=
      le_abs_self _
    _ = (β * interpWeight h x₀ x) * |⟪c, gradH x⟫_ℝ| := by
      rw [abs_mul, unrescaledStepSize_mul_interpWeight_div_sub hx₀ hx hβ₀]
    _ ≤ (β * interpWeight h x₀ x) * (L * H) :=
      mul_le_mul_of_nonneg_left
        (abs_inner_grad_le_mul_of_anchor_neg_of_pos hconv (hgrad x) hH hL hx₀ hx)
        (mul_nonneg hβ₀ (interpWeight_nonneg hx₀ hx))
    _ ≤ (β * 1) * (L * H) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (interpWeight_lt_one hx₀ hx).le hβ₀)
        (mul_nonneg hL_nonneg hH_nonneg)
    _ = β * L * H := by ring

/-- Inductive step in the infeasible case $h(x_k) > 0$. -/
theorem inner_interpProj_unrescaledAlgStep_nonpos_of_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ x : E} (hx₀ : h x₀ < 0) (hx : 0 < h x)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β * L * H ≤ 1)
    (hind : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) :
    ⟪c, interpProj h x₀ (unrescaledAlgStep c h gradH x₀ β x) - x₀⟫_ℝ ≤ 0 := by
  have hind_x : ⟪c, x - x₀⟫_ℝ ≤ 0 := by
    rw [interpProj_sub_anchor_of_gt hx, inner_smul_right] at hind
    exact nonpos_of_mul_nonpos_right hind (interpWeight_pos hx₀ hx)
  have hcoeff :
      0 ≤ 1 - (unrescaledStepSize h x₀ β x * interpWeight h x₀ x / (h x₀ - h x)) *
        ⟪c, gradH x⟫_ℝ := by
    linarith [unrescaled_step_coeff_inner_grad_le hL hconv hgrad hH hx₀ hx hβ₀]
  have hstep_nonneg : 0 ≤ unrescaledStepSize h x₀ β x * interpWeight h x₀ x := by
    rw [unrescaledStepSize_mul_interpWeight hx₀ hx β]
    exact mul_nonneg (abs_nonneg (h x₀)) hβ₀
  have hcc : 0 ≤ ⟪c, c⟫_ℝ := real_inner_self_nonneg
  have heff := effInterpWeight_nonneg hx₀ (unrescaledAlgStep c h gradH x₀ β x)
  rw [inner_interpProj_unrescaledAlgStep_of_gt hx₀ hx]
  refine mul_nonpos_of_nonneg_of_nonpos heff ?_
  have hterm1 : -unrescaledStepSize h x₀ β x * interpWeight h x₀ x * ⟪c, c⟫_ℝ ≤ 0 := by
    have : 0 ≤ (unrescaledStepSize h x₀ β x * interpWeight h x₀ x) * ⟪c, c⟫_ℝ :=
      mul_nonneg hstep_nonneg hcc
    linarith
  have hterm2 := mul_nonpos_of_nonpos_of_nonneg hind_x hcoeff
  linarith

/-- Non-positivity of $\langle c, g(x_k) - x_0 \rangle$ for the unrescaled iterate sequence
`unrescaledAlgIter` when $\beta L H \le 1$. -/
theorem lemma_neg_unrescaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β * L * H ≤ 1) :
    ∀ k : ℕ, ⟪c, interpProj h x₀ (unrescaledAlgIter c h gradH x₀ β k) - x₀⟫_ℝ ≤ 0
  | 0 => by simp [inner_interpProj_anchor_sub_self hx₀]
  | k + 1 => by
    let xk := unrescaledAlgIter c h gradH x₀ β k
    have hind := lemma_neg_unrescaled hL hconv hgrad hH hx₀ hβ₀ hβ k
    rw [unrescaledAlgIter_succ]
    by_cases hxk : h xk ≤ 0
    · exact inner_interpProj_unrescaledAlgStep_nonpos_of_le hx₀ hxk hβ₀ hind
    · exact inner_interpProj_unrescaledAlgStep_nonpos_of_gt hL hconv hgrad hH hx₀
        (not_le.mp hxk) hβ₀ hβ hind

/-- Non-positivity of $\langle c, g(x_k) - x_0 \rangle$ for `unrescaledAlgIter` under
$\beta \le \frac{1}{L H}$. -/
theorem lemma_neg_unrescaled_of_le_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c : E} {L : ℝ} (hL_pos : 0 < L) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ} (hH_pos : 0 < H)
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / (L * H)) :
    ∀ k : ℕ, ⟪c, interpProj h x₀ (unrescaledAlgIter c h gradH x₀ β k) - x₀⟫_ℝ ≤ 0 :=
  lemma_neg_unrescaled hL hconv hgrad hH hx₀ hβ₀
    (by rw [mul_assoc]; exact (le_div_iff₀ (mul_pos hL_pos hH_pos)).mp hβ)

/-- Non-positivity of $\langle c, g(x_k) - x_0 \rangle$ for the iterate sequence `algIter` with
constraint normalization $H_0 = H / |h(x_0)|$ and $\beta L (H / |h(x_0)|) \le 1$. -/
theorem lemma_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β * L * (H / |h x₀|) ≤ 1) (k : ℕ) :
    ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x₀⟫_ℝ ≤ 0 := by
  rw [algIter_eq_unrescaledAlgIter_rescaled hx₀, ← interpProj_rescaledConstraint hx₀]
  exact lemma_neg_unrescaled hL (convexOn_rescaledConstraint hconv)
    (fun x ↦ hasGradientAt_rescaledConstraint (hgrad x))
    (lipschitz_rescaledConstraint hH) (rescaledConstraint_anchor_lt_zero hx₀) hβ₀ hβ k

/-- Non-positivity of $\langle c, g(x_k) - x_0 \rangle$ for `algIter` with
$\beta \le \frac{1}{L H_0}$ where $H_0 = \frac{H}{|h(x_0)|}$. -/
theorem lemma_neg_of_le_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c : E} {L : ℝ} (hL_pos : 0 < L) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H H₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) (hH₀ : H₀ = H / |h x₀|) (hH₀_pos : 0 < H₀)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / (L * H₀)) (k : ℕ) :
    ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x₀⟫_ℝ ≤ 0 :=
  lemma_neg hL hconv hgrad hH hx₀ hβ₀
    (by rw [← hH₀, mul_assoc]; exact (le_div_iff₀ (mul_pos hL_pos hH₀_pos)).mp hβ) k

private lemma gradient_eq_of_linear_obj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {c : E} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (y : E) :
    gradient f y = c := by
  have hfun : f = fun x ↦ ⟪c, x⟫_ℝ := funext hf
  have hgrad : HasGradientAt f c y := by
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    exact (toDual ℝ E c).hasFDerivAt
  exact hgrad.gradient

/-- Non-positivity of $\langle \nabla f(g(x_k)), g(x_k) - x_0 \rangle$ and objective monotonicity
$f(g(x_k)) \le f(x_0)$ for a linear objective $f(x) = \langle c, x \rangle$. -/
theorem lemma_neg_linear_obj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β * L * (H / |h x₀|) ≤ 1) (k : ℕ) :
    ⟪gradient f (interpProj h x₀ (algIter c h gradH x₀ β k)),
      interpProj h x₀ (algIter c h gradH x₀ β k) - x₀⟫_ℝ ≤ 0 ∧
      f (interpProj h x₀ (algIter c h gradH x₀ β k)) ≤ f x₀ := by
  have hneg := lemma_neg hL hconv hgrad hH hx₀ hβ₀ hβ k
  rw [gradient_eq_of_linear_obj hf]
  refine ⟨hneg, ?_⟩
  rw [hf, hf, ← sub_nonpos, ← inner_sub_right]
  exact hneg

/-- Euclidean space $\mathbb{R}^d$ specialization of `lemma_neg_linear_obj`. -/
theorem lemma_neg_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : ℝ} (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β * L * (H / |h x₀|) ≤ 1) (k : ℕ) :
    ⟪gradient f (interpProj h x₀ (algIter c h gradH x₀ β k)),
      interpProj h x₀ (algIter c h gradH x₀ β k) - x₀⟫_ℝ ≤ 0 :=
  (lemma_neg_linear_obj hf hL hconv hgrad hH hx₀ hβ₀ hβ k).1

/-- Non-positivity of $\langle \nabla f(g(x_k)), g(x_k) - x_0 \rangle$ for a differentiable
convex constraint $h$ using `gradient h` and step-size bound $\beta L (H / |h(x_0)|) \le 1$. -/
theorem lemma_neg_differentiable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {H : ℝ} (hconv : ConvexOn ℝ Set.univ h) (hh : Differentiable ℝ h)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β * L * (H / |h x₀|) ≤ 1) (k : ℕ) :
    ⟪gradient f (interpProj h x₀ (algIter c h (gradient h) x₀ β k)),
      interpProj h x₀ (algIter c h (gradient h) x₀ β k) - x₀⟫_ℝ ≤ 0 :=
  (lemma_neg_linear_obj hf hL hconv (fun x ↦ (hh x).hasGradientAt) hH hx₀ hβ₀ hβ k).1

/-- Euclidean space $\mathbb{R}^d$ specialization of `lemma_neg_differentiable`. -/
theorem lemma_neg_euclidean_differentiable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hh : Differentiable ℝ h)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : h x₀ < 0) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β * L * (H / |h x₀|) ≤ 1) (k : ℕ) :
    ⟪gradient f (interpProj h x₀ (algIter c h (gradient h) x₀ β k)),
      interpProj h x₀ (algIter c h (gradient h) x₀ β k) - x₀⟫_ℝ ≤ 0 :=
  lemma_neg_euclidean hf hL hconv (fun x ↦ (hh x).hasGradientAt) hH hx₀ hβ₀ hβ k

/-! ### Section 4, Proof of Theorem 4.2: Equations (4)–(11) -/

/-- Quadratic distance expansion for `unrescaledAlgStep` when $x \notin \mathcal{C}$
($0 < h(x)$). -/
theorem norm_unrescaledAlgStep_sub_sq_eq_1th1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E} {β : ℝ}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ‖unrescaledAlgStep c h gradH x₀ β x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 +
        ‖unrescaledStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 -
        2 * unrescaledStepSize h x₀ β x * interpWeight h x₀ x * ⟪c, x - x_star⟫_ℝ -
        2 * unrescaledStepSize h x₀ β x * interpWeight h x₀ x *
          (⟪c, x - x₀⟫_ℝ * ⟪gradH x, x - x_star⟫_ℝ / (h x₀ - h x)) := by
  let v := unrescaledStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x
  have hstep : unrescaledAlgStep c h gradH x₀ β x - x_star = (x - x_star) - v := by
    rw [unrescaledAlgStep_of_gt hx]; dsimp [v]; module
  rw [hstep, norm_sub_sq_real]
  have hinner :
      ⟪x - x_star, v⟫_ℝ =
        unrescaledStepSize h x₀ β x * interpWeight h x₀ x * ⟪c, x - x_star⟫_ℝ +
          unrescaledStepSize h x₀ β x * interpWeight h x₀ x *
            (⟪c, x - x₀⟫_ℝ * ⟪gradH x, x - x_star⟫_ℝ / (h x₀ - h x)) := by
    dsimp [v]
    rw [← compGradJacobianForm_eq_compGradMixingForm hx₀ hx, compGradJacobianForm_def,
      inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
      real_inner_comm (x - x_star) c, real_inner_comm (x - x_star) (gradH x)]
    ring
  rw [hinner]; ring

/-- Quadratic distance expansion for `algStep` when $x \notin \mathcal{C}$ ($0 < h(x)$). -/
theorem norm_algStep_sub_sq_eq_1th1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E} {β : ℝ}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ‖algStep c h gradH x₀ β x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 +
        ‖algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 -
        2 * algStepSize h x₀ β x * interpWeight h x₀ x * ⟪c, x - x_star⟫_ℝ -
        2 * algStepSize h x₀ β x * interpWeight h x₀ x *
          (⟪c, x - x₀⟫_ℝ * ⟪gradH x, x - x_star⟫_ℝ / (h x₀ - h x)) := by
  let v := algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x
  have hstep : algStep c h gradH x₀ β x - x_star = (x - x_star) - v := by
    rw [algStep_of_gt hx]; dsimp [v]; module
  rw [hstep, norm_sub_sq_real]
  have hinner :
      ⟪x - x_star, v⟫_ℝ =
        algStepSize h x₀ β x * interpWeight h x₀ x * ⟪c, x - x_star⟫_ℝ +
          algStepSize h x₀ β x * interpWeight h x₀ x *
            (⟪c, x - x₀⟫_ℝ * ⟪gradH x, x - x_star⟫_ℝ / (h x₀ - h x)) := by
    dsimp [v]
    rw [← compGradJacobianForm_eq_compGradMixingForm hx₀ hx, compGradJacobianForm_def,
      inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
      real_inner_comm (x - x_star) c, real_inner_comm (x - x_star) (gradH x)]
    ring
  rw [hinner]; ring

/-- Decomposition of $\langle c, x - x^* \rangle$ by adding and subtracting $g(x)$ when
$h(x) > 0$. -/
theorem inner_sub_opt_eq_inner_interpProj_sub_opt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x₀ c x x_star : E} (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ⟪c, x - x_star⟫_ℝ =
      ⟪c, interpProj h x₀ x - x_star⟫_ℝ - (h x / (h x₀ - h x)) * ⟪c, x - x₀⟫_ℝ := by
  have hsplit : x - x_star = (interpProj h x₀ x - x_star) - (interpProj h x₀ x - x) := by module
  rw [hsplit, inner_sub_right, self_sub_interpProj_of_gt hx₀ hx, inner_smul_right]

/-- Rearranged quadratic distance expansion for `unrescaledAlgStep` in terms of $g(x) - x^*$ and
$g(x) - x_0$ when $h(x_0) < 0 < h(x)$. -/
theorem norm_unrescaledAlgStep_sub_sq_eq_1th2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E} {β : ℝ}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ‖unrescaledAlgStep c h gradH x₀ β x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 +
        ‖unrescaledStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 -
        2 * unrescaledStepSize h x₀ β x * interpWeight h x₀ x *
          ⟪c, interpProj h x₀ x - x_star⟫_ℝ +
        2 * unrescaledStepSize h x₀ β x * interpWeight h x₀ x *
          ((h x + ⟪gradH x, x_star - x⟫_ℝ) / h x₀) * ⟪c, interpProj h x₀ x - x₀⟫_ℝ := by
  rw [norm_unrescaledAlgStep_sub_sq_eq_1th1 hx₀ hx,
    inner_sub_opt_eq_inner_interpProj_sub_opt hx₀ hx,
    interpProj_sub_anchor_of_gt hx, inner_smul_right, interpWeight_def]
  have hrev : ⟪gradH x, x_star - x⟫_ℝ = -⟪gradH x, x - x_star⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hrev]
  have hx₀_ne : h x₀ ≠ 0 := hx₀.ne
  have hden_ne : h x₀ - h x ≠ 0 := (sub_neg.mpr (hx₀.trans hx)).ne
  field_simp
  ring

/-- Rearranged quadratic distance expansion for `algStep` in terms of $\alpha_x \eta_x$ when
$h(x_0) < 0 < h(x)$. -/
theorem norm_algStep_sub_sq_eq_1th2_raw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E} {β : ℝ}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ‖algStep c h gradH x₀ β x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 +
        ‖algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 -
        2 * algStepSize h x₀ β x * interpWeight h x₀ x *
          ⟪c, interpProj h x₀ x - x_star⟫_ℝ +
        2 * algStepSize h x₀ β x * interpWeight h x₀ x *
          ((h x + ⟪gradH x, x_star - x⟫_ℝ) / h x₀) * ⟪c, interpProj h x₀ x - x₀⟫_ℝ := by
  rw [norm_algStep_sub_sq_eq_1th1 hx₀ hx, inner_sub_opt_eq_inner_interpProj_sub_opt hx₀ hx,
    interpProj_sub_anchor_of_gt hx, inner_smul_right, interpWeight_def]
  have hrev : ⟪gradH x, x_star - x⟫_ℝ = -⟪gradH x, x - x_star⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hrev]
  have hx₀_ne : h x₀ ≠ 0 := hx₀.ne
  have hden_ne : h x₀ - h x ≠ 0 := (sub_neg.mpr (hx₀.trans hx)).ne
  field_simp
  ring

/-- Rearranged quadratic distance expansion for `algStep` simplified via $\alpha_x \eta_x = \beta$
when $h(x_0) < 0 < h(x)$. -/
theorem norm_algStep_sub_sq_eq_1th2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E} {β : ℝ}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) :
    ‖algStep c h gradH x₀ β x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 +
        ‖algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 -
        2 * β * ⟪c, interpProj h x₀ x - x_star⟫_ℝ +
        2 * β * ((h x + ⟪gradH x, x_star - x⟫_ℝ) / h x₀) *
          ⟪c, interpProj h x₀ x - x₀⟫_ℝ := by
  have hraw := norm_algStep_sub_sq_eq_1th2_raw (c := c) (gradH := gradH)
    (x_star := x_star) (β := β) hx₀ hx
  have hmul : 2 * algStepSize h x₀ β x * interpWeight h x₀ x = 2 * β := by
    rw [mul_assoc, algStepSize_mul_interpWeight hx₀ hx β]
  rw [hraw, hmul]

/-- Distance upper bound for one step from an exterior point $x$ ($0 < h(x)$) satisfying
$\langle c, g(x) - x_0 \rangle \le 0$. -/
theorem norm_algStep_sub_sq_le_1th3 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h (gradH x) x)
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (hx_star_mem : x_star ∈ feasibleSet h)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hneg : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) :
    ‖algStep c h gradH x₀ β x - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 +
        ‖algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 -
        2 * β * ⟪c, interpProj h x₀ x - x_star⟫_ℝ := by
  rw [norm_algStep_sub_sq_eq_1th2 hx₀ hx]
  have hquot := subgradient_div_anchor_nonneg_of_mem_feasibleSet hconv hgrad hx₀ hx_star_mem
  have hlast := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg zero_le_two hβ₀) hquot) hneg
  linarith

/-- Exterior-point distance upper bound before gradient-norm bounding applied to the $k$-th iterate
`algIter` when $0 < h(x_k)$. -/
theorem norm_algIter_succ_sub_sq_le_1th3 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ x_star : E} (hx₀ : h x₀ < 0) (hx_star_mem : x_star ∈ feasibleSet h)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β * L * (H / |h x₀|) ≤ 1)
    (k : ℕ) (hxk : 0 < h (algIter c h gradH x₀ β k)) :
    ‖algIter c h gradH x₀ β (k + 1) - x_star‖ ^ 2 ≤
      ‖algIter c h gradH x₀ β k - x_star‖ ^ 2 +
        ‖algStepSize h x₀ β (algIter c h gradH x₀ β k) •
          compGradMixingForm h x₀ c (gradH (algIter c h gradH x₀ β k))
            (algIter c h gradH x₀ β k)‖ ^ 2 -
        2 * β * ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ := by
  rw [algIter_succ]
  exact norm_algStep_sub_sq_le_1th3 hconv (hgrad _) hx₀ hxk hx_star_mem hβ₀
    (lemma_neg hL hconv hgrad hH hx₀ hβ₀ hβ k)

/-- Exact norm-squared identity $\|\alpha_x \nabla(f \circ g)(x)\|^2 =
\beta^2 \left\|c + \frac{\langle c, g(x) - x_0 \rangle}{h(x_0)} \nabla h(x)\right\|^2$ when
$h(x_0) < 0 < h(x)$. -/
theorem norm_algStepSize_smul_compGrad_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {h : E → ℝ} {gradH : E → E} {x₀ x : E}
    (hx₀ : h x₀ < 0) (hx : 0 < h x) (β : ℝ) :
    ‖algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 =
      β ^ 2 * ‖c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x‖ ^ 2 := by
  rw [compGradMixingForm_def, smul_smul, algStepSize_mul_interpWeight hx₀ hx β, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-- Objective sandwich on any point $x$ satisfying $\langle c, g(x) - x_0 \rangle \le 0$: if $x^*$
minimizes $\langle c, y \rangle$ over $\mathcal{C}$ and $\|x_0 - x^*\| \le R$, then
$|\langle c, g(x) - x_0 \rangle| \le L R$. -/
theorem abs_inner_interpProj_sub_anchor_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} (hconv : ConvexOn ℝ Set.univ h) {x₀ x x_star : E} {R : ℝ} (hx₀ : h x₀ < 0)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ)
    (hR : ‖x₀ - x_star‖ ≤ R) (hneg : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) :
    |⟪c, interpProj h x₀ x - x₀⟫_ℝ| ≤ L * R := by
  have hmin : ⟪c, x_star⟫_ℝ ≤ ⟪c, interpProj h x₀ x⟫_ℝ :=
    hx_star_min _ (interpProj_mem_feasibleSet hconv hx₀ x)
  have habs : |⟪c, interpProj h x₀ x - x₀⟫_ℝ| ≤ ⟪c, x₀ - x_star⟫_ℝ := by
    rw [abs_of_nonpos hneg, inner_sub_right, inner_sub_right]; linarith
  calc |⟪c, interpProj h x₀ x - x₀⟫_ℝ|
    _ ≤ ⟪c, x₀ - x_star⟫_ℝ := habs
    _ ≤ |⟪c, x₀ - x_star⟫_ℝ| := le_abs_self _
    _ ≤ ‖c‖ * ‖x₀ - x_star‖ := abs_real_inner_le_norm c (x₀ - x_star)
    _ ≤ L * R := mul_le_mul hL hR (norm_nonneg _) ((norm_nonneg c).trans hL)

/-- Squared norm bound $\|\alpha_x \nabla(f \circ g)(x)\|^2 \le
\beta^2 L^2 (1 + (H / |h(x_0)|) R)^2$ for an exterior point $x$ ($0 < h(x)$) satisfying
$\langle c, g(x) - x_0 \rangle \le 0$. -/
theorem norm_algStepSize_smul_compGrad_sq_le_1th_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ} {x₀ x x_star : E} {R : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : HasGradientAt h (gradH x) x)
    (hH : ∀ u v, |h u - h v| ≤ H * ‖u - v‖) (hx₀ : h x₀ < 0) (hx : 0 < h x)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ)
    (hR : ‖x₀ - x_star‖ ≤ R) (hneg : ⟪c, interpProj h x₀ x - x₀⟫_ℝ ≤ 0) (β : ℝ) :
    ‖algStepSize h x₀ β x • compGradMixingForm h x₀ c (gradH x) x‖ ^ 2 ≤
      β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2 := by
  have hL_nonneg : 0 ≤ L := (norm_nonneg c).trans hL
  have hR_nonneg : 0 ≤ R := (norm_nonneg (x₀ - x_star)).trans hR
  have habs_x₀ : 0 < |h x₀| := abs_pos.mpr hx₀.ne
  have hnorm_bound :
      ‖c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x‖ ≤
        L * (1 + (H / |h x₀|) * R) := by
    calc ‖c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x‖
      _ ≤ ‖c‖ + ‖(⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x‖ := norm_add_le _ _
      _ = ‖c‖ + (|⟪c, interpProj h x₀ x - x₀⟫_ℝ| / |h x₀|) * ‖gradH x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div]
      _ ≤ L + ((L * R) / |h x₀|) * H := by
        refine add_le_add hL (mul_le_mul ?_
          (norm_grad_le_of_anchor_neg_of_pos hconv hgrad hH hx₀ hx)
          (norm_nonneg _) (div_nonneg (mul_nonneg hL_nonneg hR_nonneg) habs_x₀.le))
        exact div_le_div_of_nonneg_right
          (abs_inner_interpProj_sub_anchor_le hL hconv hx₀ hx_star_min hR hneg) habs_x₀.le
      _ = L * (1 + (H / |h x₀|) * R) := by ring
  rw [norm_algStepSize_smul_compGrad_sq_eq hx₀ hx β]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_bound 2
  calc β ^ 2 * ‖c + (⟪c, interpProj h x₀ x - x₀⟫_ℝ / h x₀) • gradH x‖ ^ 2
    _ ≤ β ^ 2 * (L * (1 + (H / |h x₀|) * R)) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg β)
    _ = β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2 := by ring

/-- Exterior-case distance recursion when $x_k \notin \mathcal{C}$ ($0 < h(x_k)$). -/
theorem norm_algIter_succ_sub_sq_le_1th_out {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) {x₀ x_star : E} {R : ℝ} (hx₀ : h x₀ < 0)
    (hx_star_mem : x_star ∈ feasibleSet h)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ) (hR : ‖x₀ - x_star‖ ≤ R)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β * L * (H / |h x₀|) ≤ 1)
    (k : ℕ) (hxk : 0 < h (algIter c h gradH x₀ β k)) :
    ‖algIter c h gradH x₀ β (k + 1) - x_star‖ ^ 2 ≤
      ‖algIter c h gradH x₀ β k - x_star‖ ^ 2 +
        β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2 -
        2 * β * ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ := by
  have h3 := norm_algIter_succ_sub_sq_le_1th3 hL hconv hgrad hH hx₀ hx_star_mem hβ₀ hβ k hxk
  have hnorm := norm_algStepSize_smul_compGrad_sq_le_1th_norm hL hconv (hgrad _) hH hx₀ hxk
    hx_star_min hR (lemma_neg hL hconv hgrad hH hx₀ hβ₀ hβ k) β
  linarith

/-- Feasible-case distance recursion for one step when $x \in \mathcal{C}$ ($h(x) \le 0$). -/
theorem norm_algStep_sub_sq_le_1th4 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {x₀ x x_star : E} {β : ℝ} (hx : h x ≤ 0) :
    ‖algStep c h gradH x₀ β x - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 + β ^ 2 * L ^ 2 - 2 * β * ⟪c, interpProj h x₀ x - x_star⟫_ℝ := by
  have hstep : algStep c h gradH x₀ β x - x_star = (x - x_star) - β • c := by
    rw [algStep_of_le hx]; module
  rw [hstep, norm_sub_sq_real, interpProj_of_le hx, inner_smul_right,
    real_inner_comm (x - x_star) c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcsq : ‖c‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg c) hL 2
  have hmul : β ^ 2 * ‖c‖ ^ 2 ≤ β ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hcsq (sq_nonneg β)
  linarith

/-- Feasible-case distance recursion applied to the $k$-th iterate when $h(x_k) \le 0$. -/
theorem norm_algIter_succ_sub_sq_le_1th4 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {x₀ x_star : E} {β : ℝ}
    (k : ℕ) (hxk : h (algIter c h gradH x₀ β k) ≤ 0) :
    ‖algIter c h gradH x₀ β (k + 1) - x_star‖ ^ 2 ≤
      ‖algIter c h gradH x₀ β k - x_star‖ ^ 2 + β ^ 2 * L ^ 2 -
        2 * β * ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ := by
  rw [algIter_succ]
  exact norm_algStep_sub_sq_le_1th4 hL hxk

/-- Unified per-iteration distance recursion valid for all iterates $k \ge 0$ of `algIter`. -/
theorem norm_algIter_succ_sub_sq_le_unified {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ x_star : E} {R : ℝ} (hx₀ : h x₀ < 0) (hx_star_mem : x_star ∈ feasibleSet h)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ) (hR : ‖x₀ - x_star‖ ≤ R)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β * L * (H / |h x₀|) ≤ 1) (k : ℕ) :
    ‖algIter c h gradH x₀ β (k + 1) - x_star‖ ^ 2 ≤
      ‖algIter c h gradH x₀ β k - x_star‖ ^ 2 +
        β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2 -
        2 * β * ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ := by
  by_cases hxk : h (algIter c h gradH x₀ β k) ≤ 0
  · have hin := norm_algIter_succ_sub_sq_le_1th4 (gradH := gradH) (x₀ := x₀)
      (x_star := x_star) (β := β) hL k hxk
    have hR_nonneg : 0 ≤ R := (norm_nonneg (x₀ - x_star)).trans hR
    have hHR : 0 ≤ (H / |h x₀|) * R :=
      mul_nonneg (div_nonneg hH_nonneg (abs_nonneg (h x₀))) hR_nonneg
    have hone_le : 1 ≤ (1 + (H / |h x₀|) * R) ^ 2 := by nlinarith
    have hterm : β ^ 2 * L ^ 2 ≤ β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg β) (sq_nonneg L)) hone_le
    linarith
  · exact norm_algIter_succ_sub_sq_le_1th_out hL hconv hgrad hH hx₀ hx_star_mem hx_star_min
      hR hβ₀ hβ k (not_le.mp hxk)

/-- Telescoping sum inequality over the first $K$ iterations of `algIter`. -/
theorem sum_inner_interpProj_sub_opt_le_telescoping {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ x_star : E} {R : ℝ} (hx₀ : h x₀ < 0) (hx_star_mem : x_star ∈ feasibleSet h)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ) (hR : ‖x₀ - x_star‖ ≤ R)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β * L * (H / |h x₀|) ≤ 1) (K : ℕ) :
    2 * β * ∑ k ∈ Finset.range K,
        ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ ≤
      ‖x₀ - x_star‖ ^ 2 - ‖algIter c h gradH x₀ β K - x_star‖ ^ 2 +
        (K : ℝ) * (β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2) := by
  let d : ℕ → ℝ := fun k ↦ ‖algIter c h gradH x₀ β k - x_star‖ ^ 2
  let A : ℝ := β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2
  have hstep : ∀ k ∈ Finset.range K,
      2 * β * ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ ≤
        (d k - d (k + 1)) + A := by
    intro k _
    have hu := norm_algIter_succ_sub_sq_le_unified hL hconv hgrad hH hH_nonneg hx₀
      hx_star_mem hx_star_min hR hβ₀ hβ k
    dsimp [d, A]; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' d K,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  simpa [d, A] using hsum

/-- Exact linearity identity relating the average of $\langle c, g(x_k) - x^* \rangle$ to the
returned ergodic average `algReturnedAverage`. -/
theorem inner_algReturnedAverage_sub_opt_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) (h : E → ℝ) (gradH : E → E) (x₀ x_star : E) (β : ℝ)
    {K : ℕ} (hK : 0 < K) :
    ⟪c, algReturnedAverage c h gradH x₀ β K⟫_ℝ - ⟪c, x_star⟫_ℝ =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [algReturnedAverage_def, inner_smul_right, inner_sum]
  simp only [inner_sub_right, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp

/-- Telescoping suboptimality bound for `algReturnedAverage` before bounding $\|x_0 - x^*\| \le R$
and dropping $-\|x_K - x^*\|^2$. -/
theorem algReturnedAverage_sub_opt_le_telescoping {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ x_star : E} {R : ℝ} (hx₀ : h x₀ < 0) (hx_star_mem : x_star ∈ feasibleSet h)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ) (hR : ‖x₀ - x_star‖ ≤ R)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : β * L * (H / |h x₀|) ≤ 1) {K : ℕ} (hK : 0 < K) :
    ⟪c, algReturnedAverage c h gradH x₀ β K⟫_ℝ - ⟪c, x_star⟫_ℝ ≤
      (‖x₀ - x_star‖ ^ 2 - ‖algIter c h gradH x₀ β K - x_star‖ ^ 2 +
        (K : ℝ) * (β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2)) / (2 * β * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2βK_pos : 0 < 2 * β * (K : ℝ) := mul_pos (mul_pos zero_lt_two hβ_pos) hK_pos
  rw [inner_algReturnedAverage_sub_opt_eq c h gradH x₀ x_star β hK, le_div_iff₀ h2βK_pos]
  have htel := sum_inner_interpProj_sub_opt_le_telescoping hL hconv hgrad hH hH_nonneg hx₀
    hx_star_mem hx_star_min hR hβ_pos.le hβ K
  have hId :
      (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K,
        ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ) * (2 * β * (K : ℝ)) =
        2 * β * ∑ k ∈ Finset.range K,
          ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k) - x_star⟫_ℝ := by
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp
  linarith

/-- Parametric suboptimality bound $\frac{R^2}{2 \beta K} + \frac{\beta L^2 (1 + H_0 R)^2}{2}$ for
`algReturnedAverage` in terms of $\beta$ and $K$. -/
theorem algReturnedAverage_sub_opt_le_of_beta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E} {L : ℝ} (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ x_star : E} {R : ℝ} (hx₀ : h x₀ < 0) (hx_star_mem : x_star ∈ feasibleSet h)
    (hx_star_min : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ) (hR : ‖x₀ - x_star‖ ≤ R)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : β * L * (H / |h x₀|) ≤ 1) {K : ℕ} (hK : 0 < K) :
    ⟪c, algReturnedAverage c h gradH x₀ β K⟫_ℝ - ⟪c, x_star⟫_ℝ ≤
      R ^ 2 / (2 * β * (K : ℝ)) + β * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2 / 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2βK_pos : 0 < 2 * β * (K : ℝ) := mul_pos (mul_pos zero_lt_two hβ_pos) hK_pos
  have htel := algReturnedAverage_sub_opt_le_telescoping hL hconv hgrad hH hH_nonneg hx₀
    hx_star_mem hx_star_min hR hβ_pos hβ hK
  have hR_sq : ‖x₀ - x_star‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have hK_sq_nonneg : 0 ≤ ‖algIter c h gradH x₀ β K - x_star‖ ^ 2 := sq_nonneg _
  have hnum :
      ‖x₀ - x_star‖ ^ 2 - ‖algIter c h gradH x₀ β K - x_star‖ ^ 2 +
        (K : ℝ) * (β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2) ≤
      R ^ 2 + (K : ℝ) * (β ^ 2 * L ^ 2 * (1 + (H / |h x₀|) * R) ^ 2) := by linarith
  refine htel.trans ((div_le_div_of_nonneg_right hnum h2βK_pos.le).trans_eq ?_)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  field_simp

/-- Equivalence between the step-size condition `algOptimalBeta R L H₀ K ≤ 1 / (L * H₀)` and
the horizon bound $K \ge \frac{R^2 H_0^2}{(1 + H_0 R)^2}$. -/
theorem algOptimalBeta_le_inv_iff_condK {R L H₀ : ℝ} {K : ℕ}
    (hR : 0 < R) (hL : 0 < L) (hH₀ : 0 < H₀) (hK : 0 < K) :
    algOptimalBeta R L H₀ K ≤ 1 / (L * H₀) ↔
      R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ) := by
  rw [algOptimalBeta_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have h1_pos : 0 < 1 + H₀ * R := by positivity
  have hden1_pos : 0 < L * (1 + H₀ * R) * Real.sqrt (K : ℝ) := by positivity
  have hden2_pos : 0 < L * H₀ := by positivity
  have h1_sq_pos : 0 < (1 + H₀ * R) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  have hcancel :
      R * (L * H₀) ≤ 1 * (L * (1 + H₀ * R) * Real.sqrt (K : ℝ)) ↔
        R * H₀ ≤ Real.sqrt (K : ℝ) * (1 + H₀ * R) := by
    calc R * (L * H₀) ≤ 1 * (L * (1 + H₀ * R) * Real.sqrt (K : ℝ))
      _ ↔ (R * H₀) * L ≤ (Real.sqrt (K : ℝ) * (1 + H₀ * R)) * L := by
        constructor <;> intro h <;> linarith
      _ ↔ R * H₀ ≤ Real.sqrt (K : ℝ) * (1 + H₀ * R) := mul_le_mul_iff_left₀ hL
  have hiff : R * H₀ ≤ Real.sqrt (K : ℝ) * (1 + H₀ * R) ↔
      (R * H₀) ^ 2 ≤ (Real.sqrt (K : ℝ) * (1 + H₀ * R)) ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2,
      fun h ↦ le_of_pow_le_pow_left₀ (by decide) (by positivity) h⟩
  rw [hcancel, hiff, mul_pow, mul_pow, Real.sq_sqrt hK_pos.le, ← div_le_iff₀ h1_sq_pos]

/-- Whenever $0 \le R$, $0 \le H_0$, $0 < K$, and $\frac{R^2 H_0^2}{(1 + H_0 R)^2} \le K$,
`algOptimalBeta R L H₀ K * L * H₀ ≤ 1`. -/
theorem algOptimalBeta_mul_le_one_of_condK {R L H₀ : ℝ} {K : ℕ}
    (hR : 0 ≤ R) (hH₀ : 0 ≤ H₀) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ)) :
    algOptimalBeta R L H₀ K * L * H₀ ≤ 1 := by
  rw [algOptimalBeta_def]
  by_cases hL0 : L = 0
  · simp [hL0]
  · have hK_cast_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_cast_pos
    have h1_pos : 0 < 1 + H₀ * R := by positivity
    have hsq : (R * H₀ / (1 + H₀ * R)) ^ 2 ≤ Real.sqrt (K : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hK_cast_pos.le]; exact hK
    have hle : R * H₀ / (1 + H₀ * R) ≤ Real.sqrt (K : ℝ) :=
      le_of_pow_le_pow_left₀ (by decide) hsqrt_pos.le hsq
    have hdiv : (R * H₀ / (1 + H₀ * R)) / Real.sqrt (K : ℝ) ≤ 1 := (div_le_one hsqrt_pos).mpr hle
    have hEq :
        (R / (L * (1 + H₀ * R) * Real.sqrt K)) * L * H₀ =
          (R * H₀ / (1 + H₀ * R)) / Real.sqrt (K : ℝ) := by
      have h1_ne : 1 + H₀ * R ≠ 0 := h1_pos.ne'
      have hsqrt_ne : Real.sqrt (K : ℝ) ≠ 0 := hsqrt_pos.ne'
      field_simp
    rwa [hEq]

/-! ### Section 4, Theorem 4.2: Main Convergence Bound -/

/-- Main $\mathcal{O}(1/\sqrt{K})$ convergence bound for the ergodic average
$\frac{1}{K}\sum_{k=0}^{K-1} g(x_k)$ with $H_0 = \frac{H}{|h(x_0)|}$,
$K \ge \frac{R^2 H_0^2}{(1 + H_0 R)^2}$, and $\beta = \frac{R}{L(1 + H_0 R)\sqrt{K}}$:
$$f\left(\frac{1}{K}\sum_{k=0}^{K-1} g(x_k)\right) - f(x^*) \le \frac{R L (1 + H_0 R)}{\sqrt{K}}.$$
-/
theorem algReturnedAverage_convergence_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ : E} (hx₀ : h x₀ < 0) {x_star : E} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    f (algReturnedAverage c h gradH x₀ β K) - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt K := by
  rw [hf (algReturnedAverage c h gradH x₀ β K), hf x_star]
  have hL_nonneg : 0 ≤ L := (norm_nonneg c).trans hL
  have hH₀_nonneg : 0 ≤ H₀ := hH₀ ▸ div_nonneg hH_nonneg (abs_nonneg (h x₀))
  have hx_star_min_inner : ∀ y ∈ feasibleSet h, ⟪c, x_star⟫_ℝ ≤ ⟪c, y⟫_ℝ := by
    intro y hy; simpa only [hf] using hx_star_min y hy
  by_cases hL_zero : L = 0
  · have hc_zero : c = 0 := norm_le_zero_iff.mp (hL_zero ▸ hL)
    simp [hc_zero, hL_zero]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_zero)
    by_cases hR_zero : R = 0
    · have hx₀_eq : x₀ = x_star := sub_eq_zero.mp (norm_le_zero_iff.mp (hR_zero ▸ hR))
      have hβ_zero : β = 0 := by simp [hβ, hR_zero]
      have hK_cast_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      rw [inner_algReturnedAverage_sub_opt_eq c h gradH x₀ x_star β hK_pos, hR_zero]
      simp only [zero_mul, mul_zero, zero_div]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hK_cast_pos.le)
        (Finset.sum_nonpos fun k _ ↦ ?_)
      rw [← hx₀_eq]
      exact lemma_neg hL hconv hgrad hH hx₀ (by simp [hβ_zero]) (by simp [hβ_zero]) k
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR_zero)
      have hK_cast_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_cast_pos
      have h1_pos : 0 < 1 + H₀ * R := by positivity
      have hβ_pos : 0 < β := by
        rw [hβ]; exact div_pos hR_pos (mul_pos (mul_pos hL_pos h1_pos) hsqrt_pos)
      have hβ_cond : β * L * (H / |h x₀|) ≤ 1 := by
        rw [← hH₀, hβ, ← algOptimalBeta_def]
        exact algOptimalBeta_mul_le_one_of_condK hR_nonneg hH₀_nonneg hK_pos hK
      have hbound := algReturnedAverage_sub_opt_le_of_beta hL hconv hgrad hH hH_nonneg hx₀
        hx_star_mem hx_star_min_inner hR hβ_pos hβ_cond hK_pos
      rw [← hH₀] at hbound
      refine hbound.trans_eq ?_
      rw [hβ]
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have h1_ne : 1 + H₀ * R ≠ 0 := h1_pos.ne'
      have hsqrt_ne : Real.sqrt (K : ℝ) ≠ 0 := hsqrt_pos.ne'
      have hK_eq_sq : (K : ℝ) = Real.sqrt (K : ℝ) ^ 2 := (Real.sq_sqrt hK_cast_pos.le).symm
      calc R ^ 2 / (2 * (R / (L * (1 + H₀ * R) * Real.sqrt (K : ℝ))) * (K : ℝ)) +
            R / (L * (1 + H₀ * R) * Real.sqrt (K : ℝ)) * L ^ 2 * (1 + H₀ * R) ^ 2 / 2
        _ = R ^ 2 / (2 * (R / (L * (1 + H₀ * R) * Real.sqrt (K : ℝ))) *
              Real.sqrt (K : ℝ) ^ 2) +
            R / (L * (1 + H₀ * R) * Real.sqrt (K : ℝ)) * L ^ 2 * (1 + H₀ * R) ^ 2 / 2 := by
          rw [← hK_eq_sq]
        _ = R * L * (1 + H₀ * R) / Real.sqrt (K : ℝ) := by field_simp; ring

/-- Ergodic average convergence bound on any nontrivial real inner product space $E$: here
$0 \le H$ follows automatically from $|h(x) - h(y)| \le H \|x - y\|$. -/
theorem algReturnedAverage_convergence_bound_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ x, HasGradientAt h (gradH x) x) (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : E} (hx₀ : h x₀ < 0) {x_star : E} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    f (algReturnedAverage c h gradH x₀ β K) - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt K :=
  algReturnedAverage_convergence_bound hf hL hconv hgrad hH
    (lipschitz_const_nonneg_of_nontrivial hH) hx₀ hx_star_mem hx_star_min hR_nonneg hR
    hH₀ hK_pos hK hβ

/-- Euclidean space $\mathbb{R}^d$ ($d \ge 1$) specialization of the ergodic average convergence
bound, requiring no separate $0 \le H$ hypothesis. -/
theorem algReturnedAverage_convergence_bound_euclidean {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : h x₀ < 0)
    {x_star : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    f (algReturnedAverage c h gradH x₀ β K) - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt K :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  algReturnedAverage_convergence_bound_of_nontrivial hf hL hconv hgrad hH hx₀
    hx_star_mem hx_star_min hR_nonneg hR hH₀ hK_pos hK hβ

/-- Ergodic average $\mathcal{O}(1/\sqrt{K})$ convergence bound for a differentiable convex
constraint $h$ using `gradient h`. -/
theorem algReturnedAverage_convergence_bound_differentiable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {H : ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hh : Differentiable ℝ h) (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ : E} (hx₀ : h x₀ < 0) {x_star : E} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    f (algReturnedAverage c h (gradient h) x₀ β K) - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt K :=
  algReturnedAverage_convergence_bound hf hL hconv (fun x ↦ (hh x).hasGradientAt) hH hH_nonneg
    hx₀ hx_star_mem hx_star_min hR_nonneg hR hH₀ hK_pos hK hβ

/-- Euclidean space $\mathbb{R}^d$ ($d \ge 1$) specialization of
`algReturnedAverage_convergence_bound_differentiable`. -/
theorem algReturnedAverage_convergence_bound_euclidean_differentiable {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℝ}
    (hconv : ConvexOn ℝ Set.univ h) (hh : Differentiable ℝ h)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : h x₀ < 0)
    {x_star : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    f (algReturnedAverage c h (gradient h) x₀ β K) - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt K :=
  algReturnedAverage_convergence_bound_euclidean hf hL hconv (fun x ↦ (hh x).hasGradientAt) hH
    hx₀ hx_star_mem hx_star_min hR_nonneg hR hH₀ hK_pos hK hβ

/-! ### Best-Iterate ($\min$) Evaluation Metric and Convergence Guarantee -/

/-- The best-iterate evaluation criterion $\min_{k \in \{0, \dots, K-1\}} f(g(x_k))$. -/
noncomputable def algBestIterateValue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (K : ℕ) (hK : 0 < K) : ℝ :=
  (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
    (fun k ↦ f (interpProj h x₀ (algIter c h gradH x₀ β k)))

/-- Definitional unfolding of `algBestIterateValue`. -/
theorem algBestIterateValue_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) (K : ℕ) (hK : 0 < K) :
    algBestIterateValue f c h gradH x₀ β K hK =
      (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
        (fun k ↦ f (interpProj h x₀ (algIter c h gradH x₀ β k))) := by rfl

/-- For every $k < K$, `algBestIterateValue` is at most $f(g(x_k))$. -/
theorem algBestIterateValue_le_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (c : E) (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ)
    {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k < K) :
    algBestIterateValue f c h gradH x₀ β K hK ≤
      f (interpProj h x₀ (algIter c h gradH x₀ β k)) :=
  Finset.inf'_le _ (Finset.mem_range.mpr hk)

/-- There exists an iteration index $k \in \{0, \dots, K - 1\}$ attaining `algBestIterateValue`
whose projected iterate $g(x_k)$ lies in `feasibleSet h`. -/
theorem exists_mem_range_eq_algBestIterateValue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ) (c : E) {h : E → ℝ} (gradH : E → E) {x₀ : E}
    (hconv : ConvexOn ℝ Set.univ h) (hx₀ : h x₀ < 0) (β : ℝ) {K : ℕ} (hK : 0 < K) :
    ∃ k ∈ Finset.range K,
      interpProj h x₀ (algIter c h gradH x₀ β k) ∈ feasibleSet h ∧
        f (interpProj h x₀ (algIter c h gradH x₀ β k)) =
          algBestIterateValue f c h gradH x₀ β K hK := by
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hK.ne')
    (fun k ↦ f (interpProj h x₀ (algIter c h gradH x₀ β k)))
  exact ⟨k, hk, interpProj_mem_feasibleSet hconv hx₀ _, heq.symm⟩

/-- For a linear objective $f(x) = \langle c, x \rangle$, the best projected iterate value
$\min_{0 \le k < K} f(g(x_k))$ is at most the value at the ergodic average
$f\left(\frac{1}{K}\sum_{k=0}^{K-1} g(x_k)\right)$. -/
theorem algBestIterateValue_le_algReturnedAverage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {c : E} (hf : ∀ x, f x = ⟪c, x⟫_ℝ)
    (h : E → ℝ) (gradH : E → E) (x₀ : E) (β : ℝ) {K : ℕ} (hK : 0 < K) :
    algBestIterateValue f c h gradH x₀ β K hK ≤
      f (algReturnedAverage c h gradH x₀ β K) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [hf (algReturnedAverage c h gradH x₀ β K), algReturnedAverage_def, inner_smul_right, inner_sum]
  have hsum :
      (K : ℝ) * algBestIterateValue f c h gradH x₀ β K hK ≤
        ∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k)⟫_ℝ := by
    calc (K : ℝ) * algBestIterateValue f c h gradH x₀ β K hK
      _ = ∑ _k ∈ Finset.range K, algBestIterateValue f c h gradH x₀ β K hK := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, ⟪c, interpProj h x₀ (algIter c h gradH x₀ β k)⟫_ℝ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← hf]
        exact algBestIterateValue_le_apply f c h gradH x₀ β hK (Finset.mem_range.mp hk)
  exact (le_inv_mul_iff₀ hK_pos).mpr hsum

/-- Best-iterate convergence guarantee:
$\min_{0 \le k < K} f(g(x_k)) - f(x^*) \le \frac{RL(1 + H_0 R)}{\sqrt{K}}$. -/
theorem algBestIterateValue_convergence_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ : E} (hx₀ : h x₀ < 0) {x_star : E} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    algBestIterateValue f c h gradH x₀ β K hK_pos - f x_star ≤
      R * L * (1 + H₀ * R) / Real.sqrt K := by
  have hle := algBestIterateValue_le_algReturnedAverage hf h gradH x₀ β hK_pos
  have havg := algReturnedAverage_convergence_bound hf hL hconv hgrad hH hH_nonneg hx₀
    hx_star_mem hx_star_min hR_nonneg hR hH₀ hK_pos hK hβ
  linarith

/-- There exists an iterate $k \in \{0, \dots, K - 1\}$ whose projection $g(x_k) \in \mathcal{C}$
satisfies $f(g(x_k)) - f(x^*) \le \frac{RL(1 + H_0 R)}{\sqrt{K}}$. -/
theorem exists_feasible_iterate_convergence_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {c : E} {L : ℝ} (hf : ∀ x, f x = ⟪c, x⟫_ℝ) (hL : ‖c‖ ≤ L)
    {h : E → ℝ} {gradH : E → E} {H : ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ x, HasGradientAt h (gradH x) x)
    (hH : ∀ x y, |h x - h y| ≤ H * ‖x - y‖) (hH_nonneg : 0 ≤ H)
    {x₀ : E} (hx₀ : h x₀ < 0) {x_star : E} {R : ℝ}
    (hx_star_mem : x_star ∈ feasibleSet h) (hx_star_min : ∀ x ∈ feasibleSet h, f x_star ≤ f x)
    (hR_nonneg : 0 ≤ R) (hR : ‖x₀ - x_star‖ ≤ R)
    {H₀ β : ℝ} {K : ℕ} (hH₀ : H₀ = H / |h x₀|) (hK_pos : 0 < K)
    (hK : R ^ 2 * H₀ ^ 2 / (1 + H₀ * R) ^ 2 ≤ (K : ℝ))
    (hβ : β = R / (L * (1 + H₀ * R) * Real.sqrt K)) :
    ∃ k ∈ Finset.range K,
      interpProj h x₀ (algIter c h gradH x₀ β k) ∈ feasibleSet h ∧
        f (interpProj h x₀ (algIter c h gradH x₀ β k)) - f x_star ≤
          R * L * (1 + H₀ * R) / Real.sqrt K := by
  obtain ⟨k, hk, hmem, heq⟩ :=
    exists_mem_range_eq_algBestIterateValue f c gradH hconv hx₀ β hK_pos
  refine ⟨k, hk, hmem, ?_⟩
  rw [heq]
  exact algBestIterateValue_convergence_bound hf hL hconv hgrad hH hH_nonneg hx₀
    hx_star_mem hx_star_min hR_nonneg hR hH₀ hK_pos hK hβ

end Papers.arxiv_2011_07016
