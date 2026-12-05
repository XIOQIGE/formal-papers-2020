module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Banholzer, Tim Keil, Luca Mechelli,
   Mario Ohlberger, Felix Schindler, Stefan Volkwein, "An adaptive projected Newton
   non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained
   parameter optimization", arXiv:2012.11653v1, https://arxiv.org/abs/2012.11653. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2012_11653.ReducedOrderModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# A Posteriori Error Analysis for the NCD-Corrected Reduced Order Model

Formalization of Section 2.3 and Appendix A of Banholzer,
Keil, Mechelli, Ohlberger, Schindler, and Volkwein (`arXiv:2012.11653v1`), covering canonical
sensitivity residuals, upper error bounds for reduced primal, dual, cost, and sensitivity
quantities (Proposition 2.5), auxiliary lift and sensitivity error bounds, the full 23-term
entrywise and spectral-norm Hessian error bound (Proposition 2.6 and Appendix A), and the optimal
parameter a posteriori bound (Proposition 2.7), under standard Lean axioms.

## Main declarations

- **Canonical sensitivity residuals and estimators (Equations 2.12–2.13, Proposition 2.5)**:
  `sensResidualPr`, `sensResidualDu`, `estDeltaPr`, `estDeltaDu`, `estDeltaCost`,
  `estDeltaSensPr`, `estDeltaSensDu`, `norm_fom_sub_rom_primal_le`, `norm_fom_sub_rom_dual_le`,
  `abs_fom_sub_ncdReducedCost_le`, `norm_fom_sub_rom_sensPr_le`, `norm_fom_sub_rom_sensDu_le`,
  `norm_fom_sub_ncdSensU_spaces_le`, `norm_fom_sub_ncdSensP_spaces_le`,
  `norm_fom_sub_ncdSensU_le`, `norm_fom_sub_ncdSensP_le`.
- **Auxiliary lift bounds and Hessian error estimator (Proposition 2.6 and Appendix A)**:
  `norm_ncdAuxZ_le`, `norm_ncdAuxW_le`, `norm_ncdSensZ_le`, `norm_ncdSensW_le`,
  `ncdSensZ_printed_index_counterexample`, `estDeltaHessianEntry`, `estDeltaHessian`,
  `abs_fom_sub_ncdHessianMatrix_entry_le`, `spectralNorm_fom_sub_ncdHessianMatrix_le`,
  `spectralNorm_fom_sub_ncdHessianMatrix_le_of_fderiv`.
- **Optimal parameter a posteriori bound (Proposition 2.7)**:
  `argminResidualZeta`, `estDeltaOptParam`, `exists_ball_hessian_coercive`,
  `norm_optParam_sub_le`, `norm_optParam_sub_le_of_ball_coercive`,
  `argmin_criticalCone_only_counterexample`.

## Source correspondence

Anchored to Section 2.3 (`\label{sec:a_post_error_estimates}`, lines 641–745) and Appendix A
(lines 2137–2297) of `paper_2.tex` (`arXiv:2012.11653v1`):

- Equations `(2.12)–(2.13)`: `sensResidualPr`,
  `sensResidualDu`.
- Proposition 2.5 `(i)–(v)`: `estDeltaPr`,
  `estDeltaDu`, `estDeltaCost`, `estDeltaSensPr`, `estDeltaSensDu`,
  `norm_fom_sub_rom_primal_le`, `norm_fom_sub_rom_dual_le`, `abs_fom_sub_ncdReducedCost_le`,
  `norm_fom_sub_ncdSensU_spaces_le`, `norm_fom_sub_ncdSensP_spaces_le`.
- Proposition 2.6 and Appendix A `(i)–(iv)`:
  `norm_ncdAuxZ_le`, `norm_ncdAuxW_le`, `norm_ncdSensZ_le`, `norm_ncdSensW_le`,
  `estDeltaHessianEntry`, `estDeltaHessian`, `abs_fom_sub_ncdHessianMatrix_entry_le`,
  `spectralNorm_fom_sub_ncdHessianMatrix_le`.
- Proposition 2.7 (`\label{Prop:argmin}`, Equations 2.14–2.15): `exists_ball_hessian_coercive`,
  `argminResidualZeta`, `estDeltaOptParam`, `norm_optParam_sub_le`,
  `norm_optParam_sub_le_of_ball_coercive`.

## Formalization Notes

- Appendix A `(iii)–(iv)` (`paper_2.tex:2203–2207` and `2282–2294`): the printed upper bounds for
  `‖d_{μ_l} z_{r,μ}‖` and `‖d_{μ_l} w_{r,μ}‖` write sensitivity-residual index `d_{μ_i}` on the
  right-hand side while estimating direction `ν = e_l`. When `P ≥ 2` and `i ≠ l`, the `i`-th
  sensitivity residual can vanish while `‖d_{μ_l} z_{r,μ}‖ > 0`
  (`ncdSensZ_printed_index_counterexample`); replacing `d_{μ_i}` with `d_{μ_l}` yields the sharp
  bounds (`norm_ncdSensZ_le`, `norm_ncdSensW_le`).
- Proposition 2.7 (`\label{Prop:argmin}`, `paper_2.tex:703–726`): Equation `(2.14)` assumes
  positivity of `Ĥ_{h,μ}(μ̄_h)` only on `C(μ̄_h) \ {0}`, while defining `λ_min` as the smallest
  unrestricted eigenvalue of `Ĥ_{h,μ}(μ̄_h)`. On `P = [0, 1]^2`, a strict local minimizer
  `μ̄_h = (0, 0)` can satisfy `(2.14)` globally on `C(μ̄_h)` with constant `1` while having
  `λ_min = -1 < 0` and admitting a strict global ROM minimizer `μ̄_r = (0, ε)` arbitrarily close to
  `μ̄_h` at which `ζ = 0` (`argmin_criticalCone_only_counterexample`). Under positive coercivity
  along `[μ̄_h, μ̄_r]` (in particular under positive neighborhood Hessian coercivity `λ_min > 0`),
  Equation `(2.15)` holds (`norm_optParam_sub_le`, `norm_optParam_sub_le_of_ball_coercive`).
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Real

namespace Papers.arxiv_2012_11653

local notation:max "ParamSpace " P:max => EuclideanSpace ℝ (Fin P)
local notation:max "BilinForm " W:max => W →L[ℝ] W →L[ℝ] ℝ

/-! ### Private Coercivity and Norm Helpers -/

section PrivateHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sq_paramSpace {P : ℕ} (x : ParamSpace P) : ‖x‖ ^ 2 = ∑ i : Fin P, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private lemma isCoercive_of_lower_bound {B : BilinForm H} {αLB : ℝ} (hα : 0 < αLB)
    (hB : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ B v v) : IsCoercive B := by
  refine ⟨αLB, hα, fun v ↦ ?_⟩; simpa only [sq, mul_assoc] using hB v

private lemma norm_le_inv_mul_of_coerc {B : BilinForm H} {αLB C : ℝ} (hα : 0 < αLB)
    (hB : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ B v v) {e : H} (hC : 0 ≤ C) (he : B e e ≤ C * ‖e‖) :
    ‖e‖ ≤ αLB⁻¹ * C := by
  by_cases h0 : ‖e‖ = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hα.le) hC
  · have hpos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm h0)
    have h1 : (αLB * ‖e‖) * ‖e‖ ≤ C * ‖e‖ := by
      calc (αLB * ‖e‖) * ‖e‖ = αLB * ‖e‖ ^ 2 := by ring
        _ ≤ B e e := hB e
        _ ≤ C * ‖e‖ := he
    calc ‖e‖ = αLB⁻¹ * (αLB * ‖e‖) := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ αLB⁻¹ * C := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h1 hpos)
            (inv_nonneg.mpr hα.le)

private lemma abs_bilin_le (B : BilinForm H) (u v : H) : |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using B.le_opNorm₂ u v

private lemma abs_dual_le (f : StrongDual ℝ H) (v : H) : |f v| ≤ ‖f‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using f.le_opNorm v

private lemma bilin_le_norm (B : BilinForm H) (u v : H) : B u v ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  (le_abs_self _).trans (abs_bilin_le B u v)

private lemma neg_bilin_le_norm (B : BilinForm H) (u v : H) : -B u v ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  (neg_le_abs _).trans (abs_bilin_le B u v)

private lemma dual_le_norm (f : StrongDual ℝ H) (v : H) : f v ≤ ‖f‖ * ‖v‖ :=
  (le_abs_self _).trans (abs_dual_le f v)

private lemma neg_dual_le_norm (f : StrongDual ℝ H) (v : H) : -f v ≤ ‖f‖ * ‖v‖ :=
  (neg_le_abs _).trans (abs_dual_le f v)

private lemma abs_dual_le_mul (f : StrongDual ℝ H) {v : H} {c : ℝ} (hv : ‖v‖ ≤ c) :
    |f v| ≤ ‖f‖ * c :=
  (abs_dual_le f v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

private lemma abs_bilin_le_l (B : BilinForm H) {u : H} (v : H) {c : ℝ} (hu : ‖u‖ ≤ c) :
    |B u v| ≤ ‖B‖ * c * ‖v‖ :=
  (abs_bilin_le B u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (norm_nonneg _))

private lemma abs_bilin_le_r (B : BilinForm H) (u : H) {v : H} {c : ℝ} (hv : ‖v‖ ≤ c) :
    |B u v| ≤ ‖B‖ * ‖u‖ * c :=
  (abs_bilin_le B u v).trans (mul_le_mul_of_nonneg_left hv (by positivity))

private lemma abs_bilin_le_lr (B : BilinForm H) {u v : H} {cu cv : ℝ}
    (hu : ‖u‖ ≤ cu) (hv : ‖v‖ ≤ cv) : |B u v| ≤ ‖B‖ * cu * cv :=
  have hcu : 0 ≤ cu := (norm_nonneg u).trans hu
  (abs_bilin_le B u v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hv (norm_nonneg _) (by positivity))

end PrivateHelpers

/-! ### Section 2.3: Canonical Sensitivity Residuals and Proposition 2.5 `(i)`–`(v)` -/

section ReducedQuantityErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : ℕ}

/-- Canonical primal sensitivity residual `r_μ^{pr, d_{μ_i}}(u, d_{μ_i} u) ∈ H'`
(Equation 2.12). -/
noncomputable def sensResidualPr (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (μ : ParamSpace P) (u du_i : H) (i : Fin P) : StrongDual ℝ H :=
  dl (EuclideanSpace.single i 1) - da (EuclideanSpace.single i 1) u - a μ du_i

/-- Definitional unfolding of `sensResidualPr`. -/
theorem sensResidualPr_def (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (μ : ParamSpace P) (u du_i : H) (i : Fin P) :
    sensResidualPr da dl a μ u du_i i =
      dl (EuclideanSpace.single i 1) - da (EuclideanSpace.single i 1) u - a μ du_i := by rfl

/-- Evaluation of `sensResidualPr` on `v : H`. -/
@[simp, grind =]
theorem sensResidualPr_apply (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (μ : ParamSpace P) (u du_i : H) (i : Fin P) (v : H) :
    sensResidualPr da dl a μ u du_i i v =
      (dl (EuclideanSpace.single i 1) v - da (EuclideanSpace.single i 1) u v) - a μ du_i v := by rfl

/-- Canonical dual sensitivity residual `r_μ^{du, d_{μ_i}}(u, p, d_{μ_i} u, d_{μ_i} p) ∈ H'`
(Equation 2.13). -/
noncomputable def sensResidualDu (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj : ParamSpace P →L[ℝ] StrongDual ℝ H) (a k : ParamSpace P → BilinForm H)
    (μ : ParamSpace P) (u p du_i dp_i : H) (i : Fin P) : StrongDual ℝ H :=
  (dj (EuclideanSpace.single i 1) + (2 : ℝ) • (dk (EuclideanSpace.single i 1)).flip u -
      (da (EuclideanSpace.single i 1)).flip p) +
    (2 : ℝ) • (k μ).flip du_i - (a μ).flip dp_i

/-- Definitional unfolding of `sensResidualDu`. -/
theorem sensResidualDu_def (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj : ParamSpace P →L[ℝ] StrongDual ℝ H) (a k : ParamSpace P → BilinForm H)
    (μ : ParamSpace P) (u p du_i dp_i : H) (i : Fin P) :
    sensResidualDu da dk dj a k μ u p du_i dp_i i =
      (dj (EuclideanSpace.single i 1) + (2 : ℝ) • (dk (EuclideanSpace.single i 1)).flip u -
          (da (EuclideanSpace.single i 1)).flip p) +
        (2 : ℝ) • (k μ).flip du_i - (a μ).flip dp_i := by rfl

/-- Evaluation of `sensResidualDu` on `v : H`. -/
@[simp, grind =]
theorem sensResidualDu_apply (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj : ParamSpace P →L[ℝ] StrongDual ℝ H) (a k : ParamSpace P → BilinForm H)
    (μ : ParamSpace P) (u p du_i dp_i : H) (i : Fin P) (v : H) :
    sensResidualDu da dk dj a k μ u p du_i dp_i i v =
      (dj (EuclideanSpace.single i 1) v + 2 * dk (EuclideanSpace.single i 1) v u -
          da (EuclideanSpace.single i 1) v p) +
        2 * k μ v du_i - a μ v dp_i := by
  simp [sensResidualDu]

/-- Primal state error estimator `Δ_pr(μ) := α_LB⁻¹ * ‖r_μ^pr(u_{r,μ})‖` (Prop. 2.5 `(i)`). -/
noncomputable def estDeltaPr (αLB : ℝ) (a : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r : H) : ℝ :=
  αLB⁻¹ * ‖primalResidual a l μ u_r‖

/-- Definitional unfolding of `estDeltaPr`. -/
theorem estDeltaPr_def (αLB : ℝ) (a : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r : H) :
    estDeltaPr αLB a l μ u_r = αLB⁻¹ * ‖primalResidual a l μ u_r‖ := by rfl

/-- Nonnegativity of `estDeltaPr` when `0 ≤ αLB`. -/
theorem estDeltaPr_nonneg {αLB : ℝ} (hα : 0 ≤ αLB) (a : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r : H) :
    0 ≤ estDeltaPr αLB a l μ u_r :=
  mul_nonneg (inv_nonneg.mpr hα) (norm_nonneg _)

/-- Dual state error estimator `Δ_du(μ) := α_LB⁻¹ * (2 * ‖k_μ‖ * Δ_pr(μ) + ‖r_μ^du(u_r, p_r)‖)`
(Proposition 2.5 `(ii)`). -/
noncomputable def estDeltaDu (αLB : ℝ) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r : H) : ℝ :=
  αLB⁻¹ * (2 * ‖k μ‖ * estDeltaPr αLB a l μ u_r + ‖dualResidual a j k μ u_r p_r‖)

/-- Definitional unfolding of `estDeltaDu`. -/
theorem estDeltaDu_def (αLB : ℝ) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r : H) :
    estDeltaDu αLB a j k l μ u_r p_r =
      αLB⁻¹ * (2 * ‖k μ‖ * estDeltaPr αLB a l μ u_r + ‖dualResidual a j k μ u_r p_r‖) := by rfl

/-- Nonnegativity of `estDeltaDu` when `0 ≤ αLB`. -/
theorem estDeltaDu_nonneg {αLB : ℝ} (hα : 0 ≤ αLB) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r : H) :
    0 ≤ estDeltaDu αLB a j k l μ u_r p_r :=
  have hpr := estDeltaPr_nonneg hα a l μ u_r; mul_nonneg (inv_nonneg.mpr hα) (by positivity)

/-- NCD-corrected reduced cost error estimator
`Δ_{J̃_r}(μ) := Δ_pr(μ) * ‖r_μ^du(u_r, p_r)‖ + Δ_pr(μ)^2 * ‖k_μ‖` (Proposition 2.5 `(iii)`). -/
noncomputable def estDeltaCost (αLB : ℝ) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r : H) : ℝ :=
  estDeltaPr αLB a l μ u_r * ‖dualResidual a j k μ u_r p_r‖ +
    estDeltaPr αLB a l μ u_r ^ 2 * ‖k μ‖

/-- Definitional unfolding of `estDeltaCost`. -/
theorem estDeltaCost_def (αLB : ℝ) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r : H) :
    estDeltaCost αLB a j k l μ u_r p_r =
      estDeltaPr αLB a l μ u_r * ‖dualResidual a j k μ u_r p_r‖ +
        estDeltaPr αLB a l μ u_r ^ 2 * ‖k μ‖ := by rfl

/-- Nonnegativity of `estDeltaCost` when `0 ≤ αLB`. -/
theorem estDeltaCost_nonneg {αLB : ℝ} (hα : 0 ≤ αLB) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r : H) :
    0 ≤ estDeltaCost αLB a j k l μ u_r p_r :=
  have hpr := estDeltaPr_nonneg hα a l μ u_r; by unfold estDeltaCost; positivity

/-- Primal sensitivity error estimator `Δ_{d_{μ_i} pr}(μ)` (Proposition 2.5 `(iv)`). -/
noncomputable def estDeltaSensPr (αLB : ℝ) (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r du_ri : H) (i : Fin P) : ℝ :=
  αLB⁻¹ * (‖da (EuclideanSpace.single i 1)‖ * estDeltaPr αLB a l μ u_r +
    ‖sensResidualPr da dl a μ u_r du_ri i‖)

/-- Definitional unfolding of `estDeltaSensPr`. -/
theorem estDeltaSensPr_def (αLB : ℝ) (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r du_ri : H) (i : Fin P) :
    estDeltaSensPr αLB da dl a l μ u_r du_ri i =
      αLB⁻¹ * (‖da (EuclideanSpace.single i 1)‖ * estDeltaPr αLB a l μ u_r +
        ‖sensResidualPr da dl a μ u_r du_ri i‖) := by rfl

/-- Nonnegativity of `estDeltaSensPr` when `0 ≤ αLB`. -/
theorem estDeltaSensPr_nonneg {αLB : ℝ} (hα : 0 ≤ αLB) (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r du_ri : H) (i : Fin P) :
    0 ≤ estDeltaSensPr αLB da dl a l μ u_r du_ri i :=
  have hpr := estDeltaPr_nonneg hα a l μ u_r; mul_nonneg (inv_nonneg.mpr hα) (by positivity)

/-- Dual sensitivity error estimator `Δ_{d_{μ_i} du}(μ)` (Proposition 2.5 `(v)`). -/
noncomputable def estDeltaSensDu (αLB : ℝ) (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r du_ri dp_ri : H)
    (i : Fin P) : ℝ :=
  let ei := EuclideanSpace.single i (1 : ℝ)
  αLB⁻¹ * (2 * ‖dk ei‖ * estDeltaPr αLB a l μ u_r +
    ‖da ei‖ * estDeltaDu αLB a j k l μ u_r p_r +
    2 * ‖k μ‖ * estDeltaSensPr αLB da dl a l μ u_r du_ri i +
    ‖sensResidualDu da dk dj a k μ u_r p_r du_ri dp_ri i‖)

/-- Definitional unfolding of `estDeltaSensDu`. -/
theorem estDeltaSensDu_def (αLB : ℝ) (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r du_ri dp_ri : H)
    (i : Fin P) :
    estDeltaSensDu αLB da dk dj dl a j k l μ u_r p_r du_ri dp_ri i =
      let ei := EuclideanSpace.single i (1 : ℝ)
      αLB⁻¹ * (2 * ‖dk ei‖ * estDeltaPr αLB a l μ u_r +
        ‖da ei‖ * estDeltaDu αLB a j k l μ u_r p_r +
        2 * ‖k μ‖ * estDeltaSensPr αLB da dl a l μ u_r du_ri i +
        ‖sensResidualDu da dk dj a k μ u_r p_r du_ri dp_ri i‖) := by rfl

/-- Nonnegativity of `estDeltaSensDu` when `0 ≤ αLB`. -/
theorem estDeltaSensDu_nonneg {αLB : ℝ} (hα : 0 ≤ αLB) (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (a : ParamSpace P → BilinForm H)
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (μ : ParamSpace P) (u_r p_r du_ri dp_ri : H)
    (i : Fin P) :
    0 ≤ estDeltaSensDu αLB da dk dj dl a j k l μ u_r p_r du_ri dp_ri i := by
  have hpr := estDeltaPr_nonneg hα a l μ u_r
  have hdu := estDeltaDu_nonneg hα a j k l μ u_r p_r
  have hspr := estDeltaSensPr_nonneg hα da dl a l μ u_r du_ri i
  unfold estDeltaSensDu; dsimp only; exact mul_nonneg (inv_nonneg.mpr hα) (by positivity)

section CompleteSpaceBounds

variable [CompleteSpace H]

/-- Proposition 2.5 `(i)`: upper bound on the primal
state reduction error `‖u_{h,μ} - u_r‖ ≤ Δ_pr(μ)`. -/
theorem norm_fom_sub_rom_primal_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (l : ParamSpace P → StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (u_r : H) :
    ‖primalSol a l μ - u_r‖ ≤ estDeltaPr αLB a l μ u_r := by
  let eu := primalSol a l μ - u_r
  have hC := isCoercive_of_lower_bound hα hcoerc
  refine norm_le_inv_mul_of_coerc hα hcoerc (norm_nonneg _) ?_
  have heq : a μ eu eu = primalResidual a l μ u_r eu := by
    have hsub : a μ eu eu = a μ (primalSol a l μ) eu - a μ u_r eu := by
      rw [← sub_apply, ← map_sub (a μ)]
    rw [hsub, primalSol_state_eq l hC eu, primalResidual_apply]
  rw [heq]; exact dual_le_norm _ eu

/-- Proposition 2.5 `(ii)`: upper bound on the dual
state reduction error `‖p_{h,μ} - p_r‖ ≤ Δ_du(μ)`. -/
theorem norm_fom_sub_rom_dual_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (u_r p_r : H) :
    ‖dualSol a j k l μ - p_r‖ ≤ estDeltaDu αLB a j k l μ u_r p_r := by
  let eu := primalSol a l μ - u_r; let ep := dualSol a j k l μ - p_r
  have hC := isCoercive_of_lower_bound hα hcoerc
  have heu : ‖eu‖ ≤ estDeltaPr αLB a l μ u_r := norm_fom_sub_rom_primal_le l hα hcoerc u_r
  have hpr_nn := (norm_nonneg eu).trans heu
  refine norm_le_inv_mul_of_coerc hα hcoerc (by positivity) ?_
  have heq : a μ ep ep = 2 * k μ ep eu + dualResidual a j k μ u_r p_r ep := by
    have hsub : a μ ep ep = a μ ep (dualSol a j k l μ) - a μ ep p_r := map_sub (a μ ep) _ _
    have h1 := dualSol_adjoint_eq j k l hC ep
    have h2 : k μ ep eu = k μ ep (primalSol a l μ) - k μ ep u_r := map_sub (k μ ep) _ _
    rw [hsub, h1, h2, dualResidual_apply]; ring
  have hk_bd : k μ ep eu ≤ ‖k μ‖ * ‖eu‖ * ‖ep‖ := by linarith [bilin_le_norm (k μ) ep eu]
  have hk_est : ‖k μ‖ * ‖eu‖ * ‖ep‖ ≤ ‖k μ‖ * estDeltaPr αLB a l μ u_r * ‖ep‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heu (norm_nonneg _)) (norm_nonneg _)
  linarith [dual_le_norm (dualResidual a j k μ u_r p_r) ep]

/-- Proposition 2.5 `(iii)`: upper bound on the
NCD-corrected reduced cost error `|Ĵ_h(μ) - J̃_r(μ)| ≤ Δ_{J̃_r}(μ)`. -/
theorem abs_fom_sub_ncdReducedCost_le (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr]
    [CompleteSpace Vdu] {αLB : ℝ} (Θ : ParamSpace P → ℝ) (j : ParamSpace P → StrongDual ℝ H)
    (k : ParamSpace P → BilinForm H) {a : ParamSpace P → BilinForm H}
    (l : ParamSpace P → StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (hk_symm : ∀ v w : H, k μ v w = k μ w v) :
    |reducedCost Θ j k a l μ - ncdReducedCost Vpr Vdu Θ j k a l μ| ≤
      estDeltaCost αLB a j k l μ (ncdPrimalSol Vpr a l μ : H)
        (ncdDualSol Vpr Vdu a j k l μ : H) := by
  let u_h := primalSol a l μ
  let u_r : H := ncdPrimalSol Vpr a l μ
  let p_r : H := ncdDualSol Vpr Vdu a j k l μ
  let eu := u_h - u_r
  have hC := isCoercive_of_lower_bound hα hcoerc
  have heu : ‖eu‖ ≤ estDeltaPr αLB a l μ u_r := norm_fom_sub_rom_primal_le l hα hcoerc u_r
  have hId : reducedCost Θ j k a l μ - ncdReducedCost Vpr Vdu Θ j k a l μ =
      dualResidual a j k μ u_r p_r eu + k μ eu eu := by
    have hst := primalSol_state_eq l hC p_r
    have hu_eq : u_h = u_r + eu := (add_sub_cancel u_r u_h).symm
    have hsym := hk_symm u_r eu
    have ha_add : a μ u_h p_r = a μ u_r p_r + a μ eu p_r := by
      rw [hu_eq, map_add (a μ), add_apply]
    rw [reducedCost_apply, ncdReducedCost_apply, quadCost_apply,
      primalResidual_apply, dualResidual_apply]
    dsimp only [u_h, u_r, p_r] at hst hu_eq ha_add ⊢
    rw [← hst, ha_add, hu_eq, map_add (j μ), map_add (k μ), add_apply,
      map_add (k μ u_r), map_add (k μ eu), hsym]
    ring
  rw [hId, estDeltaCost]
  have h1 := abs_add_le (dualResidual a j k μ u_r p_r eu) (k μ eu eu)
  have h2 : |dualResidual a j k μ u_r p_r eu| ≤
      estDeltaPr αLB a l μ u_r * ‖dualResidual a j k μ u_r p_r‖ := by
    calc |dualResidual a j k μ u_r p_r eu|
        ≤ ‖dualResidual a j k μ u_r p_r‖ * ‖eu‖ := abs_dual_le _ eu
      _ ≤ ‖dualResidual a j k μ u_r p_r‖ * estDeltaPr αLB a l μ u_r :=
          mul_le_mul_of_nonneg_left heu (norm_nonneg _)
      _ = estDeltaPr αLB a l μ u_r * ‖dualResidual a j k μ u_r p_r‖ := mul_comm _ _
  have h3 : |k μ eu eu| ≤ estDeltaPr αLB a l μ u_r ^ 2 * ‖k μ‖ := by
    have hsq : ‖eu‖ * ‖eu‖ ≤ estDeltaPr αLB a l μ u_r ^ 2 := by
      rw [sq]; exact mul_le_mul heu heu (norm_nonneg _) (estDeltaPr_nonneg hα.le a l μ u_r)
    calc |k μ eu eu| ≤ ‖k μ‖ * (‖eu‖ * ‖eu‖) := by
          simpa only [mul_assoc] using abs_bilin_le (k μ) eu eu
      _ ≤ ‖k μ‖ * estDeltaPr αLB a l μ u_r ^ 2 := mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = estDeltaPr αLB a l μ u_r ^ 2 * ‖k μ‖ := mul_comm _ _
  linarith

/-- Proposition 2.5 `(iv)` (`\label{prop:error_reduced_quantities}`, general vector form): upper
bound on the primal sensitivity error `‖d_{μ_i} u_{h,μ} - du_ri‖ ≤ Δ_{d_{μ_i} pr}(μ)`. -/
theorem norm_fom_sub_rom_sensPr_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (l : ParamSpace P → StrongDual ℝ H) (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (u_r du_ri : H) (i : Fin P) :
    ‖primalSens a l da dl μ (EuclideanSpace.single i 1) - du_ri‖ ≤
      estDeltaSensPr αLB da dl a l μ u_r du_ri i := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let eu := primalSol a l μ - u_r; let edu := primalSens a l da dl μ ei - du_ri
  have hC := isCoercive_of_lower_bound hα hcoerc
  have heu : ‖eu‖ ≤ estDeltaPr αLB a l μ u_r := norm_fom_sub_rom_primal_le l hα hcoerc u_r
  have hpr_nn := (norm_nonneg eu).trans heu
  refine norm_le_inv_mul_of_coerc hα hcoerc (by positivity) ?_
  have heq : a μ edu edu = -da ei eu edu + sensResidualPr da dl a μ u_r du_ri i edu := by
    have hsub : a μ edu edu = a μ (primalSens a l da dl μ ei) edu - a μ du_ri edu := by
      rw [← sub_apply, ← map_sub (a μ)]
    have h1 := primalSens_eq l da dl hC ei edu
    have h2 : da ei eu edu = da ei (primalSol a l μ) edu - da ei u_r edu := by
      rw [← sub_apply, ← map_sub (da ei)]
    rw [hsub, h1, h2, sensResidualPr_apply]; dsimp only [ei]; ring
  have hda : -da ei eu edu ≤ ‖da ei‖ * estDeltaPr αLB a l μ u_r * ‖edu‖ :=
    (neg_bilin_le_norm (da ei) eu edu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heu (norm_nonneg _)) (norm_nonneg _))
  linarith [dual_le_norm (sensResidualPr da dl a μ u_r du_ri i) edu]

/-- Proposition 2.5 `(v)` (`\label{prop:error_reduced_quantities}`, general vector form): upper
bound on the dual sensitivity error `‖d_{μ_i} p_{h,μ} - dp_ri‖ ≤ Δ_{d_{μ_i} du}(μ)`. -/
theorem norm_fom_sub_rom_sensDu_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (u_r p_r du_ri dp_ri : H) (i : Fin P) :
    ‖dualSens a j k l da dk dj dl μ (EuclideanSpace.single i 1) - dp_ri‖ ≤
      estDeltaSensDu αLB da dk dj dl a j k l μ u_r p_r du_ri dp_ri i := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let eu := primalSol a l μ - u_r; let ep := dualSol a j k l μ - p_r
  let edu := primalSens a l da dl μ ei - du_ri
  let edp := dualSens a j k l da dk dj dl μ ei - dp_ri
  have hC := isCoercive_of_lower_bound hα hcoerc
  have heu : ‖eu‖ ≤ estDeltaPr αLB a l μ u_r := norm_fom_sub_rom_primal_le l hα hcoerc u_r
  have hep : ‖ep‖ ≤ estDeltaDu αLB a j k l μ u_r p_r :=
    norm_fom_sub_rom_dual_le j k l hα hcoerc u_r p_r
  have hedu : ‖edu‖ ≤ estDeltaSensPr αLB da dl a l μ u_r du_ri i :=
    norm_fom_sub_rom_sensPr_le l da dl hα hcoerc u_r du_ri i
  have hpr_nn := (norm_nonneg eu).trans heu
  have hdu_nn := (norm_nonneg ep).trans hep
  have hspr_nn := (norm_nonneg edu).trans hedu
  rw [estDeltaSensDu_def]; dsimp only
  refine norm_le_inv_mul_of_coerc hα hcoerc (by positivity) ?_
  have heq : a μ edp edp =
      2 * dk ei edp eu - da ei edp ep + 2 * k μ edp edu +
        sensResidualDu da dk dj a k μ u_r p_r du_ri dp_ri i edp := by
    have hsub : a μ edp edp = a μ edp (dualSens a j k l da dk dj dl μ ei) - a μ edp dp_ri :=
      map_sub (a μ edp) _ _
    have h1 := dualSens_eq j k l da dk dj dl hC ei edp
    have hu : dk ei edp eu = dk ei edp (primalSol a l μ) - dk ei edp u_r :=
      map_sub (dk ei edp) _ _
    have hp : da ei edp ep = da ei edp (dualSol a j k l μ) - da ei edp p_r :=
      map_sub (da ei edp) _ _
    have hdu : k μ edp edu = k μ edp (primalSens a l da dl μ ei) - k μ edp du_ri :=
      map_sub (k μ edp) _ _
    rw [hsub, h1, hu, hp, hdu, sensResidualDu_apply]; dsimp only [ei]; ring
  have hdk_bd : dk ei edp eu ≤ ‖dk ei‖ * estDeltaPr αLB a l μ u_r * ‖edp‖ := by
    calc dk ei edp eu ≤ ‖dk ei‖ * ‖edp‖ * ‖eu‖ := bilin_le_norm (dk ei) edp eu
      _ ≤ ‖dk ei‖ * ‖edp‖ * estDeltaPr αLB a l μ u_r :=
          mul_le_mul_of_nonneg_left heu (by positivity)
      _ = ‖dk ei‖ * estDeltaPr αLB a l μ u_r * ‖edp‖ := by ring
  have hda_bd : -da ei edp ep ≤ ‖da ei‖ * estDeltaDu αLB a j k l μ u_r p_r * ‖edp‖ := by
    calc -da ei edp ep ≤ ‖da ei‖ * ‖edp‖ * ‖ep‖ := neg_bilin_le_norm (da ei) edp ep
      _ ≤ ‖da ei‖ * ‖edp‖ * estDeltaDu αLB a j k l μ u_r p_r :=
          mul_le_mul_of_nonneg_left hep (by positivity)
      _ = ‖da ei‖ * estDeltaDu αLB a j k l μ u_r p_r * ‖edp‖ := by ring
  have hk_bd : k μ edp edu ≤ ‖k μ‖ * estDeltaSensPr αLB da dl a l μ u_r du_ri i * ‖edp‖ := by
    calc k μ edp edu ≤ ‖k μ‖ * ‖edp‖ * ‖edu‖ := bilin_le_norm (k μ) edp edu
      _ ≤ ‖k μ‖ * ‖edp‖ * estDeltaSensPr αLB da dl a l μ u_r du_ri i :=
          mul_le_mul_of_nonneg_left hedu (by positivity)
      _ = ‖k μ‖ * estDeltaSensPr αLB da dl a l μ u_r du_ri i * ‖edp‖ := by ring
  linarith [dual_le_norm (sensResidualDu da dk dj a k μ u_r p_r du_ri dp_ri i) edp]

/-- Proposition 2.5 `(iv)` on direction-dependent primal sensitivity RB spaces `Vpr_sens i`. -/
theorem norm_fom_sub_ncdSensU_spaces_le (Vpr : Submodule ℝ H) [CompleteSpace Vpr]
    (Vpr_sens : Fin P → Submodule ℝ H) [∀ i, CompleteSpace (Vpr_sens i)] {αLB : ℝ}
    {a : ParamSpace P → BilinForm H} (l : ParamSpace P → StrongDual ℝ H)
    (da : ParamSpace P →L[ℝ] BilinForm H) (dl : ParamSpace P →L[ℝ] StrongDual ℝ H)
    {μ : ParamSpace P} (hα : 0 < αLB) (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (i : Fin P) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    ‖primalSens a l da dl μ ei - (ncdSensU (Vpr_sens i) a l da dl μ ei : H)‖ ≤
      estDeltaSensPr αLB da dl a l μ (ncdPrimalSol Vpr a l μ : H)
        (ncdSensU (Vpr_sens i) a l da dl μ ei : H) i :=
  norm_fom_sub_rom_sensPr_le l da dl hα hcoerc _ _ i

/-- Proposition 2.5 `(v)` on direction-dependent sensitivity RB spaces `Vpr_sens i`,
`Vdu_sens i`. -/
theorem norm_fom_sub_ncdSensP_spaces_le (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr]
    [CompleteSpace Vdu] (Vpr_sens Vdu_sens : Fin P → Submodule ℝ H)
    [∀ i, CompleteSpace (Vpr_sens i)] [∀ i, CompleteSpace (Vdu_sens i)] {αLB : ℝ}
    {a : ParamSpace P → BilinForm H} (j : ParamSpace P → StrongDual ℝ H)
    (k : ParamSpace P → BilinForm H) (l : ParamSpace P → StrongDual ℝ H)
    (da dk : ParamSpace P →L[ℝ] BilinForm H) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H)
    {μ : ParamSpace P} (hα : 0 < αLB) (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (i : Fin P) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    ‖dualSens a j k l da dk dj dl μ ei -
        (ncdSensP Vpr (Vdu_sens i) a j k l da dk dj dl μ ei : H)‖ ≤
      estDeltaSensDu αLB da dk dj dl a j k l μ (ncdPrimalSol Vpr a l μ : H)
        (ncdDualSol Vpr Vdu a j k l μ : H) (ncdSensU (Vpr_sens i) a l da dl μ ei : H)
        (ncdSensP Vpr (Vdu_sens i) a j k l da dk dj dl μ ei : H) i :=
  norm_fom_sub_rom_sensDu_le j k l da dk dj dl hα hcoerc _ _ _ _ i

/-- Proposition 2.5 `(iv)` specialized to `Vpr`. -/
theorem norm_fom_sub_ncdSensU_le (Vpr : Submodule ℝ H) [CompleteSpace Vpr] {αLB : ℝ}
    {a : ParamSpace P → BilinForm H} (l : ParamSpace P → StrongDual ℝ H)
    (da : ParamSpace P →L[ℝ] BilinForm H) (dl : ParamSpace P →L[ℝ] StrongDual ℝ H)
    {μ : ParamSpace P} (hα : 0 < αLB) (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (i : Fin P) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    ‖primalSens a l da dl μ ei - (ncdSensU Vpr a l da dl μ ei : H)‖ ≤
      estDeltaSensPr αLB da dl a l μ (ncdPrimalSol Vpr a l μ : H)
        (ncdSensU Vpr a l da dl μ ei : H) i :=
  norm_fom_sub_rom_sensPr_le l da dl hα hcoerc _ _ i

/-- Proposition 2.5 `(v)` specialized to `(Vpr, Vdu)`. -/
theorem norm_fom_sub_ncdSensP_le (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr]
    [CompleteSpace Vdu] {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (i : Fin P) :
    let ei := EuclideanSpace.single i (1 : ℝ)
    ‖dualSens a j k l da dk dj dl μ ei -
        (ncdSensP Vpr Vdu a j k l da dk dj dl μ ei : H)‖ ≤
      estDeltaSensDu αLB da dk dj dl a j k l μ (ncdPrimalSol Vpr a l μ : H)
        (ncdDualSol Vpr Vdu a j k l μ : H) (ncdSensU Vpr a l da dl μ ei : H)
        (ncdSensP Vpr Vdu a j k l da dk dj dl μ ei : H) i :=
  norm_fom_sub_rom_sensDu_le j k l da dk dj dl hα hcoerc _ _ _ _ i

end CompleteSpaceBounds

end ReducedQuantityErrorBounds

/-! ### Proposition 2.6 and Appendix A: Auxiliary Bounds and 23-Term Hessian Error Estimator -/

section HessianErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : ℕ}

section AuxiliaryBounds

variable (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr] [CompleteSpace Vdu]

/-- Appendix A `(i)` (`paper_2.tex:2200`): upper bound on `‖z_{r,μ}‖`. -/
theorem norm_ncdAuxZ_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (l : ParamSpace P → StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) :
    ‖(ncdAuxZ Vpr Vdu a l μ : H)‖ ≤
      αLB⁻¹ * ‖primalResidual a l μ (ncdPrimalSol Vpr a l μ : H)‖ := by
  let zr := ncdAuxZ Vpr Vdu a l μ
  have hC := isCoercive_of_lower_bound hα hcoerc
  refine norm_le_inv_mul_of_coerc hα hcoerc (norm_nonneg _) ?_
  rw [ncdAuxZ_eq Vpr Vdu l hC zr]
  exact neg_dual_le_norm _ zr.1

/-- Appendix A `(ii)` (`paper_2.tex:2201–2202`): upper bound on `‖w_{r,μ}‖`. -/
theorem norm_ncdAuxW_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) :
    ‖(ncdAuxW Vpr Vdu a j k l μ : H)‖ ≤
      αLB⁻¹ * (‖dualResidual a j k μ (ncdPrimalSol Vpr a l μ : H)
          (ncdDualSol Vpr Vdu a j k l μ : H)‖ +
        2 * ‖k μ‖ * ‖(ncdAuxZ Vpr Vdu a l μ : H)‖) := by
  let wr := ncdAuxW Vpr Vdu a j k l μ
  let zr : H := ncdAuxZ Vpr Vdu a l μ
  have hC := isCoercive_of_lower_bound hα hcoerc
  refine norm_le_inv_mul_of_coerc hα hcoerc (by positivity) ?_
  rw [ncdAuxW_eq Vpr Vdu j k l hC wr]
  have hdr := dual_le_norm (dualResidual a j k μ (ncdPrimalSol Vpr a l μ : H)
    (ncdDualSol Vpr Vdu a j k l μ : H)) wr.1
  have hk_bd := neg_bilin_le_norm (k μ) zr wr.1
  dsimp only [zr] at hk_bd ⊢
  linarith

/-- Appendix A `(iii)` (`paper_2.tex:2203` & `2280–2284`, repaired with directional index `l_idx`):
upper bound on `‖d_{μ_{l_idx}} z_{r,μ}‖`. -/
theorem norm_ncdSensZ_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (l : ParamSpace P → StrongDual ℝ H) (da : ParamSpace P →L[ℝ] BilinForm H)
    (dl : ParamSpace P →L[ℝ] StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (l_idx : Fin P) :
    let el := EuclideanSpace.single l_idx (1 : ℝ)
    ‖(ncdSensZ Vpr Vdu a l da dl μ el : H)‖ ≤
      αLB⁻¹ * (‖sensResidualPr da dl a μ (ncdPrimalSol Vpr a l μ : H)
          (ncdSensU Vpr a l da dl μ el : H) l_idx‖ +
        ‖da el‖ * ‖(ncdAuxZ Vpr Vdu a l μ : H)‖) := by
  intro el
  let dz := ncdSensZ Vpr Vdu a l da dl μ el
  let zr : H := ncdAuxZ Vpr Vdu a l μ
  have hC := isCoercive_of_lower_bound hα hcoerc
  refine norm_le_inv_mul_of_coerc hα hcoerc (by positivity) ?_
  have heq : a μ dz.1 dz.1 =
      -sensResidualPr da dl a μ (ncdPrimalSol Vpr a l μ : H)
          (ncdSensU Vpr a l da dl μ el : H) l_idx dz.1 - da el zr dz.1 := by
    rw [ncdSensZ_eq Vpr Vdu l da dl hC el dz, sensResidualPr_apply]
    dsimp only [el, zr]; ring
  rw [heq]
  have hres := neg_dual_le_norm (sensResidualPr da dl a μ (ncdPrimalSol Vpr a l μ : H)
    (ncdSensU Vpr a l da dl μ el : H) l_idx) dz.1
  have hda := neg_bilin_le_norm (da el) zr dz.1
  linarith

/-- Appendix A `(iv)` (`paper_2.tex:2204–2207` & `2287–2295`, repaired with directional index
`l_idx`): upper bound on `‖d_{μ_{l_idx}} w_{r,μ}‖`. -/
theorem norm_ncdSensW_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (da dk : ParamSpace P →L[ℝ] BilinForm H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) {μ : ParamSpace P} (hα : 0 < αLB)
    (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v) (l_idx : Fin P) :
    let el := EuclideanSpace.single l_idx (1 : ℝ)
    ‖(ncdSensW Vpr Vdu a j k l da dk dj dl μ el : H)‖ ≤
      αLB⁻¹ * (‖sensResidualDu da dk dj a k μ (ncdPrimalSol Vpr a l μ : H)
          (ncdDualSol Vpr Vdu a j k l μ : H) (ncdSensU Vpr a l da dl μ el : H)
          (ncdSensP Vpr Vdu a j k l da dk dj dl μ el : H) l_idx‖ +
        2 * ‖k μ‖ * ‖(ncdSensZ Vpr Vdu a l da dl μ el : H)‖ +
        2 * ‖dk el‖ * ‖(ncdAuxZ Vpr Vdu a l μ : H)‖ +
        ‖da el‖ * ‖(ncdAuxW Vpr Vdu a j k l μ : H)‖) := by
  intro el
  let dw := ncdSensW Vpr Vdu a j k l da dk dj dl μ el
  let zr : H := ncdAuxZ Vpr Vdu a l μ
  let wr : H := ncdAuxW Vpr Vdu a j k l μ
  let dz : H := ncdSensZ Vpr Vdu a l da dl μ el
  have hC := isCoercive_of_lower_bound hα hcoerc
  refine norm_le_inv_mul_of_coerc hα hcoerc (by positivity) ?_
  have heq : a μ dw.1 dw.1 =
      sensResidualDu da dk dj a k μ (ncdPrimalSol Vpr a l μ : H)
          (ncdDualSol Vpr Vdu a j k l μ : H) (ncdSensU Vpr a l da dl μ el : H)
          (ncdSensP Vpr Vdu a j k l da dk dj dl μ el : H) l_idx dw.1 -
        2 * k μ dw.1 dz - 2 * dk el zr dw.1 - da el dw.1 wr := by
    rw [ncdSensW_eq Vpr Vdu j k l da dk dj dl hC el dw, sensResidualDu_apply, map_sub]
    dsimp only [el, zr, wr, dz]; ring
  rw [heq]
  have hres := dual_le_norm (sensResidualDu da dk dj a k μ (ncdPrimalSol Vpr a l μ : H)
    (ncdDualSol Vpr Vdu a j k l μ : H) (ncdSensU Vpr a l da dl μ el : H)
    (ncdSensP Vpr Vdu a j k l da dk dj dl μ el : H) l_idx) dw.1
  have hk_bd : -k μ dw.1 dz ≤ ‖k μ‖ * ‖dz‖ * ‖dw.1‖ := by
    calc -k μ dw.1 dz ≤ ‖k μ‖ * ‖dw.1‖ * ‖dz‖ := neg_bilin_le_norm (k μ) dw.1 dz
      _ = ‖k μ‖ * ‖dz‖ * ‖dw.1‖ := by ring
  have hdk_bd := neg_bilin_le_norm (dk el) zr dw.1
  have hda_bd : -da el dw.1 wr ≤ ‖da el‖ * ‖wr‖ * ‖dw.1‖ := by
    calc -da el dw.1 wr ≤ ‖da el‖ * ‖dw.1‖ * ‖wr‖ := neg_bilin_le_norm (da el) dw.1 wr
      _ = ‖da el‖ * ‖wr‖ * ‖dw.1‖ := by ring
  linarith

end AuxiliaryBounds

/-- Counterexample to the printed index `i` in Appendix A `(iii)` (`paper_2.tex:2203`): on `H = ℝ`,
`P = 2`, `Vpr = ⊥`, `Vdu = ⊤`, `a_μ(u, v) = u * v` (`α_LB = 1`), and `l_μ(v) = μ_1 * v` at `μ = 0`,
all standing smoothness, parameter-separability, and coercivity assumptions hold, yet for `i = 0`
and `l = 1` the printed right-hand side vanishes while `‖d_{e_1} z_{r,0}‖ = 1`. -/
theorem ncdSensZ_printed_index_counterexample :
    ∃ (a : ParamSpace 2 → BilinForm ℝ) (l : ParamSpace 2 → StrongDual ℝ ℝ)
      (da : ParamSpace 2 →L[ℝ] BilinForm ℝ) (dl : ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ),
      (∀ μ v, 1 * ‖v‖ ^ 2 ≤ a μ v v) ∧
      (∀ μ, HasFDerivAt a da μ ∧ HasFDerivAt l dl μ) ∧
      let Vpr : Submodule ℝ ℝ := ⊥
      let Vdu : Submodule ℝ ℝ := ⊤
      let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      ‖(ncdSensZ Vpr Vdu a l da dl 0 e1 : ℝ)‖ = 1 ∧
      (1 : ℝ)⁻¹ * (‖sensResidualPr da dl a 0 (ncdPrimalSol Vpr a l 0 : ℝ)
          (ncdSensU Vpr a l da dl 0 (EuclideanSpace.single 0 1) : ℝ) 0‖ +
        ‖da e1‖ * ‖(ncdAuxZ Vpr Vdu a l 0 : ℝ)‖) = 0 ∧
      ¬ (‖(ncdSensZ Vpr Vdu a l da dl 0 e1 : ℝ)‖ ≤
          (1 : ℝ)⁻¹ * (‖sensResidualPr da dl a 0 (ncdPrimalSol Vpr a l 0 : ℝ)
              (ncdSensU Vpr a l da dl 0 (EuclideanSpace.single 0 1) : ℝ) 0‖ +
            ‖da e1‖ * ‖(ncdAuxZ Vpr Vdu a l 0 : ℝ)‖)) := by
  let a : ParamSpace 2 → BilinForm ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
  let da : ParamSpace 2 →L[ℝ] BilinForm ℝ := 0
  let proj1 : StrongDual ℝ (ParamSpace 2) := EuclideanSpace.proj (1 : Fin 2)
  let dl : ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ :=
    proj1.smulRight (ContinuousLinearMap.id ℝ ℝ)
  let l : ParamSpace 2 → StrongDual ℝ ℝ := fun μ ↦ dl μ
  refine ⟨a, l, da, dl, ?_, ?_, ?_⟩
  · intro μ v
    change 1 * ‖v‖ ^ 2 ≤ v * v
    rw [Real.norm_eq_abs, sq_abs]; ring_nf; rfl
  · exact fun μ ↦ ⟨hasFDerivAt_const _ μ, dl.hasFDerivAt⟩
  · dsimp only
    let Vpr : Submodule ℝ ℝ := ⊥
    let Vdu : Submodule ℝ ℝ := ⊤
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hC : IsCoercive (a 0) := ⟨1, one_pos, fun v ↦ by
      change 1 * ‖v‖ * ‖v‖ ≤ v * v; rw [Real.norm_eq_abs]; nlinarith [sq_abs v]⟩
    have hu0 : (ncdPrimalSol Vpr a l 0 : ℝ) = 0 :=
      Subsingleton.elim (ncdPrimalSol Vpr a l 0) 0 ▸ rfl
    have hdu0 : (ncdSensU Vpr a l da dl 0 e0 : ℝ) = 0 :=
      Subsingleton.elim (ncdSensU Vpr a l da dl 0 e0) 0 ▸ rfl
    have hdu1 : (ncdSensU Vpr a l da dl 0 e1 : ℝ) = 0 :=
      Subsingleton.elim (ncdSensU Vpr a l da dl 0 e1) 0 ▸ rfl
    have hdl0 : dl e0 = 0 := by ext; simp [dl, proj1, e0]
    have hdl1 : ∀ v : ℝ, dl e1 v = v := fun v ↦ by simp [dl, proj1, e1]
    have hsens0 : sensResidualPr da dl a 0 (ncdPrimalSol Vpr a l 0 : ℝ)
        (ncdSensU Vpr a l da dl 0 e0 : ℝ) 0 = 0 := by
      ext; simp [sensResidualPr_apply, e0, hu0, hdu0, hdl0, da, a]
    have hz_eq := ncdSensZ_eq Vpr Vdu l da dl hC e1 ⟨1, trivial⟩
    change (ncdSensZ Vpr Vdu a l da dl 0 e1 : ℝ) * 1 =
      -(dl e1 1 - 0 + 0) + (ncdSensU Vpr a l da dl 0 e1 : ℝ) * 1 at hz_eq
    rw [hdl1 1, hdu1] at hz_eq
    have hdz_val : (ncdSensZ Vpr Vdu a l da dl 0 e1 : ℝ) = -1 := by linarith
    have hdz_norm : ‖(ncdSensZ Vpr Vdu a l da dl 0 e1 : ℝ)‖ = 1 := by simp [hdz_val]
    have hrhs : (1 : ℝ)⁻¹ * (‖sensResidualPr da dl a 0 (ncdPrimalSol Vpr a l 0 : ℝ)
        (ncdSensU Vpr a l da dl 0 e0 : ℝ) 0‖ + ‖da e1‖ * ‖(ncdAuxZ Vpr Vdu a l 0 : ℝ)‖) = 0 := by
      simp [hsens0, da]
    exact ⟨hdz_norm, hrhs, by rw [hdz_norm, hrhs]; norm_num⟩

/-- Exact 23-term entrywise Hessian error estimator `Δ_{H_{i,l}}(μ)` from Appendix A
(`paper_2.tex:2148–2196`). -/
noncomputable def estDeltaHessianEntry (αLB : ℝ) (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr]
    [CompleteSpace Vdu] (a : ParamSpace P → BilinForm H) (j : ParamSpace P → StrongDual ℝ H)
    (k : ParamSpace P → BilinForm H) (l : ParamSpace P → StrongDual ℝ H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (dk da : ParamSpace P →L[ℝ] BilinForm H)
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ H)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H)
    (μ : ParamSpace P) (i l_idx : Fin P) : ℝ :=
  let ei := EuclideanSpace.single i (1 : ℝ)
  let el := EuclideanSpace.single l_idx (1 : ℝ)
  let u_r : H := ncdPrimalSol Vpr a l μ
  let p_r : H := ncdDualSol Vpr Vdu a j k l μ
  let z_r : H := ncdAuxZ Vpr Vdu a l μ
  let w_r : H := ncdAuxW Vpr Vdu a j k l μ
  let du_l : H := ncdSensU Vpr a l da dl μ el
  let dp_l : H := ncdSensP Vpr Vdu a j k l da dk dj dl μ el
  let dz_l : H := ncdSensZ Vpr Vdu a l da dl μ el
  let dw_l : H := ncdSensW Vpr Vdu a j k l da dk dj dl μ el
  let Δpr := estDeltaPr αLB a l μ u_r
  let Δdu := estDeltaDu αLB a j k l μ u_r p_r
  let Δdpr_l := estDeltaSensPr αLB da dl a l μ u_r du_l l_idx
  let Δddu_l := estDeltaSensDu αLB da dk dj dl a j k l μ u_r p_r du_l dp_l l_idx
  Δpr * (‖d2j el ei‖ + 2 * ‖d2k el ei‖ * ‖u_r‖ + ‖d2a el ei‖ * ‖p_r‖ +
      2 * ‖dk ei‖ * ‖du_l‖ + ‖da ei‖ * ‖dp_l‖) +
    Δdpr_l * (‖dj ei‖ + 2 * ‖dk ei‖ * ‖u_r‖ + ‖da ei‖ * ‖p_r‖) +
    Δdu * (‖d2l el ei‖ + ‖d2a el ei‖ * ‖u_r‖ + ‖da ei‖ * ‖du_l‖) +
    Δddu_l * (‖dl ei‖ + ‖da ei‖ * ‖u_r‖) +
    Δpr ^ 2 * ‖d2k el ei‖ +
    Δpr * Δdu * ‖d2a el ei‖ +
    Δpr * Δdpr_l * (2 * ‖dk ei‖) +
    Δpr * Δddu_l * ‖da ei‖ +
    Δdpr_l * Δdu * ‖da ei‖ +
    ‖da ei‖ * ‖du_l‖ * ‖w_r‖ + ‖dl ei‖ * ‖dw_l‖ + ‖da ei‖ * ‖u_r‖ * ‖dw_l‖ +
    2 * ‖dk ei‖ * ‖z_r‖ * ‖du_l‖ + ‖da ei‖ * ‖z_r‖ * ‖dp_l‖ + ‖dj ei‖ * ‖dz_l‖ +
    2 * ‖dk ei‖ * ‖dz_l‖ * ‖u_r‖ + ‖da ei‖ * ‖dz_l‖ * ‖p_r‖ +
    ‖d2l el ei‖ * ‖w_r‖ + ‖d2a el ei‖ * ‖w_r‖ * ‖u_r‖ +
    ‖d2j el ei‖ * ‖z_r‖ + 2 * ‖d2k el ei‖ * ‖z_r‖ * ‖u_r‖ + ‖d2a el ei‖ * ‖z_r‖ * ‖p_r‖

/-- Spectral-norm Hessian error estimator `Δ_H(μ) := ‖(Δ_{H_{i,l}}(μ))_{i,l}‖_2`
(Proposition 2.6). -/
noncomputable def estDeltaHessian (αLB : ℝ) (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr]
    [CompleteSpace Vdu] (a : ParamSpace P → BilinForm H) (j : ParamSpace P → StrongDual ℝ H)
    (k : ParamSpace P → BilinForm H) (l : ParamSpace P → StrongDual ℝ H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (dk da : ParamSpace P →L[ℝ] BilinForm H)
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ H)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H) (μ : ParamSpace P) : ℝ :=
  Matrix.spectralNorm (Matrix.of fun i l_idx ↦
    estDeltaHessianEntry αLB Vpr Vdu a j k l dj dl dk da d2j d2l d2k d2a μ i l_idx)

/-- Definitional unfolding of `estDeltaHessian`. -/
theorem estDeltaHessian_def (αLB : ℝ) (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr]
    [CompleteSpace Vdu] (a : ParamSpace P → BilinForm H) (j : ParamSpace P → StrongDual ℝ H)
    (k : ParamSpace P → BilinForm H) (l : ParamSpace P → StrongDual ℝ H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H) (dk da : ParamSpace P →L[ℝ] BilinForm H)
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ H)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H) (μ : ParamSpace P) :
    estDeltaHessian αLB Vpr Vdu a j k l dj dl dk da d2j d2l d2k d2a μ =
      Matrix.spectralNorm (Matrix.of fun i l_idx ↦
        estDeltaHessianEntry αLB Vpr Vdu a j k l dj dl dk da d2j d2l d2k d2a μ i l_idx) := by rfl

private lemma d2k_symm_of_symm {k : ParamSpace P → BilinForm H}
    {dk : ParamSpace P → ParamSpace P →L[ℝ] BilinForm H}
    {d2k : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H} {μ : ParamSpace P}
    (hk_symm : ∀ ν v w, k ν v w = k ν w v) (hdk_near : ∀ᶠ ν in 𝓝 μ, HasFDerivAt k (dk ν) ν)
    (hd2k : HasFDerivAt dk d2k μ) (ξ₁ ξ₂ : ParamSpace P) (v w : H) :
    d2k ξ₁ ξ₂ v w = d2k ξ₁ ξ₂ w v := by
  have hdk_symm :
      (fun ν ↦ dk ν ξ₂ v w) =ᶠ[𝓝 μ] (fun ν ↦ dk ν ξ₂ w v) := by
    filter_upwards [hdk_near] with ν hν
    have h1 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp ν
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ H) v).hasFDerivAt.comp ν hν)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp ν
      ((ContinuousLinearMap.apply ℝ (StrongDual ℝ H) w).hasFDerivAt.comp ν hν)
    have hEv : (fun η ↦ k η w v) =ᶠ[𝓝 ν] (fun η ↦ k η v w) :=
      Eventually.of_forall fun η ↦ (hk_symm η v w).symm
    exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq hEv).unique h2) ξ₂
  have hd1 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp μ
    ((ContinuousLinearMap.apply ℝ (StrongDual ℝ H) v).hasFDerivAt.comp μ
      ((ContinuousLinearMap.apply ℝ (BilinForm H) ξ₂).hasFDerivAt.comp μ hd2k))
  have hd2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp μ
    ((ContinuousLinearMap.apply ℝ (StrongDual ℝ H) w).hasFDerivAt.comp μ
      ((ContinuousLinearMap.apply ℝ (BilinForm H) ξ₂).hasFDerivAt.comp μ hd2k))
  exact DFunLike.congr_fun ((hd1.congr_of_eventuallyEq hdk_symm.symm).unique hd2) ξ₁

private lemma spectralNorm_sub_le_of_entrywise_le {A B M : Matrix (Fin P) (Fin P) ℝ}
    (hM : ∀ i l_idx, |A i l_idx - B i l_idx| ≤ M i l_idx) :
    Matrix.spectralNorm (A - B) ≤ Matrix.spectralNorm M := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]
  intro x
  let absX : ParamSpace P := WithLp.toLp 2 fun l_idx ↦ |x l_idx|
  have hnorm_absX : ‖absX‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_paramSpace, norm_sq_paramSpace]
    exact Finset.sum_congr rfl fun l_idx _ ↦ sq_abs (x l_idx)
  have hcoord : ∀ i : Fin P,
      |((A - B).toEuclideanLin x) i| ≤ (M.toEuclideanLin absX) i := fun i ↦ by
    change |((A - B) *ᵥ x.ofLp) i| ≤ (M *ᵥ absX.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    calc |∑ l_idx : Fin P, (A i l_idx - B i l_idx) * x l_idx|
        ≤ ∑ l_idx : Fin P, |(A i l_idx - B i l_idx) * x l_idx| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l_idx : Fin P, |A i l_idx - B i l_idx| * |x l_idx| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ l_idx : Fin P, M i l_idx * |x l_idx| :=
          Finset.sum_le_sum fun l_idx _ ↦
            mul_le_mul_of_nonneg_right (hM i l_idx) (abs_nonneg _)
  have hvec : ‖(A - B).toEuclideanLin x‖ ≤ ‖M.toEuclideanLin absX‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_paramSpace, norm_sq_paramSpace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hcoord i
    have hnonneg : 0 ≤ (M.toEuclideanLin absX) i := (abs_nonneg _).trans hi
    nlinarith [sq_abs (((A - B).toEuclideanLin x) i), abs_nonneg (((A - B).toEuclideanLin x) i)]
  exact hvec.trans ((Matrix.norm_toEuclideanLin_le_spectralNorm M absX).trans_eq
    (by rw [hnorm_absX]))

section CompleteHessianBounds

variable [CompleteSpace H] (Vpr Vdu : Submodule ℝ H) [CompleteSpace Vpr] [CompleteSpace Vdu]

/-- Appendix A entrywise bound (`paper_2.tex:2148–2276`): entry `(i, l_idx)` of the difference
between the FOM Hessian matrix and the NCD-corrected RB Hessian matrix is bounded by
`estDeltaHessianEntry`. -/
theorem abs_fom_sub_ncdHessianMatrix_entry_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H)
    (dk da : ParamSpace P →L[ℝ] BilinForm H)
    (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ H)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H)
    {μ : ParamSpace P} {i l_idx : Fin P} (hα : 0 < αLB) (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v)
    (hd2k_symm : ∀ v w : H,
      d2k (EuclideanSpace.single l_idx 1) (EuclideanSpace.single i 1) v w =
        d2k (EuclideanSpace.single l_idx 1) (EuclideanSpace.single i 1) w v) :
    |reducedHessianMatrix (primalSol a l μ) (dualSol a j k l μ)
        (primalSens a l da dl μ) (dualSens a j k l da dk dj dl μ)
        dj dl dk da d2Θ d2j d2l d2k d2a i l_idx -
      ncdHessianMatrix (ncdPrimalSol Vpr a l μ : H) (ncdDualSol Vpr Vdu a j k l μ : H)
        (ncdAuxZ Vpr Vdu a l μ : H) (ncdAuxW Vpr Vdu a j k l μ : H)
        (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))
        (Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ))
        (Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ))
        (Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l da dk dj dl μ))
        dj dl dk da d2Θ d2j d2l d2k d2a i l_idx| ≤
      estDeltaHessianEntry αLB Vpr Vdu a j k l dj dl dk da d2j d2l d2k d2a μ i l_idx := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  let el := EuclideanSpace.single l_idx (1 : ℝ)
  let u_h := primalSol a l μ; let p_h := dualSol a j k l μ
  let du_h := primalSens a l da dl μ el; let dp_h := dualSens a j k l da dk dj dl μ el
  let u_r : H := ncdPrimalSol Vpr a l μ; let p_r : H := ncdDualSol Vpr Vdu a j k l μ
  let z_r : H := ncdAuxZ Vpr Vdu a l μ; let w_r : H := ncdAuxW Vpr Vdu a j k l μ
  let du_l : H := ncdSensU Vpr a l da dl μ el
  let dp_l : H := ncdSensP Vpr Vdu a j k l da dk dj dl μ el
  let dz_l : H := ncdSensZ Vpr Vdu a l da dl μ el
  let dw_l : H := ncdSensW Vpr Vdu a j k l da dk dj dl μ el
  let eu := u_h - u_r; let ep := p_h - p_r
  let edu := du_h - du_l; let edp := dp_h - dp_l
  let Δpr := estDeltaPr αLB a l μ u_r
  let Δdu := estDeltaDu αLB a j k l μ u_r p_r
  let Δdpr_l := estDeltaSensPr αLB da dl a l μ u_r du_l l_idx
  let Δddu_l := estDeltaSensDu αLB da dk dj dl a j k l μ u_r p_r du_l dp_l l_idx
  have heu : ‖eu‖ ≤ Δpr := norm_fom_sub_rom_primal_le l hα hcoerc u_r
  have hep : ‖ep‖ ≤ Δdu := norm_fom_sub_rom_dual_le j k l hα hcoerc u_r p_r
  have hedu : ‖edu‖ ≤ Δdpr_l := norm_fom_sub_rom_sensPr_le l da dl hα hcoerc u_r du_l l_idx
  have hedp : ‖edp‖ ≤ Δddu_l :=
    norm_fom_sub_rom_sensDu_le j k l da dk dj dl hα hcoerc u_r p_r du_l dp_l l_idx
  have hId : reducedHessianMatrix u_h p_h (primalSens a l da dl μ)
        (dualSens a j k l da dk dj dl μ) dj dl dk da d2Θ d2j d2l d2k d2a i l_idx -
      ncdHessianMatrix u_r p_r z_r w_r
        (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))
        (Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ))
        (Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ))
        (Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l da dk dj dl μ))
        dj dl dk da d2Θ d2j d2l d2k d2a i l_idx =
      (dj ei edu + 2 * dk ei edu u_r + 2 * dk ei du_l eu + 2 * dk ei edu eu +
        dl ei edp - dl ei dw_l -
        da ei eu dp_l - da ei u_r edp - da ei eu edp + da ei u_r dw_l -
        da ei edu p_r - da ei du_l ep - da ei edu ep + da ei du_l w_r) +
      (d2j el ei eu + 2 * d2k el ei eu u_r + d2k el ei eu eu +
        d2l el ei ep - d2l el ei w_r -
        d2a el ei eu p_r - d2a el ei u_r ep - d2a el ei eu ep + d2a el ei u_r w_r) +
      (dj ei dz_l + 2 * dk ei dz_l u_r + 2 * dk ei z_r du_l -
        da ei dz_l p_r - da ei z_r dp_l +
        d2j el ei z_r + 2 * d2k el ei z_r u_r - d2a el ei z_r p_r) := by
    have hu_eq : u_h = u_r + eu := (add_sub_cancel u_r u_h).symm
    have hp_eq : p_h = p_r + ep := (add_sub_cancel p_r p_h).symm
    have hdu_eq : du_h = du_l + edu := (add_sub_cancel du_l du_h).symm
    have hdp_eq : dp_h = dp_l + edp := (add_sub_cancel dp_l dp_h).symm
    have hsym := hd2k_symm u_r eu
    rw [reducedHessianMatrix_apply, ncdHessianMatrix_apply, ncdHessianCoordFDeriv_apply]
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    change (dj ei du_h + 2 * dk ei du_h u_h + dl ei dp_h - da ei u_h dp_h - da ei du_h p_h +
        (d2Θ el ei + d2j el ei u_h + d2k el ei u_h u_h + d2l el ei p_h - d2a el ei u_h p_h)) -
      ((dj ei du_l + 2 * dk ei du_l u_r + dl ei (dp_l + dw_l) - da ei u_r (dp_l + dw_l) -
        da ei du_l (p_r + w_r) +
        (d2Θ el ei + d2j el ei u_r + d2k el ei u_r u_r + d2l el ei (p_r + w_r) -
          d2a el ei u_r (p_r + w_r))) -
      (dj ei dz_l + 2 * dk ei dz_l u_r + 2 * dk ei z_r du_l - da ei dz_l p_r - da ei z_r dp_l +
        (d2j el ei z_r + 2 * d2k el ei z_r u_r - d2a el ei z_r p_r))) = _
    rw [hu_eq, hp_eq, hdu_eq, hdp_eq]
    simp only [map_add, add_apply]
    dsimp only [el, ei] at hsym ⊢
    linarith
  rw [hId, estDeltaHessianEntry]
  dsimp only [ei, el, u_r, p_r, z_r, w_r, du_l, dp_l, dz_l, dw_l, Δpr, Δdu, Δdpr_l, Δddu_l]
  have b1 := abs_dual_le_mul (dj ei) hedu
  have b2 := abs_bilin_le_l (dk ei) u_r hedu
  have b3 := abs_bilin_le_r (dk ei) du_l heu
  have b4 := abs_bilin_le_lr (dk ei) hedu heu
  have b5 := abs_dual_le_mul (dl ei) hedp
  have b7 := abs_bilin_le_l (da ei) dp_l heu
  have b8 := abs_bilin_le_r (da ei) u_r hedp
  have b9 := abs_bilin_le_lr (da ei) heu hedp
  have b11 := abs_bilin_le_l (da ei) p_r hedu
  have b12 := abs_bilin_le_r (da ei) du_l hep
  have b13 := abs_bilin_le_lr (da ei) hedu hep
  have b15 := abs_dual_le_mul (d2j el ei) heu
  have b16 := abs_bilin_le_l (d2k el ei) u_r heu
  have b17 : |d2k el ei eu eu| ≤ ‖d2k el ei‖ * Δpr ^ 2 := by
    simpa only [sq, mul_assoc] using abs_bilin_le_lr (d2k el ei) heu heu
  have b18 := abs_dual_le_mul (d2l el ei) hep
  have b20 := abs_bilin_le_l (d2a el ei) p_r heu
  have b21 := abs_bilin_le_r (d2a el ei) u_r hep
  have b22 := abs_bilin_le_lr (d2a el ei) heu hep
  have b6 := abs_dual_le (dl ei) dw_l; have b10 := abs_bilin_le (da ei) u_r dw_l
  have b14 := abs_bilin_le (da ei) du_l w_r; have b19 := abs_dual_le (d2l el ei) w_r
  have b23 := abs_bilin_le (d2a el ei) u_r w_r; have b24 := abs_dual_le (dj ei) dz_l
  have b25 := abs_bilin_le (dk ei) dz_l u_r; have b26 := abs_bilin_le (dk ei) z_r du_l
  have b27 := abs_bilin_le (da ei) dz_l p_r; have b28 := abs_bilin_le (da ei) z_r dp_l
  have b29 := abs_dual_le (d2j el ei) z_r; have b30 := abs_bilin_le (d2k el ei) z_r u_r
  have b31 := abs_bilin_le (d2a el ei) z_r p_r
  refine abs_le.mpr ⟨by linarith [(abs_le.mp b1).1, (abs_le.mp b2).1, (abs_le.mp b3).1,
      (abs_le.mp b4).1, (abs_le.mp b5).1, (abs_le.mp b6).2, (abs_le.mp b7).2, (abs_le.mp b8).2,
      (abs_le.mp b9).2, (abs_le.mp b10).1, (abs_le.mp b11).2, (abs_le.mp b12).2,
      (abs_le.mp b13).2, (abs_le.mp b14).1, (abs_le.mp b15).1, (abs_le.mp b16).1,
      (abs_le.mp b17).1, (abs_le.mp b18).1, (abs_le.mp b19).2, (abs_le.mp b20).2,
      (abs_le.mp b21).2, (abs_le.mp b22).2, (abs_le.mp b23).1, (abs_le.mp b24).1,
      (abs_le.mp b25).1, (abs_le.mp b26).1, (abs_le.mp b27).2, (abs_le.mp b28).2,
      (abs_le.mp b29).1, (abs_le.mp b30).1, (abs_le.mp b31).2],
    by linarith [(abs_le.mp b1).2, (abs_le.mp b2).2, (abs_le.mp b3).2, (abs_le.mp b4).2,
      (abs_le.mp b5).2, (abs_le.mp b6).1, (abs_le.mp b7).1, (abs_le.mp b8).1, (abs_le.mp b9).1,
      (abs_le.mp b10).2, (abs_le.mp b11).1, (abs_le.mp b12).1, (abs_le.mp b13).1,
      (abs_le.mp b14).2, (abs_le.mp b15).2, (abs_le.mp b16).2, (abs_le.mp b17).2,
      (abs_le.mp b18).2, (abs_le.mp b19).1, (abs_le.mp b20).1, (abs_le.mp b21).1,
      (abs_le.mp b22).1, (abs_le.mp b23).2, (abs_le.mp b24).2, (abs_le.mp b25).2,
      (abs_le.mp b26).2, (abs_le.mp b27).1, (abs_le.mp b28).1, (abs_le.mp b29).2,
      (abs_le.mp b30).2, (abs_le.mp b31).1]⟩

/-- Proposition 2.6: spectral-norm upper bound on the
model-reduction error between the FOM Hessian and the NCD-corrected RB Hessian. -/
theorem spectralNorm_fom_sub_ncdHessianMatrix_le {αLB : ℝ} {a : ParamSpace P → BilinForm H}
    (j : ParamSpace P → StrongDual ℝ H) (k : ParamSpace P → BilinForm H)
    (l : ParamSpace P → StrongDual ℝ H) (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H)
    (dk da : ParamSpace P →L[ℝ] BilinForm H)
    (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ H)
    (d2k d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H)
    {μ : ParamSpace P} (hα : 0 < αLB) (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v)
    (hd2k_symm : ∀ l_idx i : Fin P, ∀ v w : H,
      d2k (EuclideanSpace.single l_idx 1) (EuclideanSpace.single i 1) v w =
        d2k (EuclideanSpace.single l_idx 1) (EuclideanSpace.single i 1) w v) :
    Matrix.spectralNorm
        (reducedHessianMatrix (primalSol a l μ) (dualSol a j k l μ)
          (primalSens a l da dl μ) (dualSens a j k l da dk dj dl μ)
          dj dl dk da d2Θ d2j d2l d2k d2a -
        ncdHessianMatrix (ncdPrimalSol Vpr a l μ : H) (ncdDualSol Vpr Vdu a j k l μ : H)
          (ncdAuxZ Vpr Vdu a l μ : H) (ncdAuxW Vpr Vdu a j k l μ : H)
          (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))
          (Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da dk dj dl μ))
          (Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ))
          (Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l da dk dj dl μ))
          dj dl dk da d2Θ d2j d2l d2k d2a) ≤
      estDeltaHessian αLB Vpr Vdu a j k l dj dl dk da d2j d2l d2k d2a μ :=
  spectralNorm_sub_le_of_entrywise_le fun i l_idx ↦
    abs_fom_sub_ncdHessianMatrix_entry_le Vpr Vdu j k l dj dl dk da d2Θ d2j d2l d2k d2a hα hcoerc
      (hd2k_symm l_idx i)

/-- Proposition 2.6 (`\label{prop:hessian_Jhat_error_NCD}`, Fréchet-derivative form): when `k` is
symmetric and `dk`, `d2k` are first and second Fréchet derivatives of `k`, symmetry of `d2k` holds
automatically and the spectral-norm Hessian bound follows. -/
theorem spectralNorm_fom_sub_ncdHessianMatrix_le_of_fderiv {αLB : ℝ}
    {a : ParamSpace P → BilinForm H} (j : ParamSpace P → StrongDual ℝ H)
    {k : ParamSpace P → BilinForm H} (l : ParamSpace P → StrongDual ℝ H)
    (dj dl : ParamSpace P →L[ℝ] StrongDual ℝ H)
    {dk : ParamSpace P → ParamSpace P →L[ℝ] BilinForm H}
    (da : ParamSpace P →L[ℝ] BilinForm H)
    (d2Θ : ParamSpace P →L[ℝ] StrongDual ℝ (ParamSpace P))
    (d2j d2l : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] StrongDual ℝ H)
    {d2k : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H}
    (d2a : ParamSpace P →L[ℝ] ParamSpace P →L[ℝ] BilinForm H)
    {μ : ParamSpace P} (hα : 0 < αLB) (hcoerc : ∀ v : H, αLB * ‖v‖ ^ 2 ≤ a μ v v)
    (hk_symm : ∀ ν v w, k ν v w = k ν w v) (hdk_near : ∀ᶠ ν in 𝓝 μ, HasFDerivAt k (dk ν) ν)
    (hd2k : HasFDerivAt dk d2k μ) :
    Matrix.spectralNorm
        (reducedHessianMatrix (primalSol a l μ) (dualSol a j k l μ)
          (primalSens a l da dl μ) (dualSens a j k l da (dk μ) dj dl μ)
          dj dl (dk μ) da d2Θ d2j d2l d2k d2a -
        ncdHessianMatrix (ncdPrimalSol Vpr a l μ : H) (ncdDualSol Vpr Vdu a j k l μ : H)
          (ncdAuxZ Vpr Vdu a l μ : H) (ncdAuxW Vpr Vdu a j k l μ : H)
          (Vpr.subtypeL.comp (ncdSensU Vpr a l da dl μ))
          (Vdu.subtypeL.comp (ncdSensP Vpr Vdu a j k l da (dk μ) dj dl μ))
          (Vdu.subtypeL.comp (ncdSensZ Vpr Vdu a l da dl μ))
          (Vpr.subtypeL.comp (ncdSensW Vpr Vdu a j k l da (dk μ) dj dl μ))
          dj dl (dk μ) da d2Θ d2j d2l d2k d2a) ≤
      estDeltaHessian αLB Vpr Vdu a j k l dj dl (dk μ) da d2j d2l d2k d2a μ :=
  spectralNorm_fom_sub_ncdHessianMatrix_le Vpr Vdu j k l dj dl (dk μ) da d2Θ d2j d2l d2k d2a
    hα hcoerc fun _ _ v w ↦ d2k_symm_of_symm hk_symm hdk_near hd2k _ _ v w

end CompleteHessianBounds

end HessianErrorBounds

/-! ### Proposition 2.7: Optimal Parameter A Posteriori Error Bound -/

section OptimalParameterBound

variable {P : ℕ}

/-- Active-set projected gradient residual vector `ζ ∈ ℝ^P` evaluated at `μBarR` using the FOM
gradient `gradFh` (`paper_2.tex:720–724`). -/
noncomputable def argminResidualZeta (μa μb gradFh μBarR : ParamSpace P) : ParamSpace P :=
  WithLp.toLp 2 fun i ↦
    if μBarR i = μa i then -min 0 (gradFh i)
    else if μBarR i = μb i then -max 0 (gradFh i)
    else -(gradFh i)

/-- Definitional unfolding of `argminResidualZeta`. -/
theorem argminResidualZeta_def (μa μb gradFh μBarR : ParamSpace P) :
    argminResidualZeta μa μb gradFh μBarR =
      WithLp.toLp 2 fun i ↦
        if μBarR i = μa i then -min 0 (gradFh i)
        else if μBarR i = μb i then -max 0 (gradFh i)
        else -(gradFh i) := by rfl

/-- Coordinatewise evaluation of `argminResidualZeta`. -/
@[simp]
theorem argminResidualZeta_apply (μa μb gradFh μBarR : ParamSpace P) (i : Fin P) :
    (argminResidualZeta μa μb gradFh μBarR) i =
      if μBarR i = μa i then -min 0 (gradFh i)
      else if μBarR i = μb i then -max 0 (gradFh i)
      else -(gradFh i) := by rfl

/-- Optimal parameter error estimator `Δ_μ(μBarR) := (2 / lamMin) * ‖ζ‖`
(Equation 2.15). -/
noncomputable def estDeltaOptParam (lamMin : ℝ) (μa μb gradFh μBarR : ParamSpace P) : ℝ :=
  (2 / lamMin) * ‖argminResidualZeta μa μb gradFh μBarR‖

/-- Definitional unfolding of `estDeltaOptParam`. -/
theorem estDeltaOptParam_def (lamMin : ℝ) (μa μb gradFh μBarR : ParamSpace P) :
    estDeltaOptParam lamMin μa μb gradFh μBarR =
      (2 / lamMin) * ‖argminResidualZeta μa μb gradFh μBarR‖ := by rfl

/-- Local stability of Hessian coercivity on a closed ball `Metric.closedBall μBarH r`
(`paper_2.tex:707–710`): if `Hh` is continuous at `μBarH` and coercive with constant `lamMin` on a
direction set `S` (such as `criticalCone` or `Set.univ`), then for every `lamTilde < lamMin` there
exists `r > 0` such that `Hh μ` is coercive with constant `lamTilde` on `S` throughout
`Metric.closedBall μBarH r`. -/
theorem exists_ball_hessian_coercive {Hh : ParamSpace P → ParamSpace P →L[ℝ] ParamSpace P}
    {μBarH : ParamSpace P} {S : Set (ParamSpace P)} {lamMin lamTilde : ℝ}
    (hCont : ContinuousAt Hh μBarH)
    (hCoerc : ∀ ν ∈ S, lamMin * ‖ν‖ ^ 2 ≤ ⟪ν, Hh μBarH ν⟫_ℝ) (hLt : lamTilde < lamMin) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ ∈ Metric.closedBall μBarH r, ∀ ν ∈ S,
      lamTilde * ‖ν‖ ^ 2 ≤ ⟪ν, Hh μ ν⟫_ℝ := by
  have hδ : 0 < lamMin - lamTilde := sub_pos.mpr hLt
  obtain ⟨r₀, hr₀, hBall⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hCont (lamMin - lamTilde) hδ)
  refine ⟨r₀ / 2, half_pos hr₀, fun μ hμ ν hν ↦ ?_⟩
  rw [Metric.mem_closedBall] at hμ
  have hdist : ‖Hh μ - Hh μBarH‖ < lamMin - lamTilde := by
    simpa only [dist_eq_norm] using hBall (lt_of_le_of_lt hμ (half_lt_self hr₀))
  have hdiff : |⟪ν, (Hh μ - Hh μBarH) ν⟫_ℝ| ≤ (lamMin - lamTilde) * ‖ν‖ ^ 2 := by
    calc |⟪ν, (Hh μ - Hh μBarH) ν⟫_ℝ|
        ≤ ‖ν‖ * ‖(Hh μ - Hh μBarH) ν‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ν‖ * (‖Hh μ - Hh μBarH‖ * ‖ν‖) :=
          mul_le_mul_of_nonneg_left ((Hh μ - Hh μBarH).le_opNorm ν) (norm_nonneg _)
      _ = ‖Hh μ - Hh μBarH‖ * ‖ν‖ ^ 2 := by ring
      _ ≤ (lamMin - lamTilde) * ‖ν‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hdist.le (sq_nonneg _)
  have hsplit : ⟪ν, Hh μ ν⟫_ℝ = ⟪ν, Hh μBarH ν⟫_ℝ + ⟪ν, (Hh μ - Hh μBarH) ν⟫_ℝ := by
    rw [sub_apply, inner_sub_right]; ring
  linarith [hCoerc ν hν, (abs_le.mp hdiff).1]

/-- Proposition 2.7 (`\label{Prop:argmin}`, segment-coercivity form): if
`μBarH, μBarR ∈ trBox μa μb`, `μBarH` satisfies the first-order variational inequality for
`gradFh`, and `Hh` is coercive with constant `lamMin / 2 > 0` in direction `μBarR - μBarH` along
`[μBarH, μBarR]`, then `‖μBarH - μBarR‖ ≤ (2 / lamMin) * ‖ζ‖`. -/
theorem norm_optParam_sub_le {μa μb μBarH μBarR : ParamSpace P}
    {gradFh : ParamSpace P → ParamSpace P}
    {Hh : ParamSpace P → ParamSpace P →L[ℝ] ParamSpace P} {lamMin : ℝ}
    (hMemH : μBarH ∈ trBox μa μb) (hMemR : μBarR ∈ trBox μa μb)
    (hFOC : ∀ ν ∈ trBox μa μb, 0 ≤ ⟪gradFh μBarH, ν - μBarH⟫_ℝ)
    (hDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt gradFh (Hh (μBarH + t • (μBarR - μBarH))) (μBarH + t • (μBarR - μBarH)))
    (hLam : 0 < lamMin)
    (hSegCoerc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (lamMin / 2) * ‖μBarR - μBarH‖ ^ 2 ≤
        ⟪μBarR - μBarH, Hh (μBarH + t • (μBarR - μBarH)) (μBarR - μBarH)⟫_ℝ) :
    ‖μBarH - μBarR‖ ≤ estDeltaOptParam lamMin μa μb (gradFh μBarR) μBarR := by
  let d := μBarR - μBarH
  let ζ := argminResidualZeta μa μb (gradFh μBarR) μBarR
  by_cases hd0 : ‖d‖ = 0
  · rw [norm_sub_rev, hd0, estDeltaOptParam]
    exact mul_nonneg (div_nonneg zero_le_two hLam.le) (norm_nonneg _)
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    let φ : ℝ → ℝ := fun t ↦ ⟪d, gradFh (μBarH + t • d)⟫_ℝ
    let φ' : ℝ → ℝ := fun t ↦ ⟪d, Hh (μBarH + t • d) d⟫_ℝ
    have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ μBarH + s • d) d t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add μBarH
      have hg : HasDerivAt (fun s : ℝ ↦ gradFh (μBarH + s • d)) (Hh (μBarH + t • d) d) t :=
        (hDeriv t ht).comp_hasDerivAt t hline
      exact (hasDerivAt_const t d).inner ℝ hg |>.congr_deriv (by simp [φ'])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hφ t (Ioo_subset_Icc_self ht))
    have hφ_diff : φ 1 - φ 0 = ⟪d, gradFh μBarR⟫_ℝ - ⟪d, gradFh μBarH⟫_ℝ := by simp [φ, d]
    rw [sub_zero, div_one, hφ_diff] at hslope
    have hlo : (lamMin / 2) * ‖d‖ ^ 2 ≤ ⟪d, gradFh μBarR⟫_ℝ := by
      have hc_coerc := hSegCoerc c (Ioo_subset_Icc_self hc)
      have hfoc : 0 ≤ ⟪d, gradFh μBarH⟫_ℝ := by rw [real_inner_comm]; exact hFOC μBarR hMemR
      dsimp only [φ'] at hslope; linarith
    have hcoord_le : ⟪d, gradFh μBarR⟫_ℝ ≤ ⟪μBarH - μBarR, ζ⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hHi := (mem_trBox_iff.mp hMemH) i
      dsimp only [d, ζ]
      simp only [PiLp.sub_apply, argminResidualZeta_apply]
      split_ifs with ha hb
      · nlinarith [hHi.1, min_le_right 0 (gradFh μBarR i)]
      · nlinarith [hHi.2, le_max_right 0 (gradFh μBarR i)]
      · linarith
    have hcs : ⟪μBarH - μBarR, ζ⟫_ℝ ≤ ‖d‖ * ‖ζ‖ := by
      calc ⟪μBarH - μBarR, ζ⟫_ℝ ≤ |⟪μBarH - μBarR, ζ⟫_ℝ| := le_abs_self _
        _ ≤ ‖μBarH - μBarR‖ * ‖ζ‖ := abs_real_inner_le_norm _ _
        _ = ‖d‖ * ‖ζ‖ := by rw [norm_sub_rev]
    have hmul : ((lamMin / 2) * ‖d‖) * ‖d‖ ≤ ‖ζ‖ * ‖d‖ := by
      calc ((lamMin / 2) * ‖d‖) * ‖d‖ = (lamMin / 2) * ‖d‖ ^ 2 := by ring
        _ ≤ ⟪d, gradFh μBarR⟫_ℝ := hlo
        _ ≤ ⟪μBarH - μBarR, ζ⟫_ℝ := hcoord_le
        _ ≤ ‖d‖ * ‖ζ‖ := hcs
        _ = ‖ζ‖ * ‖d‖ := mul_comm _ _
    have hdiv : (lamMin / 2) * ‖d‖ ≤ ‖ζ‖ := le_of_mul_le_mul_right hmul hd_pos
    rw [norm_sub_rev, estDeltaOptParam]
    calc ‖d‖ = (2 / lamMin) * ((lamMin / 2) * ‖d‖) := by field_simp [hLam.ne']
      _ ≤ (2 / lamMin) * ‖ζ‖ := mul_le_mul_of_nonneg_left hdiv (div_nonneg zero_le_two hLam.le)

/-- Proposition 2.7 (`\label{Prop:argmin}`, closed-ball Hessian coercivity form): if `μBarH` is a
local (or strict local) minimizer of `Jhat_h` on `trBox μa μb`, `μBarR ∈ trBox μa μb` lies in
`Metric.closedBall μBarH r`, and `Hh` has coercivity constant `lamMin / 2 > 0` on
`Metric.closedBall μBarH r`, then `‖μBarH - μBarR‖ ≤ (2 / lamMin) * ‖ζ‖`. -/
theorem norm_optParam_sub_le_of_ball_coercive {μa μb μBarH μBarR : ParamSpace P}
    {Jhat_h : ParamSpace P → ℝ} {gradFh : ParamSpace P → ParamSpace P}
    {Hh : ParamSpace P → ParamSpace P →L[ℝ] ParamSpace P} {r lamMin : ℝ}
    (hMemH : μBarH ∈ trBox μa μb) (hMinH : IsLocalMinOn Jhat_h (trBox μa μb) μBarH)
    (hGradH : HasGradientAt Jhat_h (gradFh μBarH) μBarH)
    (hMemR : μBarR ∈ trBox μa μb) (hBallR : μBarR ∈ Metric.closedBall μBarH r)
    (hDeriv : ∀ μ ∈ Metric.closedBall μBarH r, HasFDerivAt gradFh (Hh μ) μ)
    (hLam : 0 < lamMin)
    (hBallCoerc : ∀ μ ∈ Metric.closedBall μBarH r, ∀ ν : ParamSpace P,
      (lamMin / 2) * ‖ν‖ ^ 2 ≤ ⟪ν, Hh μ ν⟫_ℝ) :
    ‖μBarH - μBarR‖ ≤ estDeltaOptParam lamMin μa μb (gradFh μBarR) μBarR := by
  have hr_nn : 0 ≤ r := le_trans dist_nonneg (Metric.mem_closedBall.mp hBallR)
  have hSegMem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μBarH + t • (μBarR - μBarH) ∈ Metric.closedBall μBarH r := fun t ht ↦ by
    have hEq : μBarH + t • (μBarR - μBarH) = (1 - t) • μBarH + t • μBarR := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hEq]
    exact (convex_closedBall μBarH r) (Metric.mem_closedBall_self hr_nn) hBallR
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hFOC : ∀ ν ∈ trBox μa μb, 0 ≤ ⟪gradFh μBarH, ν - μBarH⟫_ℝ := fun ν hν ↦ by
    by_contra hNeg; push Not at hNeg
    let v := ν - μBarH
    have hMinBall : ∀ᶠ y in 𝓝 μBarH, y ∈ trBox μa μb → Jhat_h μBarH ≤ Jhat_h y := by
      rwa [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hMinH
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hMinBall
    let ε := (-⟪gradFh μBarH, v⟫_ℝ) / (2 * (‖v‖ + 1))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp hGradH.hasFDerivAt.isLittleO hε)
    let t := min (1 / 2) (min (r₁ / (2 * (‖v‖ + 1))) (r₂ / (2 * (‖v‖ + 1))))
    have ht : 0 < t := lt_min (by norm_num)
      (lt_min (div_pos hr₁ (by positivity)) (div_pos hr₂ (by positivity)))
    have htv_lt : ∀ ρ > 0, t ≤ ρ / (2 * (‖v‖ + 1)) → ‖t • v‖ < ρ := fun ρ hρ htle ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc t * ‖v‖ ≤ (ρ / (2 * (‖v‖ + 1))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right htle (norm_nonneg v)
        _ < (ρ / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (div_pos hρ (by positivity))
        _ = ρ := div_mul_cancel₀ ρ (by positivity)
    have hMemT : μBarH + t • v ∈ trBox μa μb := by
      have hEq : μBarH + t • v = (1 - t) • μBarH + t • ν := by
        dsimp [v]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [hEq]; exact (convex_trBox μa μb) hMemH hν
        (by linarith [min_le_left (1 / 2 : ℝ) (min (r₁ / (2 * (‖v‖ + 1))) (r₂ / (2 * (‖v‖ + 1))))])
        ht.le (by ring)
    have hLo := hb₁ (y := μBarH + t • v) (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact htv_lt r₁ hr₁ ((min_le_right _ _).trans (min_le_left _ _))) hMemT
    have hUp := hb₂ (y := μBarH + t • v) (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact htv_lt r₂ hr₂ ((min_le_right _ _).trans (min_le_right _ _)))
    rw [add_sub_cancel_left, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      map_smul, InnerProductSpace.toDual_apply_apply, smul_eq_mul] at hUp
    have hEps : ε * (t * ‖v‖) < -(t * ⟪gradFh μBarH, v⟫_ℝ) / 2 := by
      have h1 : ε * ‖v‖ < (-⟪gradFh μBarH, v⟫_ℝ) / 2 := by
        dsimp [ε]
        calc (-⟪gradFh μBarH, v⟫_ℝ) / (2 * (‖v‖ + 1)) * ‖v‖
            < (-⟪gradFh μBarH, v⟫_ℝ) / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) (by positivity))
          _ = (-⟪gradFh μBarH, v⟫_ℝ) / 2 := by field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
      linarith [mul_lt_mul_of_pos_left h1 ht]
    linarith [(abs_le.mp hUp).2, mul_neg_of_pos_of_neg ht hNeg]
  exact norm_optParam_sub_le hMemH hMemR hFOC (fun t ht ↦ hDeriv _ (hSegMem t ht)) hLam
    fun t ht ↦ hBallCoerc _ (hSegMem t ht) (μBarR - μBarH)

/-- Genuine PDE-optimization counterexample on `H = ℝ`, `P = 2`, `trBox 0 (1, 1)` showing that
critical-cone-only Hessian coercivity `(2.14)` does not suffice for Proposition 2.7 `(2.15)`: for
every radius `r > 0`, there exists a smooth parameter-separable problem with exact truth
discretization `Vh = ⊤` (`SatisfiesTruthDiscretization ... 0 0 0 0`), symmetric positive
semidefinite `k = 0`, coercive `a` (`α_LB = 1`), a strict local FOM minimizer `μBarH = 0` whose
Hessian `diag(1, -1)` has coercivity constant `1` on `criticalCone` globally across all `μ ∈ ℝ^2`,
and a strict global NCD-ROM minimizer `μBarR ∈ trBox 0 (1, 1) ∩ Metric.closedBall μBarH r` with
`‖μBarH - μBarR‖ > 0` at which `argminResidualZeta = 0` (so `(2 / lam) * ‖ζ‖ = 0 < ‖μBarH - μBarR‖`
for every `lam : ℝ`). -/
theorem argmin_criticalCone_only_counterexample (r : ℝ) (hr : 0 < r) :
    let μa : ParamSpace 2 := 0
    let μb : ParamSpace 2 := WithLp.toLp 2 fun _ ↦ 1
    let Vh : Submodule ℝ ℝ := ⊤
    let Vpr : Submodule ℝ ℝ := ⊥
    let Vdu : Submodule ℝ ℝ := ⊥
    ∃ (Θ : ParamSpace 2 → ℝ) (j l : ParamSpace 2 → StrongDual ℝ ℝ)
      (k a : ParamSpace 2 → BilinForm ℝ) (dΘ : ParamSpace 2 → StrongDual ℝ (ParamSpace 2))
      (dj dl : ParamSpace 2 → ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ)
      (dk da : ParamSpace 2 → ParamSpace 2 →L[ℝ] BilinForm ℝ)
      (d2Θ : ParamSpace 2 →L[ℝ] StrongDual ℝ (ParamSpace 2))
      (d2j d2l : ParamSpace 2 →L[ℝ] ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ)
      (d2k d2a : ParamSpace 2 →L[ℝ] ParamSpace 2 →L[ℝ] BilinForm ℝ)
      (μBarH μBarR : ParamSpace 2),
      SatisfiesTruthDiscretization Vh a j k l da dk dj dl (trBox μa μb) 0 0 0 0 ∧
      (∀ μ v, 1 * ‖v‖ ^ 2 ≤ a μ v v) ∧
      (∀ μ v w, k μ v w = k μ w v ∧ 0 ≤ k μ v v) ∧
      (∀ μ, HasFDerivAt Θ (dΘ μ) μ ∧ HasFDerivAt j (dj μ) μ ∧ HasFDerivAt k (dk μ) μ ∧
        HasFDerivAt a (da μ) μ ∧ HasFDerivAt l (dl μ) μ ∧ HasFDerivAt dΘ d2Θ μ ∧
        HasFDerivAt dj d2j μ ∧ HasFDerivAt dk d2k μ ∧ HasFDerivAt da d2a μ ∧
        HasFDerivAt dl d2l μ) ∧
      Optimization.IsStrictLocalMinOn (fomReducedCost Vh Θ j k a l) (trBox μa μb) μBarH ∧
      Optimization.IsStrictLocalMinOn (ncdReducedCost Vpr Vdu Θ j k a l) (trBox μa μb) μBarR ∧
      μBarR ∈ Metric.closedBall μBarH r ∧
      (∀ μ ν, ν ∈ criticalCone μa μb
          (fomGradVec Vh a j k l (dΘ μBarH) (dj μBarH) (dl μBarH) (dk μBarH) (da μBarH) μBarH)
          μBarH →
        1 * ‖ν‖ ^ 2 ≤
          ⟪ν, fomHessianCLM Vh a j k l (dj μ) (dl μ) (dk μ) (da μ)
            d2Θ d2j d2l d2k d2a μ ν⟫_ℝ) ∧
      0 < ‖μBarH - μBarR‖ ∧
      argminResidualZeta μa μb
        (fomGradVec Vh a j k l (dΘ μBarR) (dj μBarR) (dl μBarR) (dk μBarR) (da μBarR) μBarR)
        μBarR = 0 ∧
      ∀ lam : ℝ, ¬ (‖μBarH - μBarR‖ ≤
        estDeltaOptParam lam μa μb
          (fomGradVec Vh a j k l (dΘ μBarR) (dj μBarR) (dl μBarR) (dk μBarR) (da μBarR) μBarR)
          μBarR) := by
  intro μa μb Vh Vpr Vdu
  let ε : ℝ := min (1 / 4) (r / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hr)
  have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  let p0 : StrongDual ℝ (ParamSpace 2) := EuclideanSpace.proj 0
  let p1 : StrongDual ℝ (ParamSpace 2) := EuclideanSpace.proj 1
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let Θ : ParamSpace 2 → ℝ := fun μ ↦ (1 / 2) * (μ 0) ^ 2 + (1 / 2) * (μ 1 - ε) ^ 2
  let dΘ : ParamSpace 2 → StrongDual ℝ (ParamSpace 2) := fun μ ↦ (μ 0) • p0 + (μ 1 - ε) • p1
  let d2Θ : ParamSpace 2 →L[ℝ] StrongDual ℝ (ParamSpace 2) := p0.smulRight p0 + p1.smulRight p1
  let j0 : StrongDual ℝ ℝ := (2 * ε) • idR
  let dj_const : ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ := -(p1.smulRight idR)
  let j : ParamSpace 2 → StrongDual ℝ ℝ := fun μ ↦ j0 + dj_const μ
  let dj : ParamSpace 2 → ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ := fun _ ↦ dj_const
  let dl_const : ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ := p1.smulRight idR
  let l : ParamSpace 2 → StrongDual ℝ ℝ := fun μ ↦ dl_const μ
  let dl : ParamSpace 2 → ParamSpace 2 →L[ℝ] StrongDual ℝ ℝ := fun _ ↦ dl_const
  let k : ParamSpace 2 → BilinForm ℝ := fun _ ↦ 0
  let dk : ParamSpace 2 → ParamSpace 2 →L[ℝ] BilinForm ℝ := fun _ ↦ 0
  let a : ParamSpace 2 → BilinForm ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
  let da : ParamSpace 2 → ParamSpace 2 →L[ℝ] BilinForm ℝ := fun _ ↦ 0
  let μBarH : ParamSpace 2 := 0
  let μBarR : ParamSpace 2 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else ε
  have hC : ∀ μ, IsCoercive (a μ) := fun _ ↦ ⟨1, one_pos, fun v ↦ by
    change 1 * ‖v‖ * ‖v‖ ≤ v * v; rw [Real.norm_eq_abs]; nlinarith [sq_abs v]⟩
  have hu_all : ∀ μ, (fomPrimalSol Vh a l μ : ℝ) = μ 1 := fun μ ↦ by
    have h1 := fomPrimalSol_state_eq Vh l (hC μ) ⟨1, trivial⟩
    change (fomPrimalSol Vh a l μ : ℝ) * 1 = (μ 1 * 1) at h1; linarith
  have hp_all : ∀ μ, (fomDualSol Vh a j k l μ : ℝ) = 2 * ε - μ 1 := fun μ ↦ by
    have h1 := fomDualSol_adjoint_eq Vh j k l (hC μ) ⟨1, trivial⟩
    change 1 * (fomDualSol Vh a j k l μ : ℝ) = ((2 * ε) * 1 - μ 1 * 1) + 2 * 0 at h1
    linarith
  have hgrad_all : ∀ μ i,
      (fomGradVec Vh a j k l (dΘ μ) (dj μ) (dl μ) (dk μ) (da μ) μ) i =
        if i = 0 then μ 0 else ε - μ 1 := fun μ i ↦ by
    rw [fomGradVec_eq_restricted, reducedGradVec_apply]
    simp only [ContinuousLinearMap.comp_apply, restrictLinearCLM_apply, restrictLinear_apply,
      restrictBilinCLM_apply, restrictBilin_apply]
    change _ = if i = 0 then μ 0 else ε - μ 1
    rw [hu_all μ, hp_all μ]
    fin_cases i
    · simp [dΘ, dj, dj_const, dl, dl_const, dk, da, p0, p1, idR]
    · simp [dΘ, dj, dj_const, dl, dl_const, dk, da, p0, p1, idR]; ring
  have hnorm_HR : ‖μBarH - μBarR‖ = ε := by
    rw [norm_sub_rev]
    refine (sq_eq_sq₀ (norm_nonneg _) hε_pos.le).mp ?_
    rw [norm_sq_paramSpace, Fin.sum_univ_two]; simp [μBarR, μBarH]
  have hgradR : fomGradVec Vh a j k l (dΘ μBarR) (dj μBarR) (dl μBarR) (dk μBarR) (da μBarR)
      μBarR = 0 := by ext i; rw [hgrad_all μBarR i]; fin_cases i <;> simp [μBarR]
  have hzeta0 : argminResidualZeta μa μb
      (fomGradVec Vh a j k l (dΘ μBarR) (dj μBarR) (dl μBarR) (dk μBarR) (da μBarR) μBarR)
      μBarR = 0 := by rw [hgradR]; ext i; simp [argminResidualZeta_apply]
  refine ⟨Θ, j, l, k, a, dΘ, dj, dl, dk, da, d2Θ, 0, 0, 0, 0, μBarH, μBarR,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzeta0, ?_⟩
  · -- SatisfiesTruthDiscretization with zero error on Vh = ⊤
    rw [satisfiesTruthDiscretization_iff]
    refine fun μ _ ↦ ?_
    have hu_eq : (fomPrimalSol Vh a l μ : ℝ) = primalSol a l μ :=
      eq_primalSol_of_state_eq (hC μ) fun v ↦ fomPrimalSol_state_eq Vh l (hC μ) ⟨v, trivial⟩
    have hp_eq : (fomDualSol Vh a j k l μ : ℝ) = dualSol a j k l μ := by
      refine eq_dualSol_of_adjoint_eq (hC μ) fun q ↦ ?_
      simpa only [hu_eq] using fomDualSol_adjoint_eq Vh j k l (hC μ) ⟨q, trivial⟩
    refine ⟨by simp [hu_eq], by simp [hp_eq], fun i ↦ ?_, fun i ↦ ?_⟩
    · let ei := EuclideanSpace.single i (1 : ℝ)
      have hdu_eq : (fomPrimalSens Vh a l (da μ) (dl μ) μ ei : ℝ) =
          primalSens a l (da μ) (dl μ) μ ei := eq_primalSens_of_eq (hC μ) fun v ↦ by
        simpa only [hu_eq] using fomPrimalSens_eq Vh l (da μ) (dl μ) (hC μ) ei ⟨v, trivial⟩
      simp [ei, hdu_eq]
    · let ei := EuclideanSpace.single i (1 : ℝ)
      have hdu_eq : (fomPrimalSens Vh a l (da μ) (dl μ) μ ei : ℝ) =
          primalSens a l (da μ) (dl μ) μ ei := eq_primalSens_of_eq (hC μ) fun v ↦ by
        simpa only [hu_eq] using fomPrimalSens_eq Vh l (da μ) (dl μ) (hC μ) ei ⟨v, trivial⟩
      have hdp_eq : (fomDualSens Vh a j k l (da μ) (dk μ) (dj μ) (dl μ) μ ei : ℝ) =
          dualSens a j k l (da μ) (dk μ) (dj μ) (dl μ) μ ei := eq_dualSens_of_eq (hC μ) fun q ↦ by
        simpa only [hu_eq, hp_eq, hdu_eq] using
          fomDualSens_eq Vh j k l (da μ) (dk μ) (dj μ) (dl μ) (hC μ) ei ⟨q, trivial⟩
      simp [ei, hdp_eq]
  · intro μ v; change 1 * ‖v‖ ^ 2 ≤ v * v; rw [Real.norm_eq_abs, sq_abs]; ring_nf; rfl
  · exact fun _ _ _ ↦ ⟨rfl, le_rfl⟩
  · intro μ
    have hΘ : HasFDerivAt Θ (dΘ μ) μ :=
      (((p0.hasFDerivAt.pow 2).const_smul (1 / 2 : ℝ)).congr_fderiv
        (by ext ν; simp [p0]; ring)).add
        ((((p1.hasFDerivAt.sub_const ε).pow 2).const_smul (1 / 2 : ℝ)).congr_fderiv
          (by ext ν; simp [p1]; ring))
    have hdΘ : HasFDerivAt dΘ d2Θ μ :=
      (p0.hasFDerivAt.smul_const p0).add ((p1.hasFDerivAt.sub_const ε).smul_const p1)
    have hj_fd : HasFDerivAt j (dj μ) μ :=
      ((hasFDerivAt_const j0 μ).add dj_const.hasFDerivAt).congr_fderiv (zero_add _)
    exact ⟨hΘ, hj_fd, hasFDerivAt_const _ μ, hasFDerivAt_const _ μ, dl_const.hasFDerivAt,
      hdΘ, hasFDerivAt_const _ μ, hasFDerivAt_const _ μ, hasFDerivAt_const _ μ,
      hasFDerivAt_const _ μ⟩
  · -- Strict local minimum of fomReducedCost at μBarH = 0
    have hfom_val : ∀ μ, fomReducedCost Vh Θ j k a l μ =
        (1 / 2) * (μ 0) ^ 2 + (1 / 2) * ε ^ 2 + ε * (μ 1) - (1 / 2) * (μ 1) ^ 2 := fun μ ↦ by
      rw [fomReducedCost_apply, quadCost_apply]
      change Θ μ + (j μ) (fomPrimalSol Vh a l μ : ℝ) +
        (k μ) (fomPrimalSol Vh a l μ : ℝ) (fomPrimalSol Vh a l μ : ℝ) = _
      rw [hu_all μ]; simp [Θ, j, j0, dj_const, k, p1, idR]; ring
    rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨by simp [mem_trBox_iff, μa, μb, μBarH], ?_⟩
    filter_upwards [Metric.ball_mem_nhds μBarH hε_pos] with μ hball hmem hne
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hball
    rw [hfom_val μ, hfom_val μBarH]
    have h1_nn : 0 ≤ μ 1 := (mem_trBox_iff.mp hmem 1).1
    have h1_lt : μ 1 < ε := by
      have hsq : (μ 1) ^ 2 ≤ ‖μ‖ ^ 2 := by
        rw [norm_sq_paramSpace, Fin.sum_univ_two]; nlinarith [sq_nonneg (μ 0)]
      have hlt : ‖μ‖ ^ 2 < ε ^ 2 := (sq_lt_sq₀ (norm_nonneg μ) hε_pos.le).mpr hball
      nlinarith
    have hnz : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := by
      by_contra h; push Not at h
      apply hne; ext i; fin_cases i <;> simp [h.1, h.2, μBarH]
    simp only [PiLp.zero_apply, μBarH]
    rcases hnz with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0]
    · nlinarith [lt_of_le_of_ne h1_nn (Ne.symm h1)]
  · -- Strict global/local minimum of ncdReducedCost at μBarR = (0, ε)
    have hncd_val : ∀ μ, ncdReducedCost Vpr Vdu Θ j k a l μ = Θ μ := fun μ ↦ by
      have hu : (ncdPrimalSol Vpr a l μ : ℝ) = 0 :=
        Subsingleton.elim (ncdPrimalSol Vpr a l μ) 0 ▸ rfl
      have hp : (ncdDualSol Vpr Vdu a j k l μ : ℝ) = 0 :=
        Subsingleton.elim (ncdDualSol Vpr Vdu a j k l μ) 0 ▸ rfl
      simp [ncdReducedCost_apply, quadCost_apply, primalResidual_apply, hu, hp]
    rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨?_, Eventually.of_forall fun μ _ hne ↦ ?_⟩
    · rw [mem_trBox_iff]; intro i
      fin_cases i
      · simp [μa, μb, μBarR]
      · simp [μa, μb, μBarR, hε_pos.le]; linarith [hε_le_q]
    · rw [hncd_val μ, hncd_val μBarR]
      have hR0 : μBarR 0 = 0 := by simp [μBarR]
      have hR1 : μBarR 1 = ε := by simp [μBarR]
      have hnz : μ 0 ≠ 0 ∨ μ 1 - ε ≠ 0 := by
        by_contra h; push Not at h
        apply hne; ext i; fin_cases i
        · simp [h.1, hR0]
        · simp [sub_eq_zero.mp h.2, hR1]
      dsimp [Θ]; rw [hR0, hR1]
      rcases hnz with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (μ 1 - ε)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (μ 0)]
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hnorm_HR]; exact hε_lt_r.le
  · -- Critical-cone coercivity with constant 1 for all μ
    intro μ ν hν
    rw [mem_criticalCone_iff] at hν
    have hν1 : ν 1 = 0 := by
      have hinn := hν.2
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        hgrad_all μBarH 0, hgrad_all μBarH 1, μBarH, PiLp.zero_apply, sub_zero] at hinn
      have h1 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h1, ↓reduceIte, mul_zero, zero_add] at hinn
      exact (mul_eq_zero.mp hinn).resolve_right hε_pos.ne'
    have hgrad_fd : HasFDerivAt
        (fun η ↦ fomGradVec Vh a j k l (dΘ η) (dj η) (dl η) (dk η) (da η) η)
        (fomHessianCLM Vh a j k l (dj μ) (dl μ) (dk μ) (da μ) d2Θ 0 0 0 0 μ) μ := by
      have hΘ_fd : HasFDerivAt dΘ d2Θ μ :=
        (p0.hasFDerivAt.smul_const p0).add ((p1.hasFDerivAt.sub_const ε).smul_const p1)
      have hj_fd : HasFDerivAt j (dj μ) μ :=
        ((hasFDerivAt_const j0 μ).add dj_const.hasFDerivAt).congr_fderiv (zero_add _)
      exact hasFDerivAt_fomGradVec Vh (hC μ) (fun _ _ _ ↦ rfl) hj_fd (hasFDerivAt_const _ μ)
        (hasFDerivAt_const _ μ) dl_const.hasFDerivAt hΘ_fd (hasFDerivAt_const _ μ)
        (hasFDerivAt_const _ μ) (hasFDerivAt_const _ μ) (hasFDerivAt_const _ μ)
    have hgrad_proj : HasFDerivAt
        (fun η ↦ (fomGradVec Vh a j k l (dΘ η) (dj η) (dl η) (dk η) (da η) η) 0)
        ((EuclideanSpace.proj 0 : StrongDual ℝ (ParamSpace 2)).comp
          (fomHessianCLM Vh a j k l (dj μ) (dl μ) (dk μ) (da μ) d2Θ 0 0 0 0 μ)) μ :=
      (EuclideanSpace.proj 0 : StrongDual ℝ (ParamSpace 2)).hasFDerivAt.comp μ hgrad_fd
    have hgrad0_eq : (fun η ↦ (fomGradVec Vh a j k l (dΘ η) (dj η) (dl η) (dk η) (da η) η) 0) =
        (p0 : ParamSpace 2 → ℝ) := funext fun η ↦ by simp [hgrad_all η 0, p0]
    have hH0 : (fomHessianCLM Vh a j k l (dj μ) (dl μ) (dk μ) (da μ) d2Θ 0 0 0 0 μ ν) 0 =
        ν 0 := by
      have hu := ((hgrad_proj.congr_of_eventuallyEq (Eventually.of_forall fun η ↦
        (congrFun hgrad0_eq η).symm)).unique p0.hasFDerivAt)
      simpa [p0] using DFunLike.congr_fun hu ν
    have hnorm_sq : ‖ν‖ ^ 2 = (ν 0) ^ 2 := by
      rw [norm_sq_paramSpace, Fin.sum_univ_two, hν1]; ring
    rw [hnorm_sq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, hH0, hν1]
    linarith
  · rw [hnorm_HR]; exact hε_pos
  · intro lam
    rw [estDeltaOptParam, hzeta0, norm_zero, mul_zero, hnorm_HR]; exact not_le.mpr hε_pos

end OptimalParameterBound

end Papers.arxiv_2012_11653
