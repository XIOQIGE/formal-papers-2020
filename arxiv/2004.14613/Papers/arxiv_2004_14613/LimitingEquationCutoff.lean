/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14613.LimitingEquationBasis

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Linearity and Tail-Cutoff Bounds for the Limiting Equation Residual

Establishes the algebraic and analytic infrastructure on `IsBoundedC2LinearWeighted`,
`limitingEqOperator`, and `limitingEqResidual` used to reduce `SatisfiesBetaLaguerreLimitingEq`
to the countable basis `{expBasis j}`:

1. **Vector-space closure**: `IsBoundedC2LinearWeighted` is closed under zero, scalar
   multiplication, addition, subtraction, and finite sums.
2. **Integrability and linearity**: componentwise integrability and linearity of
   `limitingEqOperator` and `limitingEqResidual` in the test function `f`.
3. **Uniform and cutoff residual bounds**: uniform `|limitingEqResidual α c μ f t|` estimates from
   bounds on `[0, ∞)` (`abs_limitingEqResidual_le_of_nonneg_bounds`) and from tail bounds on
   `(R, ∞)` when `f` vanishes on `(-∞, R]` (`abs_limitingEqResidual_le_of_cutoff`).

## Main declarations

* `Papers.arxiv_2004_14613.isBoundedC2LinearWeighted_zero`,
  `Papers.arxiv_2004_14613.isBoundedC2LinearWeighted_const_mul`,
  `Papers.arxiv_2004_14613.isBoundedC2LinearWeighted_add`,
  `Papers.arxiv_2004_14613.isBoundedC2LinearWeighted_sub`,
  `Papers.arxiv_2004_14613.isBoundedC2LinearWeighted_finsetSum`.
* `Papers.arxiv_2004_14613.limitingEqOperator_components_integrable`,
  `Papers.arxiv_2004_14613.limitingEqOperator_zero`,
  `Papers.arxiv_2004_14613.limitingEqOperator_const_mul`,
  `Papers.arxiv_2004_14613.limitingEqOperator_add`.
* `Papers.arxiv_2004_14613.limitingEqResidual_zero`,
  `Papers.arxiv_2004_14613.limitingEqResidual_const_mul`,
  `Papers.arxiv_2004_14613.limitingEqResidual_add`,
  `Papers.arxiv_2004_14613.limitingEqResidual_sub`,
  `Papers.arxiv_2004_14613.limitingEqResidual_finsetSum`.
* `Papers.arxiv_2004_14613.abs_limitingEqResidual_le_of_nonneg_bounds`,
  `Papers.arxiv_2004_14613.abs_limitingEqResidual_le_of_cutoff`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Linearity of Divided Differences and `IsBoundedC2LinearWeighted` -/

section Linearity

theorem dividedDiff_zero (x y : ℝ) : dividedDiff (fun _ ↦ 0) (fun _ ↦ 0) x y = 0 := by
  by_cases hxy : x = y <;> simp [dividedDiff_def, hxy]

theorem dividedDiff_const_mul (a : ℝ) (g g' : ℝ → ℝ) (x y : ℝ) :
    dividedDiff (fun u ↦ a * g u) (fun u ↦ a * g' u) x y = a * dividedDiff g g' x y := by
  by_cases hxy : x = y
  · subst hxy; simp [dividedDiff_self]
  · rw [dividedDiff_of_ne _ _ hxy, dividedDiff_of_ne g g' hxy]; ring

theorem dividedDiff_add (g₁ g₁' g₂ g₂' : ℝ → ℝ) (x y : ℝ) :
    dividedDiff (fun u ↦ g₁ u + g₂ u) (fun u ↦ g₁' u + g₂' u) x y =
      dividedDiff g₁ g₁' x y + dividedDiff g₂ g₂' x y := by
  by_cases hxy : x = y
  · subst hxy; simp [dividedDiff_self]
  · rw [dividedDiff_of_ne _ _ hxy, dividedDiff_of_ne g₁ g₁' hxy, dividedDiff_of_ne g₂ g₂' hxy]
    ring

theorem dividedDiff_sub (g₁ g₁' g₂ g₂' : ℝ → ℝ) (x y : ℝ) :
    dividedDiff (fun u ↦ g₁ u - g₂ u) (fun u ↦ g₁' u - g₂' u) x y =
      dividedDiff g₁ g₁' x y - dividedDiff g₂ g₂' x y := by
  by_cases hxy : x = y
  · subst hxy; simp [dividedDiff_self]
  · rw [dividedDiff_of_ne _ _ hxy, dividedDiff_of_ne g₁ g₁' hxy, dividedDiff_of_ne g₂ g₂' hxy]
    ring

private lemma deriv_const_mul_of_contDiff {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (deriv (fun x ↦ a * f x) = fun x ↦ a * deriv f x) ∧
      (deriv (deriv (fun x ↦ a * f x)) = fun x ↦ a * deriv (deriv f) x) := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf : deriv (fun x ↦ a * f x) = fun x ↦ a * deriv f x :=
    funext fun x ↦ deriv_const_mul a (hd1 x)
  have hd2 : Differentiable ℝ (deriv f) :=
    ((hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv' (n := 1)).differentiable one_ne_zero
  have hddf : deriv (deriv (fun x ↦ a * f x)) = fun x ↦ a * deriv (deriv f) x := by
    rw [hdf]; exact funext fun x ↦ deriv_const_mul a (hd2 x)
  exact ⟨hdf, hddf⟩

private lemma deriv_add_of_contDiff {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x) ∧
      (deriv (deriv (fun x ↦ f x + g x)) = fun x ↦ deriv (deriv f) x + deriv (deriv g) x) := by
  have hd1f : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1g : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdf : deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x :=
    funext fun x ↦ deriv_fun_add (hd1f x) (hd1g x)
  have hd2f : Differentiable ℝ (deriv f) :=
    ((hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv' (n := 1)).differentiable one_ne_zero
  have hd2g : Differentiable ℝ (deriv g) :=
    ((hg : ContDiff ℝ ((1 : ℕ) + 1) g).deriv' (n := 1)).differentiable one_ne_zero
  have hddf : deriv (deriv (fun x ↦ f x + g x)) =
      fun x ↦ deriv (deriv f) x + deriv (deriv g) x := by
    rw [hdf]; exact funext fun x ↦ deriv_fun_add (hd2f x) (hd2g x)
  exact ⟨hdf, hddf⟩

theorem isBoundedC2LinearWeighted_zero : IsBoundedC2LinearWeighted (fun _ : ℝ ↦ 0) :=
  ⟨contDiff_const, ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩,
    ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩⟩

theorem isBoundedC2LinearWeighted_const_mul (a : ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) :
    IsBoundedC2LinearWeighted (fun x ↦ a * f x) := by
  rcases hf with ⟨hcd, ⟨C0, hC0⟩, ⟨C1, hC1⟩, ⟨C2, hC2⟩, ⟨Cx1, hCx1⟩, ⟨Cx2, hCx2⟩⟩
  obtain ⟨hd1, hd2⟩ := deriv_const_mul_of_contDiff hcd
  refine ⟨contDiff_const.mul hcd, ⟨|a| * C0, fun x ↦ ?_⟩, ⟨|a| * C1, fun x ↦ ?_⟩,
    ⟨|a| * C2, fun x ↦ ?_⟩, ⟨|a| * Cx1, fun x ↦ ?_⟩, ⟨|a| * Cx2, fun x ↦ ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC0 x) (abs_nonneg a)
  · rw [hd1, abs_mul]; exact mul_le_mul_of_nonneg_left (hC1 x) (abs_nonneg a)
  · rw [hd2, abs_mul]; exact mul_le_mul_of_nonneg_left (hC2 x) (abs_nonneg a)
  · rw [hd1, show x * (a * deriv f x) = a * (x * deriv f x) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hCx1 x) (abs_nonneg a)
  · rw [hd2, show x * (a * deriv (deriv f) x) = a * (x * deriv (deriv f) x) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hCx2 x) (abs_nonneg a)

theorem isBoundedC2LinearWeighted_add {f g : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) (hg : IsBoundedC2LinearWeighted g) :
    IsBoundedC2LinearWeighted (fun x ↦ f x + g x) := by
  rcases hf with ⟨hcdf, ⟨C0f, hC0f⟩, ⟨C1f, hC1f⟩, ⟨C2f, hC2f⟩, ⟨Cx1f, hCx1f⟩, ⟨Cx2f, hCx2f⟩⟩
  rcases hg with ⟨hcdg, ⟨C0g, hC0g⟩, ⟨C1g, hC1g⟩, ⟨C2g, hC2g⟩, ⟨Cx1g, hCx1g⟩, ⟨Cx2g, hCx2g⟩⟩
  obtain ⟨hd1, hd2⟩ := deriv_add_of_contDiff hcdf hcdg
  refine ⟨hcdf.add hcdg, ⟨C0f + C0g, fun x ↦ ?_⟩, ⟨C1f + C1g, fun x ↦ ?_⟩,
    ⟨C2f + C2g, fun x ↦ ?_⟩, ⟨Cx1f + Cx1g, fun x ↦ ?_⟩, ⟨Cx2f + Cx2g, fun x ↦ ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (hC0f x) (hC0g x))
  · rw [hd1]; exact (abs_add_le _ _).trans (add_le_add (hC1f x) (hC1g x))
  · rw [hd2]; exact (abs_add_le _ _).trans (add_le_add (hC2f x) (hC2g x))
  · rw [hd1, mul_add]; exact (abs_add_le _ _).trans (add_le_add (hCx1f x) (hCx1g x))
  · rw [hd2, mul_add]; exact (abs_add_le _ _).trans (add_le_add (hCx2f x) (hCx2g x))

theorem isBoundedC2LinearWeighted_sub {f g : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) (hg : IsBoundedC2LinearWeighted g) :
    IsBoundedC2LinearWeighted (fun x ↦ f x - g x) := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-1) * g x := by ext x; ring
  rw [hsub]
  exact isBoundedC2LinearWeighted_add hf (isBoundedC2LinearWeighted_const_mul (-1) hg)

theorem isBoundedC2LinearWeighted_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsBoundedC2LinearWeighted (f i)) :
    IsBoundedC2LinearWeighted (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact isBoundedC2LinearWeighted_zero
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact isBoundedC2LinearWeighted_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Linearity

/-! ### Section 2: Integrability and Linearity of `limitingEqOperator` and `limitingEqResidual` -/

section OperatorAndResidualLinearity

private lemma limitingEqOperator_components_cont_bdd (α : ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) :
    (Continuous (fun x : ℝ ↦ α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∧
      ∃ Mlin : ℝ, 0 ≤ Mlin ∧
        ∀ x, |α * deriv f x - x * deriv f x + x * deriv (deriv f) x| ≤ Mlin) ∧
    (Continuous (fun p : ℝ × ℝ ↦ dividedDiff (fun u ↦ u * deriv f u)
      (fun u ↦ u * deriv (deriv f) u + deriv f u) p.1 p.2) ∧
      ∃ Mker : ℝ, 0 ≤ Mker ∧ ∀ p : ℝ × ℝ, |dividedDiff (fun u ↦ u * deriv f u)
        (fun u ↦ u * deriv (deriv f) u + deriv f u) p.1 p.2| ≤ Mker) := by
  rcases hf with ⟨hcd, -, ⟨C1, hC1⟩, -, ⟨Cx1, hCx1⟩, ⟨Cx2, hCx2⟩⟩
  have hC1_nn : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  have hCx1_nn : 0 ≤ Cx1 := (abs_nonneg _).trans (hCx1 0)
  have hCx2_nn : 0 ≤ Cx2 := (abs_nonneg _).trans (hCx2 0)
  have hdf_cont : Continuous (deriv f) := hcd.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    ((hcd : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv le_rfl
  let linFun : ℝ → ℝ := fun x ↦ α * deriv f x - x * deriv f x + x * deriv (deriv f) x
  have hlin_cont : Continuous linFun :=
    ((continuous_const.mul hdf_cont).sub (continuous_id.mul hdf_cont)).add
      (continuous_id.mul hddf_cont)
  have hlin_bdd : ∀ x, |linFun x| ≤ |α| * C1 + Cx1 + Cx2 := fun x ↦ by
    dsimp only [linFun]
    calc |α * deriv f x - x * deriv f x + x * deriv (deriv f) x|
        ≤ |α * deriv f x - x * deriv f x| + |x * deriv (deriv f) x| := abs_add_le _ _
      _ ≤ (|α * deriv f x| + |x * deriv f x|) + |x * deriv (deriv f) x| := by
            gcongr; exact abs_sub _ _
      _ ≤ |α| * C1 + Cx1 + Cx2 := by
            rw [abs_mul]; gcongr <;> [exact hC1 x; exact hCx1 x; exact hCx2 x]
  have hg_cd : ContDiff ℝ 1 (fun u : ℝ ↦ u * deriv f u) :=
    contDiff_id.mul (hcd : ContDiff ℝ ((1 : ℕ) + 1) f).deriv'
  have hg_deriv : deriv (fun u : ℝ ↦ u * deriv f u) =
      fun u : ℝ ↦ u * deriv (deriv f) u + deriv f u :=
    funext (deriv_mul_deriv_of_contDiff hcd)
  let ker : ℝ × ℝ → ℝ := fun p ↦ dividedDiff (fun u ↦ u * deriv f u)
    (fun u ↦ u * deriv (deriv f) u + deriv f u) p.1 p.2
  have hker_cont : Continuous ker := by
    have : ker = fun p : ℝ × ℝ ↦ dividedDiff (fun u ↦ u * deriv f u)
        (deriv fun u ↦ u * deriv f u) p.1 p.2 := by rw [hg_deriv]
    rw [this]; exact continuous_dividedDiff_of_contDiff hg_cd
  have hker_bdd : ∀ p : ℝ × ℝ, |ker p| ≤ Cx2 + C1 := fun p ↦ by
    dsimp only [ker]; rw [← hg_deriv]
    exact abs_dividedDiff_le hg_cd (fun u ↦ by
      rw [hg_deriv]; exact (abs_add_le _ _).trans (add_le_add (hCx2 u) (hC1 u))) p.1 p.2
  exact ⟨⟨hlin_cont, |α| * C1 + Cx1 + Cx2, by positivity, hlin_bdd⟩,
    ⟨hker_cont, Cx2 + C1, by positivity, hker_bdd⟩⟩

/-- Componentwise integrability of the integrand of `limitingEqOperator α c ν f` against any
`ν : ProbabilityMeasure ℝ` and `f ∈ IsBoundedC2LinearWeighted`. -/
theorem limitingEqOperator_components_integrable (α : ℝ) (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) :
    Integrable (fun x ↦ α * deriv f x - x * deriv f x + x * deriv (deriv f) x) (ν : Measure ℝ) ∧
      Integrable (fun p : ℝ × ℝ ↦ dividedDiff (fun u ↦ u * deriv f u)
        (fun u ↦ u * deriv (deriv f) u + deriv f u) p.1 p.2)
        ((ν : Measure ℝ).prod (ν : Measure ℝ)) ∧
      (∀ x, Integrable (fun y ↦ dividedDiff (fun u ↦ u * deriv f u)
        (fun u ↦ u * deriv (deriv f) u + deriv f u) x y) (ν : Measure ℝ)) ∧
      Integrable (fun x ↦ ∫ y, dividedDiff (fun u ↦ u * deriv f u)
        (fun u ↦ u * deriv (deriv f) u + deriv f u) x y ∂(ν : Measure ℝ)) (ν : Measure ℝ) := by
  obtain ⟨⟨hlin_c, Mlin, _, hlin_b⟩, ⟨hker_c, Mker, _, hker_b⟩⟩ :=
    limitingEqOperator_components_cont_bdd α hf
  have hlin_int :
      Integrable (fun x ↦ α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
        (ν : Measure ℝ) :=
    Integrable.of_bound hlin_c.aestronglyMeasurable Mlin
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hlin_b x)
  have hker_prod : Integrable (fun p : ℝ × ℝ ↦ dividedDiff (fun u ↦ u * deriv f u)
      (fun u ↦ u * deriv (deriv f) u + deriv f u) p.1 p.2)
      ((ν : Measure ℝ).prod (ν : Measure ℝ)) :=
    Integrable.of_bound hker_c.aestronglyMeasurable Mker
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hker_b p)
  have hker_y (x : ℝ) : Integrable (fun y ↦ dividedDiff (fun u ↦ u * deriv f u)
      (fun u ↦ u * deriv (deriv f) u + deriv f u) x y) (ν : Measure ℝ) :=
    Integrable.of_bound (hker_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      Mker (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hker_b (x, y))
  exact ⟨hlin_int, hker_prod, hker_y, hker_prod.integral_prod_left⟩

theorem limitingEqOperator_zero (α c : ℝ) (ν : ProbabilityMeasure ℝ) :
    limitingEqOperator α c ν (fun _ ↦ 0) = 0 := by
  simp [limitingEqOperator_def, dividedDiff_zero]

theorem limitingEqOperator_const_mul (α c a : ℝ) (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) :
    limitingEqOperator α c ν (fun x ↦ a * f x) = a * limitingEqOperator α c ν f := by
  obtain ⟨hd1, hd2⟩ := deriv_const_mul_of_contDiff hf.1
  obtain ⟨hlin_int, _, hker_y, hker_x⟩ := limitingEqOperator_components_integrable α ν hf
  have hlin_rew : (fun x ↦ α * deriv (fun u ↦ a * f u) x - x * deriv (fun u ↦ a * f u) x +
      x * deriv (deriv (fun u ↦ a * f u)) x) =
      fun x ↦ a * (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) := by
    ext x; rw [hd2, hd1]; ring
  have hker_rew : ∀ x y,
      dividedDiff (fun u ↦ u * deriv (fun v ↦ a * f v) u)
        (fun u ↦ u * deriv (deriv (fun v ↦ a * f v)) u + deriv (fun v ↦ a * f v) u) x y =
      a * dividedDiff (fun u ↦ u * deriv f u)
        (fun u ↦ u * deriv (deriv f) u + deriv f u) x y := fun x y ↦ by
    have hg1 : (fun u ↦ u * deriv (fun v ↦ a * f v) u) = fun u ↦ a * (u * deriv f u) := by
      ext u; rw [hd1]; ring
    have hg2 : (fun u ↦ u * deriv (deriv (fun v ↦ a * f v)) u + deriv (fun v ↦ a * f v) u) =
        fun u ↦ a * (u * deriv (deriv f) u + deriv f u) := by
      ext u; rw [hd2, hd1]; ring
    rw [hg1, hg2, dividedDiff_const_mul]
  rw [limitingEqOperator_def, limitingEqOperator_def, hlin_rew, integral_const_mul]
  simp_rw [hker_rew, integral_const_mul]
  ring

theorem limitingEqOperator_add (α c : ℝ) (ν : ProbabilityMeasure ℝ) {f g : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) (hg : IsBoundedC2LinearWeighted g) :
    limitingEqOperator α c ν (fun x ↦ f x + g x) =
      limitingEqOperator α c ν f + limitingEqOperator α c ν g := by
  obtain ⟨hd1, hd2⟩ := deriv_add_of_contDiff hf.1 hg.1
  obtain ⟨hlin_f, _, hker_yf, hker_xf⟩ := limitingEqOperator_components_integrable α ν hf
  obtain ⟨hlin_g, _, hker_yg, hker_xg⟩ := limitingEqOperator_components_integrable α ν hg
  have hlin_rew : (fun x ↦ α * deriv (fun u ↦ f u + g u) x - x * deriv (fun u ↦ f u + g u) x +
      x * deriv (deriv (fun u ↦ f u + g u)) x) = fun x ↦
      (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) +
      (α * deriv g x - x * deriv g x + x * deriv (deriv g) x) := by
    ext x; rw [hd2, hd1]; ring
  have hker_rew : ∀ x y,
      dividedDiff (fun u ↦ u * deriv (fun v ↦ f v + g v) u)
        (fun u ↦ u * deriv (deriv (fun v ↦ f v + g v)) u + deriv (fun v ↦ f v + g v) u) x y =
      dividedDiff (fun u ↦ u * deriv f u) (fun u ↦ u * deriv (deriv f) u + deriv f u) x y +
        dividedDiff (fun u ↦ u * deriv g u) (fun u ↦ u * deriv (deriv g) u + deriv g u) x y :=
    fun x y ↦ by
      have h1 : (fun u ↦ u * deriv (fun v ↦ f v + g v) u) =
          fun u ↦ u * deriv f u + u * deriv g u := by ext u; rw [hd1]; ring
      have h2 : (fun u ↦ u * deriv (deriv (fun v ↦ f v + g v)) u +
            deriv (fun v ↦ f v + g v) u) =
          fun u ↦ (u * deriv (deriv f) u + deriv f u) +
            (u * deriv (deriv g) u + deriv g u) := by ext u; rw [hd2, hd1]; ring
      rw [h1, h2, dividedDiff_add]
  rw [limitingEqOperator_def, limitingEqOperator_def, limitingEqOperator_def, hlin_rew,
    integral_add hlin_f hlin_g]
  simp_rw [hker_rew]
  have hinner (x : ℝ) :
      ∫ y, (dividedDiff (fun u ↦ u * deriv f u) (fun u ↦ u * deriv (deriv f) u + deriv f u) x y +
        dividedDiff (fun u ↦ u * deriv g u) (fun u ↦ u * deriv (deriv g) u + deriv g u) x y)
        ∂(ν : Measure ℝ) =
      (∫ y, dividedDiff (fun u ↦ u * deriv f u) (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
        ∂(ν : Measure ℝ)) +
      (∫ y, dividedDiff (fun u ↦ u * deriv g u) (fun u ↦ u * deriv (deriv g) u + deriv g u) x y
        ∂(ν : Measure ℝ)) :=
    integral_add (hker_yf x) (hker_yg x)
  simp_rw [hinner]
  rw [integral_add hker_xf hker_xg]; ring

theorem limitingEqResidual_zero (α c : ℝ) (μ : ℝ → ProbabilityMeasure ℝ) (t : ℝ) :
    limitingEqResidual α c μ (fun _ ↦ 0) t = 0 := by
  simp [limitingEqResidual_def, limitingEqOperator_zero]

private lemma integrable_of_isBoundedC2LinearWeighted (ν : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) : Integrable f (ν : Measure ℝ) := by
  rcases hf with ⟨hcd, ⟨C0, hC0⟩, -⟩
  exact Integrable.of_bound hcd.continuous.aestronglyMeasurable C0
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC0 x)

theorem limitingEqResidual_const_mul {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hcont : ContinuousOn μ (Icc 0 T)) (a : ℝ) {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    limitingEqResidual α c μ (fun x ↦ a * f x) t = a * limitingEqResidual α c μ f t := by
  have hsub : Set.uIcc 0 t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hop_int : IntervalIntegrable (fun s ↦ limitingEqOperator α c (μ s) f) volume 0 t :=
    (((continuous_and_bdd_limitingEqOperator α c hf).1.comp_continuousOn hcont).mono
      hsub).intervalIntegrable
  rw [limitingEqResidual_def, limitingEqResidual_def]
  simp_rw [limitingEqOperator_const_mul α c a _ hf, integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem limitingEqResidual_add {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hcont : ContinuousOn μ (Icc 0 T)) {f g : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) (hg : IsBoundedC2LinearWeighted g)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    limitingEqResidual α c μ (fun x ↦ f x + g x) t =
      limitingEqResidual α c μ f t + limitingEqResidual α c μ g t := by
  have hsub : Set.uIcc 0 t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hop_f : IntervalIntegrable (fun s ↦ limitingEqOperator α c (μ s) f) volume 0 t :=
    (((continuous_and_bdd_limitingEqOperator α c hf).1.comp_continuousOn hcont).mono
      hsub).intervalIntegrable
  have hop_g : IntervalIntegrable (fun s ↦ limitingEqOperator α c (μ s) g) volume 0 t :=
    (((continuous_and_bdd_limitingEqOperator α c hg).1.comp_continuousOn hcont).mono
      hsub).intervalIntegrable
  rw [limitingEqResidual_def, limitingEqResidual_def, limitingEqResidual_def,
    integral_add (integrable_of_isBoundedC2LinearWeighted _ hf)
      (integrable_of_isBoundedC2LinearWeighted _ hg),
    integral_add (integrable_of_isBoundedC2LinearWeighted _ hf)
      (integrable_of_isBoundedC2LinearWeighted _ hg)]
  simp_rw [limitingEqOperator_add α c _ hf hg]
  rw [intervalIntegral.integral_add hop_f hop_g]; ring

theorem limitingEqResidual_sub {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hcont : ContinuousOn μ (Icc 0 T)) {f g : ℝ → ℝ}
    (hf : IsBoundedC2LinearWeighted f) (hg : IsBoundedC2LinearWeighted g)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    limitingEqResidual α c μ (fun x ↦ f x - g x) t =
      limitingEqResidual α c μ f t - limitingEqResidual α c μ g t := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-1) * g x := by ext x; ring
  rw [hsub, limitingEqResidual_add hcont hf (isBoundedC2LinearWeighted_const_mul (-1) hg) ht,
    limitingEqResidual_const_mul hcont (-1) hg ht]
  ring

theorem limitingEqResidual_finsetSum {ι : Type*} {α c T : ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hcont : ContinuousOn μ (Icc 0 T)) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsBoundedC2LinearWeighted (f i)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    limitingEqResidual α c μ (fun x ↦ ∑ i ∈ s, f i x) t =
      ∑ i ∈ s, limitingEqResidual α c μ (f i) t := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact limitingEqResidual_zero α c μ t
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum, limitingEqResidual_add hcont (hf a (Finset.mem_insert_self a s))
      (isBoundedC2LinearWeighted_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ht,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end OperatorAndResidualLinearity

/-! ### Section 3: Uniform and Tail-Cutoff Estimates for `limitingEqResidual` -/

section ResidualBounds

private lemma ae_nonneg_of_Iio_zero_eq_zero {ν : ProbabilityMeasure ℝ}
    (hν : (ν : Measure ℝ) (Iio 0) = 0) : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x := by
  rw [ae_iff]; simpa only [not_le] using show (ν : Measure ℝ) {x : ℝ | x < 0} = 0 from hν

/-- Uniform residual estimate on `[0, T]` from bounds on `[0, ∞)` when `μ s` is supported on
`[0, ∞)`. -/
theorem abs_limitingEqResidual_le_of_nonneg_bounds {α c T : ℝ} (hT : 0 ≤ T)
    {μ : ℝ → ProbabilityMeasure ℝ} (hcont : ContinuousOn μ (Icc 0 T))
    (hsupp : ∀ s ∈ Icc 0 T, (μ s : Measure ℝ) (Iio 0) = 0)
    {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f) {M₀ M₁ Mx₁ Mx₂ : ℝ}
    (hf₀ : ∀ x, 0 ≤ x → |f x| ≤ M₀)
    (hf₁ : ∀ x, 0 ≤ x → |deriv f x| ≤ M₁)
    (hfx₁ : ∀ x, 0 ≤ x → |x * deriv f x| ≤ Mx₁)
    (hfx₂ : ∀ x, 0 ≤ x → |x * deriv (deriv f) x| ≤ Mx₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |limitingEqResidual α c μ f t| ≤
      2 * M₀ + T * ((|α| * M₁ + Mx₁ + Mx₂) + |c| * (Mx₂ + M₁)) := by
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hf₁ 0 le_rfl)
  have hMx₁ : 0 ≤ Mx₁ := (abs_nonneg _).trans (hfx₁ 0 le_rfl)
  have hMx₂ : 0 ≤ Mx₂ := (abs_nonneg _).trans (hfx₂ 0 le_rfl)
  have hMlin_nn : 0 ≤ |α| * M₁ + Mx₁ + Mx₂ := by positivity
  have hMker_nn : 0 ≤ Mx₂ + M₁ := by positivity
  let Mlin : ℝ := |α| * M₁ + Mx₁ + Mx₂
  let Mker : ℝ := Mx₂ + M₁
  have hint_abs (s : ℝ) (hs : s ∈ Icc 0 T) : |∫ x, f x ∂(μ s : Measure ℝ)| ≤ M₀ := by
    have hae := ae_nonneg_of_Iio_zero_eq_zero (hsupp s hs)
    calc |∫ x, f x ∂(μ s : Measure ℝ)|
        ≤ ∫ x, |f x| ∂(μ s : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, M₀ ∂(μ s : Measure ℝ) :=
            integral_mono_ae (integrable_of_isBoundedC2LinearWeighted _ hf).abs
              (integrable_const M₀) (hae.mono fun x hx ↦ hf₀ x hx)
      _ = M₀ := by simp [integral_const, probReal_univ]
  have hop_abs (s : ℝ) (hs : s ∈ Icc 0 T) :
      |limitingEqOperator α c (μ s) f| ≤ Mlin + |c| * Mker := by
    obtain ⟨hlin_int, _, hker_y, hker_x⟩ := limitingEqOperator_components_integrable α (μ s) hf
    have hae := ae_nonneg_of_Iio_zero_eq_zero (hsupp s hs)
    have h1 : |∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
        ∂(μ s : Measure ℝ)| ≤ Mlin := by
      calc |∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
            ∂(μ s : Measure ℝ)|
          ≤ ∫ x, |α * deriv f x - x * deriv f x + x * deriv (deriv f) x|
              ∂(μ s : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, Mlin ∂(μ s : Measure ℝ) := by
              refine integral_mono_ae hlin_int.abs (integrable_const Mlin)
                (hae.mono fun x hx ↦ ?_)
              calc |α * deriv f x - x * deriv f x + x * deriv (deriv f) x|
                  ≤ |α * deriv f x - x * deriv f x| + |x * deriv (deriv f) x| :=
                      abs_add_le _ _
                _ ≤ (|α * deriv f x| + |x * deriv f x|) + |x * deriv (deriv f) x| := by
                      gcongr; exact abs_sub _ _
                _ ≤ |α| * M₁ + Mx₁ + Mx₂ := by
                      rw [abs_mul]; gcongr <;> [exact hf₁ x hx; exact hfx₁ x hx; exact hfx₂ x hx]
        _ = Mlin := by simp [integral_const, probReal_univ]
    have hg_cd := contDiff_mul_deriv_of_isBoundedC2LinearWeighted hf
    have hg_deriv : deriv (fun u : ℝ ↦ u * deriv f u) =
        fun u : ℝ ↦ u * deriv (deriv f) u + deriv f u :=
      funext (deriv_mul_deriv_of_contDiff hf.1)
    have hker_pt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
        |dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y| ≤ Mker := by
      rw [← hg_deriv]
      refine abs_dividedDiff_le_of_nonneg hg_cd (fun u hu ↦ ?_) hx hy
      rw [hg_deriv]
      exact (abs_add_le _ _).trans (add_le_add (hfx₂ u hu) (hf₁ u hu))
    have h2 : |∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
          ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)| ≤ Mker := by
      calc |∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
            (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
            ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)|
          ≤ ∫ x, |∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y ∂(μ s : Measure ℝ)|
              ∂(μ s : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, Mker ∂(μ s : Measure ℝ) := by
              refine integral_mono_ae hker_x.abs (integrable_const Mker)
                (hae.mono fun x hx ↦ ?_)
              calc |∫ y, dividedDiff (fun u ↦ u * deriv f u)
                    (fun u ↦ u * deriv (deriv f) u + deriv f u) x y ∂(μ s : Measure ℝ)|
                  ≤ ∫ y, |dividedDiff (fun u ↦ u * deriv f u)
                      (fun u ↦ u * deriv (deriv f) u + deriv f u) x y| ∂(μ s : Measure ℝ) :=
                      abs_integral_le_integral_abs
                _ ≤ ∫ _ : ℝ, Mker ∂(μ s : Measure ℝ) :=
                      integral_mono_ae (hker_y x).abs (integrable_const Mker)
                        (hae.mono fun y hy ↦ hker_pt hx hy)
                _ = Mker := by simp [integral_const, probReal_univ]
        _ = Mker := by simp [integral_const, probReal_univ]
    rw [limitingEqOperator_def]
    calc |(∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∂(μ s : Measure ℝ)) +
            c * ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
              ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)|
        ≤ |∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∂(μ s : Measure ℝ)| +
            |c| * |∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
              ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)| := by
              rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Mlin + |c| * Mker := by gcongr
  have hop_cont : ContinuousOn (fun s ↦ limitingEqOperator α c (μ s) f) (Icc 0 T) :=
    (continuous_and_bdd_limitingEqOperator α c hf).1.comp_continuousOn hcont
  have hsub : Set.uIcc 0 t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hint_op : |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f| ≤
      T * (Mlin + |c| * Mker) := by
    calc |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f|
        ≤ ∫ s in (0 : ℝ)..t, |limitingEqOperator α c (μ s) f| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, (Mlin + |c| * Mker) :=
            intervalIntegral.integral_mono_on ht.1 (hop_cont.mono hsub).abs.intervalIntegrable
              intervalIntegrable_const fun s hs ↦ hop_abs s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t * (Mlin + |c| * Mker) := by simp; ring
      _ ≤ T * (Mlin + |c| * Mker) := by gcongr; exact ht.2
  rw [limitingEqResidual_def]
  calc |(∫ x, f x ∂(μ t : Measure ℝ)) - (∫ x, f x ∂(μ 0 : Measure ℝ)) -
          ∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f|
      ≤ |(∫ x, f x ∂(μ t : Measure ℝ)) - (∫ x, f x ∂(μ 0 : Measure ℝ))| +
          |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f| := abs_sub _ _
    _ ≤ (|∫ x, f x ∂(μ t : Measure ℝ)| + |∫ x, f x ∂(μ 0 : Measure ℝ)|) +
          |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f| := by gcongr; exact abs_sub _ _
    _ ≤ (M₀ + M₀) + T * (Mlin + |c| * Mker) := by
          gcongr <;> [exact hint_abs t ht; exact hint_abs 0 ⟨le_rfl, hT⟩]
    _ = 2 * M₀ + T * ((|α| * M₁ + Mx₁ + Mx₂) + |c| * (Mx₂ + M₁)) := by ring

private lemma deriv_eq_zero_of_eq_zero_on_Iic {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {R : ℝ}
    (hzero : ∀ x ≤ R, f x = 0) :
    (∀ x ≤ R, deriv f x = 0) ∧ (∀ x ≤ R, deriv (deriv f) x = 0) := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    ((hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv le_rfl
  have hd : ∀ x ≤ R, deriv f x = 0 := fun x hx ↦ by
    have h0 : ∀ u < R, deriv f u = 0 := fun u hu ↦ by
      have hev : f =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hu) fun v hv ↦ hzero v (le_of_lt hv)
      rw [hev.deriv_eq]; simp
    have ht1 : Tendsto (deriv f) (𝓝[<] x) (𝓝 (deriv f x)) :=
      hdf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv f) (𝓝[<] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (h0 u (lt_of_lt_of_le hu hx)).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hdd : ∀ x ≤ R, deriv (deriv f) x = 0 := fun x hx ↦ by
    have h0 : ∀ u < R, deriv (deriv f) u = 0 := fun u hu ↦ by
      have hev : deriv f =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hu) fun v hv ↦ hd v (le_of_lt hv)
      rw [hev.deriv_eq]; simp
    have ht1 : Tendsto (deriv (deriv f)) (𝓝[<] x) (𝓝 (deriv (deriv f) x)) :=
      hddf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (deriv f)) (𝓝[<] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (h0 u (lt_of_lt_of_le hu hx)).symm)
    exact tendsto_nhds_unique ht1 ht2
  exact ⟨hd, hdd⟩

/-- Tail-cutoff residual bound: if `f ∈ IsBoundedC2LinearWeighted` vanishes on `(-∞, R]` and has
uniform bounds on `(R, ∞) ∩ [0, ∞)`, then `|limitingEqResidual α c μ f t|` is bounded linearly in
the uniform tail mass `sup_{s ∈ [0, T]} (μ s).real (Ioi R)`. -/
theorem abs_limitingEqResidual_le_of_cutoff {α c T R δ : ℝ} (hT : 0 ≤ T)
    {μ : ℝ → ProbabilityMeasure ℝ} (hcont : ContinuousOn μ (Icc 0 T))
    (hsupp : ∀ s ∈ Icc 0 T, (μ s : Measure ℝ) (Iio 0) = 0)
    (htail : ∀ s ∈ Icc 0 T, (μ s : Measure ℝ).real (Ioi R) ≤ δ)
    {f : ℝ → ℝ} (hf : IsBoundedC2LinearWeighted f)
    (hf_left : ∀ x ≤ R, f x = 0)
    {M₀ M₁ Mx₁ Mx₂ : ℝ}
    (hf₀ : ∀ x, R < x → 0 ≤ x → |f x| ≤ M₀)
    (hf₁ : ∀ x, R < x → 0 ≤ x → |deriv f x| ≤ M₁)
    (hfx₁ : ∀ x, R < x → 0 ≤ x → |x * deriv f x| ≤ Mx₁)
    (hfx₂ : ∀ x, R < x → 0 ≤ x → |x * deriv (deriv f) x| ≤ Mx₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |limitingEqResidual α c μ f t| ≤
      (2 * M₀ + T * ((|α| * M₁ + Mx₁ + Mx₂) + 2 * |c| * (Mx₂ + M₁))) * δ := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans
    (hf₀ (max R 0 + 1) (by linarith [le_max_left R 0]) (by linarith [le_max_right R 0]))
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans
    (hf₁ (max R 0 + 1) (by linarith [le_max_left R 0]) (by linarith [le_max_right R 0]))
  have hMx₁ : 0 ≤ Mx₁ := (abs_nonneg _).trans
    (hfx₁ (max R 0 + 1) (by linarith [le_max_left R 0]) (by linarith [le_max_right R 0]))
  have hMx₂ : 0 ≤ Mx₂ := (abs_nonneg _).trans
    (hfx₂ (max R 0 + 1) (by linarith [le_max_left R 0]) (by linarith [le_max_right R 0]))
  obtain ⟨hd_left, hdd_left⟩ := deriv_eq_zero_of_eq_zero_on_Iic hf.1 hf_left
  let ind : ℝ → ℝ := (Ioi R).indicator (fun _ ↦ (1 : ℝ))
  have hind_int (ν : ProbabilityMeasure ℝ) : Integrable ind (ν : Measure ℝ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hind_eq (s : ℝ) : ∫ x, ind x ∂(μ s : Measure ℝ) = (μ s : Measure ℝ).real (Ioi R) := by
    simp [ind, integral_indicator measurableSet_Ioi]
  have hind_nn (x : ℝ) : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hMlin_nn : 0 ≤ |α| * M₁ + Mx₁ + Mx₂ := by positivity
  have hMker_nn : 0 ≤ Mx₂ + M₁ := by positivity
  let Mlin : ℝ := |α| * M₁ + Mx₁ + Mx₂
  let Mker : ℝ := Mx₂ + M₁
  have hδ : 0 ≤ δ := measureReal_nonneg.trans (htail 0 ⟨le_rfl, hT⟩)
  have hf_all (x : ℝ) (hx : 0 ≤ x) : |f x| ≤ M₀ * ind x := by
    rcases le_or_gt x R with hle | hgt
    · rw [hf_left x hle, abs_zero]; exact mul_nonneg hM₀ (hind_nn x)
    · rw [show ind x = 1 from Set.indicator_of_mem (Set.mem_Ioi.mpr hgt) _, mul_one]
      exact hf₀ x hgt hx
  have hf₁_all (x : ℝ) (hx : 0 ≤ x) : |deriv f x| ≤ M₁ := by
    rcases le_or_gt x R with hle | hgt
    · rw [hd_left x hle, abs_zero]; exact hM₁
    · exact hf₁ x hgt hx
  have hfx₁_all (x : ℝ) (hx : 0 ≤ x) : |x * deriv f x| ≤ Mx₁ := by
    rcases le_or_gt x R with hle | hgt
    · rw [hd_left x hle, mul_zero, abs_zero]; exact hMx₁
    · exact hfx₁ x hgt hx
  have hfx₂_all (x : ℝ) (hx : 0 ≤ x) : |x * deriv (deriv f) x| ≤ Mx₂ := by
    rcases le_or_gt x R with hle | hgt
    · rw [hdd_left x hle, mul_zero, abs_zero]; exact hMx₂
    · exact hfx₂ x hgt hx
  have hlin_all (x : ℝ) (hx : 0 ≤ x) :
      |α * deriv f x - x * deriv f x + x * deriv (deriv f) x| ≤ Mlin * ind x := by
    rcases le_or_gt x R with hle | hgt
    · rw [hd_left x hle, hdd_left x hle]
      simpa using mul_nonneg hMlin_nn (hind_nn x)
    · rw [show ind x = 1 from Set.indicator_of_mem (Set.mem_Ioi.mpr hgt) _, mul_one]
      calc |α * deriv f x - x * deriv f x + x * deriv (deriv f) x|
          ≤ |α * deriv f x - x * deriv f x| + |x * deriv (deriv f) x| := abs_add_le _ _
        _ ≤ (|α * deriv f x| + |x * deriv f x|) + |x * deriv (deriv f) x| := by
              gcongr; exact abs_sub _ _
        _ ≤ Mlin := by
              dsimp only [Mlin]; rw [abs_mul]
              gcongr <;> [exact hf₁ x hgt hx; exact hfx₁ x hgt hx; exact hfx₂ x hgt hx]
  have hg_cd := contDiff_mul_deriv_of_isBoundedC2LinearWeighted hf
  have hg_deriv : deriv (fun u : ℝ ↦ u * deriv f u) =
      fun u : ℝ ↦ u * deriv (deriv f) u + deriv f u :=
    funext (deriv_mul_deriv_of_contDiff hf.1)
  have hker_all {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |dividedDiff (fun u ↦ u * deriv f u) (fun u ↦ u * deriv (deriv f) u + deriv f u) x y| ≤
        Mker * (ind x + ind y) := by
    by_cases hxyR : x ≤ R ∧ y ≤ R
    · have hdd0 : dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y = 0 := by
        by_cases hxy : x = y
        · subst hxy; rw [dividedDiff_self, hd_left x hxyR.1, hdd_left x hxyR.1]; ring
        · rw [dividedDiff_of_ne _ _ hxy, hd_left x hxyR.1, hd_left y hxyR.2]; simp
      rw [hdd0, abs_zero]
      exact mul_nonneg hMker_nn (add_nonneg (hind_nn x) (hind_nn y))
    · have h1 : 1 ≤ ind x + ind y := by
        rcases not_and_or.mp hxyR with hgt | hgt
        · linarith [show ind x = 1 from
            Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_not_ge hgt)) _, hind_nn y]
        · linarith [show ind y = 1 from
            Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_not_ge hgt)) _, hind_nn x]
      have hdd_le : |dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y| ≤ Mker := by
        rw [← hg_deriv]
        refine abs_dividedDiff_le_of_nonneg hg_cd (fun u hu ↦ ?_) hx hy
        rw [hg_deriv]
        exact (abs_add_le _ _).trans (add_le_add (hfx₂_all u hu) (hf₁_all u hu))
      exact hdd_le.trans (le_mul_of_one_le_right hMker_nn h1)
  have hint_abs (s : ℝ) (hs : s ∈ Icc 0 T) : |∫ x, f x ∂(μ s : Measure ℝ)| ≤ M₀ * δ := by
    have hae := ae_nonneg_of_Iio_zero_eq_zero (hsupp s hs)
    calc |∫ x, f x ∂(μ s : Measure ℝ)|
        ≤ ∫ x, |f x| ∂(μ s : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ x, M₀ * ind x ∂(μ s : Measure ℝ) :=
            integral_mono_ae (integrable_of_isBoundedC2LinearWeighted _ hf).abs
              ((hind_int (μ s)).const_mul M₀) (hae.mono fun x hx ↦ hf_all x hx)
      _ = M₀ * (μ s : Measure ℝ).real (Ioi R) := by rw [integral_const_mul, hind_eq s]
      _ ≤ M₀ * δ := mul_le_mul_of_nonneg_left (htail s hs) hM₀
  have hop_abs (s : ℝ) (hs : s ∈ Icc 0 T) :
      |limitingEqOperator α c (μ s) f| ≤ (Mlin + 2 * |c| * Mker) * δ := by
    obtain ⟨hlin_int, _, hker_y, hker_x⟩ := limitingEqOperator_components_integrable α (μ s) hf
    have hae := ae_nonneg_of_Iio_zero_eq_zero (hsupp s hs)
    have h1 : |∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
        ∂(μ s : Measure ℝ)| ≤ Mlin * δ := by
      calc |∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x)
            ∂(μ s : Measure ℝ)|
          ≤ ∫ x, |α * deriv f x - x * deriv f x + x * deriv (deriv f) x|
              ∂(μ s : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ x, Mlin * ind x ∂(μ s : Measure ℝ) :=
              integral_mono_ae hlin_int.abs ((hind_int (μ s)).const_mul Mlin)
                (hae.mono fun x hx ↦ hlin_all x hx)
        _ = Mlin * (μ s : Measure ℝ).real (Ioi R) := by rw [integral_const_mul, hind_eq s]
        _ ≤ Mlin * δ := mul_le_mul_of_nonneg_left (htail s hs) hMlin_nn
    have h2 : |∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
          (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
          ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)| ≤ 2 * Mker * δ := by
      have hinner_bd (x : ℝ) (hx : 0 ≤ x) :
          |∫ y, dividedDiff (fun u ↦ u * deriv f u)
            (fun u ↦ u * deriv (deriv f) u + deriv f u) x y ∂(μ s : Measure ℝ)| ≤
            Mker * (ind x + (μ s : Measure ℝ).real (Ioi R)) := by
        calc |∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y ∂(μ s : Measure ℝ)|
            ≤ ∫ y, |dividedDiff (fun u ↦ u * deriv f u)
                (fun u ↦ u * deriv (deriv f) u + deriv f u) x y| ∂(μ s : Measure ℝ) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ y, Mker * (ind x + ind y) ∂(μ s : Measure ℝ) :=
                integral_mono_ae (hker_y x).abs
                  (((integrable_const (ind x)).add (hind_int (μ s))).const_mul Mker)
                  (hae.mono fun y hy ↦ hker_all hx hy)
          _ = Mker * (ind x + (μ s : Measure ℝ).real (Ioi R)) := by
                rw [integral_const_mul, integral_add (integrable_const (ind x)) (hind_int (μ s)),
                  integral_const, probReal_univ, one_smul, hind_eq s]
      calc |∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
            (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
            ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)|
          ≤ ∫ x, |∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y ∂(μ s : Measure ℝ)|
              ∂(μ s : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ x, Mker * (ind x + (μ s : Measure ℝ).real (Ioi R)) ∂(μ s : Measure ℝ) :=
              integral_mono_ae hker_x.abs
                (((hind_int (μ s)).add (integrable_const _)).const_mul Mker)
                (hae.mono fun x hx ↦ hinner_bd x hx)
        _ = 2 * Mker * (μ s : Measure ℝ).real (Ioi R) := by
              rw [integral_const_mul, integral_add (hind_int (μ s)) (integrable_const _),
                integral_const, probReal_univ, one_smul, hind_eq s]
              ring
        _ ≤ 2 * Mker * δ := mul_le_mul_of_nonneg_left (htail s hs) (by positivity)
    rw [limitingEqOperator_def]
    calc |(∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∂(μ s : Measure ℝ)) +
            c * ∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
              ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)|
        ≤ |∫ x, (α * deriv f x - x * deriv f x + x * deriv (deriv f) x) ∂(μ s : Measure ℝ)| +
            |c| * |∫ x, ∫ y, dividedDiff (fun u ↦ u * deriv f u)
              (fun u ↦ u * deriv (deriv f) u + deriv f u) x y
              ∂(μ s : Measure ℝ) ∂(μ s : Measure ℝ)| := by
              rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Mlin * δ + |c| * (2 * Mker * δ) := by gcongr
      _ = (Mlin + 2 * |c| * Mker) * δ := by ring
  have hop_cont : ContinuousOn (fun s ↦ limitingEqOperator α c (μ s) f) (Icc 0 T) :=
    (continuous_and_bdd_limitingEqOperator α c hf).1.comp_continuousOn hcont
  have hsub : Set.uIcc 0 t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hint_op : |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f| ≤
      T * ((Mlin + 2 * |c| * Mker) * δ) := by
    calc |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f|
        ≤ ∫ s in (0 : ℝ)..t, |limitingEqOperator α c (μ s) f| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, ((Mlin + 2 * |c| * Mker) * δ) :=
            intervalIntegral.integral_mono_on ht.1 (hop_cont.mono hsub).abs.intervalIntegrable
              intervalIntegrable_const fun s hs ↦ hop_abs s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t * ((Mlin + 2 * |c| * Mker) * δ) := by simp; ring
      _ ≤ T * ((Mlin + 2 * |c| * Mker) * δ) := by gcongr; exact ht.2
  rw [limitingEqResidual_def]
  calc |(∫ x, f x ∂(μ t : Measure ℝ)) - (∫ x, f x ∂(μ 0 : Measure ℝ)) -
          ∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f|
      ≤ |(∫ x, f x ∂(μ t : Measure ℝ)) - (∫ x, f x ∂(μ 0 : Measure ℝ))| +
          |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f| := abs_sub _ _
    _ ≤ (|∫ x, f x ∂(μ t : Measure ℝ)| + |∫ x, f x ∂(μ 0 : Measure ℝ)|) +
          |∫ s in (0 : ℝ)..t, limitingEqOperator α c (μ s) f| := by gcongr; exact abs_sub _ _
    _ ≤ (M₀ * δ + M₀ * δ) + T * ((Mlin + 2 * |c| * Mker) * δ) := by
          gcongr <;> [exact hint_abs t ht; exact hint_abs 0 ⟨le_rfl, hT⟩]
    _ = (2 * M₀ + T * ((|α| * M₁ + Mx₁ + Mx₂) + 2 * |c| * (Mx₂ + M₁))) * δ := by ring

end ResidualBounds

end Papers.arxiv_2004_14613
