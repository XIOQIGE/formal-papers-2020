module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "The Non-Iterative
   Transformation Method", arXiv:2003.07730v1, https://arxiv.org/abs/2003.07730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_07730.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rubel Truncated Boundary Error Analysis (`arXiv:2003.07730v1`)

Formalization of Section 4 of Riccardo Fazio, *The Non-Iterative Transformation Method*
(`arXiv:2003.07730v1`), establishing Rubel's error estimate for the truncated-boundary Blasius
problem (Eq. (18) and Teorema 1 / Eq. (20)) under standard Lean axioms:

1. **Scaling correspondence (Eq. (18))**: `rubel_scaled_solves_truncated_bvp` shows that if `f`
   solves the Blasius differential equation with `f(0) = f'(0) = 0` and `λ > 0` satisfies
   `λ² f'(λ M) = 1`, then `f_M(η) = λ f(λ η)` solves Rubel's truncated-boundary BVP on `[0, M]`
   and satisfies `f_M'(η) → λ²` as `η → ∞`.
2. **Existence, uniqueness, and `λ > 1` (Eqs. (21)–(24))**: `rubel_scaling_param_gt_one` and
   `exists_rubel_scaling_param` use Weyl's convexity condition `f''(η) > 0` on `(0, ∞)` (Eq. (21))
   and the Intermediate Value Theorem to prove `1 < λ` for any positive root and construct such a
   root; `blasius_ivp_unique` (via Grönwall's inequality) and `rubel_truncated_bvp_eq_scaled`
   prove that every solution `f_M` of Eq. (18) equals `η ↦ λ f(λ η)` on `[0, ∞)`, establishing
   `exists_unique_rubel_truncated_bvp_solution`.
3. **Mean-value intermediate bound (Eqs. (25)–(26))**: `rubel_error_le_mul_sq_sub_one` proves
   `0 ≤ f'(t) ≤ 1`, deduces `0 ≤ f(λ η) ≤ λ η` and `|f(λ η) - f(η)| ≤ (λ - 1) η` via the Mean
   Value Theorem, and establishes `|f(η) - f_M(η)| ≤ M (λ² - 1)` for `η ∈ [0, M]`.
4. **First-integral tail bound (Eq. (27))**: `rubel_tail_bound` integrates `g''' = -c₀ g g''` on
   `[M, R]` via the Fundamental Theorem of Calculus, uses `g''(R) > 0`, and lets `R → ∞` to obtain
   `λ² - 1 ≤ c₀⁻¹ f_M''(M) [f_M(M)]⁻¹` without any extra assumption on `f''(∞)`.
5. **Teorema 1 (Eq. (20))**: `rubel_error_estimate`, `rubel_error_estimate_rubel_norm` (`c₀ = 1`),
   and `rubel_error_estimate_blasius_norm` (`c₀ = 1 / 2`) prove Rubel's a posteriori truncation
   error estimate for every solution `f_M` of Eq. (18).
6. **ODE coupling mismatch counterexample**: `erratum_p7_ode_mismatch_counterexample` proves
   that rescaling a solution of the `c₀ = 1 / 2` Blasius equation (Eq. (5)) yields a positive
   residual for the `c₀ = 1` equation printed in Eq. (18).
-/

public section

namespace Papers.arxiv_2003_07730

open Filter Topology

section ScalingDerivatives

/-- Scaling `η ↦ lam * f (lam * η)` preserves `C³` regularity. -/
theorem rubel_scaled_contDiff {lam : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (fun η ↦ lam * f (lam * η)) :=
  contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))

/-- First derivative of `η ↦ lam * f (lam * η)` for `C³` functions. -/
theorem rubel_scaled_deriv {lam : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (η : ℝ) :
    deriv (fun t ↦ lam * f (lam * t)) η = lam ^ 2 * deriv f (lam * η) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam η := by
    simpa using (hasDerivAt_id η).const_mul lam
  have hcomp : HasDerivAt (fun t ↦ f (lam * t)) (deriv f (lam * η) * lam) η :=
    (hf1 (lam * η)).hasDerivAt.comp η hlin
  have hmul : HasDerivAt (fun t ↦ lam * f (lam * t)) (lam * (deriv f (lam * η) * lam)) η :=
    hcomp.const_mul lam
  rw [hmul.deriv]
  ring

/-- Second derivative of `η ↦ lam * f (lam * η)` for `C³` functions. -/
theorem rubel_scaled_iteratedDeriv_two {lam : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (η : ℝ) :
    iteratedDeriv 2 (fun t ↦ lam * f (lam * t)) η = lam ^ 3 * iteratedDeriv 2 f (lam * η) := by
  have hdf1 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 2)).differentiable (by decide)
  have hfn : deriv (fun t ↦ lam * f (lam * t)) = fun t ↦ lam ^ 2 * deriv f (lam * t) :=
    funext (rubel_scaled_deriv hf)
  rw [iteratedDeriv_succ' (n := 1), hfn, iteratedDeriv_succ' (n := 1), iteratedDeriv_one,
    iteratedDeriv_one]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam η := by
    simpa using (hasDerivAt_id η).const_mul lam
  have hcomp : HasDerivAt (fun t ↦ deriv f (lam * t)) (deriv (deriv f) (lam * η) * lam) η :=
    (hdf1 (lam * η)).hasDerivAt.comp η hlin
  have hmul :
      HasDerivAt (fun t ↦ lam ^ 2 * deriv f (lam * t))
        (lam ^ 2 * (deriv (deriv f) (lam * η) * lam)) η :=
    hcomp.const_mul (lam ^ 2)
  rw [hmul.deriv]
  ring

/-- Third derivative of `η ↦ lam * f (lam * η)` for `C³` functions. -/
theorem rubel_scaled_iteratedDeriv_three {lam : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (η : ℝ) :
    iteratedDeriv 3 (fun t ↦ lam * f (lam * t)) η = lam ^ 4 * iteratedDeriv 3 f (lam * η) := by
  have hddf : ContDiff ℝ 1 (iteratedDeriv 2 f) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact (hf.deriv' (n := 2)).deriv' (n := 1)
  have hddf1 : Differentiable ℝ (iteratedDeriv 2 f) := hddf.differentiable (by decide)
  have hfn :
      iteratedDeriv 2 (fun t ↦ lam * f (lam * t)) =
        fun t ↦ lam ^ 3 * iteratedDeriv 2 f (lam * t) :=
    funext (rubel_scaled_iteratedDeriv_two hf)
  rw [iteratedDeriv_succ, hfn, iteratedDeriv_succ (n := 2)]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam η := by
    simpa using (hasDerivAt_id η).const_mul lam
  have hcomp :
      HasDerivAt (fun t ↦ iteratedDeriv 2 f (lam * t))
        (deriv (iteratedDeriv 2 f) (lam * η) * lam) η :=
    (hddf1 (lam * η)).hasDerivAt.comp η hlin
  have hmul :
      HasDerivAt (fun t ↦ lam ^ 3 * iteratedDeriv 2 f (lam * t))
        (lam ^ 3 * (deriv (iteratedDeriv 2 f) (lam * η) * lam)) η :=
    hcomp.const_mul (lam ^ 3)
  rw [hmul.deriv]
  ring

/-- Scaling correspondence for Rubel's truncated-boundary BVP (Eq. (18)): if `f` solves the
Blasius ODE with coupling `c₀` and `f(0) = f'(0) = 0`, and `λ > 0` satisfies `λ² f'(λ M) = 1`,
then `f_M(η) = λ f(λ η)` solves Rubel's truncated BVP on `[0, M]` and satisfies
`f_M'(η) → λ²` as `η → ∞` whenever `f'(η) → 1`. -/
theorem rubel_scaled_solves_truncated_bvp {c₀ M lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE c₀ f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hlam : 0 < lam) (hM_bc : lam ^ 2 * deriv f (lam * M) = 1) :
    IsRubelTruncatedBVPSolution c₀ M (fun η ↦ lam * f (lam * η)) ∧
      (Tendsto (deriv f) atTop (nhds 1) →
        Tendsto (deriv (fun η ↦ lam * f (lam * η))) atTop (nhds (lam ^ 2))) := by
  rw [isRubelTruncatedBVPSolution_def, isBlasiusODE_def]
  rw [isBlasiusODE_def] at hode
  refine ⟨⟨rubel_scaled_contDiff hf, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro η hη
    rw [rubel_scaled_iteratedDeriv_three hf η, rubel_scaled_iteratedDeriv_two hf η]
    have hode_at := hode (lam * η) (mul_nonneg (le_of_lt hlam) hη)
    calc
      lam ^ 4 * iteratedDeriv 3 f (lam * η) +
          c₀ * (lam * f (lam * η)) * (lam ^ 3 * iteratedDeriv 2 f (lam * η))
        = lam ^ 4 *
            (iteratedDeriv 3 f (lam * η) + c₀ * f (lam * η) * iteratedDeriv 2 f (lam * η)) := by
          ring
      _ = lam ^ 4 * 0 := by rw [hode_at]
      _ = 0 := by ring
  · simp [hf0]
  · rw [rubel_scaled_deriv hf 0, mul_zero, hdf0, mul_zero]
  · rw [rubel_scaled_deriv hf M, hM_bc]
  · intro htend
    have hfn : deriv (fun η ↦ lam * f (lam * η)) = fun η ↦ lam ^ 2 * deriv f (lam * η) :=
      funext (rubel_scaled_deriv hf)
    rw [hfn]
    have hcomp : Tendsto (fun η ↦ deriv f (lam * η)) atTop (nhds 1) :=
      htend.comp (tendsto_id.const_mul_atTop hlam)
    simpa using hcomp.const_mul (lam ^ 2)

end ScalingDerivatives

section ConvexityAndScalingParam

/-- Under Weyl's convexity condition `f''(η) > 0` for `η > 0` (Eq. (21)), `f'` is strictly
increasing on `[0, ∞)` (Eq. (22)). -/
theorem blasius_deriv_strictMonoOn {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η) :
    StrictMonoOn (deriv f) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (hf.deriv' (n := 2)).continuous.continuousOn
  intro η hη
  rw [interior_Ici] at hη
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
  exact hconvex η hη

/-- Under Weyl's convexity condition `f''(η) > 0` for `η > 0` (Eq. (21)) and `f'(0) = 0`, `f` is
strictly increasing on `[0, ∞)` (Eq. (22)). -/
theorem blasius_strictMonoOn {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η) :
    StrictMonoOn f (Set.Ici 0) := by
  have hmono' := blasius_deriv_strictMonoOn hf hconvex
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuous.continuousOn
  intro η hη
  rw [interior_Ici] at hη
  rw [← hdf0]
  exact hmono' (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hη)) hη

/-- If `f` is `C³`, `f'(0) = 0`, `f''(η) > 0` for `η > 0`, and `f'(η) → 1` as `η → ∞`, then
`0 < f'(t) < 1` for all `t > 0`. -/
theorem blasius_deriv_pos_and_lt_one {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1))
    {t : ℝ} (ht : 0 < t) :
    0 < deriv f t ∧ deriv f t < 1 := by
  have hmono' := blasius_deriv_strictMonoOn hf hconvex
  refine ⟨?_, ?_⟩
  · rw [← hdf0]
    exact hmono' (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
  · by_contra hge
    push Not at hge
    have hlt1 : deriv f t < deriv f (t + 1) :=
      hmono' (Set.mem_Ici.mpr (le_of_lt ht)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hgt1 : 1 < deriv f (t + 1) := lt_of_le_of_lt hge hlt1
    have hev : ∀ᶠ x in atTop, deriv f x < deriv f (t + 1) :=
      (tendsto_order.mp htend).2 (deriv f (t + 1)) hgt1
    obtain ⟨x, hx_lt, hx_ge⟩ := (hev.and (eventually_ge_atTop (t + 1))).exists
    have hle : deriv f (t + 1) ≤ deriv f x :=
      hmono'.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hx_ge
    linarith

/-- Non-strict derivative bounds `0 ≤ f'(t) ≤ 1` for all `t ≥ 0`. -/
theorem blasius_deriv_nonneg_and_le_one {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv f t ∧ deriv f t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hdf0]
  · obtain ⟨h1, h2⟩ := blasius_deriv_pos_and_lt_one hf hdf0 hconvex htend ht_pos
    exact ⟨le_of_lt h1, le_of_lt h2⟩

/-- Any positive scaling parameter `λ > 0` satisfying `λ² f'(λ M) = 1` (Eq. (23)) automatically
satisfies `1 < λ` because `0 < f'(λ M) < 1`. -/
theorem rubel_scaling_param_gt_one {M lam : ℝ} {f : ℝ → ℝ}
    (hM : 0 < M) (hf : ContDiff ℝ 3 f) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1))
    (hlam_pos : 0 < lam) (hlam_eq : lam ^ 2 * deriv f (lam * M) = 1) :
    1 < lam := by
  obtain ⟨hd_pos, hd_lt⟩ :=
    blasius_deriv_pos_and_lt_one hf hdf0 hconvex htend (mul_pos hlam_pos hM)
  by_contra hle
  push Not at hle
  have hsq : lam ^ 2 ≤ 1 := by nlinarith
  have hprod : lam ^ 2 * deriv f (lam * M) < 1 := by nlinarith
  linarith

/-- Existence of a scaling parameter `λ > 1` satisfying `λ² f'(λ M) = 1` (Eq. (23)) via strict
monotonicity of `f'` on `[0, ∞)` and the Intermediate Value Theorem. -/
theorem exists_rubel_scaling_param {M : ℝ} {f : ℝ → ℝ}
    (hM : 0 < M) (hf : ContDiff ℝ 3 f) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1)) :
    ∃ lam : ℝ, 1 < lam ∧ lam ^ 2 * deriv f (lam * M) = 1 := by
  have hdf_cont : Continuous (deriv f) := (hf.deriv' (n := 2)).continuous
  have hmono' := blasius_deriv_strictMonoOn hf hconvex
  obtain ⟨hdM_pos, hdM_lt⟩ := blasius_deriv_pos_and_lt_one hf hdf0 hconvex htend hM
  let Φ : ℝ → ℝ := fun r ↦ r ^ 2 * deriv f (r * M)
  have hΦ_cont : Continuous Φ :=
    (continuous_pow 2).mul (hdf_cont.comp (continuous_id.mul continuous_const))
  have hΦ_one : Φ 1 ≤ 1 := by
    simp [Φ, le_of_lt hdM_lt]
  let R : ℝ := max 1 (1 / deriv f M + 1)
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_gt_inv : 1 / deriv f M < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR_mul_gt_one : 1 < R * deriv f M := by
    have := (div_lt_iff₀ hdM_pos).mp hR_gt_inv
    linarith
  have hRM_ge_M : M ≤ R * M := by nlinarith
  have hd_ge : deriv f M ≤ deriv f (R * M) :=
    hmono'.monotoneOn (Set.mem_Ici.mpr (le_of_lt hM)) (Set.mem_Ici.mpr (by linarith)) hRM_ge_M
  have hR_sq_ge_R : R ≤ R ^ 2 := by nlinarith
  have hΦ_R : 1 ≤ Φ R := by
    dsimp [Φ]
    calc
      (1 : ℝ) ≤ R * deriv f M := le_of_lt hR_mul_gt_one
      _ ≤ R ^ 2 * deriv f M := mul_le_mul_of_nonneg_right hR_sq_ge_R (le_of_lt hdM_pos)
      _ ≤ R ^ 2 * deriv f (R * M) := mul_le_mul_of_nonneg_left hd_ge (sq_nonneg R)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc hR_ge_one hΦ_cont.continuousOn ⟨hΦ_one, hΦ_R⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_mem.1
  have hlam_gt_one : 1 < lam :=
    rubel_scaling_param_gt_one hM hf hdf0 hconvex htend hlam_pos hlam_eq
  exact ⟨lam, hlam_gt_one, hlam_eq⟩

end ConvexityAndScalingParam

section Uniqueness

/-- Initial-value uniqueness for the Blasius ODE `f''' + c₀ f f'' = 0` on `[0, ∞)` via Grönwall's
inequality: two `C³` solutions with identical `(f(0), f'(0), f''(0))` agree together with their
first two derivatives for all `η ≥ 0`. -/
theorem blasius_ivp_unique {c₀ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (hode₁ : IsBlasiusODE c₀ f₁) (hode₂ : IsBlasiusODE c₀ f₂)
    (h0 : f₁ 0 = f₂ 0) (hd0 : deriv f₁ 0 = deriv f₂ 0)
    (hdd0 : iteratedDeriv 2 f₁ 0 = iteratedDeriv 2 f₂ 0) :
    ∀ η : ℝ, 0 ≤ η →
      f₁ η = f₂ η ∧ deriv f₁ η = deriv f₂ η ∧ iteratedDeriv 2 f₁ η = iteratedDeriv 2 f₂ η := by
  rw [isBlasiusODE_def] at hode₁ hode₂
  intro b hb
  have hdf₁_cd : ContDiff ℝ 2 (deriv f₁) := hf₁.deriv' (n := 2)
  have hdf₂_cd : ContDiff ℝ 2 (deriv f₂) := hf₂.deriv' (n := 2)
  have hddf₁_cd : ContDiff ℝ 1 (iteratedDeriv 2 f₁) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact hdf₁_cd.deriv' (n := 1)
  have hddf₂_cd : ContDiff ℝ 1 (iteratedDeriv 2 f₂) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact hdf₂_cd.deriv' (n := 1)
  let u : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (f₁ t - f₂ t, deriv f₁ t - deriv f₂ t, iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t)
  let u' : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (deriv f₁ t - deriv f₂ t, iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t,
      iteratedDeriv 3 f₁ t - iteratedDeriv 3 f₂ t)
  have hu_cont : ContinuousOn u (Set.Icc 0 b) :=
    ((hf₁.continuous.sub hf₂.continuous).prodMk
      ((hdf₁_cd.continuous.sub hdf₂_cd.continuous).prodMk
        (hddf₁_cd.continuous.sub hddf₂_cd.continuous))).continuousOn
  have hu_deriv : ∀ t ∈ Set.Ico 0 b, HasDerivWithinAt u (u' t) (Set.Ici t) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ f₁ x - f₂ x) (deriv f₁ t - deriv f₂ t) t :=
      ((hf₁.differentiable (by decide) t).hasDerivAt).sub
        ((hf₂.differentiable (by decide) t).hasDerivAt)
    have h2 : HasDerivAt (fun x ↦ deriv f₁ x - deriv f₂ x)
        (iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t) t := by
      have ha : HasDerivAt (deriv f₁) (iteratedDeriv 2 f₁ t) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdf₁_cd.differentiable (by decide) t).hasDerivAt
      have hb' : HasDerivAt (deriv f₂) (iteratedDeriv 2 f₂ t) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdf₂_cd.differentiable (by decide) t).hasDerivAt
      exact ha.sub hb'
    have h3 : HasDerivAt (fun x ↦ iteratedDeriv 2 f₁ x - iteratedDeriv 2 f₂ x)
        (iteratedDeriv 3 f₁ t - iteratedDeriv 3 f₂ t) t := by
      have ha : HasDerivAt (iteratedDeriv 2 f₁) (iteratedDeriv 3 f₁ t) t := by
        rw [iteratedDeriv_succ (n := 2)]
        exact (hddf₁_cd.differentiable (by decide) t).hasDerivAt
      have hb' : HasDerivAt (iteratedDeriv 2 f₂) (iteratedDeriv 3 f₂ t) t := by
        rw [iteratedDeriv_succ (n := 2)]
        exact (hddf₂_cd.differentiable (by decide) t).hasDerivAt
      exact ha.sub hb'
    simpa using
      (h1.hasFDerivAt.prodMk (h2.hasFDerivAt.prodMk h3.hasFDerivAt)).hasDerivAt.hasDerivWithinAt
  have hu0 : u 0 = 0 := by
    ext <;> simp [u, h0, hd0, hdd0]
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    hf₁.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    hddf₂_cd.continuous.continuousOn
  let B : ℝ := max 0 (max B₁ B₂)
  have hB_nonneg : 0 ≤ B := le_max_left _ _
  have hB₁_le : B₁ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB₂_le : B₂ ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  let K : ℝ := max 1 (2 * |c₀| * B)
  have hK_ge_one : 1 ≤ K := le_max_left _ _
  have hK_ge_c : 2 * |c₀| * B ≤ K := le_max_right _ _
  have hbound : ∀ t ∈ Set.Ico 0 b, ‖u' t‖ ≤ K * ‖u t‖ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 b := ⟨ht.1, le_of_lt ht.2⟩
    have hu1 : ‖f₁ t - f₂ t‖ ≤ ‖u t‖ := le_max_left _ _
    have hu2 : ‖deriv f₁ t - deriv f₂ t‖ ≤ ‖u t‖ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hu3 : ‖iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t‖ ≤ ‖u t‖ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hf1_le : ‖f₁ t‖ ≤ B := le_trans (hB₁ t ht_icc) hB₁_le
    have hddf2_le : ‖iteratedDeriv 2 f₂ t‖ ≤ B := le_trans (hB₂ t ht_icc) hB₂_le
    have hdiff3 :
        iteratedDeriv 3 f₁ t - iteratedDeriv 3 f₂ t =
          -c₀ * (f₁ t * (iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t) +
            (f₁ t - f₂ t) * iteratedDeriv 2 f₂ t) := by
      have ho1 := hode₁ t ht.1
      have ho2 := hode₂ t ht.1
      linarith
    have hnorm3 : ‖iteratedDeriv 3 f₁ t - iteratedDeriv 3 f₂ t‖ ≤ K * ‖u t‖ := by
      rw [hdiff3, norm_mul, norm_neg, Real.norm_eq_abs c₀]
      calc
        |c₀| * ‖f₁ t * (iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t) +
            (f₁ t - f₂ t) * iteratedDeriv 2 f₂ t‖
          ≤ |c₀| * (‖f₁ t * (iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t)‖ +
              ‖(f₁ t - f₂ t) * iteratedDeriv 2 f₂ t‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg c₀)
        _ = |c₀| * (‖f₁ t‖ * ‖iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t‖ +
              ‖f₁ t - f₂ t‖ * ‖iteratedDeriv 2 f₂ t‖) := by
            rw [norm_mul, norm_mul]
        _ ≤ |c₀| * (B * ‖u t‖ + ‖u t‖ * B) := by
            gcongr
        _ = (2 * |c₀| * B) * ‖u t‖ := by ring
        _ ≤ K * ‖u t‖ := mul_le_mul_of_nonneg_right hK_ge_c (norm_nonneg _)
    have hnorm1 : ‖deriv f₁ t - deriv f₂ t‖ ≤ K * ‖u t‖ :=
      le_trans hu2 (le_mul_of_one_le_left (norm_nonneg _) hK_ge_one)
    have hnorm2 : ‖iteratedDeriv 2 f₁ t - iteratedDeriv 2 f₂ t‖ ≤ K * ‖u t‖ :=
      le_trans hu3 (le_mul_of_one_le_left (norm_nonneg _) hK_ge_one)
    exact max_le hnorm1 (max_le hnorm2 hnorm3)
  have hzero : u b = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hu_cont hu_deriv hu0 hbound b
      ⟨hb, le_rfl⟩
  have hc1 : f₁ b - f₂ b = 0 := congrArg Prod.fst hzero
  have hc2 : deriv f₁ b - deriv f₂ b = 0 := congrArg (fun p ↦ p.2.1) hzero
  have hc3 : iteratedDeriv 2 f₁ b - iteratedDeriv 2 f₂ b = 0 := congrArg (fun p ↦ p.2.2) hzero
  exact ⟨sub_eq_zero.mp hc1, sub_eq_zero.mp hc2, sub_eq_zero.mp hc3⟩

/-- Any `C³` solution `f` of `IsBlasiusODE c₀ f` with `f(0) = f'(0) = 0` and `f''(η) > 0` for
`η > 0` satisfies `f''(0) > 0`. -/
theorem blasius_deriv2_zero_pos {c₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE c₀ f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η) :
    0 < iteratedDeriv 2 f 0 := by
  have hddf_cont : Continuous (iteratedDeriv 2 f) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact ((hf.deriv' (n := 2)).deriv' (n := 1)).continuous
  have hge : 0 ≤ iteratedDeriv 2 f 0 := by
    have htend : Tendsto (iteratedDeriv 2 f) (𝓝[>] 0) (nhds (iteratedDeriv 2 f 0)) :=
      hddf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx ↦ le_of_lt (hconvex x hx))
  rcases eq_or_lt_of_le hge with hzero | hpos
  · exfalso
    have hzero_ode : IsBlasiusODE c₀ (fun _ : ℝ ↦ (0 : ℝ)) := by
      rw [isBlasiusODE_def]
      intro η _
      simp
    have hEq := blasius_ivp_unique hf contDiff_const hode hzero_ode
      (by simp [hf0]) (by simp [hdf0]) (by simp [hzero.symm]) 1 zero_le_one
    have hdd1 : iteratedDeriv 2 f 1 = 0 := by simpa using hEq.2.2
    linarith [hconvex 1 zero_lt_one]
  · exact hpos

/-- Every solution `f_M` of Rubel's truncated-boundary BVP (Eq. (18)) with `c₀ > 0` and `M > 0`
necessarily has strictly positive wall second derivative `f_M''(0) > 0`. -/
theorem rubel_truncated_bvp_deriv2_zero_pos {c₀ M : ℝ} {fM : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M) (hfM : IsRubelTruncatedBVPSolution c₀ M fM) :
    0 < iteratedDeriv 2 fM 0 := by
  rw [isRubelTruncatedBVPSolution_def] at hfM
  obtain ⟨hfM_cd, hfM_ode, hfM0, hdfM0, hdfMM⟩ := hfM
  have hdfM_cd : ContDiff ℝ 2 (deriv fM) := hfM_cd.deriv' (n := 2)
  have hddfM_cd : ContDiff ℝ 1 (iteratedDeriv 2 fM) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact hdfM_cd.deriv' (n := 1)
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hzero | hneg
  · have hzero_ode : IsBlasiusODE c₀ (fun _ : ℝ ↦ (0 : ℝ)) := by
      rw [isBlasiusODE_def]
      intro η _
      simp
    have hEq := blasius_ivp_unique hfM_cd contDiff_const hfM_ode hzero_ode
      (by simp [hfM0]) (by simp [hdfM0]) (by simp [hzero]) M (le_of_lt hM)
    have : deriv fM M = 0 := by simpa using hEq.2.1
    linarith
  · let S : Set ℝ := {t ∈ Set.Icc 0 M | 0 ≤ iteratedDeriv 2 fM t}
    by_cases hS : S.Nonempty
    · have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le continuous_const hddfM_cd.continuous)
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₀ : ℝ := sInf S
      have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS hS_bdd
      have ht₀_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀_mem.1.1 with heq | hlt
        · have : 0 ≤ iteratedDeriv 2 fM 0 := by simpa [heq] using ht₀_mem.2
          linarith
        · exact hlt
      have hneg_lt : ∀ t ∈ Set.Ico 0 t₀, iteratedDeriv 2 fM t < 0 := by
        intro t ht
        by_contra hge
        push Not at hge
        have ht_mem : t ∈ S := ⟨⟨ht.1, le_trans (le_of_lt ht.2) ht₀_mem.1.2⟩, hge⟩
        exact not_le_of_gt ht.2 (csInf_le hS_bdd ht_mem)
      have hdf_anti : StrictAntiOn (deriv fM) (Set.Icc 0 t₀) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 t₀) hdfM_cd.continuous.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
        exact hneg_lt t ⟨le_of_lt ht.1, ht.2⟩
      have hdf_nonpos : ∀ t ∈ Set.Icc 0 t₀, deriv fM t ≤ 0 := by
        intro t ht
        rw [← hdfM0]
        exact hdf_anti.antitoneOn ⟨le_rfl, le_of_lt ht₀_pos⟩ ht ht.1
      have hf_anti : AntitoneOn fM (Set.Icc 0 t₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hfM_cd.continuous.continuousOn
          (hfM_cd.differentiable (by decide)).differentiableOn
        intro t ht
        rw [interior_Icc] at ht
        exact hdf_nonpos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hddf_anti : AntitoneOn (iteratedDeriv 2 fM) (Set.Icc 0 t₀) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hddfM_cd.continuous.continuousOn
          (hddfM_cd.differentiable (by decide)).differentiableOn
        intro t ht
        rw [interior_Icc] at ht
        rw [← iteratedDeriv_succ (n := 2)]
        have ht_icc : t ∈ Set.Icc 0 t₀ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hft_le : fM t ≤ 0 := by
          rw [← hfM0]
          exact hf_anti ⟨le_rfl, le_of_lt ht₀_pos⟩ ht_icc (le_of_lt ht.1)
        have hddt_lt : iteratedDeriv 2 fM t < 0 := hneg_lt t ⟨le_of_lt ht.1, ht.2⟩
        have hode_t := (isBlasiusODE_def c₀ fM).mp hfM_ode t (le_of_lt ht.1)
        have hprod : 0 ≤ c₀ * fM t * iteratedDeriv 2 fM t :=
          mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc₀) hft_le) (le_of_lt hddt_lt)
        linarith
      have hle0 : iteratedDeriv 2 fM t₀ ≤ iteratedDeriv 2 fM 0 :=
        hddf_anti ⟨le_rfl, le_of_lt ht₀_pos⟩ ⟨le_of_lt ht₀_pos, le_rfl⟩ (le_of_lt ht₀_pos)
      linarith [ht₀_mem.2]
    · have hneg_all : ∀ t ∈ Set.Icc 0 M, iteratedDeriv 2 fM t < 0 := by
        intro t ht
        by_contra hge
        push Not at hge
        exact hS ⟨t, ht, hge⟩
      have hdf_anti : StrictAntiOn (deriv fM) (Set.Icc 0 M) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 M) hdfM_cd.continuous.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
        exact hneg_all t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have : deriv fM M < deriv fM 0 :=
        hdf_anti ⟨le_rfl, le_of_lt hM⟩ ⟨le_of_lt hM, le_rfl⟩ hM
      linarith

/-- Scaling representation of every solution of Rubel's truncated-boundary BVP (Eqs. (18), (24)):
if `f` solves the semi-infinite Blasius BVP with coupling `c₀ > 0` and Weyl convexity `f'' > 0`
on `(0, ∞)`, then any solution `f_M` of `IsRubelTruncatedBVPSolution c₀ M f_M` equals
`η ↦ λ f(λ η)` on `[0, ∞)` for a unique `λ > 1` satisfying `λ² f'(λ M) = 1`. -/
theorem rubel_truncated_bvp_eq_scaled {c₀ M : ℝ} {f fM : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M)
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE c₀ f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1))
    (hfM : IsRubelTruncatedBVPSolution c₀ M fM) :
    ∃ lam : ℝ, 1 < lam ∧ lam ^ 2 * deriv f (lam * M) = 1 ∧
      ∀ η : ℝ, 0 ≤ η →
        fM η = lam * f (lam * η) ∧
        deriv fM η = lam ^ 2 * deriv f (lam * η) ∧
        iteratedDeriv 2 fM η = lam ^ 3 * iteratedDeriv 2 f (lam * η) := by
  have hddf0_pos : 0 < iteratedDeriv 2 f 0 :=
    blasius_deriv2_zero_pos hf hode hf0 hdf0 hconvex
  have hddfM0_pos : 0 < iteratedDeriv 2 fM 0 :=
    rubel_truncated_bvp_deriv2_zero_pos hc₀ hM hfM
  rw [isRubelTruncatedBVPSolution_def] at hfM
  obtain ⟨hfM_cd, hfM_ode, hfM0, hdfM0, hdfMM⟩ := hfM
  let lam : ℝ := (iteratedDeriv 2 fM 0 / iteratedDeriv 2 f 0) ^ (1 / 3 : ℝ)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hddfM0_pos hddf0_pos) _
  have hlam_cube : lam ^ 3 = iteratedDeriv 2 fM 0 / iteratedDeriv 2 f 0 := by
    dsimp [lam]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos hddfM0_pos hddf0_pos).le]
    norm_num
  let g : ℝ → ℝ := fun η ↦ lam * f (lam * η)
  have hg_cd : ContDiff ℝ 3 g := rubel_scaled_contDiff hf
  have hg_ode : IsBlasiusODE c₀ g := by
    rw [isBlasiusODE_def] at hode ⊢
    intro η hη
    dsimp [g]
    rw [rubel_scaled_iteratedDeriv_three hf η, rubel_scaled_iteratedDeriv_two hf η]
    have hode_at := hode (lam * η) (mul_nonneg (le_of_lt hlam_pos) hη)
    calc
      lam ^ 4 * iteratedDeriv 3 f (lam * η) +
          c₀ * (lam * f (lam * η)) * (lam ^ 3 * iteratedDeriv 2 f (lam * η))
        = lam ^ 4 *
            (iteratedDeriv 3 f (lam * η) + c₀ * f (lam * η) * iteratedDeriv 2 f (lam * η)) := by
          ring
      _ = lam ^ 4 * 0 := by rw [hode_at]
      _ = 0 := by ring
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hdg0 : deriv g 0 = 0 := by
    dsimp [g]
    rw [rubel_scaled_deriv hf 0, mul_zero, hdf0, mul_zero]
  have hddg0 : iteratedDeriv 2 g 0 = iteratedDeriv 2 fM 0 := by
    dsimp [g]
    rw [rubel_scaled_iteratedDeriv_two hf 0, mul_zero, hlam_cube,
      div_mul_cancel₀ _ hddf0_pos.ne']
  have hEq := blasius_ivp_unique hfM_cd hg_cd hfM_ode hg_ode
    (hfM0.trans hg0.symm) (hdfM0.trans hdg0.symm) hddg0.symm
  have hlam_bc : lam ^ 2 * deriv f (lam * M) = 1 := by
    have hM_eq := (hEq M (le_of_lt hM)).2.1
    dsimp [g] at hM_eq
    rw [rubel_scaled_deriv hf M] at hM_eq
    linarith
  have hlam_gt_one : 1 < lam :=
    rubel_scaling_param_gt_one hM hf hdf0 hconvex htend hlam_pos hlam_bc
  refine ⟨lam, hlam_gt_one, hlam_bc, fun η hη ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hEq η hη
  dsimp [g] at h1 h2 h3
  rw [rubel_scaled_deriv hf η] at h2
  rw [rubel_scaled_iteratedDeriv_two hf η] at h3
  exact ⟨h1, h2, h3⟩

/-- Existence and uniqueness on `[0, ∞)` of the solution `f_M` to Rubel's truncated-boundary BVP
(Eq. (18), `Fazio2019.tex`, line 445). -/
theorem exists_unique_rubel_truncated_bvp_solution {c₀ M : ℝ} {f : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M)
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE c₀ f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1)) :
    ∃ fM : ℝ → ℝ, IsRubelTruncatedBVPSolution c₀ M fM ∧
      ∀ g : ℝ → ℝ, IsRubelTruncatedBVPSolution c₀ M g → ∀ η : ℝ, 0 ≤ η → g η = fM η := by
  obtain ⟨lam, hlam_gt_one, hlam_eq⟩ := exists_rubel_scaling_param hM hf hdf0 hconvex htend
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  let fM : ℝ → ℝ := fun η ↦ lam * f (lam * η)
  obtain ⟨hsol, _⟩ := rubel_scaled_solves_truncated_bvp hf hode hf0 hdf0 hlam_pos hlam_eq
  refine ⟨fM, hsol, fun g hg η hη ↦ ?_⟩
  obtain ⟨mu, hmu_gt_one, hmu_eq, hmu_rep⟩ :=
    rubel_truncated_bvp_eq_scaled hc₀ hM hf hode hf0 hdf0 hconvex htend hg
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt_one
  have hmono' := blasius_deriv_strictMonoOn hf hconvex
  have hlam_eq_mu : mu = lam := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd_lt : deriv f (mu * M) < deriv f (lam * M) :=
        hmono' (Set.mem_Ici.mpr (mul_pos hmu_pos hM).le)
          (Set.mem_Ici.mpr (mul_pos hlam_pos hM).le) (by nlinarith)
      have hd_pos : 0 < deriv f (mu * M) :=
        (blasius_deriv_pos_and_lt_one hf hdf0 hconvex htend (mul_pos hmu_pos hM)).1
      have hsq_lt : mu ^ 2 < lam ^ 2 := by nlinarith
      nlinarith
    · have hd_lt : deriv f (lam * M) < deriv f (mu * M) :=
        hmono' (Set.mem_Ici.mpr (mul_pos hlam_pos hM).le)
          (Set.mem_Ici.mpr (mul_pos hmu_pos hM).le) (by nlinarith)
      have hd_pos : 0 < deriv f (lam * M) :=
        (blasius_deriv_pos_and_lt_one hf hdf0 hconvex htend (mul_pos hlam_pos hM)).1
      have hsq_lt : lam ^ 2 < mu ^ 2 := by nlinarith
      nlinarith
  rw [(hmu_rep η hη).1, hlam_eq_mu]

end Uniqueness

section MeanValueBound

/-- Mean Value Theorem consequences for `f` on `[0, ∞)`: `0 ≤ f(λ η) ≤ λ η` and
`|f(λ η) - f(η)| ≤ (λ - 1) η` for `1 < λ` and `0 ≤ η`. -/
theorem blasius_sublinear_and_lipschitz {lam η : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ t, 0 < t → 0 < iteratedDeriv 2 f t)
    (htend : Tendsto (deriv f) atTop (nhds 1))
    (hlam : 1 < lam) (hη : 0 ≤ η) :
    (0 ≤ f (lam * η) ∧ f (lam * η) ≤ lam * η) ∧ |f (lam * η) - f η| ≤ (lam - 1) * η := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hderiv_bounds : ∀ t, 0 ≤ t → 0 ≤ deriv f t ∧ deriv f t ≤ 1 :=
    fun _ ht ↦ blasius_deriv_nonneg_and_le_one hf hdf0 hconvex htend ht
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simp [hf0]
    · have hlη_pos : 0 < lam * η := mul_pos (by linarith) hη_pos
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope f (deriv f) hlη_pos hf.continuous.continuousOn
          (fun x _ ↦ (hf_diff x).hasDerivAt)
      obtain ⟨hc0, hc1⟩ := hderiv_bounds c (le_of_lt hc_mem.1)
      rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hlη_pos)] at hc_eq
      rw [← hc_eq]
      exact ⟨mul_nonneg hc0 (le_of_lt hlη_pos), mul_le_of_le_one_left (le_of_lt hlη_pos) hc1⟩
  · rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simp
    · have hlt : η < lam * η := by nlinarith
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope f (deriv f) hlt hf.continuous.continuousOn
          (fun x _ ↦ (hf_diff x).hasDerivAt)
      obtain ⟨hc0, hc1⟩ := hderiv_bounds c (le_trans (le_of_lt hη_pos) (le_of_lt hc_mem.1))
      have hdiff_pos : 0 < lam * η - η := sub_pos.mpr hlt
      rw [eq_div_iff (ne_of_gt hdiff_pos)] at hc_eq
      have hsub_nonneg : 0 ≤ f (lam * η) - f η := by
        rw [← hc_eq]
        exact mul_nonneg hc0 (le_of_lt hdiff_pos)
      have hsub_le : f (lam * η) - f η ≤ (lam - 1) * η := by
        rw [← hc_eq]
        have : deriv f c * (lam * η - η) ≤ 1 * (lam * η - η) :=
          mul_le_mul_of_nonneg_right hc1 (le_of_lt hdiff_pos)
        linarith
      rw [abs_of_nonneg hsub_nonneg]
      exact hsub_le

/-- Intermediate error bound `|f(η) - f_M(η)| ≤ M (λ² - 1)` for `η ∈ [0, M]` (Eq. (26)) when
`f_M(η) = λ f(λ η)` with `λ > 1`. -/
theorem rubel_error_le_mul_sq_sub_one {M lam : ℝ} {f fM : ℝ → ℝ}
    (hM : 0 < M) (hlam : 1 < lam)
    (hf : ContDiff ℝ 3 f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend : Tendsto (deriv f) atTop (nhds 1))
    (hfM : fM = fun η ↦ lam * f (lam * η)) :
    ∀ η ∈ Set.Icc 0 M, |f η - fM η| ≤ M * (lam ^ 2 - 1) := by
  intro η hη
  obtain ⟨⟨hfl_nonneg, hfl_le⟩, hlip⟩ :=
    blasius_sublinear_and_lipschitz hf hf0 hdf0 hconvex htend hlam hη.1
  have hfM_eval : fM η = lam * f (lam * η) := congrFun hfM η
  have hlam_sub_nonneg : 0 ≤ lam - 1 := by linarith
  have hlam_sq_sub_nonneg : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have hpos_M : 0 ≤ M := le_of_lt hM
  rw [hfM_eval, abs_sub_comm]
  have hsplit : lam * f (lam * η) - f η = (lam - 1) * f (lam * η) + (f (lam * η) - f η) := by
    ring
  calc
    |lam * f (lam * η) - f η|
      = |(lam - 1) * f (lam * η) + (f (lam * η) - f η)| := by rw [hsplit]
    _ ≤ |(lam - 1) * f (lam * η)| + |f (lam * η) - f η| := abs_add_le _ _
    _ = (lam - 1) * f (lam * η) + |f (lam * η) - f η| := by
        rw [abs_of_nonneg (mul_nonneg hlam_sub_nonneg hfl_nonneg)]
    _ ≤ (lam - 1) * (lam * η) + (lam - 1) * η := by
        gcongr
    _ = (lam ^ 2 - 1) * η := by ring
    _ ≤ (lam ^ 2 - 1) * M := by
        have : 0 ≤ (lam ^ 2 - 1) * M := mul_nonneg hlam_sq_sub_nonneg hpos_M
        nlinarith [hη.2]
    _ = M * (lam ^ 2 - 1) := mul_comm _ _

end MeanValueBound

section TailBoundAndTheorem1

/-- First-integral tail bound (`λ² - 1 ≤ c₀⁻¹ g''(M) [g(M)]⁻¹`, Eq. (27)): integrating
`g''' = -c₀ g g''` on `[M, R]` via the Fundamental Theorem of Calculus, dropping the negative term
`-g''(R)`, and letting `R → ∞`. -/
theorem rubel_tail_bound {c₀ M lam : ℝ} {g : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M)
    (hg : ContDiff ℝ 3 g) (hode : IsBlasiusODE c₀ g)
    (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 g η)
    (hdgM : deriv g M = 1)
    (htend_deriv : Tendsto (deriv g) atTop (nhds (lam ^ 2))) :
    0 < g M ∧ lam ^ 2 - 1 ≤ c₀⁻¹ * iteratedDeriv 2 g M * (g M)⁻¹ := by
  rw [isBlasiusODE_def] at hode
  have hmono_g : StrictMonoOn g (Set.Ici 0) := blasius_strictMonoOn hg hdg0 hconvex
  have hgM_pos : 0 < g M := by
    rw [← hg0]
    exact hmono_g (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hM)) hM
  have h_le : c₀ * g M * (lam ^ 2 - 1) ≤ iteratedDeriv 2 g M := by
    have hddf_cd : ContDiff ℝ 1 (iteratedDeriv 2 g) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact (hg.deriv' (n := 2)).deriv' (n := 1)
    have hddf_cont : Continuous (iteratedDeriv 2 g) := hddf_cd.continuous
    have hdddf_cont : Continuous (iteratedDeriv 3 g) := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
      exact (((hg.deriv' (n := 2)).deriv' (n := 1)).deriv' (n := 0)).continuous
    have hdf_diff : Differentiable ℝ (deriv g) := (hg.deriv' (n := 2)).differentiable (by decide)
    have hddf_diff : Differentiable ℝ (iteratedDeriv 2 g) := hddf_cd.differentiable (by decide)
    have hev : ∀ᶠ R in atTop, c₀ * g M * (deriv g R - 1) ≤ iteratedDeriv 2 g M := by
      filter_upwards [eventually_ge_atTop M] with R hMR
      have hint_lhs : IntervalIntegrable (iteratedDeriv 3 g) MeasureTheory.volume M R :=
        hdddf_cont.intervalIntegrable M R
      have hint_rhs :
          IntervalIntegrable (fun η ↦ -(c₀ * g M * iteratedDeriv 2 g η))
            MeasureTheory.volume M R :=
        (by fun_prop : Continuous fun η ↦ -(c₀ * g M * iteratedDeriv 2 g η)).intervalIntegrable
          M R
      have hmono_int :
          (∫ η in M..R, iteratedDeriv 3 g η) ≤
            ∫ η in M..R, -(c₀ * g M * iteratedDeriv 2 g η) := by
        apply intervalIntegral.integral_mono_on hMR hint_lhs hint_rhs
        intro η hη
        have hη_pos : 0 < η := lt_of_lt_of_le hM hη.1
        have hode_η := hode η (le_of_lt hη_pos)
        have hdd_pos : 0 < iteratedDeriv 2 g η := hconvex η hη_pos
        have hg_ge : g M ≤ g η :=
          hmono_g.monotoneOn
            (Set.mem_Ici.mpr (le_of_lt hM)) (Set.mem_Ici.mpr (le_of_lt hη_pos)) hη.1
        have hprod : c₀ * g M * iteratedDeriv 2 g η ≤ c₀ * g η * iteratedDeriv 2 g η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg_ge (le_of_lt hc₀)) (le_of_lt hdd_pos)
        linarith
      have hftc_lhs :
          (∫ η in M..R, iteratedDeriv 3 g η) = iteratedDeriv 2 g R - iteratedDeriv 2 g M := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x _
          rw [iteratedDeriv_succ (n := 2)]
          exact (hddf_diff x).hasDerivAt
        · exact hint_lhs
      have hftc_rhs :
          (∫ η in M..R, -(c₀ * g M * iteratedDeriv 2 g η)) =
            -(c₀ * g M) * (deriv g R - 1) := by
        have hlin :
            (fun η ↦ -(c₀ * g M * iteratedDeriv 2 g η)) =
              fun η ↦ (-(c₀ * g M)) * iteratedDeriv 2 g η := by
          ext η; ring
        rw [hlin, intervalIntegral.integral_const_mul]
        have hftc_d2 : (∫ η in M..R, iteratedDeriv 2 g η) = deriv g R - deriv g M := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro x _
            rw [iteratedDeriv_succ', iteratedDeriv_one]
            exact (hdf_diff x).hasDerivAt
          · exact hddf_cont.intervalIntegrable M R
        rw [hftc_d2, hdgM]
      rw [hftc_lhs, hftc_rhs] at hmono_int
      have hddR_pos : 0 < iteratedDeriv 2 g R := hconvex R (lt_of_lt_of_le hM hMR)
      linarith
    have htend_lhs :
        Tendsto (fun R ↦ c₀ * g M * (deriv g R - 1)) atTop (nhds (c₀ * g M * (lam ^ 2 - 1))) :=
      (htend_deriv.sub_const 1).const_mul (c₀ * g M)
    exact le_of_tendsto htend_lhs hev
  have hpos : 0 < c₀ * g M := mul_pos hc₀ hgM_pos
  have hdiv : lam ^ 2 - 1 ≤ iteratedDeriv 2 g M / (c₀ * g M) := by
    rw [le_div_iff₀ hpos]
    linarith
  refine ⟨hgM_pos, ?_⟩
  calc
    lam ^ 2 - 1 ≤ iteratedDeriv 2 g M / (c₀ * g M) := hdiv
    _ = c₀⁻¹ * iteratedDeriv 2 g M * (g M)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]
        ring

/-- **Teorema 1** (Rubel 1955; Fazio `arXiv:2003.07730v1`, Section 4, Eq. (20)): for any `C³`
solution `f` of the Blasius ODE `f''' + c₀ f f'' = 0` (`c₀ > 0`) satisfying `f(0) = f'(0) = 0`,
Weyl's convexity condition `f''(η) > 0` for `η > 0` (Eq. (21)), and `f'(η) → 1` as `η → ∞`,
every solution `f_M` of Rubel's truncated-boundary BVP on `[0, M]` (`M > 0`, Eq. (18)) satisfies
`f_M(M) > 0` and `|f(η) - f_M(η)| ≤ c₀⁻¹ M f_M''(M) [f_M(M)]⁻¹` for all `η ∈ [0, M]`. -/
theorem rubel_error_estimate {c₀ M : ℝ} {f fM : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M)
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE c₀ f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend_deriv : Tendsto (deriv f) atTop (nhds 1))
    (hfM : IsRubelTruncatedBVPSolution c₀ M fM) :
    0 < fM M ∧
      ∀ η ∈ Set.Icc 0 M, |f η - fM η| ≤ c₀⁻¹ * M * iteratedDeriv 2 fM M * (fM M)⁻¹ := by
  obtain ⟨lam, hlam_gt_one, hlam_eq, hrep⟩ :=
    rubel_truncated_bvp_eq_scaled hc₀ hM hf hode hf0 hdf0 hconvex htend_deriv hfM
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  let g : ℝ → ℝ := fun η ↦ lam * f (lam * η)
  obtain ⟨hg_sol, htend_g_deriv⟩ :=
    rubel_scaled_solves_truncated_bvp hf hode hf0 hdf0 hlam_pos hlam_eq
  have hg_convex : ∀ η, 0 < η → 0 < iteratedDeriv 2 g η := by
    intro η hη
    dsimp [g]
    rw [rubel_scaled_iteratedDeriv_two hf η]
    exact mul_pos (pow_pos hlam_pos 3) (hconvex (lam * η) (mul_pos hlam_pos hη))
  obtain ⟨hg_cont, hg_ode, hg0, hdg0, hdgM⟩ := (isRubelTruncatedBVPSolution_def c₀ M g).mp hg_sol
  obtain ⟨hgM_pos, htail⟩ :=
    rubel_tail_bound hc₀ hM hg_cont hg_ode hg0 hdg0 hg_convex hdgM (htend_g_deriv htend_deriv)
  have hmid := rubel_error_le_mul_sq_sub_one hM hlam_gt_one hf hf0 hdf0 hconvex htend_deriv rfl
  have hfMM : fM M = g M := (hrep M (le_of_lt hM)).1
  have hddfMM : iteratedDeriv 2 fM M = iteratedDeriv 2 g M := by
    dsimp [g]
    rw [rubel_scaled_iteratedDeriv_two hf M]
    exact (hrep M (le_of_lt hM)).2.2
  rw [hfMM, hddfMM]
  refine ⟨hgM_pos, fun η hη ↦ ?_⟩
  have hfMη : fM η = g η := (hrep η hη.1).1
  rw [hfMη]
  calc
    |f η - g η| ≤ M * (lam ^ 2 - 1) := hmid η hη
    _ ≤ M * (c₀⁻¹ * iteratedDeriv 2 g M * (g M)⁻¹) :=
        mul_le_mul_of_nonneg_left htail (le_of_lt hM)
    _ = c₀⁻¹ * M * iteratedDeriv 2 g M * (g M)⁻¹ := by ring

/-- Teorema 1 specialized to `c₀ = 1` (Rubel normalization, Eq. (18)):
`|f(η) - f_M(η)| ≤ M f_M''(M) [f_M(M)]⁻¹` for all `η ∈ [0, M]`. -/
theorem rubel_error_estimate_rubel_norm {M : ℝ} {f fM : ℝ → ℝ}
    (hM : 0 < M)
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE 1 f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend_deriv : Tendsto (deriv f) atTop (nhds 1))
    (hfM : IsRubelTruncatedBVPSolution 1 M fM) :
    0 < fM M ∧
      ∀ η ∈ Set.Icc 0 M, |f η - fM η| ≤ M * iteratedDeriv 2 fM M * (fM M)⁻¹ := by
  obtain ⟨hpos, hbound⟩ :=
    rubel_error_estimate zero_lt_one hM hf hode hf0 hdf0 hconvex htend_deriv hfM
  refine ⟨hpos, fun η hη ↦ ?_⟩
  simpa using hbound η hη

/-- Teorema 1 specialized to `c₀ = 1 / 2` (standard Blasius normalization, Eq. (5)):
`|f(η) - f_M(η)| ≤ 2 M f_M''(M) [f_M(M)]⁻¹` for all `η ∈ [0, M]`. -/
theorem rubel_error_estimate_blasius_norm {M : ℝ} {f fM : ℝ → ℝ}
    (hM : 0 < M)
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE (1 / 2) f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0)
    (hconvex : ∀ η, 0 < η → 0 < iteratedDeriv 2 f η)
    (htend_deriv : Tendsto (deriv f) atTop (nhds 1))
    (hfM : IsRubelTruncatedBVPSolution (1 / 2) M fM) :
    0 < fM M ∧
      ∀ η ∈ Set.Icc 0 M, |f η - fM η| ≤ 2 * M * iteratedDeriv 2 fM M * (fM M)⁻¹ := by
  obtain ⟨hpos, hbound⟩ :=
    rubel_error_estimate (by norm_num : (0 : ℝ) < 1 / 2) hM hf hode hf0 hdf0 hconvex
      htend_deriv hfM
  refine ⟨hpos, fun η hη ↦ ?_⟩
  have h := hbound η hη
  norm_num at h
  exact h

end TailBoundAndTheorem1

section DiscrepancyCounterexample

/-- Counterexample showing that rescaling a solution `f` of the `c₀ = 1 / 2` Blasius equation
(Eq. (5)) via `g(η) = λ f(λ η)` does not satisfy the `c₀ = 1` equation printed in Eq. (18):
at any `η > 0` where `f(λ η) > 0` and `f''(λ η) > 0`,
`g'''(η) + 1 · g(η) g''(η) = (1 / 2) λ⁴ f(λ η) f''(λ η) > 0`, so `¬ IsBlasiusODE 1 g`. -/
theorem erratum_p7_ode_mismatch_counterexample {lam η : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hode : IsBlasiusODE (1 / 2) f)
    (hlam : 0 < lam) (hη : 0 < η)
    (hf_pos : 0 < f (lam * η)) (hdd_pos : 0 < iteratedDeriv 2 f (lam * η)) :
    let g : ℝ → ℝ := fun t ↦ lam * f (lam * t)
    (iteratedDeriv 3 g η + 1 * g η * iteratedDeriv 2 g η =
        (1 / 2) * lam ^ 4 * f (lam * η) * iteratedDeriv 2 f (lam * η) ∧
      0 < iteratedDeriv 3 g η + 1 * g η * iteratedDeriv 2 g η) ∧
      ¬ IsBlasiusODE 1 g := by
  rw [isBlasiusODE_def] at hode
  intro g
  have hode_at :
      iteratedDeriv 3 f (lam * η) = -(1 / 2) * f (lam * η) * iteratedDeriv 2 f (lam * η) := by
    linarith [hode (lam * η) (mul_nonneg (le_of_lt hlam) (le_of_lt hη))]
  have hres :
      iteratedDeriv 3 g η + 1 * g η * iteratedDeriv 2 g η =
        (1 / 2) * lam ^ 4 * f (lam * η) * iteratedDeriv 2 f (lam * η) := by
    dsimp [g]
    rw [rubel_scaled_iteratedDeriv_three hf η, rubel_scaled_iteratedDeriv_two hf η, hode_at]
    ring
  have hpos : 0 < iteratedDeriv 3 g η + 1 * g η * iteratedDeriv 2 g η := by
    rw [hres]
    positivity
  refine ⟨⟨hres, hpos⟩, ?_⟩
  rw [isBlasiusODE_def]
  intro hode1
  linarith [hode1 η (le_of_lt hη)]

end DiscrepancyCounterexample

end Papers.arxiv_2003_07730
