module

/- Source paper attribution (adapted work):
   Adapted from: Dang Quang A, Dang Quang Long, "Existence results and iterative
   method for solving a fourth order nonlinear integro-differential equation",
   arXiv:2012.11351v1 (2020-12-21), https://arxiv.org/abs/2012.11351.
   Copyright (c) 2020 Dang Quang A, Dang Quang Long, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2012_11351.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Fourth-Order Nonlinear Navier Integro-Differential Equations: Discrete Analysis

Regularity of the continuous Picard iterates, $O(h^2)$ composite trapezoidal quadrature error
estimates for the Navier Green kernels and $C^2$ integral kernels, and $O(h^2)$ grid error
estimates for the discrete iterative method of `arXiv:2012.11351v1`
(`Paper2toArchive.tex`, Section 3).

## Main declarations

* `Papers.arxiv_2012_11351.contDiffOn_parametric_integral_Icc`: closed-square $C^2$ parametric
  differentiation for $x \mapsto \int_0^1 k(x, t)\,u(t)\,dt$ on `[0, 1]`.
* `Papers.arxiv_2012_11351.prop1_iter_regularity`: `Proposition 3.2` — inductive regularity
  $\varphi_m, z_m \in C^2[0,1]$, $u_m \in C^6[0,1]$, $v_m \in C^5[0,1]$, and uniform bound
  $|\varphi_m| \le M$.
* `Papers.arxiv_2012_11351.prop2_green_trapezoidal_error`: `Proposition 3.3` — uniform
  $O(N^{-2})$ composite trapezoidal quadrature error for `ODE.navierGreenOp` and
  `ODE.navierGreenDerivOp`.
* `Papers.arxiv_2012_11351.kernel_trapezoidal_error`: uniform $O(N^{-2})$ composite trapezoidal
  quadrature error for smooth integral kernels $k(x_i, \cdot)\,u(\cdot)$ over `[0, 1]`.
* `Papers.arxiv_2012_11351.prop3_discIter_error`: `Proposition 3.4` — $O(N^{-2})$ grid error
  estimates for `Papers.arxiv_2012_11351.discIterPhi`, `Papers.arxiv_2012_11351.discIterU`,
  `Papers.arxiv_2012_11351.discIterV`, `Papers.arxiv_2012_11351.discIterZ` alongside domain
  containment in `Papers.arxiv_2012_11351.navierIDEDom M (Papers.arxiv_2012_11351.kernelL1Sup k)`
  for sufficiently fine grids.

## Source correspondence

`Paper2toArchive.tex` (Section 3):
* Proposition 3.2 (lines 337–340): `Papers.arxiv_2012_11351.prop1_iter_regularity`.
* Proposition 3.3 (Eq. (22), lines 362–369):
  `Papers.arxiv_2012_11351.prop2_green_trapezoidal_error`.
* Proposition 3.4 (Eq. (23)–Eq. (24), lines 377–388):
  `Papers.arxiv_2012_11351.prop3_discIter_error`.
* Supporting regularity and quadrature lemmas:
  `Papers.arxiv_2012_11351.contDiffOn_parametric_integral_Icc`,
  `Papers.arxiv_2012_11351.kernel_trapezoidal_error`.

## Formalization notes

* In the proof of Proposition 3.3 (line 371), the intervals of piecewise polynomial smoothness
  are printed as $[0, t_j]$ and $[t_j, 1]$ rather than $[0, x_i]$ and $[x_i, 1]$.
* In Proposition 3.2 (lines 337–340) and Proposition 3.4 (lines 377–388), keeping iterates inside
  $\mathcal{D}_M$ uses the Theorem 2.2 bound $|f| \le M$ and same-$x$ Lipschitz condition on
  $\mathcal{D}_M$, and the discrete integral term $Z_m(x_i)$ satisfies
  $|Z_m(x_i)| \le \frac{5}{384} M_2 M$ for sufficiently large grid size $N \ge N_0(m)$. Also in
  the proof of Proposition 3.4, line 423 prints Proposition 3.4 instead of
  Proposition 3.3 and line 435 prints $z_{k+1}$ instead of $z_{m+1}$.
-/

public section

open Filter MeasureTheory ODE Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2012_11351

/-! ### 1. Parametric $C^2$ Differentiation on `[0, 1] × [0, 1]` -/

section ParametricDiff

private noncomputable def partialDir (v : ℝ × ℝ) (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (x, t) v

private lemma uniqueDiffOn_unitSquare :
    UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

private lemma partialDir_contDiffOn {n : ℕ} {v : ℝ × ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ n (Function.uncurry (partialDir v g)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hfd : ContDiffOn ℝ n
      (fderivWithin ℝ (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hg.fderivWithin uniqueDiffOn_unitSquare (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hfd

private lemma partialDir_x_hasDerivWithinAt {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r ↦ g r t) (partialDir (1, 0) g s t) (Icc (0 : ℝ) 1) s := by
  have hfd : HasFDerivWithinAt (Function.uncurry g)
      (fderivWithin ℝ (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (s, t))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (s, t) :=
    (hg.differentiableOn one_ne_zero (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, t)) (1, 0) (Icc (0 : ℝ) 1) s :=
    (hasDerivWithinAt_id s (Icc 0 1)).prodMk (hasDerivWithinAt_const s (Icc 0 1) t)
  have hmaps : MapsTo (fun r : ℝ ↦ (r, t)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hr ↦ ⟨hr, ht⟩
  exact hfd.comp_hasDerivWithinAt s hline hmaps

private lemma partialDir_t_hasDerivWithinAt {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r ↦ g x r) (partialDir (0, 1) g x t) (Icc (0 : ℝ) 1) t := by
  have hfd : HasFDerivWithinAt (Function.uncurry g)
      (fderivWithin ℝ (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (x, t))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (x, t) :=
    (hg.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun r : ℝ ↦ (x, r)) (0, 1) (Icc (0 : ℝ) 1) t :=
    (hasDerivWithinAt_const t (Icc 0 1) x).prodMk (hasDerivWithinAt_id t (Icc 0 1))
  have hmaps : MapsTo (fun r : ℝ ↦ (x, r)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hr ↦ ⟨hx, hr⟩
  exact hfd.comp_hasDerivWithinAt t hline hmaps

private lemma continuousOn_slice_mul {g : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ g x t * u t) (Icc (0 : ℝ) 1) :=
  (hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hx, ht⟩).mul hu

private lemma continuousOn_integral_mul_Icc {g : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, g x t * u t) (Icc (0 : ℝ) 1) := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨t₀, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn hne hu.abs
  let M : ℝ := |u t₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (M + 1))) (by positivity)
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ ?_⟩
  have hint_y : IntervalIntegrable (fun t ↦ g y t * u t) volume 0 1 :=
    (continuousOn_slice_mul hg hu hy).intervalIntegrable_of_Icc (zero_le_one (α := ℝ))
  have hint_x : IntervalIntegrable (fun t ↦ g x t * u t) volume 0 1 :=
    (continuousOn_slice_mul hg hu hx).intervalIntegrable_of_Icc (zero_le_one (α := ℝ))
  have hsub_eq : (∫ t in (0 : ℝ)..1, g y t * u t) - ∫ t in (0 : ℝ)..1, g x t * u t =
      ∫ t in (0 : ℝ)..1, (g y t - g x t) * u t := by
    rw [← intervalIntegral.integral_sub hint_y hint_x]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [Real.dist_eq, hsub_eq]
  have hbd : ∀ t ∈ Ι (0 : ℝ) 1, ‖(g y t - g x t) * u t‖ ≤ ε / 2 := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)
    have hprod : dist (y, t) (x, t) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxy
    have hdg : |g y t - g x t| ≤ ε / (2 * (M + 1)) :=
      (hδ (y, t) ⟨hy, ht_icc⟩ (x, t) ⟨hx, ht_icc⟩ hprod).le
    rw [Real.norm_eq_abs, abs_mul]
    calc |g y t - g x t| * |u t|
        ≤ (ε / (2 * (M + 1))) * M := mul_le_mul hdg (hu_max ht_icc) (abs_nonneg _) (by positivity)
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [hM_nn, hε]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
  linarith

private lemma sub_eq_integral_partialDir_x {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ s in x..y, partialDir (1, 0) g s t = g y t - g x t := by
  have hsub : uIcc x y ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx hy
  have hcont : ContinuousOn (fun r ↦ g r t) (uIcc x y) :=
    hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hr ↦ ⟨hsub hr, ht⟩
  have hderiv : ∀ s ∈ Ioo (min x y) (max x y),
      HasDerivWithinAt (fun r ↦ g r t) (partialDir (1, 0) g s t) (Ioi s) s := fun s hs ↦ by
    have hs_ioo : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_min hx.1 hy.1) hs.1, lt_of_lt_of_le hs.2 (max_le hx.2 hy.2)⟩
    exact ((partialDir_x_hasDerivWithinAt hg (Ioo_subset_Icc_self hs_ioo) ht).hasDerivAt
      (Icc_mem_nhds hs_ioo.1 hs_ioo.2)).hasDerivWithinAt
  have hg1_cont : ContinuousOn (fun r ↦ partialDir (1, 0) g r t) (uIcc x y) :=
    (partialDir_contDiffOn (n := 0) hg).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hr ↦ ⟨hsub hr, ht⟩
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hg1_cont.intervalIntegrable

private lemma hasDerivWithinAt_integral_Icc_of_contDiffOn {g : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∫ t in (0 : ℝ)..1, g y t * u t)
      (∫ t in (0 : ℝ)..1, partialDir (1, 0) g x t * u t) (Icc (0 : ℝ) 1) x := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨t₀, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn hne hu.abs
  let M : ℝ := |u t₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hg1_cont : ContinuousOn (Function.uncurry (partialDir (1, 0) g))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (partialDir_contDiffOn (n := 0) hg).continuousOn
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg1_cont
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simpa using hε
  have hyx_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
  have hint_y : IntervalIntegrable (fun t ↦ g y t * u t) volume 0 1 :=
    (continuousOn_slice_mul hg.continuousOn hu hy).intervalIntegrable_of_Icc (zero_le_one (α := ℝ))
  have hint_x : IntervalIntegrable (fun t ↦ g x t * u t) volume 0 1 :=
    (continuousOn_slice_mul hg.continuousOn hu hx).intervalIntegrable_of_Icc (zero_le_one (α := ℝ))
  have hint_d : IntervalIntegrable (fun t ↦ partialDir (1, 0) g x t * u t) volume 0 1 :=
    (continuousOn_slice_mul hg1_cont hu hx).intervalIntegrable_of_Icc (zero_le_one (α := ℝ))
  have hrem_eq : (∫ t in (0 : ℝ)..1, g y t * u t) - (∫ t in (0 : ℝ)..1, g x t * u t) -
      (y - x) • ∫ t in (0 : ℝ)..1, partialDir (1, 0) g x t * u t =
      ∫ t in (0 : ℝ)..1, (g y t - g x t - (y - x) * partialDir (1, 0) g x t) * u t := by
    rw [smul_eq_mul, ← intervalIntegral.integral_sub hint_y hint_x,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_y.sub hint_x) (hint_d.const_mul (y - x))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hrem_bd : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖(g y t - g x t - (y - x) * partialDir (1, 0) g x t) * u t‖ ≤ η * M * |y - x| := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)
    have hsub_icc : uIcc x y ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx hy
    have hs_int : IntervalIntegrable (fun s ↦ partialDir (1, 0) g s t) volume x y :=
      (hg1_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hsub_icc hs, ht_icc⟩).intervalIntegrable
    have hdiff_eq : g y t - g x t - (y - x) * partialDir (1, 0) g x t =
        ∫ s in x..y, (partialDir (1, 0) g s t - partialDir (1, 0) g x t) := by
      rw [← sub_eq_integral_partialDir_x hg hx hy ht_icc,
        intervalIntegral.integral_sub hs_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have hs_bd : ∀ s ∈ Ι x y, ‖partialDir (1, 0) g s t - partialDir (1, 0) g x t‖ ≤ η := by
      intro s hs
      have hs_uicc : s ∈ uIcc x y := uIoc_subset_uIcc hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := hsub_icc hs_uicc
      have hs_dist : |s - x| ≤ |y - x| := by
        rcases le_total x y with hle | hle
        · rw [uIcc_of_le hle] at hs_uicc
          rw [abs_of_nonneg (sub_nonneg.mpr hs_uicc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs_uicc.2]
        · rw [uIcc_of_ge hle] at hs_uicc
          rw [abs_sub_comm s x, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hs_uicc.2),
            abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs_uicc.1]
      have hprod : dist (s, t) (x, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact hs_dist.trans_lt (by simpa [Real.dist_eq] using hxy)
      exact (hδ (s, t) ⟨hs_icc, ht_icc⟩ (x, t) ⟨hx, ht_icc⟩ hprod).le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hs_bd
    rw [← hdiff_eq, Real.norm_eq_abs] at hint_bd
    rw [Real.norm_eq_abs, abs_mul]
    calc |g y t - g x t - (y - x) * partialDir (1, 0) g x t| * |u t|
        ≤ (η * |y - x|) * M := mul_le_mul hint_bd (hu_max ht_icc) (abs_nonneg _) (by positivity)
      _ = η * M * |y - x| := by ring
  have hnorm_rem := intervalIntegral.norm_integral_le_of_norm_le_const hrem_bd
  rw [← hrem_eq, sub_zero, abs_one, mul_one] at hnorm_rem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  calc |y - x|⁻¹ * ‖(∫ t in (0 : ℝ)..1, g y t * u t) - (∫ t in (0 : ℝ)..1, g x t * u t) -
        (y - x) • ∫ t in (0 : ℝ)..1, partialDir (1, 0) g x t * u t‖
      ≤ |y - x|⁻¹ * (η * M * |y - x|) := mul_le_mul_of_nonneg_left hnorm_rem (by positivity)
    _ = η * M := by rw [mul_comm (η * M), ← mul_assoc, inv_mul_cancel₀ hyx_pos.ne', one_mul]
    _ ≤ ε / 2 := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hM_nn, hε]
    _ < ε := by linarith

/-- Closed-square parametric $C^2$ differentiation: if `k` is $C^2$ on `[0, 1] × [0, 1]` and `u`
is continuous on `[0, 1]`, then `x ↦ ∫ t in 0..1, k x t * u t` is $C^2$ on `[0, 1]`. -/
theorem contDiffOn_parametric_integral_Icc {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hk : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun x ↦ ∫ t in (0 : ℝ)..1, k x t * u t) (Icc (0 : ℝ) 1) := by
  let hud := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  let k₁ := partialDir (1, 0) k
  let k₂ := partialDir (1, 0) k₁
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, k x t * u t
  let F₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, k₁ x t * u t
  let F₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, k₂ x t * u t
  have hk₁ : ContDiffOn ℝ 1 (Function.uncurry k₁) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    partialDir_contDiffOn (n := 1) hk
  have hk₂ : ContinuousOn (Function.uncurry k₂) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (partialDir_contDiffOn (n := 0) hk₁).continuousOn
  have hF_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F₁ x) (Icc (0 : ℝ) 1) x :=
    fun _ hx ↦ hasDerivWithinAt_integral_Icc_of_contDiffOn (hk.of_le (by norm_num)) hu hx
  have hF₁_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F₁ (F₂ x) (Icc (0 : ℝ) 1) x :=
    fun _ hx ↦ hasDerivWithinAt_integral_Icc_of_contDiffOn hk₁ hu hx
  have hF₁_cd : ContDiffOn ℝ 1 F₁ (Icc (0 : ℝ) 1) := by
    rw [contDiffOn_one_iff_derivWithin hud]
    refine ⟨fun x hx ↦ (hF₁_deriv x hx).differentiableWithinAt,
      (continuousOn_integral_mul_Icc hk₂ hu).congr fun x hx ↦ ?_⟩
    exact (hF₁_deriv x hx).derivWithin (hud x hx)
  rw [show (2 : ℕ∞ω) = 1 + 1 from by norm_num, contDiffOn_succ_iff_derivWithin hud]
  refine ⟨fun x hx ↦ (hF_deriv x hx).differentiableWithinAt, fun htop ↦ by simp at htop,
    hF₁_cd.congr fun x hx ↦ (hF_deriv x hx).derivWithin (hud x hx)⟩

end ParametricDiff

/-! ### 2. Regularity of Continuous Iterations (Proposition 1) -/

section Proposition1

/-- **Proposition 3.2**: under $C^2$ regularity of `f` on
`navierIDEDom M (kernelL1Sup k)` with `|f| ≤ M` and $C^2$ regularity of `k` on
`[0, 1] × [0, 1]`, every continuous Picard iterate satisfies
`φₘ ∈ C^2([0, 1])`, `|φₘ| ≤ M`, `uₘ ∈ C^6([0, 1])`, `vₘ ∈ C^5([0, 1])`, and
`zₘ ∈ C^2([0, 1])`. -/
theorem prop1_iter_regularity {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (m : ℕ) :
    ContDiffOn ℝ 2 (contIterPhi f k m) (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |contIterPhi f k m x| ≤ M) ∧
      ContDiffOn ℝ 6 (contIterU f k m) (Icc 0 1) ∧
      ContDiffOn ℝ 5 (contIterV f k m) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterZ f k m) (Icc 0 1) := by
  have lift_uvz : ∀ n : ℕ, ContDiffOn ℝ 2 (contIterPhi f k n) (Icc 0 1) →
      ContDiffOn ℝ 6 (contIterU f k n) (Icc 0 1) ∧
      ContDiffOn ℝ 5 (contIterV f k n) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (contIterZ f k n) (Icc 0 1) := by
    intro n hφ_c2
    have hu_c6 : ContDiffOn ℝ 6 (contIterU f k n) (Icc 0 1) := by
      have h := contDiffOn_navierGreenOp 2 hφ_c2
      rw [show contIterU f k n = navierGreenOp (contIterPhi f k n) from
        funext (contIterU_def f k n)]
      exact h
    have hv_c5 : ContDiffOn ℝ 5 (contIterV f k n) (Icc 0 1) := by
      have h := contDiffOn_navierGreenDerivOp 2 hφ_c2
      rw [show contIterV f k n = navierGreenDerivOp (contIterPhi f k n) from
        funext (contIterV_def f k n)]
      exact h
    have hz_c2 : ContDiffOn ℝ 2 (contIterZ f k n) (Icc 0 1) := by
      rw [show contIterZ f k n = fun x ↦ ∫ t in (0 : ℝ)..1, k x t * contIterU f k n t from
        funext (contIterZ_def f k n)]
      exact contDiffOn_parametric_integral_Icc hk_c2 hu_c6.continuousOn
    exact ⟨hu_c6, hv_c5, hz_c2⟩
  induction m with
  | zero =>
    have hmem0 : ∀ x ∈ Icc (0 : ℝ) 1, (x, 0, 0, 0) ∈ navierIDEDom M (kernelL1Sup k) := by
      intro x hx
      rw [mem_navierIDEDom_iff]
      refine ⟨hx.1, hx.2, ?_, ?_, ?_⟩
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (kernelL1Sup_nonneg k)) hM
    have hmap0 : ContDiffOn ℝ 2 (fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ), (0 : ℝ))) (Icc 0 1) :=
      contDiffOn_id.prodMk (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_const))
    have hφ0_c2 : ContDiffOn ℝ 2 (contIterPhi f k 0) (Icc 0 1) := by
      rw [show contIterPhi f k 0 = fun x ↦ f x 0 0 0 from funext (contIterPhi_zero f k)]
      exact hf_c2.comp hmap0 hmem0
    have hφ0_bd : ∀ x ∈ Icc (0 : ℝ) 1, |contIterPhi f k 0 x| ≤ M := fun x hx ↦ by
      rw [contIterPhi_zero]; exact hf_bound (x, 0, 0, 0) (hmem0 x hx)
    exact ⟨hφ0_c2, hφ0_bd, lift_uvz 0 hφ0_c2⟩
  | succ m ih =>
    obtain ⟨hφ_c2, hφ_bd, hu_c6, hv_c5, hz_c2⟩ := ih
    have hmem : ∀ x ∈ Icc (0 : ℝ) 1,
        (x, contIterU f k m x, contIterV f k m x, contIterZ f k m x) ∈
          navierIDEDom M (kernelL1Sup k) := fun x hx ↦ by
      rw [contIterU_def, contIterV_def, contIterZ_def]
      simpa only [contIterU_def] using
        navierGreenOp_mem_navierIDEDom hk_c2.continuousOn hφ_c2.continuousOn hφ_bd hx
    have hmap : ContDiffOn ℝ 2
        (fun x ↦ (x, contIterU f k m x, contIterV f k m x, contIterZ f k m x)) (Icc 0 1) :=
      contDiffOn_id.prodMk ((hu_c6.of_le (by norm_num)).prodMk
        ((hv_c5.of_le (by norm_num)).prodMk hz_c2))
    have hφ1_c2 : ContDiffOn ℝ 2 (contIterPhi f k (m + 1)) (Icc 0 1) := by
      rw [show contIterPhi f k (m + 1) =
          fun x ↦ f x (contIterU f k m x) (contIterV f k m x) (contIterZ f k m x) from
        funext (contIterPhi_succ f k m)]
      exact hf_c2.comp hmap hmem
    have hφ1_bd : ∀ x ∈ Icc (0 : ℝ) 1, |contIterPhi f k (m + 1) x| ≤ M := fun x hx ↦ by
      rw [contIterPhi_succ]; exact hf_bound _ (hmem x hx)
    exact ⟨hφ1_c2, hφ1_bd, lift_uvz (m + 1) hφ1_c2⟩

end Proposition1

/-! ### 3. Composite Trapezoidal Error for Green and Kernel Operators (Proposition 2) -/

section QuadratureError

/-- **Proposition 3.3** (Eq. (22)): for every $\varphi \in C^2([0, 1])$, the composite
trapezoidal quadrature errors for both `ODE.navierGreenOp` and `ODE.navierGreenDerivOp` at
all grid nodes `gridNode N i` are uniformly $O(N^{-2})$. -/
theorem prop2_green_trapezoidal_error {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) :
    ∃ C ≥ 0, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
      |navierGreenOp φ (gridNode N i) -
          ∑ j ∈ Finset.range (N + 1),
            (1 / (N : ℝ)) * trapWeight N j * navierGreen0 (gridNode N i) (gridNode N j) *
              φ (gridNode N j)| ≤ C / (N : ℝ) ^ 2 ∧
        |navierGreenDerivOp φ (gridNode N i) -
          ∑ j ∈ Finset.range (N + 1),
            (1 / (N : ℝ)) * trapWeight N j * navierGreen1 (gridNode N i) (gridNode N j) *
              φ (gridNode N j)| ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, h0⟩ := abs_integral_sub_compositeTrapezoidal_navierGreen0_le hφ
  obtain ⟨C₁, hC₁, h1⟩ := abs_integral_sub_compositeTrapezoidal_navierGreen1_le hφ
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), fun N hN i hi ↦ ?_⟩
  have hsum0 : ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen0 (gridNode N i) (gridNode N j) *
        φ (gridNode N j) =
      intervalIntegral.compositeTrapezoidal
        (fun s ↦ navierGreen0 (gridNode N i) s * φ s) 0 1 N := by
    rw [← sum_trapWeight_eq_compositeTrapezoidal _ hN]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  have hsum1 : ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen1 (gridNode N i) (gridNode N j) *
        φ (gridNode N j) =
      intervalIntegral.compositeTrapezoidal
        (fun s ↦ navierGreen1 (gridNode N i) s * φ s) 0 1 N := by
    rw [← sum_trapWeight_eq_compositeTrapezoidal _ hN]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [hsum0, hsum1, gridNode_def]
  exact ⟨(h0 hN hi).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    (h1 hN hi).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

private lemma hasDerivAt_poly2 {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2) (hf' : f' = a₁ + 2 * a₂ * s) :
    HasDerivAt f f' s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s :=
    ((hasDerivAt_const s a₁).fun_mul (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 := (hasDerivAt_const s a₂).fun_mul (hasDerivAt_pow 2 s)
  convert ((hasDerivAt_const s a₀).fun_add h1).fun_add h2 using 1
  · exact funext hf
  · rw [hf']; ring

private lemma hasDerivAt_paste_Icc {g g' p₀ p₀' p₁ p₁' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s)
    (hp₀ : ∀ s, HasDerivAt p₀ (p₀' s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₁' s) s)
    (h0 : p₀ 0 = g 0) (h0' : p₀' 0 = g' 0) (h1 : p₁ 1 = g 1) (h1' : p₁' 1 = g' 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t) (g' s) s := by
  let G : ℝ → ℝ := fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t
  have hM : EqOn G g (Icc 0 1) := fun t ht ↦ by
    simp only [G, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  have hL : EqOn G p₀ (Iic 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [G, lt_self_iff_false, ↓reduceIte, zero_le_one, h0]
    · simp only [G, ite_eq_left hlt]
  have hR : EqOn G p₁ (Ici 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [G, show ¬(1 : ℝ) < 0 by norm_num, ↓reduceIte, le_refl, h1]
    · simp only [G, show ¬t < 0 by linarith, ↓reduceIte, ite_eq_right (not_le.mpr hlt)]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hIic1 : (Iic (0 : ℝ) ∪ Icc 0 1) = Iic 1 := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨by rintro (h | ⟨_, h⟩) <;> linarith,
        fun h ↦ by rcases le_total t 0 with h0 | h0; exacts [Or.inl h0, Or.inr ⟨h0, h⟩]⟩
    have hU := (h0' ▸ (hp₀ 0).hasDerivWithinAt.congr_of_mem hL self_mem_Iic).union
      ((hg 0 (left_mem_Icc.mpr zero_le_one)).congr_of_mem hM (left_mem_Icc.mpr zero_le_one))
    rw [hIic1] at hU; exact hU.hasDerivAt (Iic_mem_nhds zero_lt_one)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have hIci0 : (Icc (0 : ℝ) 1 ∪ Ici 1) = Ici 0 := by
        ext t; simp only [mem_union, mem_Icc, mem_Ici]
        exact ⟨by rintro (⟨h, _⟩ | h) <;> linarith,
          fun h ↦ by rcases le_total t 1 with h1 | h1; exacts [Or.inl ⟨h, h1⟩, Or.inr h1]⟩
      have hU := ((hg 1 (right_mem_Icc.mpr zero_le_one)).congr_of_mem hM
        (right_mem_Icc.mpr zero_le_one)).union
        (h1' ▸ (hp₁ 1).hasDerivWithinAt.congr_of_mem hR self_mem_Ici)
      rw [hIci0] at hU; exact hU.hasDerivAt (Ici_mem_nhds zero_lt_one)
    · exact ((hg s hs).congr_of_mem hM hs).hasDerivAt (Icc_mem_nhds hs0 hs1)

private lemma exists_c2_extend_of_hasDerivWithinAt {g g' g'' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc (0 : ℝ) 1) s)
    (hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' s) (Icc (0 : ℝ) 1) s)
    (hg'' : ContinuousOn g'' (Icc (0 : ℝ) 1)) :
    ∃ ge ge' ge'' : ℝ → ℝ, EqOn ge g (Icc 0 1) ∧ EqOn ge'' g'' (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ge (ge' s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ge' (ge'' s) s) ∧
      ContinuousOn ge'' (Icc 0 1) := by
  let p₀ : ℝ → ℝ := fun t ↦ g 0 + g' 0 * t + (g'' 0 / 2) * t ^ 2
  let p₀' : ℝ → ℝ := fun t ↦ g' 0 + g'' 0 * t
  let p₁ : ℝ → ℝ := fun t ↦ g 1 + g' 1 * (t - 1) + (g'' 1 / 2) * (t - 1) ^ 2
  let p₁' : ℝ → ℝ := fun t ↦ g' 1 + g'' 1 * (t - 1)
  let ge : ℝ → ℝ := fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t
  let ge' : ℝ → ℝ := fun t ↦ if t < 0 then p₀' t else if t ≤ 1 then g' t else p₁' t
  let ge'' : ℝ → ℝ := fun t ↦ if t < 0 then g'' 0 else if t ≤ 1 then g'' t else g'' 1
  have he0 : EqOn ge g (Icc 0 1) := fun s hs ↦ by
    simp only [ge, ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have he1 : EqOn ge' g' (Icc 0 1) := fun s hs ↦ by
    simp only [ge', ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have he2 : EqOn ge'' g'' (Icc 0 1) := fun s hs ↦ by
    simp only [ge'', ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  refine ⟨ge, ge', ge'', he0, he2, fun s hs ↦ ?_, fun s hs ↦ ?_, hg''.congr he2⟩
  · rw [he1 hs]
    exact hasDerivAt_paste_Icc (p₀ := p₀) (p₀' := p₀') (p₁ := p₁) (p₁' := p₁') hg
      (fun t ↦ hasDerivAt_poly2 (g 0) (g' 0) (g'' 0 / 2) t
        (fun _ ↦ rfl) (by dsimp only [p₀']; ring))
      (fun t ↦ hasDerivAt_poly2 (g 1 - g' 1 + g'' 1 / 2) (g' 1 - g'' 1) (g'' 1 / 2) t
        (fun _ ↦ by dsimp only [p₁]; ring) (by dsimp only [p₁']; ring))
      (by simp [p₀]) (by simp [p₀']) (by simp [p₁]) (by simp [p₁']) hs
  · rw [he2 hs]
    exact hasDerivAt_paste_Icc (p₀ := p₀') (p₀' := fun _ ↦ g'' 0)
      (p₁ := p₁') (p₁' := fun _ ↦ g'' 1) hg'
      (fun t ↦ hasDerivAt_poly2 (g' 0) (g'' 0) 0 t
        (fun _ ↦ by dsimp only [p₀']; ring) (by ring))
      (fun t ↦ hasDerivAt_poly2 (g' 1 - g'' 1) (g'' 1) 0 t
        (fun _ ↦ by dsimp only [p₁']; ring) (by ring))
      (by simp [p₀']) rfl (by simp [p₁']) rfl hs

private lemma exists_abs_bound_on_unitSquare {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ B ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g x t| ≤ B := by
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hg.abs
  exact ⟨|g p.1 p.2|, abs_nonneg _, fun x hx t ht ↦
    show |Function.uncurry g (x, t)| ≤ |Function.uncurry g p| from hp ⟨hx, ht⟩⟩

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature error for `∫ t in 0..1, k xᵢ t * u t`
when `k` is $C^2$ on `[0, 1] × [0, 1]` and `u` is $C^2$ on `[0, 1]`. -/
theorem kernel_trapezoidal_error {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 1)) :
    ∃ C ≥ 0, ∀ N : ℕ, 0 < N → ∀ i ≤ N,
      |(∫ t in (0 : ℝ)..1, k (gridNode N i) t * u t) -
          ∑ j ∈ Finset.range (N + 1),
            (1 / (N : ℝ)) * trapWeight N j * k (gridNode N i) (gridNode N j) *
              u (gridNode N j)| ≤ C / (N : ℝ) ^ 2 := by
  let hud := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  let k₁ := partialDir (0, 1) k
  let k₂ := partialDir (0, 1) k₁
  have hk₁_c1 : ContDiffOn ℝ 1 (Function.uncurry k₁) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    partialDir_contDiffOn (n := 1) hk_c2
  have hk₂_cont : ContinuousOn (Function.uncurry k₂) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (partialDir_contDiffOn (n := 0) hk₁_c1).continuousOn
  obtain ⟨K₀, hK₀, hk₀_bd⟩ := exists_abs_bound_on_unitSquare hk_c2.continuousOn
  obtain ⟨K₁, hK₁, hk₁_bd⟩ := exists_abs_bound_on_unitSquare hk₁_c1.continuousOn
  obtain ⟨K₂, hK₂, hk₂_bd⟩ := exists_abs_bound_on_unitSquare hk₂_cont
  let u₁ := derivWithin u (Icc (0 : ℝ) 1)
  let u₂ := iteratedDerivWithin 2 u (Icc (0 : ℝ) 1)
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hu₁_cont : ContinuousOn u₁ (Icc (0 : ℝ) 1) :=
    hu_c2.continuousOn_derivWithin hud (by norm_num)
  have hu₂_cont : ContinuousOn u₂ (Icc (0 : ℝ) 1) :=
    hu_c2.continuousOn_iteratedDerivWithin le_rfl hud
  obtain ⟨s₀, _, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hu_c2.continuousOn.abs
  obtain ⟨s₁, _, hu₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hu₁_cont.abs
  obtain ⟨s₂, _, hu₂_max⟩ := isCompact_Icc.exists_isMaxOn hne hu₂_cont.abs
  let U₀ := |u s₀|
  let U₁ := |u₁ s₁|
  let U₂ := |u₂ s₂|
  let M : ℝ := K₂ * U₀ + 2 * K₁ * U₁ + K₀ * U₂
  have hM_nn : 0 ≤ M := by
    have hu0 : 0 ≤ U₀ := abs_nonneg _
    have hu1 : 0 ≤ U₁ := abs_nonneg _
    have hu2 : 0 ≤ U₂ := abs_nonneg _
    positivity
  refine ⟨M / 12, by positivity, fun N hN i hi ↦ ?_⟩
  let x : ℝ := gridNode N i
  have hx : x ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN hi
  let g : ℝ → ℝ := fun t ↦ k x t * u t
  let g' : ℝ → ℝ := fun t ↦ k₁ x t * u t + k x t * u₁ t
  let g'' : ℝ → ℝ := fun t ↦ k₂ x t * u t + 2 * k₁ x t * u₁ t + k x t * u₂ t
  have hk_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (k x) (k₁ x t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ partialDir_t_hasDerivWithinAt (hk_c2.of_le (by norm_num)) hx ht
  have hk1_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (k₁ x) (k₂ x t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ partialDir_t_hasDerivWithinAt hk₁_c1 hx ht
  have hu_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u₁ t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ (hu_c2.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hu1_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₁ (u₂ t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have hdw := ((hu_c2.derivWithin hud (by norm_num)).differentiableOn
        one_ne_zero t ht).hasDerivWithinAt
      have heq : derivWithin u₁ (Icc (0 : ℝ) 1) t = u₂ t := by
        dsimp only [u₁, u₂]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rwa [heq] at hdw
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := fun t ht ↦
    (hk_deriv t ht).fun_mul (hu_deriv t ht)
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      convert ((hk1_deriv t ht).fun_mul (hu_deriv t ht)).fun_add
        ((hk_deriv t ht).fun_mul (hu1_deriv t ht)) using 1
      dsimp only [g'']; ring
  have hslice_cont : ∀ {f : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      ContinuousOn (f x) (Icc (0 : ℝ) 1) := fun hf ↦
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hx, ht⟩
  have hg''_cont : ContinuousOn g'' (Icc (0 : ℝ) 1) :=
    (((hslice_cont hk₂_cont).mul hu_c2.continuousOn).add
      ((continuousOn_const.mul (hslice_cont hk₁_c1.continuousOn)).mul hu₁_cont)).add
      ((hslice_cont hk_c2.continuousOn).mul hu₂_cont)
  obtain ⟨ge, ge', ge'', hge0, hge2, hde, hde', hce''⟩ :=
    exists_c2_extend_of_hasDerivWithinAt hg_deriv hg'_deriv hg''_cont
  have hbound_ge'' : ∀ t ∈ Icc (0 : ℝ) 1, |ge'' t| ≤ M := fun t ht ↦ by
    rw [hge2 ht]
    have ha : |k₂ x t * u t| ≤ K₂ * U₀ := by
      rw [abs_mul]; exact mul_le_mul (hk₂_bd x hx t ht) (hu₀_max ht) (abs_nonneg _) hK₂
    have hb : |2 * k₁ x t * u₁ t| ≤ 2 * K₁ * U₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hk₁_bd x hx t ht) (by norm_num))
        (hu₁_max ht) (abs_nonneg _) (by positivity)
    have hc : |k x t * u₂ t| ≤ K₀ * U₂ := by
      rw [abs_mul]; exact mul_le_mul (hk₀_bd x hx t ht) (hu₂_max ht) (abs_nonneg _) hK₀
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)
  have hquad := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    (zero_le_one (α := ℝ)) hN hde hde' (hce''.intervalIntegrable_of_Icc zero_le_one) hbound_ge''
  have hint_eq : ∫ t in (0 : ℝ)..1, ge t = ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_congr fun _ ht ↦ hge0 (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
  have htrap_eq : intervalIntegral.compositeTrapezoidal ge 0 1 N =
      ∑ j ∈ Finset.range (N + 1),
        (1 / (N : ℝ)) * trapWeight N j * k x (gridNode N j) * u (gridNode N j) := by
    rw [← sum_trapWeight_eq_compositeTrapezoidal ge hN]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hge0 (gridNode_mem_Icc hN hj_le)]
    dsimp only [g]; ring
  rw [hint_eq, htrap_eq] at hquad
  exact hquad.trans_eq (by ring)

end QuadratureError

/-! ### 4. Discrete Iteration Error Estimates (Proposition 3) -/

section Proposition3

private lemma abs_sum_trapWeight_mul_le {N : ℕ} (hN : 0 < N) (K : ℝ → ℝ) (a : ℕ → ℝ)
    {B : ℝ} (ha : ∀ j ≤ N, |a j| ≤ B) :
    |∑ j ∈ Finset.range (N + 1),
        (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * a j| ≤
      B * intervalIntegral.compositeTrapezoidal (fun s ↦ |K s|) 0 1 N := by
  have hw_nn : ∀ j : ℕ, 0 ≤ trapWeight N j := fun j ↦ by
    rw [trapWeight_def]; split_ifs <;> norm_num
  have hsum_le : ∑ j ∈ Finset.range (N + 1),
      |(1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * a j| ≤
      B * ∑ j ∈ Finset.range (N + 1), (1 / (N : ℝ)) * trapWeight N j * |K (gridNode N j)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoeff_nn : 0 ≤ (1 / (N : ℝ)) * trapWeight N j :=
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) (hw_nn j)
    rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nn, mul_comm B]
    exact mul_le_mul_of_nonneg_left (ha j hj_le) (mul_nonneg hcoeff_nn (abs_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
  rw [sum_trapWeight_eq_compositeTrapezoidal (fun s ↦ |K s|) hN]

private lemma prop3_green_step {N : ℕ} (hN : 0 < N) {M Cφ Cq B : ℝ}
    (hM : 0 ≤ M) (hCφ : 0 ≤ Cφ)
    {K : ℝ → ℝ} {φc : ℝ → ℝ} {φd : ℕ → ℝ} {I disc_val : ℝ}
    (hdisc : disc_val = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * φd j)
    (hquad : |I - ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * φc (gridNode N j)| ≤ Cq / (N : ℝ) ^ 2)
    (hK : intervalIntegral.compositeTrapezoidal (fun s ↦ |K s|) 0 1 N ≤ B)
    (hφ_err : ∀ j ≤ N, |φd j - φc (gridNode N j)| ≤ Cφ / (N : ℝ) ^ 2)
    (hφ_bd : ∀ j ≤ N, |φd j| ≤ M) :
    |disc_val - I| ≤ (B * Cφ + Cq) / (N : ℝ) ^ 2 ∧ |disc_val| ≤ B * M := by
  have hsum_diff : disc_val - ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * φc (gridNode N j) =
      ∑ j ∈ Finset.range (N + 1),
        (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * (φd j - φc (gridNode N j)) := by
    rw [hdisc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr1 : |disc_val - ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * φc (gridNode N j)| ≤
      B * (Cφ / (N : ℝ) ^ 2) := by
    rw [hsum_diff]
    exact (abs_sum_trapWeight_mul_le hN K (fun j ↦ φd j - φc (gridNode N j)) hφ_err).trans
      (by rw [mul_comm (Cφ / (N : ℝ) ^ 2)]; exact mul_le_mul_of_nonneg_right hK (by positivity))
  have herr : |disc_val - I| ≤ (B * Cφ + Cq) / (N : ℝ) ^ 2 := by
    calc |disc_val - I|
        ≤ |disc_val - ∑ j ∈ Finset.range (N + 1),
            (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * φc (gridNode N j)| +
          |I - ∑ j ∈ Finset.range (N + 1),
            (1 / (N : ℝ)) * trapWeight N j * K (gridNode N j) * φc (gridNode N j)| := by
          rw [abs_sub_comm I]; exact abs_sub_le _ _ _
      _ ≤ B * (Cφ / (N : ℝ) ^ 2) + Cq / (N : ℝ) ^ 2 := add_le_add herr1 hquad
      _ = (B * Cφ + Cq) / (N : ℝ) ^ 2 := by ring
  have hbd : |disc_val| ≤ B * M := by
    rw [hdisc]
    exact (abs_sum_trapWeight_mul_le hN K φd hφ_bd).trans
      (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hK hM)
  exact ⟨herr, hbd⟩

private lemma prop3_step_UVZ {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M)
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (m : ℕ) {Cφ : ℝ} {Nφ : ℕ} (hCφ : 0 ≤ Cφ) (hNφ : 0 < Nφ)
    (hφ_ih : ∀ N ≥ Nφ, ∀ i ≤ N,
      |discIterPhi f k N m i - contIterPhi f k m (gridNode N i)| ≤ Cφ / (N : ℝ) ^ 2 ∧
      |discIterPhi f k N m i| ≤ M) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
      |discIterPhi f k N m i - contIterPhi f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterU f k N m i - contIterU f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterV f k N m i - contIterV f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterZ f k N m i - contIterZ f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterPhi f k N m i| ≤ M ∧
      (gridNode N i, discIterU f k N m i, discIterV f k N m i, discIterZ f k N m i) ∈
        navierIDEDom M (kernelL1Sup k) := by
  obtain ⟨hφ_c2, hφ_bd, hu_c6, _, _⟩ :=
    prop1_iter_regularity hM.le hf_bound hf_c2 hk_c2 m
  obtain ⟨CqUV, hCqUV, hqUV⟩ := prop2_green_trapezoidal_error hφ_c2
  obtain ⟨CqZ, hCqZ, hqZ⟩ := kernel_trapezoidal_error hk_c2 (hu_c6.of_le (by norm_num))
  obtain ⟨K_sup, hK_sup, hk_bd⟩ := exists_abs_bound_on_unitSquare hk_c2.continuousOn
  let CU : ℝ := (5 / 384 : ℝ) * Cφ + CqUV
  let CV : ℝ := (1 / 24 : ℝ) * Cφ + CqUV
  let CZ : ℝ := K_sup * CU + CqZ
  have hCU_nn : 0 ≤ CU := by positivity
  have hU_err : ∀ N ≥ Nφ, ∀ i ≤ N,
      |discIterU f k N m i - contIterU f k m (gridNode N i)| ≤ CU / (N : ℝ) ^ 2 ∧
      |discIterU f k N m i| ≤ (5 / 384 : ℝ) * M := fun N hN_ge i hi ↦ by
    have hN : 0 < N := lt_of_lt_of_le hNφ hN_ge
    have htrap0 : intervalIntegral.compositeTrapezoidal
        (fun s ↦ |navierGreen0 (gridNode N i) s|) 0 1 N ≤ 5 / 384 := by
      rw [gridNode_def]; exact compositeTrapezoidal_abs_navierGreen0_le hN hi
    exact prop3_green_step hN hM.le hCφ (discIterU_def f k N m i)
      (by simpa only [contIterU_def] using (hqUV N hN i hi).1) htrap0
      (fun j hj ↦ (hφ_ih N hN_ge j hj).1) (fun j hj ↦ (hφ_ih N hN_ge j hj).2)
  have hV_err : ∀ N ≥ Nφ, ∀ i ≤ N,
      |discIterV f k N m i - contIterV f k m (gridNode N i)| ≤ CV / (N : ℝ) ^ 2 ∧
      |discIterV f k N m i| ≤ (1 / 24 : ℝ) * M := fun N hN_ge i hi ↦ by
    have hN : 0 < N := lt_of_lt_of_le hNφ hN_ge
    have htrap1 : intervalIntegral.compositeTrapezoidal
        (fun s ↦ |navierGreen1 (gridNode N i) s|) 0 1 N ≤ 1 / 24 :=
      compositeTrapezoidal_abs_navierGreen1_le hN (gridNode_mem_Icc hN hi)
    exact prop3_green_step hN hM.le hCφ (discIterV_def f k N m i)
      (by simpa only [contIterV_def] using (hqUV N hN i hi).2) htrap1
      (fun j hj ↦ (hφ_ih N hN_ge j hj).1) (fun j hj ↦ (hφ_ih N hN_ge j hj).2)
  have hZ_err : ∀ N ≥ Nφ, ∀ i ≤ N,
      |discIterZ f k N m i - contIterZ f k m (gridNode N i)| ≤ CZ / (N : ℝ) ^ 2 := by
    intro N hN_ge i hi
    have hN : 0 < N := lt_of_lt_of_le hNφ hN_ge
    have htrapK : intervalIntegral.compositeTrapezoidal
        (fun s ↦ |k (gridNode N i) s|) 0 1 N ≤ K_sup := by
      have hmono := intervalIntegral.compositeTrapezoidal_mono (zero_le_one (α := ℝ)) hN.ne'
        (f := fun s ↦ |k (gridNode N i) s|) (g := fun _ ↦ K_sup)
        fun s hs ↦ hk_bd (gridNode N i) (gridNode_mem_Icc hN hi) s hs
      rwa [intervalIntegral.compositeTrapezoidal_const K_sup 0 1 hN.ne', sub_zero, one_mul] at hmono
    exact (prop3_green_step hN (by positivity : 0 ≤ (5 / 384 : ℝ) * M) hCU_nn
      (discIterZ_def f k N m i) (by simpa only [contIterZ_def] using hqZ N hN i hi) htrapK
      (fun j hj ↦ (hU_err N hN_ge j hj).1) (fun j hj ↦ (hU_err N hN_ge j hj).2)).1
  obtain ⟨N₀, hNφ_le, hZ_bd⟩ :
      ∃ N₀ : ℕ, Nφ ≤ N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
        |discIterZ f k N m i| ≤ (5 / 384 : ℝ) * kernelL1Sup k * M := by
    rcases eq_or_lt_of_le (kernelL1Sup_nonneg k) with hk0 | hk_pos
    · refine ⟨Nφ, le_rfl, fun N hN_ge i hi ↦ ?_⟩
      have hN : 0 < N := lt_of_lt_of_le hNφ hN_ge
      have hk_zero := (kernelL1Sup_eq_zero_iff hk_c2.continuousOn).mp hk0.symm
      have hz0 : discIterZ f k N m i = 0 := by
        rw [discIterZ_def]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hk_zero (gridNode N i) (gridNode_mem_Icc hN hi) (gridNode N j)
            (gridNode_mem_Icc hN hj_le), mul_zero, zero_mul]
      rw [hz0, abs_zero, ← hk0]; norm_num
    · obtain ⟨δ, hδ_pos, hδ⟩ := abs_integral_kernel_mul_navierGreenOp_lt
        hk_c2.continuousOn hk_pos hM hφ_c2.continuousOn hφ_bd
      obtain ⟨K, hK⟩ := exists_nat_gt (CZ / δ)
      refine ⟨max Nφ (max 1 K), le_max_left _ _, fun N hN_ge i hi ↦ ?_⟩
      have hN_ge_φ : Nφ ≤ N := (le_max_left _ _).trans hN_ge
      have hN : 0 < N := lt_of_lt_of_le hNφ hN_ge_φ
      have hN_ge_1 : 1 ≤ N := (le_max_left 1 K).trans ((le_max_right Nφ _).trans hN_ge)
      have hN_ge_K : K ≤ N := (le_max_right 1 K).trans ((le_max_right Nφ _).trans hN_ge)
      have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_1
      have hK_real : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_K
      have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hCZ_le : CZ / (N : ℝ) ^ 2 ≤ δ := by
        rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN))]
        have hlt : CZ / δ < (N : ℝ) ^ 2 := hK.trans_le (hK_real.trans hN_sq)
        exact ((div_lt_iff₀ hδ_pos).mp hlt).le.trans_eq (mul_comm _ _)
      have hz_cont : |contIterZ f k m (gridNode N i)| ≤
          (5 / 384 : ℝ) * kernelL1Sup k * M - δ := by
        rw [contIterZ_def]
        simpa only [contIterU_def] using hδ (gridNode N i) (gridNode_mem_Icc hN hi)
      have htri : |discIterZ f k N m i| ≤
          |discIterZ f k N m i - contIterZ f k m (gridNode N i)| +
            |contIterZ f k m (gridNode N i)| := by
        simpa only [sub_add_cancel] using abs_add_le
          (discIterZ f k N m i - contIterZ f k m (gridNode N i)) (contIterZ f k m (gridNode N i))
      linarith [hZ_err N hN_ge_φ i hi, hz_cont, hCZ_le]
  let C : ℝ := max Cφ (max CU (max CV CZ))
  refine ⟨C, hCφ.trans (le_max_left _ _), N₀, lt_of_lt_of_le hNφ hNφ_le, fun N hN_ge i hi ↦ ?_⟩
  have hN_ge_φ : Nφ ≤ N := hNφ_le.trans hN_ge
  have hN : 0 < N := lt_of_lt_of_le hNφ hN_ge_φ
  have hφ_res := hφ_ih N hN_ge_φ i hi
  have hU_res := hU_err N hN_ge_φ i hi
  have hV_res := hV_err N hN_ge_φ i hi
  have hZ_res := hZ_err N hN_ge_φ i hi
  have hZ_bdi := hZ_bd N hN_ge i hi
  have hx := gridNode_mem_Icc hN hi
  have hdom : (gridNode N i, discIterU f k N m i, discIterV f k N m i, discIterZ f k N m i) ∈
      navierIDEDom M (kernelL1Sup k) := by
    rw [mem_navierIDEDom_iff]
    exact ⟨hx.1, hx.2, hU_res.2, hV_res.2, hZ_bdi⟩
  refine ⟨hφ_res.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hU_res.1.trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)),
    hV_res.1.trans (div_le_div_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (sq_nonneg _)),
    hZ_res.trans (div_le_div_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (sq_nonneg _)),
    hφ_res.2, hdom⟩

/-- **Proposition 3.4** (Eq. (23)–Eq. (24)): under the regularity assumptions of Proposition 3.2
together with `M > 0`, `|f| ≤ M`, and the same-`x` Lipschitz condition on
`navierIDEDom M (kernelL1Sup k)`, for every iteration index `m : ℕ` there exist `C ≥ 0`
and `N₀ > 0` such that for all `N ≥ N₀` and `i ≤ N`, all four discrete-to-continuous grid
errors are bounded by `C / N^2`, `|discIterPhi f k N m i| ≤ M`, and the discrete state lies in
`navierIDEDom M (kernelL1Sup k)`. -/
theorem prop3_discIter_error {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂ : ℝ,
      (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤
        L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hf_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (m : ℕ) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
      |discIterPhi f k N m i - contIterPhi f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterU f k N m i - contIterU f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterV f k N m i - contIterV f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterZ f k N m i - contIterZ f k m (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
      |discIterPhi f k N m i| ≤ M ∧
      (gridNode N i, discIterU f k N m i, discIterV f k N m i, discIterZ f k N m i) ∈
        navierIDEDom M (kernelL1Sup k) := by
  induction m with
  | zero =>
    refine prop3_step_UVZ hk_c2 hM hf_bound hf_c2 0 le_rfl Nat.zero_lt_one ?_
    intro N hN i hi
    have hx := gridNode_mem_Icc hN hi
    have hmem0 : (gridNode N i, 0, 0, 0) ∈ navierIDEDom M (kernelL1Sup k) := by
      rw [mem_navierIDEDom_iff]
      refine ⟨hx.1, hx.2, ?_, ?_, ?_⟩
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (kernelL1Sup_nonneg k)) hM.le
    rw [discIterPhi_zero, contIterPhi_zero]
    exact ⟨by simp, hf_bound (gridNode N i, 0, 0, 0) hmem0⟩
  | succ m ih =>
    obtain ⟨Cm, hCm, Nm, hNm, h_ih⟩ := ih
    obtain ⟨hφ_c2, hφ_bd, _, _, _⟩ := prop1_iter_regularity hM.le hf_bound hf_c2 hk_c2 m
    let Cφ' : ℝ := (L₀ + L₁ + L₂) * Cm
    have hCφ' : 0 ≤ Cφ' := mul_nonneg (add_nonneg (add_nonneg hL₀ hL₁) hL₂) hCm
    refine prop3_step_UVZ hk_c2 hM hf_bound hf_c2 (m + 1) hCφ' hNm ?_
    intro N hN_ge i hi
    have hN : 0 < N := lt_of_lt_of_le hNm hN_ge
    have hx := gridNode_mem_Icc hN hi
    obtain ⟨_, hU, hV, hZ, _, hdom_disc⟩ := h_ih N hN_ge i hi
    have hdom_cont : (gridNode N i, contIterU f k m (gridNode N i),
        contIterV f k m (gridNode N i), contIterZ f k m (gridNode N i)) ∈
        navierIDEDom M (kernelL1Sup k) := by
      rw [contIterU_def, contIterV_def, contIterZ_def]
      simpa only [contIterU_def] using
        navierGreenOp_mem_navierIDEDom hk_c2.continuousOn hφ_c2.continuousOn hφ_bd hx
    rw [discIterPhi_succ, contIterPhi_succ]
    refine ⟨?_, hf_bound _ hdom_disc⟩
    calc |f (gridNode N i) (discIterU f k N m i) (discIterV f k N m i) (discIterZ f k N m i) -
          f (gridNode N i) (contIterU f k m (gridNode N i)) (contIterV f k m (gridNode N i))
            (contIterZ f k m (gridNode N i))|
        ≤ L₀ * |discIterU f k N m i - contIterU f k m (gridNode N i)| +
            L₁ * |discIterV f k N m i - contIterV f k m (gridNode N i)| +
            L₂ * |discIterZ f k N m i - contIterZ f k m (gridNode N i)| :=
          hf_lip _ _ _ _ _ _ _ hdom_cont hdom_disc
      _ ≤ L₀ * (Cm / (N : ℝ) ^ 2) + L₁ * (Cm / (N : ℝ) ^ 2) + L₂ * (Cm / (N : ℝ) ^ 2) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hU hL₀)
            (mul_le_mul_of_nonneg_left hV hL₁))
            (mul_le_mul_of_nonneg_left hZ hL₂)
      _ = Cφ' / (N : ℝ) ^ 2 := by dsimp only [Cφ']; ring

end Proposition3

end Papers.arxiv_2012_11351
