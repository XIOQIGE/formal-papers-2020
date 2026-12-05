module

public import Papers.arxiv_2011_09889.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald E. Mickens, Isom H. Herron,
   "Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation",
   arXiv:2011.09889, https://arxiv.org/abs/2011.09889. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Exact Analytical Results and Small-$x$ Expansions for the Thomas-Fermi Equation

This module formalizes the exact analytical properties of solutions to the Thomas-Fermi
differential equation developed in Section 2(a)–(f) of Ronald E. Mickens and Isom H. Herron,
*"Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation"*
(`arXiv:2011.09889v1`):

* **Section 2(a)–(b) (Eqs. 2.1–2.2)**: The exact singular solution $y_s(x) = 144 / x^3$, its first
  and second derivatives on $(0, \infty)$, verification that $y_s$ and the trivial solution
  $y \equiv 0$ satisfy the Thomas-Fermi equation, the Sommerfeld large-$x$ asymptotic relation
  $\lim_{x \to \infty} x^3 y_s(x) = 144$, and the boundary limits $y_s(\infty) = 0$ and
  $y_s(0^+) = +\infty$.
* **Section 2(c)–(d) (Eqs. 2.3–2.6)**: Upward concavity $y''(x) > 0$ on $(0, \infty)$, strict
  monotonicity of $y'$ on $[0, \infty)$, strict negativity of $y'$ on $[0, \infty)$, strict
  decrease and $0 < y(x) < 1$ on $(0, \infty)$, vanishing derivative at infinity
  $\lim_{x \to \infty} y'(x) = 0$, and the singular curvature bound
  $0 < y''(x) \le 1 / \sqrt{x}$ ($y''(x) = O(1 / \sqrt{x})$ as $x \to 0^+$).
* **Section 2(e)–(f) (Eqs. 2.7–2.9, 2.16–2.24)**: Bounds on the initial-slope constant $B$,
  derivatives and second derivatives of the first and second small-$x$ Picard iterates $y_1(B, x)$
  and $y_2(B, x)$, the binomial derivative of $y_1(B, x)^{3/2}$ at $x = 0$, and the derivatives
  of the 8-term Baker small-$x$ series representation.
-/

@[expose] public section

namespace Papers.arxiv_2011_09889

open Set Filter Topology Asymptotics

private theorem hasDerivAt_congr_deriv {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (heq : f' = g') : HasDerivAt f g' x :=
  heq ▸ h

/-! ## Section 2(a)–(b): Exact Singular Solution $y_s(x) = 144 / x^3$ (Eqs. 2.1–2.2) -/

/-- The exact singular solution $y_s(x) = 144 / x^3$ is strictly positive on $(0, \infty)$. -/
theorem singularSolution_pos {x : ℝ} (hx : 0 < x) : 0 < singularSolution x := by
  rw [singularSolution_apply]
  positivity

/-- First derivative of the singular solution $y_s(x) = 144 / x^3$ on $(0, \infty)$:
$y_s'(x) = -432 / x^4$. -/
theorem hasDerivAt_singularSolution {x : ℝ} (hx : 0 < x) :
    HasDerivAt singularSolution (-432 / x ^ 4) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  refine hasDerivAt_congr_deriv
    ((hasDerivAt_const x (144 : ℝ)).div hpow (pow_ne_zero 3 hx.ne')) ?_
  have hxne : x ≠ 0 := hx.ne'
  field_simp
  ring

/-- Value of the first derivative $y_s'(x) = -432 / x^4$ for $x > 0$. -/
theorem deriv_singularSolution {x : ℝ} (hx : 0 < x) :
    deriv singularSolution x = -432 / x ^ 4 :=
  (hasDerivAt_singularSolution hx).deriv

/-- Derivative of $y_s'$ on $(0, \infty)$: $y_s''(x) = 1728 / x^5$. -/
theorem hasDerivAt_deriv_singularSolution {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv singularSolution) (1728 / x ^ 5) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hdiv : HasDerivAt (fun t : ℝ => -432 / t ^ 4) (1728 / x ^ 5) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_const x (-432 : ℝ)).div hpow (pow_ne_zero 4 hx.ne')) ?_
    have hxne : x ≠ 0 := hx.ne'
    field_simp
    ring
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  exact deriv_singularSolution ht

/-- Second derivative of the singular solution $y_s(x) = 144 / x^3$ on $(0, \infty)$:
$y_s''(x) = 1728 / x^5$. -/
theorem iteratedDeriv_two_singularSolution {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 singularSolution x = 1728 / x ^ 5 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_singularSolution hx).deriv

/-- Right-hand side of the Thomas-Fermi equation evaluated on $y_s(x) = 144 / x^3$ for $x > 0$:
$y_s(x)^{3/2} / x^{1/2} = 1728 / x^5$. -/
theorem thomasFermiRHS_singularSolution {x : ℝ} (hx : 0 < x) :
    thomasFermiRHS singularSolution x = 1728 / x ^ 5 := by
  rw [thomasFermiRHS_apply, singularSolution_apply]
  have h144 : (144 : ℝ) ^ ((3 : ℝ) / 2) = 1728 := by
    have h12 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hx3 : (x ^ 3) ^ ((3 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x ^ 5 := by
    have h1 : (x ^ 3 : ℝ) = x ^ (3 : ℝ) := (Real.rpow_ofNat x 3).symm
    have h2 : (x ^ 5 : ℝ) = x ^ (5 : ℝ) := (Real.rpow_ofNat x 5).symm
    rw [h1, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, h2]
    ring_nf
  rw [Real.div_rpow (by norm_num) (by positivity), div_div, h144, hx3]

/-- The function $y_s(x) = 144 / x^3$ is an exact solution to the Thomas-Fermi differential
equation on $(0, \infty)$ (Eq. 2.1). -/
theorem isThomasFermiSolution_singularSolution :
    IsThomasFermiSolution singularSolution := by
  intro x hx
  refine ⟨(hasDerivAt_singularSolution hx).differentiableAt,
    (hasDerivAt_deriv_singularSolution hx).differentiableAt, ?_⟩
  rw [iteratedDeriv_two_singularSolution hx, thomasFermiRHS_singularSolution hx]

/-- The singular solution $y_s(x) = 144 / x^3$ satisfies the Sommerfeld large-$x$ asymptotic
relation $\lim_{x \to \infty} x^3 y_s(x) = 144$ (Eq. 2.2). -/
theorem hasSommerfeldAsymptotics_singularSolution :
    HasSommerfeldAsymptotics singularSolution := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [singularSolution_apply, mul_div_cancel₀ _ (pow_ne_zero 3 hx.ne')]

/-- Any function satisfying the Sommerfeld asymptotic relation $\lim_{x \to \infty} x^3 y(x) = 144$
vanishes at infinity: $\lim_{x \to \infty} y(x) = 0$. -/
theorem tendsto_zero_of_hasSommerfeldAsymptotics {y : ℝ → ℝ} (h : HasSommerfeldAsymptotics y) :
    Tendsto y atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => (x ^ 3)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).inv_tendsto_atTop
  have hmul : Tendsto (fun x : ℝ => (x ^ 3)⁻¹ * (x ^ 3 * y x)) atTop (𝓝 (0 * 144)) :=
    hinv.mul h
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact inv_mul_cancel_left₀ (pow_ne_zero 3 hx.ne') (y x)

/-- The singular solution $y_s(x) = 144 / x^3$ satisfies the boundary condition at infinity
$\lim_{x \to \infty} y_s(x) = 0$ (Section 2(b), line 158). -/
theorem tendsto_singularSolution_atTop :
    Tendsto singularSolution atTop (𝓝 0) :=
  tendsto_zero_of_hasSommerfeldAsymptotics hasSommerfeldAsymptotics_singularSolution

/-- The singular solution diverges at the origin: $\lim_{x \to 0^+} y_s(x) = +\infty$
(Section 2(b), line 158). -/
theorem tendsto_singularSolution_nhdsGT_zero :
    Tendsto singularSolution (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun x : ℝ => (x⁻¹) ^ 3) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hinv
  have hmul : Tendsto (fun x : ℝ => (144 : ℝ) * (x⁻¹) ^ 3) (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 144) hpow
  refine hmul.congr fun x => ?_
  rw [singularSolution_apply, inv_pow, div_eq_mul_inv]

/-- The zero function $y(x) \equiv 0$ is an exact solution to the Thomas-Fermi equation on
$(0, \infty)$ (Section 2(b), line 155). -/
theorem isThomasFermiSolution_zero :
    IsThomasFermiSolution (fun _ => 0) := by
  intro x _
  refine ⟨differentiableAt_const 0, ?_, ?_⟩
  · simp [deriv_const']
  · rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const, thomasFermiRHS_apply,
      Real.zero_rpow (by norm_num), zero_div]

/-! ## Section 2(c)–(d): Qualitative Properties of Positive Bounded Solutions (Eqs. 2.3–2.6) -/

/-- Any positive solution to the Thomas-Fermi equation on $(0, \infty)$ is strictly concave upward:
$y''(x) > 0$ for all $x > 0$ (Section 2(c), line 166 and Eq. 2.5). -/
theorem iteratedDeriv_two_pos_of_isThomasFermiSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiSolution y) (hpos : ∀ x > 0, 0 < y x) {x : ℝ} (hx : 0 < x) :
    0 < iteratedDeriv 2 y x := by
  rw [(hy x hx).2.2, thomasFermiRHS_apply]
  have hyx : 0 < y x := hpos x hx
  positivity

/-- For any positive solution to the Thomas-Fermi equation on $(0, \infty)$, the first derivative
$y'$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_deriv_Ioi_of_isThomasFermiSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiSolution y) (hpos : ∀ x > 0, 0 < y x) :
    StrictMonoOn (deriv y) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hy x hx).2.1.continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    have h2 := iteratedDeriv_two_pos_of_isThomasFermiSolution hy hpos hx'
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2

/-- For any positive solution to the Thomas-Fermi equation on $(0, \infty)$ whose derivative is
right-continuous at $0$, the first derivative $y'$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_deriv_of_isThomasFermiSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiSolution y) (hpos : ∀ x > 0, 0 < y x)
    (h0 : ContinuousWithinAt (deriv y) (Ici 0) 0) :
    StrictMonoOn (deriv y) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
    · exact h0
    · exact (hy x hxpos).2.1.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h2 := iteratedDeriv_two_pos_of_isThomasFermiSolution hy hpos hx
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2

/-- For any solution $y$ of the Thomas-Fermi boundary-value problem, $y'$ is strictly increasing
on $[0, \infty)$. -/
theorem strictMonoOn_deriv_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    StrictMonoOn (deriv y) (Ici 0) :=
  strictMonoOn_deriv_of_isThomasFermiSolution hy.isSolution hy.pos_on_Ioi
    hy.continuousWithinAt_deriv_zero

/-- For any solution $y$ of the Thomas-Fermi boundary-value problem, $y'(x) < 0$ for all
$x \ge 0$ (Section 2(c), Eq. 2.5). -/
theorem deriv_neg_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : 0 ≤ x) :
    deriv y x < 0 := by
  by_contra hge
  push Not at hge
  have hmono := strictMonoOn_deriv_of_isThomasFermiBVPSolution hy
  set x₁ : ℝ := x + 1
  have hx₁_pos : 0 < x₁ := by linarith
  have hx_lt_x₁ : x < x₁ := by linarith
  set c : ℝ := deriv y x₁
  have hc_gt : deriv y x < c := hmono hx hx₁_pos.le hx_lt_x₁
  have hc_pos : 0 < c := lt_of_le_of_lt hge hc_gt
  have hcont_x₁ : ContinuousOn y (Ici x₁) :=
    hy.continuousOn_Ici.mono (Ici_subset_Ici.mpr hx₁_pos.le)
  have hdiff_x₁ : DifferentiableOn ℝ y (interior (Ici x₁)) := by
    rw [interior_Ici]
    intro t ht
    exact (hy.isSolution t (lt_trans hx₁_pos ht)).1.differentiableWithinAt
  have hderiv_ge : ∀ t ∈ interior (Ici x₁), c ≤ deriv y t := by
    rw [interior_Ici]
    intro t ht
    exact (hmono hx₁_pos.le (lt_trans hx₁_pos ht).le ht).le
  have hmvt := (convex_Ici x₁).mul_sub_le_image_sub_of_le_deriv hcont_x₁ hdiff_x₁ hderiv_ge
  have hev : ∀ᶠ t in atTop, y t < 1 :=
    hy.boundary.2.eventually (gt_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  set t : ℝ := max x₁ (max N (x₁ + (1 - y x₁) / c + 1))
  have hx₁_le_t : x₁ ≤ t := le_max_left _ _
  have hN_le_t : N ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbound_le_t : x₁ + (1 - y x₁) / c + 1 ≤ t :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hyt_lt : y t < 1 := hN t hN_le_t
  have hmvt_t : c * (t - x₁) ≤ y t - y x₁ :=
    hmvt x₁ (mem_Ici.mpr (le_refl x₁)) t (mem_Ici.mpr hx₁_le_t) hx₁_le_t
  have hmul : c * ((1 - y x₁) / c + 1) ≤ c * (t - x₁) := by
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    linarith
  have hcancel : c * ((1 - y x₁) / c + 1) = 1 - y x₁ + c := by
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one]
  linarith

/-- Any solution $y$ of the Thomas-Fermi boundary-value problem is strictly decreasing on
$[0, \infty)$ (Section 2(c), Eq. 2.5). -/
theorem strictAntiOn_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    StrictAntiOn y (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hy.continuousOn_Ici ?_
  intro x hx
  exact deriv_neg_of_isThomasFermiBVPSolution hy (interior_subset hx)

/-- Equation (2.5) for $y$: for any solution $y$ of the Thomas-Fermi boundary-value problem and
every $x > 0$, $0 < y(x) < y(0) = 1$. -/
theorem pos_and_lt_zero_val_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : 0 < x) :
    0 < y x ∧ y x < y 0 :=
  ⟨hy.pos_on_Ioi x hx,
    strictAntiOn_of_isThomasFermiBVPSolution hy (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx.le) hx⟩

/-- Equation (2.5) with $y(0) = 1$: for every $x > 0$, $0 < y(x) < 1$. -/
theorem pos_and_lt_one_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : 0 < x) :
    0 < y x ∧ y x < 1 := by
  obtain ⟨hpos, hlt⟩ := pos_and_lt_zero_val_of_isThomasFermiBVPSolution hy hx
  exact ⟨hpos, hy.boundary.1 ▸ hlt⟩

/-- Equation (2.5) for $y'$: for any solution $y$ of the Thomas-Fermi boundary-value problem and
every $x > 0$, $y'(0) < y'(x) < 0$. -/
theorem deriv_zero_lt_and_neg_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : 0 < x) :
    deriv y 0 < deriv y x ∧ deriv y x < 0 :=
  ⟨strictMonoOn_deriv_of_isThomasFermiBVPSolution hy
      (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx.le) hx,
    deriv_neg_of_isThomasFermiBVPSolution hy hx.le⟩

/-- For any solution $y$ of the Thomas-Fermi boundary-value problem, the first derivative vanishes
at infinity: $\lim_{x \to \infty} y'(x) = 0$ (used in Section 2(g), Eq. 2.15). -/
theorem tendsto_deriv_atTop_zero_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    Tendsto (deriv y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ x₀ ≥ 0, -ε < deriv y x₀ := by
    by_contra hle
    push Not at hle
    have hdiff : DifferentiableOn ℝ y (interior (Ici 0)) := by
      rw [interior_Ici]
      intro t ht
      exact (hy.isSolution t ht).1.differentiableWithinAt
    have hderiv_le : ∀ t ∈ interior (Ici 0), deriv y t ≤ -ε := by
      rw [interior_Ici]
      intro t ht
      exact hle t ht.le
    have hmvt := (convex_Ici 0).image_sub_le_mul_sub_of_deriv_le
      hy.continuousOn_Ici hdiff hderiv_le
    set x : ℝ := 1 / ε + 1
    have hx_pos : 0 < x := by positivity
    have h1 : y x - y 0 ≤ -ε * (x - 0) :=
      hmvt 0 (mem_Ici.mpr (le_refl 0)) x (mem_Ici.mpr hx_pos.le) hx_pos.le
    have h2 : -ε * (x - 0) = -1 - ε := by
      have hne : ε ≠ 0 := hε.ne'
      dsimp [x]
      field_simp
      ring
    have hy0 : y 0 = 1 := hy.boundary.1
    have hyx_pos : 0 < y x := hy.pos_on_Ioi x hx_pos
    linarith
  rcases hex with ⟨x₀, hx₀, hderiv_x₀⟩
  refine ⟨x₀, fun x hx => ?_⟩
  have hx_nonneg : 0 ≤ x := le_trans hx₀ hx
  have hmono := (strictMonoOn_deriv_of_isThomasFermiBVPSolution hy).monotoneOn
    (mem_Ici.mpr hx₀) (mem_Ici.mpr hx_nonneg) hx
  have hneg := deriv_neg_of_isThomasFermiBVPSolution hy hx_nonneg
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_lt_of_le hderiv_x₀ hmono, lt_trans hneg hε⟩

/-- Equation (2.6) pointwise bound: for any solution $y$ of the Thomas-Fermi boundary-value
problem and every $x > 0$, $0 < y''(x) \le 1 / \sqrt{x}$. -/
theorem iteratedDeriv_two_bounds_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : 0 < x) :
    0 < iteratedDeriv 2 y x ∧ iteratedDeriv 2 y x ≤ 1 / Real.sqrt x := by
  refine ⟨iteratedDeriv_two_pos_of_isThomasFermiSolution hy.isSolution hy.pos_on_Ioi hx, ?_⟩
  rw [(hy.isSolution x hx).2.2, thomasFermiRHS_eq_div_sqrt]
  obtain ⟨hpos, hlt⟩ := pos_and_lt_one_of_isThomasFermiBVPSolution hy hx
  have hrpow : y x ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hpos.le hlt.le (by norm_num)
  exact div_le_div_of_nonneg_right hrpow (Real.sqrt_nonneg x)

/-- Equation (2.6) asymptotic bound: as $x \to 0^+$, $y''(x) = O(1 / \sqrt{x})$. -/
theorem iteratedDeriv_two_isBigO_inv_sqrt {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    iteratedDeriv 2 y =O[𝓝[>] (0 : ℝ)] (fun x => 1 / Real.sqrt x) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨hpos, hle⟩ := iteratedDeriv_two_bounds_of_isThomasFermiBVPSolution hy hx
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsqrt_pos : 0 < 1 / Real.sqrt x := by positivity
  rw [one_mul, Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hsqrt_pos.le]
  exact hle

/-- **Section 2(b) (line 158, unbounded side)**: Any function lying on or above the singular
solution $y_s(x) = 144 / x^3$ on $(0, \infty)$ diverges to $+\infty$ as $x \to 0^+$. -/
theorem tendsto_atTop_nhdsGT_zero_of_ge_singularSolution {y : ℝ → ℝ}
    (hge : ∀ x > 0, singularSolution x ≤ y x) :
    Tendsto y (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_singularSolution_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hge x hx

/-- **Section 2(b) (lines 129–158, bounded side)**: Every solution $y$ of the Thomas-Fermi
boundary-value problem lies on or below the singular solution $y_s(x) = 144 / x^3$ on
$(0, \infty)$: $y(x) \le 144 / x^3$ for all $x > 0$.

The proof uses the classical elliptic maximum principle on $w(x) = y(x) - y_s(x)$: if
$w(x_0) > 0$, then since $w(x) \to -\infty$ as $x \to 0^+$ and $w(x) \to 0$ as $x \to \infty$,
$w$ attains a strictly positive interior maximum at some $c > 0$, contradicting
$w''(c) = (y(c)^{3/2} - y_s(c)^{3/2}) / \sqrt{c} > 0$. -/
theorem le_singularSolution_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    y x₀ ≤ singularSolution x₀ := by
  by_contra hlt
  push Not at hlt
  set w : ℝ → ℝ := fun x => y x - singularSolution x
  have hw₀ : 0 < w x₀ := sub_pos.mpr hlt
  have hcont_w : ContinuousOn w (Ioi 0) := by
    intro x hx
    exact ((hy.isSolution x hx).1.continuousAt.sub
      (hasDerivAt_singularSolution hx).continuousAt).continuousWithinAt
  have hlim_zero : Tendsto w (𝓝[>] 0) atBot := by
    have hy0 : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) :=
      (hy.continuousOn_Ici 0 (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hneg : Tendsto (fun x => -singularSolution x) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_singularSolution_nhdsGT_zero
    simpa [w, sub_eq_add_neg] using hy0.add_atBot hneg
  have hlim_top : Tendsto w atTop (𝓝 0) := by
    simpa [w] using hy.boundary.2.sub tendsto_singularSolution_atTop
  have hlt_a : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < x₀ :=
    nhdsWithin_le_nhds (eventually_lt_nhds hx₀)
  have hev_a : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < x₀ ∧ w x < w x₀ :=
    hlt_a.and (hlim_zero.eventually (eventually_lt_atBot (w x₀)))
  rcases (hev_a.and self_mem_nhdsWithin).exists with ⟨a, ⟨ha_lt, hwa⟩, ha_pos⟩
  have hev_b : ∀ᶠ x in atTop, x₀ < x ∧ w x < w x₀ :=
    (eventually_gt_atTop x₀).and (hlim_top.eventually (eventually_lt_nhds hw₀))
  rcases hev_b.exists with ⟨b, hb_gt, hwb⟩
  have hab : a ≤ b := (lt_trans ha_lt hb_gt).le
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le ha_pos ht.1
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) (hcont_w.mono hIcc_sub) with
    ⟨c, hc_mem, hc_max⟩
  have hwc_ge : w x₀ ≤ w c := hc_max ⟨ha_lt.le, hb_gt.le⟩
  have hwc_pos : 0 < w c := lt_of_lt_of_le hw₀ hwc_ge
  have hca : a < c := lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith)
  have hcb : c < b := lt_of_le_of_ne hc_mem.2 (by rintro rfl; linarith)
  have hc_pos : 0 < c := lt_trans ha_pos hca
  have hc_localMax : IsLocalMax w c :=
    hc_max.isLocalMax (Icc_mem_nhds hca hcb)
  have hdw_eq : ∀ t > 0, HasDerivAt w (deriv y t - deriv singularSolution t) t := fun t ht =>
    (hy.isSolution t ht).1.hasDerivAt.sub
      (hasDerivAt_singularSolution ht).differentiableAt.hasDerivAt
  have hderiv_w_eq : ∀ t > 0, deriv w t = deriv y t - deriv singularSolution t := fun t ht =>
    (hdw_eq t ht).deriv
  have hdw_c : deriv w c = 0 := hc_localMax.deriv_eq_zero
  have hddw_c : HasDerivAt (deriv w)
      (iteratedDeriv 2 y c - iteratedDeriv 2 singularSolution c) c := by
    have h1 : HasDerivAt (deriv y) (iteratedDeriv 2 y c) c := by
      have h := (hy.isSolution c hc_pos).2.1.hasDerivAt
      have heq : deriv (deriv y) c = iteratedDeriv 2 y c := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq] at h
    have h2 : HasDerivAt (deriv singularSolution) (iteratedDeriv 2 singularSolution c) c := by
      rw [iteratedDeriv_two_singularSolution hc_pos]
      exact hasDerivAt_deriv_singularSolution hc_pos
    refine (h1.sub h2).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hc_pos] with t ht
    exact hderiv_w_eq t ht
  have hddw_pos : 0 < iteratedDeriv 2 y c - iteratedDeriv 2 singularSolution c := by
    rw [(hy.isSolution c hc_pos).2.2, iteratedDeriv_two_singularSolution hc_pos,
      ← thomasFermiRHS_singularSolution hc_pos, thomasFermiRHS_apply, thomasFermiRHS_apply,
      ← sub_div]
    have hys_pos : 0 < singularSolution c := singularSolution_pos hc_pos
    have hys_lt : singularSolution c < y c := sub_pos.mp hwc_pos
    have hrpow_lt : singularSolution c ^ ((3 : ℝ) / 2) < y c ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow hys_pos.le hys_lt (by norm_num)
    exact div_pos (sub_pos.mpr hrpow_lt) (Real.rpow_pos_of_pos hc_pos _)
  have hderiv_pos_right : ∀ᶠ t in 𝓝[>] c, 0 < deriv w t := by
    have hslope := hddw_c.tendsto_slope_zero_right
    have hpos_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv w (c + t) - deriv w c) :=
      hslope.eventually (eventually_gt_nhds hddw_pos)
    have hmap : Tendsto (fun t => t - c) (𝓝[>] c) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont_sub : Tendsto (fun t : ℝ => t - c) (𝓝 c) (𝓝 (c - c)) :=
          ((continuous_sub_right c).continuousAt (x := c)).tendsto
        simpa [sub_self] using hcont_sub.mono_left (nhdsWithin_le_nhds (s := Ioi c))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    filter_upwards [hmap.eventually hpos_slope, self_mem_nhdsWithin] with t ht htc
    have htc_pos : 0 < t - c := sub_pos.mpr htc
    simp only [smul_eq_mul, add_sub_cancel, hdw_c, sub_zero] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr htc_pos.le)
  have hlt_b : ∀ᶠ t in 𝓝[>] c, t < b :=
    nhdsWithin_le_nhds (eventually_lt_nhds hcb)
  rcases Metric.mem_nhdsWithin_iff.mp (hderiv_pos_right.and hlt_b) with ⟨δ, hδ, hδ_prop⟩
  set d : ℝ := c + δ / 2 with hd_def
  have hcd : c < d := by linarith [hd_def]
  have hd_ball : d ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hcd)]
    linarith [hd_def]
  have hdb : d < b := (hδ_prop ⟨hd_ball, hcd⟩).2
  have hmono_w : StrictMonoOn w (Icc c d) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c d)
      (hcont_w.mono fun t ht => lt_of_lt_of_le hc_pos ht.1) ?_
    intro t ht
    rw [interior_Icc] at ht
    refine (hδ_prop ⟨?_, ht.1⟩).1
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2, hd_def]
  have hw_lt : w c < w d := hmono_w (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
  have hwd_le : w d ≤ w c := hc_max ⟨(lt_trans hca hcd).le, hdb.le⟩
  linarith

/-- Sharp inverse-quartic lower bound on $y'(x)$ for any BVP solution $y$:
$-\frac{2304}{x^4} \le y'(x) < 0$ for every $x > 0$. -/
theorem deriv_ge_neg_div_pow_four_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : 0 < x) :
    -(2304 : ℝ) / x ^ 4 ≤ deriv y x := by
  have hx2_pos : 0 < x / 2 := half_pos hx
  have hle : x / 2 ≤ x := by linarith
  have hcont : ContinuousOn y (Icc (x / 2) x) :=
    hy.continuousOn_Ici.mono fun t ht => le_trans hx2_pos.le ht.1
  have hdiff : DifferentiableOn ℝ y (Ioo (x / 2) x) := fun t ht =>
    (hy.isSolution t (lt_trans hx2_pos ht.1)).1.differentiableWithinAt
  rcases exists_deriv_eq_slope y (by linarith : x / 2 < x) hcont hdiff with ⟨c, hc, hslope⟩
  have hmono : deriv y c ≤ deriv y x :=
    (strictMonoOn_deriv_of_isThomasFermiBVPSolution hy).monotoneOn
      (mem_Ici.mpr (lt_trans hx2_pos hc.1).le) (mem_Ici.mpr hx.le) hc.2.le
  have hyx_pos : 0 < y x := hy.pos_on_Ioi x hx
  have hy_half_le : y (x / 2) ≤ 144 / (x / 2) ^ 3 :=
    le_singularSolution_of_isThomasFermiBVPSolution hy hx2_pos
  have hnum : -y (x / 2) ≤ y x - y (x / 2) := by linarith
  have hdiv : -y (x / 2) / (x - x / 2) ≤ deriv y c := by
    rw [hslope]
    exact div_le_div_of_nonneg_right hnum (by linarith)
  have hbound : -(2304 : ℝ) / x ^ 4 ≤ -y (x / 2) / (x - x / 2) := by
    have hxne : x ≠ 0 := hx.ne'
    have hcalc : -(144 / (x / 2) ^ 3) / (x - x / 2) = -(2304 : ℝ) / x ^ 4 := by
      field_simp
      ring
    rw [← hcalc]
    exact div_le_div_of_nonneg_right (neg_le_neg hy_half_le) (by linarith)
  exact le_trans hbound (le_trans hdiv hmono)

/-- For any Thomas-Fermi BVP solution $y$, $\lim_{x \to \infty} x y(x) = 0$. -/
theorem tendsto_mul_self_atTop_zero_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    Tendsto (fun x => x * y x) atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ => 144 / x ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul (144 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx.le (hy.pos_on_Ioi x hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hle := le_singularSolution_of_isThomasFermiBVPSolution hy hx
    have hxne : x ≠ 0 := hx.ne'
    calc
      x * y x ≤ x * (144 / x ^ 3) := mul_le_mul_of_nonneg_left hle hx.le
      _ = 144 / x ^ 2 := by field_simp

/-- For any Thomas-Fermi BVP solution $y$, $\lim_{x \to \infty} x y'(x) = 0$. -/
theorem tendsto_mul_deriv_atTop_zero_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    Tendsto (fun x => x * deriv y x) atTop (𝓝 0) := by
  have hlower : Tendsto (fun x : ℝ => -(2304 : ℝ) / x ^ 3) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))).const_mul (-2304 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hge := deriv_ge_neg_div_pow_four_of_isThomasFermiBVPSolution hy hx
    have hxne : x ≠ 0 := hx.ne'
    calc
      -(2304 : ℝ) / x ^ 3 = x * (-(2304 : ℝ) / x ^ 4) := by field_simp
      _ ≤ x * deriv y x := mul_le_mul_of_nonneg_left hge hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hx.le (deriv_neg_of_isThomasFermiBVPSolution hy hx.le).le

/-- For any Thomas-Fermi BVP solution $y$, $\lim_{x \to \infty} x^2 y'(x) = 0$. -/
theorem tendsto_sq_mul_deriv_atTop_zero_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    Tendsto (fun x => x ^ 2 * deriv y x) atTop (𝓝 0) := by
  have hlower : Tendsto (fun x : ℝ => -(2304 : ℝ) / x ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul (-2304 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hge := deriv_ge_neg_div_pow_four_of_isThomasFermiBVPSolution hy hx
    have hxne : x ≠ 0 := hx.ne'
    calc
      -(2304 : ℝ) / x ^ 2 = x ^ 2 * (-(2304 : ℝ) / x ^ 4) := by field_simp
      _ ≤ x ^ 2 * deriv y x := mul_le_mul_of_nonneg_left hge (sq_nonneg x)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
      (deriv_neg_of_isThomasFermiBVPSolution hy hx.le).le

/-- Every Thomas-Fermi BVP solution $y$ with $y'(0) = -B$ satisfies dynamic consistency
condition (i) (Eq. 3.1). -/
theorem satisfiesInitialConditions_of_isThomasFermiBVPSolution {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) :
    SatisfiesInitialConditions B y :=
  ⟨hy.boundary.1, hB⟩

/-- Every Thomas-Fermi BVP solution $y$ with $y'(0) = -B$ satisfies dynamic consistency
condition (ii) (Eq. 3.2): $0 < y(x) \le 1$ and $-B \le y'(x) < 0$ for all $x \ge 0$. -/
theorem satisfiesMonotonicityBounds_of_isThomasFermiBVPSolution {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) :
    SatisfiesMonotonicityBounds B y := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [hy.boundary.1]
      exact ⟨zero_lt_one, le_rfl⟩
    · obtain ⟨h0, h1⟩ := pos_and_lt_one_of_isThomasFermiBVPSolution hy hpos
      exact ⟨h0, h1.le⟩
  · rcases eq_or_lt_of_le hx with rfl | hpos
    · exact ⟨hB.ge, deriv_neg_of_isThomasFermiBVPSolution hy le_rfl⟩
    · obtain ⟨h0, hneg⟩ := deriv_zero_lt_and_neg_of_isThomasFermiBVPSolution hy hpos
      rw [hB] at h0
      exact ⟨h0.le, hneg⟩

/-! ## Section 2(e)–(f): Small-$x$ Picard Iteration and Baker Series (Eqs. 2.7–2.9, 2.16–2.24) -/

private theorem B_paper_def : B_paper = (1588071 : ℝ) / 1000000 :=
  rfl

private theorem B_highPrec_def : B_highPrec = (1588071022611375 : ℝ) / 1000000000000000 :=
  rfl

/-- The 7-digit initial-slope value $B = 1.588071$ is strictly positive. -/
theorem B_paper_pos : 0 < B_paper := by
  rw [B_paper_def]
  norm_num

/-- The 16-digit initial-slope value $B = 1.588071022611375$ is strictly positive (Eq. 2.8). -/
theorem B_highPrec_pos : 0 < B_highPrec := by
  rw [B_highPrec_def]
  norm_num

/-- The 7-digit value `B_paper` agrees with the 16-digit value `B_highPrec` to within $10^{-6}$. -/
theorem abs_B_paper_sub_B_highPrec_lt :
    |B_paper - B_highPrec| < 1 / 10 ^ 6 := by
  rw [B_paper_def, B_highPrec_def]
  norm_num

/-- Value of the first Picard iterate $y_1(B, x) = 1 - Bx + \frac{4}{3} x^{3/2}$ at $x = 0$
(Eq. 2.17). -/
theorem picardIterate1_zero (B : ℝ) :
    picardIterate1 B 0 = 1 := by
  rw [picardIterate1_apply, Real.zero_rpow (by norm_num)]
  ring

/-- Derivative of the first Picard iterate $y_1(B, x) = 1 - Bx + \frac{4}{3} x^{3/2}$:
$y_1'(B, x) = -B + 2\sqrt{x}$. -/
theorem hasDerivAt_picardIterate1 (B x : ℝ) :
    HasDerivAt (picardIterate1 B) (-B + 2 * Real.sqrt x) x := by
  have hlin : HasDerivAt (fun t : ℝ => 1 - B * t) (-B) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul B)) ?_
    ring
  have hrpow : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * t ^ ((3 : ℝ) / 2))
      (2 * Real.sqrt x) x := by
    refine hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2)
        (Or.inr (by norm_num))).const_mul (4 / 3 : ℝ)) ?_
    rw [Real.sqrt_eq_rpow]
    ring_nf
  exact hlin.add hrpow

/-- Value of $y_1'(B, x) = -B + 2\sqrt{x}$. -/
theorem deriv_picardIterate1 (B x : ℝ) :
    deriv (picardIterate1 B) x = -B + 2 * Real.sqrt x :=
  (hasDerivAt_picardIterate1 B x).deriv

/-- Initial slope of the first Picard iterate at $x = 0$: $y_1'(B, 0) = -B$. -/
@[simp]
theorem deriv_picardIterate1_zero (B : ℝ) :
    deriv (picardIterate1 B) 0 = -B := by
  rw [deriv_picardIterate1 B 0, Real.sqrt_zero, mul_zero, add_zero]

/-- Derivative of $y_1'(B, \cdot)$ on $(0, \infty)$: $y_1''(B, x) = 1 / \sqrt{x}$ (Eq. 2.16). -/
theorem hasDerivAt_deriv_picardIterate1 (B : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (picardIterate1 B)) (1 / Real.sqrt x) x := by
  have hsqrt : HasDerivAt (fun t : ℝ => -B + 2 * Real.sqrt t) (1 / Real.sqrt x) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_const x (-B)).add ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)) ?_
    have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp
    ring
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t _
  exact deriv_picardIterate1 B t

/-- Second derivative of the first Picard iterate on $(0, \infty)$:
$y_1''(B, x) = 1 / \sqrt{x}$ (Eq. 2.16). -/
theorem iteratedDeriv_two_picardIterate1 (B : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (picardIterate1 B) x = 1 / Real.sqrt x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_picardIterate1 B hx).deriv

/-- The first Picard iterate $y_1(B, x)$ satisfies the Picard iteration step from
$y_0(x) = 1$ with $y_1(0) = 1$, $y_1'(0) = -B$, and $y_1''(x) = y_0(x)^{3/2} / \sqrt{x}$
(Eqs. 2.16–2.20). -/
theorem isPicardIterateStep_zero_one (B : ℝ) :
    IsPicardIterateStep B picardIterate0 (picardIterate1 B) := by
  refine ⟨picardIterate1_zero B, deriv_picardIterate1_zero B, fun x hx => ?_⟩
  refine ⟨(hasDerivAt_picardIterate1 B x).differentiableAt,
    (hasDerivAt_deriv_picardIterate1 B hx).differentiableAt, ?_⟩
  rw [iteratedDeriv_two_picardIterate1 B hx, thomasFermiRHS_eq_div_sqrt, picardIterate0_apply,
    Real.one_rpow]

/-- Leading binomial derivative of $[y_1(B, x)]^{3/2}$ at $x = 0$:
$\frac{d}{dx}\big|_{x=0^+} [y_1(B, x)]^{3/2} = -\frac{3B}{2}$, confirming the linear term
$1 - \frac{3B}{2} x$ in Eq. (2.22). -/
theorem hasDerivAt_picardIterate1_rpow_three_halves_zero (B : ℝ) :
    HasDerivWithinAt (fun x => picardIterate1 B x ^ ((3 : ℝ) / 2)) (-(3 * B / 2)) (Ici 0) 0 := by
  have hy1 : HasDerivAt (picardIterate1 B) (-B) 0 := by
    simpa using hasDerivAt_picardIterate1 B 0
  have hcomp : HasDerivAt (fun x => picardIterate1 B x ^ ((3 : ℝ) / 2)) (-(3 * B / 2)) 0 := by
    refine hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2)
        (Or.inr (by norm_num))).comp 0 hy1) ?_
    rw [picardIterate1_zero, Real.one_rpow]
    ring
  exact hcomp.hasDerivWithinAt

/-- Value of the second Picard iterate
$y_2(B, x) = 1 - Bx + \frac{4}{3} x^{3/2} - \frac{2B}{5} x^{5/2}$ at $x = 0$ (Eq. 2.24). -/
theorem picardIterate2_zero (B : ℝ) :
    picardIterate2 B 0 = 1 := by
  rw [picardIterate2_apply, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  ring

/-- Derivative of the second Picard iterate $y_2(B, x)$:
$y_2'(B, x) = -B + 2\sqrt{x} - B x^{3/2}$. -/
theorem hasDerivAt_picardIterate2 (B x : ℝ) :
    HasDerivAt (picardIterate2 B) (-B + 2 * Real.sqrt x - B * x ^ ((3 : ℝ) / 2)) x := by
  have h1 := hasDerivAt_picardIterate1 B x
  have hrpow : HasDerivAt (fun t : ℝ => (2 * B / 5 : ℝ) * t ^ ((5 : ℝ) / 2))
      (B * x ^ ((3 : ℝ) / 2)) x := by
    refine hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 2)
        (Or.inr (by norm_num))).const_mul (2 * B / 5 : ℝ)) ?_
    ring_nf
  exact h1.sub hrpow

/-- Value of $y_2'(B, x) = -B + 2\sqrt{x} - B x^{3/2}$. -/
theorem deriv_picardIterate2 (B x : ℝ) :
    deriv (picardIterate2 B) x = -B + 2 * Real.sqrt x - B * x ^ ((3 : ℝ) / 2) :=
  (hasDerivAt_picardIterate2 B x).deriv

/-- Initial slope of the second Picard iterate at $x = 0$: $y_2'(B, 0) = -B$. -/
@[simp]
theorem deriv_picardIterate2_zero (B : ℝ) :
    deriv (picardIterate2 B) 0 = -B := by
  rw [deriv_picardIterate2 B 0, Real.sqrt_zero, Real.zero_rpow (by norm_num)]
  ring

/-- Derivative of $y_2'(B, \cdot)$ on $(0, \infty)$:
$y_2''(B, x) = \frac{1}{\sqrt{x}} - \frac{3B}{2}\sqrt{x}$ (Eq. 2.23). -/
theorem hasDerivAt_deriv_picardIterate2 (B : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (picardIterate2 B)) (1 / Real.sqrt x - (3 * B / 2) * Real.sqrt x) x := by
  have hrpow : HasDerivAt (fun t : ℝ => B * t ^ ((3 : ℝ) / 2))
      ((3 * B / 2) * Real.sqrt x) x := by
    refine hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2)
        (Or.inr (by norm_num))).const_mul B) ?_
    rw [Real.sqrt_eq_rpow]
    ring_nf
  have hsqrt : HasDerivAt (fun t : ℝ => -B + 2 * Real.sqrt t) (1 / Real.sqrt x) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_const x (-B)).add ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)) ?_
    have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp
    ring
  have hsub := hsqrt.sub hrpow
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t _
  exact deriv_picardIterate2 B t

/-- Second derivative of the second Picard iterate on $(0, \infty)$:
$y_2''(B, x) = \frac{1}{\sqrt{x}} - \frac{3B}{2}\sqrt{x}$ (Eq. 2.23). -/
theorem iteratedDeriv_two_picardIterate2 (B : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (picardIterate2 B) x = 1 / Real.sqrt x - (3 * B / 2) * Real.sqrt x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_picardIterate2 B hx).deriv

/-- Value of the 8-term Baker small-$x$ representation at $x = 0$ (Eq. 2.9). -/
theorem bakerExpansion_zero (B : ℝ) :
    bakerExpansion B 0 = 1 := by
  rw [bakerExpansion_apply, Real.zero_rpow (by norm_num)]
  ring

/-- Helper polynomial part $P(B, x) = 1 - Bx + \frac{1}{3} x^3 - \frac{2B}{15} x^4$ of the Baker
expansion (Eq. 2.9). -/
private theorem hasDerivAt_bakerPoly1 (B x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - B * t + (1 / 3 : ℝ) * t ^ 3 - (2 * B / 15 : ℝ) * t ^ 4)
      (-B + x ^ 2 - (8 * B / 15 : ℝ) * x ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - B * t) (-B) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul B)) ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ => (1 / 3 : ℝ) * t ^ 3) (x ^ 2) x := by
    refine hasDerivAt_congr_deriv ((hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ)) ?_
    ring
  have h3 : HasDerivAt (fun t : ℝ => (2 * B / 15 : ℝ) * t ^ 4) ((8 * B / 15 : ℝ) * x ^ 3) x := by
    refine hasDerivAt_congr_deriv ((hasDerivAt_pow 4 x).const_mul (2 * B / 15 : ℝ)) ?_
    ring
  exact (h1.add h2).sub h3

/-- Helper polynomial multiplier
$Q(B, x) = \frac{4}{3} - \frac{2B}{5} x + \frac{3B^2}{70} x^2
  + \left(\frac{2}{27} + \frac{B^3}{252}\right) x^3$ of $x^{3/2}$ in the Baker expansion
(Eq. 2.9). -/
private theorem hasDerivAt_bakerPoly2 (B x : ℝ) :
    HasDerivAt
      (fun t : ℝ => (4 / 3 : ℝ) - (2 * B / 5 : ℝ) * t + (3 * B ^ 2 / 70 : ℝ) * t ^ 2 +
        ((2 / 27 : ℝ) + B ^ 3 / 252) * t ^ 3)
      (-(2 * B / 5 : ℝ) + (3 * B ^ 2 / 35 : ℝ) * x +
        3 * ((2 / 27 : ℝ) + B ^ 3 / 252) * x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) - (2 * B / 5 : ℝ) * t) (-(2 * B / 5 : ℝ)) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_const x (4 / 3 : ℝ)).sub
        ((hasDerivAt_id' x).const_mul (2 * B / 5 : ℝ))) ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ => (3 * B ^ 2 / 70 : ℝ) * t ^ 2)
      ((3 * B ^ 2 / 35 : ℝ) * x) x := by
    refine hasDerivAt_congr_deriv ((hasDerivAt_pow 2 x).const_mul (3 * B ^ 2 / 70 : ℝ)) ?_
    ring
  have h3 : HasDerivAt (fun t : ℝ => ((2 / 27 : ℝ) + B ^ 3 / 252) * t ^ 3)
      (3 * ((2 / 27 : ℝ) + B ^ 3 / 252) * x ^ 2) x := by
    refine hasDerivAt_congr_deriv
      ((hasDerivAt_pow 3 x).const_mul ((2 / 27 : ℝ) + B ^ 3 / 252)) ?_
    ring
  exact (h1.add h2).add h3

/-- First derivative of the 8-term Baker small-$x$ expansion for $x \ge 0$ (Eq. 2.9). -/
theorem hasDerivAt_bakerExpansion (B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (bakerExpansion B)
      ((-B + x ^ 2 - (8 * B / 15 : ℝ) * x ^ 3) +
        x ^ ((1 : ℝ) / 2) *
          (2 - B * x + (3 * B ^ 2 / 20 : ℝ) * x ^ 2 +
            ((1 / 3 : ℝ) + B ^ 3 / 56) * x ^ 3)) x := by
  have hP := hasDerivAt_bakerPoly1 B x
  have hQ := hasDerivAt_bakerPoly2 B x
  have hrpow : HasDerivAt (fun t : ℝ => t ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) x := by
    refine hasDerivAt_congr_deriv
      (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inr (by norm_num))) ?_
    norm_num
  have hmul := hrpow.mul hQ
  refine hasDerivAt_congr_deriv (hP.add hmul) ?_
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  · have hsplit : x ^ ((3 : ℝ) / 2) = x ^ ((1 : ℝ) / 2) * x := by
      have h32 : ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 := by norm_num
      rw [h32, Real.rpow_add_one hxpos.ne']
    rw [hsplit]
    ring

/-- Value of the first derivative of the Baker expansion for $x \ge 0$. -/
theorem deriv_bakerExpansion (B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (bakerExpansion B) x =
      (-B + x ^ 2 - (8 * B / 15 : ℝ) * x ^ 3) +
        x ^ ((1 : ℝ) / 2) *
          (2 - B * x + (3 * B ^ 2 / 20 : ℝ) * x ^ 2 +
            ((1 / 3 : ℝ) + B ^ 3 / 56) * x ^ 3) :=
  (hasDerivAt_bakerExpansion B hx).deriv

/-- Initial slope of the 8-term Baker small-$x$ representation at $x = 0$:
$y_{\mathrm{Baker}}'(B, 0) = -B$ (Eqs. 2.7, 2.9). -/
@[simp]
theorem deriv_bakerExpansion_zero (B : ℝ) :
    deriv (bakerExpansion B) 0 = -B := by
  rw [deriv_bakerExpansion B (le_refl 0), Real.zero_rpow (by norm_num)]
  ring

/-- Second derivative of the 8-term Baker small-$x$ representation on $(0, \infty)$:
$$y_{\mathrm{Baker}}''(B, x) = \left[2x - \frac{8B}{5} x^2\right]
  + x^{-1/2}\left[1 - \frac{3B}{2} x + \frac{3B^2}{8} x^2
  + \left(\frac{7}{6} + \frac{B^3}{16}\right) x^3\right],$$
whose leading terms $x^{-1/2}\left(1 - \frac{3B}{2} x\right) = \frac{1}{\sqrt{x}}
- \frac{3B}{2}\sqrt{x}$ match $y_2''(B, x)$ from the Picard iteration (Eq. 2.23). -/
theorem hasDerivAt_deriv_bakerExpansion (B : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (bakerExpansion B))
      ((2 * x - (8 * B / 5 : ℝ) * x ^ 2) +
        x ^ (-(1 : ℝ) / 2) *
          (1 - (3 * B / 2 : ℝ) * x + (3 * B ^ 2 / 8 : ℝ) * x ^ 2 +
            ((7 / 6 : ℝ) + B ^ 3 / 16) * x ^ 3)) x := by
  have hP' : HasDerivAt (fun t : ℝ => -B + t ^ 2 - (8 * B / 15 : ℝ) * t ^ 3)
      (2 * x - (8 * B / 5 : ℝ) * x ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => -B + t ^ 2) (2 * x) x := by
      refine hasDerivAt_congr_deriv ((hasDerivAt_const x (-B)).add (hasDerivAt_pow 2 x)) ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ => (8 * B / 15 : ℝ) * t ^ 3)
        ((8 * B / 5 : ℝ) * x ^ 2) x := by
      refine hasDerivAt_congr_deriv ((hasDerivAt_pow 3 x).const_mul (8 * B / 15 : ℝ)) ?_
      ring
    exact h1.sub h2
  have hR' : HasDerivAt
      (fun t : ℝ => 2 - B * t + (3 * B ^ 2 / 20 : ℝ) * t ^ 2 +
        ((1 / 3 : ℝ) + B ^ 3 / 56) * t ^ 3)
      (-B + (3 * B ^ 2 / 10 : ℝ) * x + 3 * ((1 / 3 : ℝ) + B ^ 3 / 56) * x ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => 2 - B * t) (-B) x := by
      refine hasDerivAt_congr_deriv
        ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id' x).const_mul B)) ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ => (3 * B ^ 2 / 20 : ℝ) * t ^ 2)
        ((3 * B ^ 2 / 10 : ℝ) * x) x := by
      refine hasDerivAt_congr_deriv ((hasDerivAt_pow 2 x).const_mul (3 * B ^ 2 / 20 : ℝ)) ?_
      ring
    have h3 : HasDerivAt (fun t : ℝ => ((1 / 3 : ℝ) + B ^ 3 / 56) * t ^ 3)
        (3 * ((1 / 3 : ℝ) + B ^ 3 / 56) * x ^ 2) x := by
      refine hasDerivAt_congr_deriv
        ((hasDerivAt_pow 3 x).const_mul ((1 / 3 : ℝ) + B ^ 3 / 56)) ?_
      ring
    exact (h1.add h2).add h3
  have hrpow : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2)) x := by
    refine hasDerivAt_congr_deriv
      (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hx.ne')) ?_
    norm_num
  have hcomb : HasDerivAt
      (fun t : ℝ => (-B + t ^ 2 - (8 * B / 15 : ℝ) * t ^ 3) +
        t ^ ((1 : ℝ) / 2) *
          (2 - B * t + (3 * B ^ 2 / 20 : ℝ) * t ^ 2 +
            ((1 / 3 : ℝ) + B ^ 3 / 56) * t ^ 3))
      ((2 * x - (8 * B / 5 : ℝ) * x ^ 2) +
        x ^ (-(1 : ℝ) / 2) *
          (1 - (3 * B / 2 : ℝ) * x + (3 * B ^ 2 / 8 : ℝ) * x ^ 2 +
            ((7 / 6 : ℝ) + B ^ 3 / 16) * x ^ 3)) x := by
    refine hasDerivAt_congr_deriv (hP'.add (hrpow.mul hR')) ?_
    have hsplit : x ^ ((1 : ℝ) / 2) = x ^ (-(1 : ℝ) / 2) * x := by
      have h12 : ((1 : ℝ) / 2) = -(1 : ℝ) / 2 + 1 := by norm_num
      rw [h12, Real.rpow_add_one hx.ne']
    rw [hsplit]
    ring
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  exact deriv_bakerExpansion B (le_of_lt ht)

/-- Exact formula for the second derivative of the 8-term Baker small-$x$ representation on
$(0, \infty)$ (Eq. 2.9). -/
theorem iteratedDeriv_two_bakerExpansion (B : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (bakerExpansion B) x =
      (2 * x - (8 * B / 5 : ℝ) * x ^ 2) +
        x ^ (-(1 : ℝ) / 2) *
          (1 - (3 * B / 2 : ℝ) * x + (3 * B ^ 2 / 8 : ℝ) * x ^ 2 +
            ((7 / 6 : ℝ) + B ^ 3 / 16) * x ^ 3) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_bakerExpansion B hx).deriv

end Papers.arxiv_2011_09889
