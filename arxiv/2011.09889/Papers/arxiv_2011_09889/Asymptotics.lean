module

public import Papers.arxiv_2011_09889.ExactResults
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
# Large-$x$ Sommerfeld and Small-$x$ Picard/Baker Asymptotics of Thomas-Fermi BVP Solutions

This module proves the asymptotic behavior at both endpoints ($x \to \infty$ and $x \to 0^+$) for
every positive solution $y$ of the Thomas-Fermi boundary-value problem (`IsThomasFermiBVPSolution`)
in Sections 2 and 3 of Ronald E. Mickens and Isom H. Herron, *"Dynamically Consistent Approximate
Rational Solutions to the Thomas-Fermi Equation"* (`arXiv:2011.09889v1`):

* **Large-$x$ Sommerfeld asymptotics (Eq. 2.2 and Section 3 Condition (iii), Eq. 3.3)**:
  Using the Emden–Fowler transformation $u(t) = e^{3t} y(e^t)$, which satisfies $0 < u(t) \le 144$
  and $u''(t) - 7 u'(t) = u(t)(\sqrt{u(t)} - 12) \le 0$, we prove unconditionally that every
  Thomas-Fermi BVP solution satisfies $\lim_{x \to \infty} x^3 y(x) = 144$
  (`hasSommerfeldAsymptotics_of_isThomasFermiBVPSolution`).
* **Small-$x$ Picard comparison bounds (Eqs. 2.16–2.24)**:
  For every Thomas-Fermi BVP solution $y$ with $y'(0) = -B$, we prove the pointwise two-sided
  enclosure `picardIterate2 B x ≤ y x` on $[0, 1/B]$ and `y x ≤ picardIterate1 B x` on
  $[0, \infty)$, yielding `(fun x => y x - picardIterate1 B x) =O[𝓝[≥] 0] (fun x => x ^ (5/2))`
  and Section 3 Condition (v) (`hasSmallXFractionalForm_of_isThomasFermiBVPSolution`).
* **Small-$x$ Baker expansion asymptotics (Eq. 2.9)**:
  Via a 4-step double-integration contraction bootstrap from the exact algebraic factorization of
  $y_{\mathrm{Baker}}(t^2)^3 - (t y_{\mathrm{Baker}}''(t^2))^2$, we prove
  `(fun x => y x - bakerExpansion B x) =O[𝓝[≥] 0] (fun x => x ^ 5)`
  (`sub_bakerExpansion_isBigO`) and deduce the $O(x^3)$ approximation error for `picardIterate2`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09889

open Set Filter Topology Asymptotics

/-! ## Section 1: Large-$x$ Sommerfeld Asymptotics for Thomas-Fermi BVP Solutions (Eq. 2.2) -/

private theorem hasDerivAt_emdenFowler {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (3 * s) * y (Real.exp s))
      (3 * Real.exp (3 * t) * y (Real.exp t) + Real.exp (4 * t) * deriv y (Real.exp t)) t := by
  have hexp3 : HasDerivAt (fun s : ℝ => Real.exp (3 * s)) (3 * Real.exp (3 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    simpa [mul_comm] using h1.exp
  have hy_comp : HasDerivAt (fun s => y (Real.exp s)) (deriv y (Real.exp t) * Real.exp t) t :=
    (hy.isSolution (Real.exp t) (Real.exp_pos t)).1.hasDerivAt.comp t (Real.hasDerivAt_exp t)
  convert hexp3.mul hy_comp using 1
  have hmul : Real.exp (3 * t) * Real.exp t = Real.exp (4 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    3 * Real.exp (3 * t) * y (Real.exp t) + Real.exp (4 * t) * deriv y (Real.exp t)
      = 3 * Real.exp (3 * t) * y (Real.exp t) +
          (Real.exp (3 * t) * Real.exp t) * deriv y (Real.exp t) := by rw [hmul]
    _ = 3 * Real.exp (3 * t) * y (Real.exp t) +
          Real.exp (3 * t) * (deriv y (Real.exp t) * Real.exp t) := by ring

private theorem hasDerivAt_deriv_emdenFowler {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) (t : ℝ) :
    HasDerivAt (deriv (fun s => Real.exp (3 * s) * y (Real.exp s)))
      (9 * Real.exp (3 * t) * y (Real.exp t) + 7 * Real.exp (4 * t) * deriv y (Real.exp t) +
        (Real.exp (3 * t) * y (Real.exp t)) ^ ((3 : ℝ) / 2)) t := by
  have hfn : deriv (fun s => Real.exp (3 * s) * y (Real.exp s)) =
      fun s => 3 * Real.exp (3 * s) * y (Real.exp s) +
        Real.exp (4 * s) * deriv y (Real.exp s) := by
    ext s
    exact (hasDerivAt_emdenFowler hy s).deriv
  rw [hfn]
  have h1 : HasDerivAt (fun s => 3 * Real.exp (3 * s) * y (Real.exp s))
      (9 * Real.exp (3 * t) * y (Real.exp t) + 3 * Real.exp (4 * t) * deriv y (Real.exp t)) t := by
    have hmul := (hasDerivAt_emdenFowler hy t).const_mul (3 : ℝ)
    convert hmul using 1
    · ext s; ring
    · ring
  have hexp4 : HasDerivAt (fun s : ℝ => Real.exp (4 * s)) (4 * Real.exp (4 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    simpa [mul_comm] using hlin.exp
  have hdy : HasDerivAt (deriv y) (thomasFermiRHS y (Real.exp t)) (Real.exp t) := by
    have h := (hy.isSolution (Real.exp t) (Real.exp_pos t)).2.1.hasDerivAt
    have heq : deriv (deriv y) (Real.exp t) = thomasFermiRHS y (Real.exp t) := by
      rw [← (hy.isSolution (Real.exp t) (Real.exp_pos t)).2.2, iteratedDeriv_succ,
        iteratedDeriv_one]
    rwa [heq] at h
  have hdy_comp : HasDerivAt (fun s => deriv y (Real.exp s))
      (thomasFermiRHS y (Real.exp t) * Real.exp t) t :=
    hdy.comp t (Real.hasDerivAt_exp t)
  have h2 := hexp4.mul hdy_comp
  convert h1.add h2 using 1
  have hrhs : Real.exp (4 * t) * (thomasFermiRHS y (Real.exp t) * Real.exp t) =
      (Real.exp (3 * t) * y (Real.exp t)) ^ ((3 : ℝ) / 2) := by
    rw [thomasFermiRHS_apply, Real.mul_rpow (Real.exp_pos _).le
      (hy.pos_on_Ioi (Real.exp t) (Real.exp_pos t)).le]
    have hexp_rpow1 : (Real.exp t) ^ ((1 : ℝ) / 2) = Real.exp (t / 2) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have hexp_rpow3 : (Real.exp (3 * t)) ^ ((3 : ℝ) / 2) = Real.exp (9 * t / 2) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [hexp_rpow1, hexp_rpow3]
    have hexp_comb : Real.exp (4 * t) * Real.exp t / Real.exp (t / 2) = Real.exp (9 * t / 2) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    calc
      Real.exp (4 * t) * (y (Real.exp t) ^ ((3 : ℝ) / 2) / Real.exp (t / 2) * Real.exp t)
        = (Real.exp (4 * t) * Real.exp t / Real.exp (t / 2)) * y (Real.exp t) ^ ((3 : ℝ) / 2) := by
            ring
      _ = Real.exp (9 * t / 2) * y (Real.exp t) ^ ((3 : ℝ) / 2) := by rw [hexp_comb]
  rw [hrhs]
  ring

/-- **Equation (2.2) and Section 3 Condition (iii) (Eq. 3.3)**: Every positive solution $y$ of the
Thomas-Fermi boundary-value problem satisfies the Sommerfeld large-$x$ asymptotic relation
$$\lim_{x \to \infty} \bigl(x^3 y(x)\bigr) = 144.$$ -/
theorem hasSommerfeldAsymptotics_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    HasSommerfeldAsymptotics y := by
  set u : ℝ → ℝ := fun t => Real.exp (3 * t) * y (Real.exp t)
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t =>
    mul_pos (Real.exp_pos (3 * t)) (hy.pos_on_Ioi (Real.exp t) (Real.exp_pos t))
  have hu_le : ∀ t : ℝ, u t ≤ 144 := fun t => by
    have hle := le_singularSolution_of_isThomasFermiBVPSolution hy (Real.exp_pos t)
    rw [singularSolution_apply] at hle
    have hpow : (Real.exp t) ^ 3 = Real.exp (3 * t) := by
      rw [← Real.exp_nat_mul]
      norm_cast
    rw [hpow] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (3 * t)).le
    rwa [mul_div_cancel₀ _ (Real.exp_pos (3 * t)).ne'] at hmul
  have hdu : ∀ t : ℝ, HasDerivAt u
      (3 * Real.exp (3 * t) * y (Real.exp t) + Real.exp (4 * t) * deriv y (Real.exp t)) t :=
    hasDerivAt_emdenFowler hy
  have hddu : ∀ t : ℝ, HasDerivAt (deriv u)
      (9 * Real.exp (3 * t) * y (Real.exp t) + 7 * Real.exp (4 * t) * deriv y (Real.exp t) +
        u t ^ ((3 : ℝ) / 2)) t :=
    hasDerivAt_deriv_emdenFowler hy
  have hode : ∀ t : ℝ, deriv (deriv u) t - 7 * deriv u t = u t * (Real.sqrt (u t) - 12) := by
    intro t
    have h1 : deriv u t = 3 * Real.exp (3 * t) * y (Real.exp t) +
        Real.exp (4 * t) * deriv y (Real.exp t) := (hdu t).deriv
    have h2 : deriv (deriv u) t = 9 * Real.exp (3 * t) * y (Real.exp t) +
        7 * Real.exp (4 * t) * deriv y (Real.exp t) + u t ^ ((3 : ℝ) / 2) := (hddu t).deriv
    have hrpow : u t ^ ((3 : ℝ) / 2) = u t * Real.sqrt (u t) := by
      have hpos := hu_pos t
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]
      norm_num
    rw [h1, h2, hrpow]
    dsimp [u]
    ring
  have hode_nonpos : ∀ t : ℝ, deriv (deriv u) t - 7 * deriv u t ≤ 0 := by
    intro t
    rw [hode t]
    have hsq : Real.sqrt (u t) ≤ 12 := by
      calc
        Real.sqrt (u t) ≤ Real.sqrt 144 := Real.sqrt_le_sqrt (hu_le t)
        _ = 12 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact mul_nonpos_of_nonneg_of_nonpos (hu_pos t).le (sub_nonpos.mpr hsq)
  have hanti_weighted : Antitone (fun t : ℝ => Real.exp (-7 * t) * deriv u t) := by
    refine antitone_of_deriv_nonpos ?_ ?_
    · intro t
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-7 * s)) (-7 * Real.exp (-7 * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => -7 * s) (-7) t := by
          simpa using (hasDerivAt_id t).const_mul (-7 : ℝ)
        simpa [mul_comm] using hlin.exp
      exact (hexp.mul (hddu t)).differentiableAt
    · intro t
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-7 * s)) (-7 * Real.exp (-7 * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => -7 * s) (-7) t := by
          simpa using (hasDerivAt_id t).const_mul (-7 : ℝ)
        simpa [mul_comm] using hlin.exp
      have hprod : HasDerivAt (fun t => Real.exp (-7 * t) * deriv u t)
          (-7 * Real.exp (-7 * t) * deriv u t +
            Real.exp (-7 * t) * (9 * Real.exp (3 * t) * y (Real.exp t) +
              7 * Real.exp (4 * t) * deriv y (Real.exp t) + u t ^ ((3 : ℝ) / 2))) t :=
        hexp.mul (hddu t)
      rw [hprod.deriv]
      have h2 : deriv (deriv u) t = 9 * Real.exp (3 * t) * y (Real.exp t) +
          7 * Real.exp (4 * t) * deriv y (Real.exp t) + u t ^ ((3 : ℝ) / 2) := (hddu t).deriv
      have hfac : -7 * Real.exp (-7 * t) * deriv u t +
          Real.exp (-7 * t) * (9 * Real.exp (3 * t) * y (Real.exp t) +
            7 * Real.exp (4 * t) * deriv y (Real.exp t) + u t ^ ((3 : ℝ) / 2)) =
          Real.exp (-7 * t) * (deriv (deriv u) t - 7 * deriv u t) := by
        rw [h2]
        ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hode_nonpos t)
  have hdu_nonneg : ∀ t : ℝ, 0 ≤ deriv u t := by
    intro t₀
    by_contra hneg
    push Not at hneg
    have hle_deriv : ∀ t ≥ t₀, deriv u t ≤ deriv u t₀ := by
      intro t ht
      have h1 : Real.exp (-7 * t) * deriv u t ≤ Real.exp (-7 * t₀) * deriv u t₀ :=
        hanti_weighted ht
      have h2 : deriv u t ≤ Real.exp (7 * (t - t₀)) * deriv u t₀ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (7 * t)).le
        have hL : Real.exp (7 * t) * (Real.exp (-7 * t) * deriv u t) = deriv u t := by
          rw [← mul_assoc, ← Real.exp_add]
          have : 7 * t + -7 * t = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        have hR : Real.exp (7 * t) * (Real.exp (-7 * t₀) * deriv u t₀) =
            Real.exp (7 * (t - t₀)) * deriv u t₀ := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rwa [hL, hR] at hmul
      have hexp_ge : 1 ≤ Real.exp (7 * (t - t₀)) := Real.one_le_exp (by linarith)
      have h3 : Real.exp (7 * (t - t₀)) * deriv u t₀ ≤ 1 * deriv u t₀ :=
        mul_le_mul_of_nonpos_right hexp_ge hneg.le
      linarith
    have hmvt := (convex_Ici t₀).image_sub_le_mul_sub_of_deriv_le
      (fun t _ => (hdu t).continuousAt.continuousWithinAt)
      (fun t _ => (hdu t).differentiableAt.differentiableWithinAt)
      (fun t ht => hle_deriv t (le_of_lt (by simpa using ht)))
    set t₁ : ℝ := t₀ + u t₀ / (-deriv u t₀) + 1
    have hpos_neg : 0 < -deriv u t₀ := neg_pos.mpr hneg
    have ht₀_le : t₀ ≤ t₁ := by
      have : 0 < u t₀ / (-deriv u t₀) := div_pos (hu_pos t₀) hpos_neg
      dsimp [t₁]
      linarith
    have hsub := hmvt t₀ self_mem_Ici t₁ (mem_Ici.mpr ht₀_le) ht₀_le
    have hcalc : deriv u t₀ * (t₁ - t₀) = -u t₀ + deriv u t₀ := by
      have hne : deriv u t₀ ≠ 0 := hneg.ne
      dsimp [t₁]
      field_simp
      ring
    have hu_t₁ : 0 < u t₁ := hu_pos t₁
    linarith
  have hu_mono : Monotone u :=
    monotone_of_deriv_nonneg (fun t => (hdu t).differentiableAt) hdu_nonneg
  have hbdd : BddAbove (Set.range u) := ⟨144, by rintro _ ⟨t, rfl⟩; exact hu_le t⟩
  set L : ℝ := ⨆ t, u t
  have hu_tendsto : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hu_mono hbdd
  have hL_le : L ≤ 144 := ciSup_le hu_le
  have hu_le_L : ∀ t : ℝ, u t ≤ L := fun t => le_ciSup hbdd t
  have hL_eq : L = 144 := by
    by_contra hne
    have hL_lt : L < 144 := lt_of_le_of_ne hL_le hne
    have hL_nonneg : 0 ≤ L := le_trans (hu_pos 0).le (hu_le_L 0)
    have hsqrt_lt : Real.sqrt L < 12 := by
      calc
        Real.sqrt L < Real.sqrt 144 := Real.sqrt_lt_sqrt hL_nonneg hL_lt
        _ = 12 := by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    set c₀ : ℝ := u 0 * (12 - Real.sqrt L)
    have hc₀_pos : 0 < c₀ := mul_pos (hu_pos 0) (sub_pos.mpr hsqrt_lt)
    set g : ℝ → ℝ := fun t => deriv u t - 7 * u t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv (deriv u) t - 7 * deriv u t) t := by
      intro t
      have h1 : HasDerivAt (deriv u) (deriv (deriv u) t) t := (hddu t).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s => 7 * u s) (7 * deriv u t) t :=
        (hdu t).differentiableAt.hasDerivAt.const_mul 7
      exact h1.sub h2
    have hg_deriv_le : ∀ t ≥ 0, deriv g t ≤ -c₀ := by
      intro t ht
      rw [(hg_deriv t).deriv, hode t]
      have hut_ge : u 0 ≤ u t := hu_mono ht
      have hsq_le : Real.sqrt (u t) ≤ Real.sqrt L := Real.sqrt_le_sqrt (hu_le_L t)
      have hfac_neg : Real.sqrt (u t) - 12 ≤ -(12 - Real.sqrt L) := by linarith
      have h1 : u t * (Real.sqrt (u t) - 12) ≤ u t * (-(12 - Real.sqrt L)) :=
        mul_le_mul_of_nonneg_left hfac_neg (hu_pos t).le
      have h2 : u t * (-(12 - Real.sqrt L)) ≤ u 0 * (-(12 - Real.sqrt L)) :=
        mul_le_mul_of_nonpos_right hut_ge (by linarith)
      have h3 : u 0 * (-(12 - Real.sqrt L)) = -c₀ := by dsimp [c₀]; ring
      linarith
    have hmvt_g := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => hg_deriv_le t (le_of_lt (by simpa using ht)))
    set T : ℝ := max 0 ((g 0 + 1009) / c₀)
    have hT_nonneg : 0 ≤ T := le_max_left _ _
    have hT_ge : (g 0 + 1009) / c₀ ≤ T := le_max_right _ _
    have hgT_le : g T - g 0 ≤ -c₀ * (T - 0) :=
      hmvt_g 0 self_mem_Ici T (mem_Ici.mpr hT_nonneg) hT_nonneg
    have hmul_T : c₀ * ((g 0 + 1009) / c₀) ≤ c₀ * T :=
      mul_le_mul_of_nonneg_left hT_ge hc₀_pos.le
    rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul_T
    have hgT_ge : -1008 ≤ g T := by
      dsimp [g]
      linarith [hdu_nonneg T, hu_le T]
    linarith
  rw [hL_eq] at hu_tendsto
  have hcomp : Tendsto (fun x => u (Real.log x)) atTop (𝓝 144) :=
    hu_tendsto.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [u]
  have hexp3 : Real.exp (3 * Real.log x) = x ^ 3 := by
    rw [show (3 : ℝ) * Real.log x = (3 : ℕ) * Real.log x by norm_cast, Real.exp_nat_mul,
      Real.exp_log hx]
  rw [hexp3, Real.exp_log hx]

/-! ## Section 2: Small-$x$ Picard Enclosure and Asymptotics (Eqs. 2.16–2.24, 3.4) -/

/-- **Equation (2.17) upper bound**: For every Thomas-Fermi BVP solution $y$ with $y'(0) = -B$,
$y(x) \le y_1(B, x) = 1 - Bx + \frac{4}{3} x^{3/2}$ for all $x \ge 0$. -/
theorem le_picardIterate1_of_isThomasFermiBVPSolution {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) {x : ℝ} (hx : 0 ≤ x) :
    y x ≤ picardIterate1 B x := by
  have hderiv_le : ∀ t ≥ 0, deriv y t ≤ deriv (picardIterate1 B) t := by
    have hanti : AntitoneOn (fun t => deriv y t - deriv (picardIterate1 B) t) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · intro t ht
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
          · exact hy.continuousWithinAt_deriv_zero
          · exact (hy.isSolution t hpos).2.1.continuousAt.continuousWithinAt
        · have hfun : deriv (picardIterate1 B) = fun t => -B + 2 * Real.sqrt t :=
            funext (deriv_picardIterate1 B)
          rw [hfun]
          exact (continuousOn_const.add (continuousOn_const.mul Real.continuous_sqrt.continuousOn))
      · intro t ht
        rw [interior_Ici] at ht
        exact ((hy.isSolution t ht).2.1.sub
          (hasDerivAt_deriv_picardIterate1 B ht).differentiableAt).differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have h1 : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
          have h := (hy.isSolution t ht).2.1.hasDerivAt
          have heq : deriv (deriv y) t = iteratedDeriv 2 y t := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rwa [heq] at h
        have h2 := hasDerivAt_deriv_picardIterate1 B ht
        rw [(h1.fun_sub h2).deriv]
        have hle := (iteratedDeriv_two_bounds_of_isThomasFermiBVPSolution hy ht).2
        linarith
    intro t ht
    have h0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    dsimp only at h0
    rw [hB, deriv_picardIterate1_zero, sub_self] at h0
    linarith
  have hanti_y : AntitoneOn (fun t => y t - picardIterate1 B t) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact hy.continuousOn_Ici.sub
        (fun t _ => (hasDerivAt_picardIterate1 B t).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hy.isSolution t ht).1.sub
        (hasDerivAt_picardIterate1 B t).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have h1 := (hy.isSolution t ht).1.hasDerivAt
      have h2 := hasDerivAt_picardIterate1 B t
      rw [(h1.fun_sub h2).deriv, ← (hasDerivAt_picardIterate1 B t).deriv]
      linarith [hderiv_le t ht.le]
  have h0 := hanti_y (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at h0
  rw [hy.boundary.1, picardIterate1_zero, sub_self] at h0
  linarith

/-- Elementary convexity inequality on $(-\infty, 1]$: $1 - \frac{3}{2} u \le (1 - u)^{3/2}$. -/
private theorem one_sub_three_halves_le_rpow {u : ℝ} (hu1 : u ≤ 1) :
    1 - (3 / 2 : ℝ) * u ≤ (1 - u) ^ ((3 : ℝ) / 2) := by
  by_cases hsign : 1 - (3 / 2 : ℝ) * u ≤ 0
  · exact le_trans hsign (Real.rpow_nonneg (sub_nonneg.mpr hu1) _)
  · push Not at hsign
    have hu_lt : u < 2 / 3 := by linarith
    have hsq : (1 - (3 / 2 : ℝ) * u) ^ 2 ≤ ((1 - u) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hr : ((1 - u) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - u) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hu1)]
        norm_num
      rw [hr]
      have hdiff : (1 - u) ^ 3 - (1 - (3 / 2 : ℝ) * u) ^ 2 = u ^ 2 * ((3 / 4 : ℝ) - u) := by ring
      have hnonneg : 0 ≤ u ^ 2 * ((3 / 4 : ℝ) - u) :=
        mul_nonneg (sq_nonneg u) (by linarith)
      linarith
    exact le_of_sq_le_sq hsq (Real.rpow_nonneg (sub_nonneg.mpr hu1) _)

/-- **Equation (2.24) lower bound**: For every Thomas-Fermi BVP solution $y$ with $y'(0) = -B$,
$y_2(B, x) = 1 - Bx + \frac{4}{3} x^{3/2} - \frac{2B}{5} x^{5/2} \le y(x)$ for all
$x \in [0, 1/B]$. -/
theorem picardIterate2_le_of_isThomasFermiBVPSolution {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B)
    {x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ 1 / B) :
    picardIterate2 B x ≤ y x := by
  have hB_pos : 0 < B := by
    have hneg := deriv_neg_of_isThomasFermiBVPSolution hy le_rfl
    linarith
  have hlin_le : ∀ t ≥ 0, 1 - B * t ≤ y t := by
    intro t ht
    have hmono : MonotoneOn (fun s => y s - (1 - B * s)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact hy.continuousOn_Ici.sub
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      · intro s hs
        rw [interior_Ici] at hs
        have hlin : DifferentiableAt ℝ (fun r => 1 - B * r) s :=
          (differentiableAt_const 1).sub ((differentiableAt_const B).mul differentiableAt_id)
        exact ((hy.isSolution s hs).1.sub hlin).differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hlin : HasDerivAt (fun r : ℝ => 1 - B * r) (-B) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul B)
          simpa using h
        rw [((hy.isSolution s hs).1.hasDerivAt.fun_sub hlin).deriv]
        have hgt := (deriv_zero_lt_and_neg_of_isThomasFermiBVPSolution hy hs).1
        linarith
    have h0 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    dsimp only at h0
    rw [hy.boundary.1] at h0
    linarith
  have hderiv_ge : ∀ t ∈ Icc 0 (1 / B), deriv (picardIterate2 B) t ≤ deriv y t := by
    have hmono : MonotoneOn (fun t => deriv y t - deriv (picardIterate2 B) t) (Icc 0 (1 / B)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / B)) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hpos
          · exact hy.continuousWithinAt_deriv_zero.mono Icc_subset_Ici_self
          · exact (hy.isSolution t hpos).2.1.continuousAt.continuousWithinAt
        · have hfun : deriv (picardIterate2 B) =
              fun t => -B + 2 * Real.sqrt t - B * t ^ ((3 : ℝ) / 2) :=
            funext (deriv_picardIterate2 B)
          rw [hfun]
          exact ((continuousOn_const.add
            (continuousOn_const.mul Real.continuous_sqrt.continuousOn)).sub
            (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))))
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hy.isSolution t ht.1).2.1.sub
          (hasDerivAt_deriv_picardIterate2 B ht.1).differentiableAt).differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
          have h := (hy.isSolution t ht.1).2.1.hasDerivAt
          have heq : deriv (deriv y) t = iteratedDeriv 2 y t := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rwa [heq] at h
        have h2 := hasDerivAt_deriv_picardIterate2 B ht.1
        rw [(h1.fun_sub h2).deriv, (hy.isSolution t ht.1).2.2, thomasFermiRHS_eq_div_sqrt]
        have hBt_le : B * t ≤ 1 := by
          have := mul_le_mul_of_nonneg_left ht.2.le hB_pos.le
          rwa [mul_one_div_cancel hB_pos.ne'] at this
        have hr1 : 1 - (3 / 2 : ℝ) * (B * t) ≤ (1 - B * t) ^ ((3 : ℝ) / 2) :=
          one_sub_three_halves_le_rpow hBt_le
        have hr2 : (1 - B * t) ^ ((3 : ℝ) / 2) ≤ y t ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hBt_le) (hlin_le t ht.1.le) (by norm_num)
        have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
        have hdiv : (1 - (3 / 2 : ℝ) * (B * t)) / Real.sqrt t ≤
            y t ^ ((3 : ℝ) / 2) / Real.sqrt t :=
          div_le_div_of_nonneg_right (le_trans hr1 hr2) hsqrt_pos.le
        have hsplit : (1 - (3 / 2 : ℝ) * (B * t)) / Real.sqrt t =
            1 / Real.sqrt t - (3 * B / 2) * Real.sqrt t := by
          have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.1.le
          have hne : Real.sqrt t ≠ 0 := hsqrt_pos.ne'
          field_simp
          nlinarith [hsq]
        linarith
    intro t ht
    have h0 := hmono (left_mem_Icc.mpr (by positivity)) ht ht.1
    dsimp only at h0
    rw [hB, deriv_picardIterate2_zero, sub_self] at h0
    linarith
  have hmono_y : MonotoneOn (fun t => y t - picardIterate2 B t) (Icc 0 (1 / B)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / B)) ?_ ?_ ?_
    · exact (hy.continuousOn_Ici.mono Icc_subset_Ici_self).sub
        (fun t _ => (hasDerivAt_picardIterate2 B t).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hy.isSolution t ht.1).1.sub
        (hasDerivAt_picardIterate2 B t).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := (hy.isSolution t ht.1).1.hasDerivAt
      have h2 := hasDerivAt_picardIterate2 B t
      rw [(h1.fun_sub h2).deriv, ← (hasDerivAt_picardIterate2 B t).deriv]
      linarith [hderiv_ge t (Ioo_subset_Icc_self ht)]
  have h0 := hmono_y (left_mem_Icc.mpr (by positivity)) ⟨hx0, hxB⟩ hx0
  dsimp only at h0
  rw [hy.boundary.1, picardIterate2_zero, sub_self] at h0
  linarith

/-- **Equation (2.17) asymptotic error**: For every Thomas-Fermi BVP solution $y$ with
$y'(0) = -B$, $y(x) - y_1(B, x) = O(x^{5/2})$ as $x \to 0^+$. -/
theorem sub_picardIterate1_isBigO {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) :
    (fun x => y x - picardIterate1 B x) =O[𝓝[≥] (0 : ℝ)] (fun x => x ^ ((5 : ℝ) / 2)) := by
  have hB_pos : 0 < B := by
    have hneg := deriv_neg_of_isThomasFermiBVPSolution hy le_rfl
    linarith
  refine IsBigO.of_bound (2 * B / 5) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (one_div_pos.mpr hB_pos)),
    eventually_mem_nhdsWithin] with x hxB hx0
  change 0 ≤ x at hx0
  have hle := le_picardIterate1_of_isThomasFermiBVPSolution hy hB hx0
  have hge := picardIterate2_le_of_isThomasFermiBVPSolution hy hB hx0 hxB.le
  have hdiff : picardIterate2 B x - picardIterate1 B x = -(2 * B / 5) * x ^ ((5 : ℝ) / 2) := by
    rw [picardIterate2_apply, picardIterate1_apply]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _), abs_le]
  constructor <;> linarith [Real.rpow_nonneg hx0 ((5 : ℝ) / 2)]

/-- **Section 3 Condition (v) (Eq. 3.4, second branch)**: Every Thomas-Fermi BVP solution $y$
with $y'(0) = -B$ satisfies $y(x) = 1 - Bx + \frac{4}{3} x^{3/2} + O(x^2)$ as $x \to 0^+$. -/
theorem hasSmallXFractionalForm_of_isThomasFermiBVPSolution {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) :
    HasSmallXFractionalForm B y := by
  have h52 := sub_picardIterate1_isBigO hy hB
  have hcmp : (fun x : ℝ => x ^ ((5 : ℝ) / 2)) =O[𝓝[≥] (0 : ℝ)] (fun x : ℝ => x ^ (2 : ℕ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
      eventually_mem_nhdsWithin] with x hx1 hx0
    change 0 ≤ x at hx0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0 _), abs_of_nonneg (sq_nonneg x), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hx0 hx1.le (by norm_num) (by norm_num)
  exact h52.trans hcmp

/-! ## Section 3: Small-$x$ Baker Series Asymptotics (Eq. 2.9) -/

/-- Double-integration error bound: if $f, g$ agree in value and first derivative at $0$ and
$|f''(x) - g''(x)| \le C x^p$ on $(0, \delta)$ with $p > -1$, then
$|f(x) - g(x)| \le \frac{C}{(p+1)(p+2)} x^{p+2}$ on $[0, \delta]$. -/
private theorem abs_sub_le_of_iteratedDeriv_two_bound {f g : ℝ → ℝ} {δ C p : ℝ}
    (hδ : 0 < δ) (hp : -1 < p)
    (hf_cont : ContinuousOn f (Icc 0 δ)) (hg_cont : ContinuousOn g (Icc 0 δ))
    (hdf_cont : ContinuousOn (deriv f) (Icc 0 δ)) (hdg_cont : ContinuousOn (deriv g) (Icc 0 δ))
    (h0 : f 0 = g 0) (hd0 : deriv f 0 = deriv g 0)
    (hdiff : ∀ x ∈ Ioo 0 δ, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
      DifferentiableAt ℝ (deriv f) x ∧ DifferentiableAt ℝ (deriv g) x)
    (hbound : ∀ x ∈ Ioo 0 δ, |iteratedDeriv 2 f x - iteratedDeriv 2 g x| ≤ C * x ^ p) :
    ∀ x ∈ Icc 0 δ, |f x - g x| ≤ C / ((p + 1) * (p + 2)) * x ^ (p + 2) := by
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 2 := by linarith
  set M1 : ℝ → ℝ := fun x => C / (p + 1) * x ^ (p + 1)
  set M : ℝ → ℝ := fun x => C / ((p + 1) * (p + 2)) * x ^ (p + 2)
  have hM1_deriv : ∀ x > 0, HasDerivAt M1 (C * x ^ p) x := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := p + 1) (Or.inl hx.ne')).const_mul
      (C / (p + 1))
    convert h using 1
    have hne : p + 1 ≠ 0 := hp1.ne'
    have hexp : p + 1 - 1 = p := by ring
    rw [hexp]
    field_simp
  have hM_deriv : ∀ x > 0, HasDerivAt M (M1 x) x := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := p + 2) (Or.inl hx.ne')).const_mul
      (C / ((p + 1) * (p + 2)))
    convert h using 1
    dsimp [M1]
    have hne1 : p + 1 ≠ 0 := hp1.ne'
    have hne2 : p + 2 ≠ 0 := hp2.ne'
    have hexp : p + 2 - 1 = p + 1 := by ring
    rw [hexp]
    field_simp
  have hM1_cont : ContinuousOn M1 (Icc 0 δ) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hp1.le)
  have hM_cont : ContinuousOn M (Icc 0 δ) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hp2.le)
  have hM1_zero : M1 0 = 0 := by
    dsimp [M1]
    rw [Real.zero_rpow hp1.ne', mul_zero]
  have hM_zero : M 0 = 0 := by
    dsimp [M]
    rw [Real.zero_rpow hp2.ne', mul_zero]
  have hstep1 : ∀ x ∈ Icc 0 δ, |deriv f x - deriv g x| ≤ M1 x := by
    have hmono_pos : MonotoneOn (fun x => M1 x - (deriv f x - deriv g x)) (Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) (hM1_cont.sub (hdf_cont.sub hdg_cont))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact ((hM1_deriv x hx.1).differentiableAt.sub
            ((hdiff x hx).2.2.1.sub (hdiff x hx).2.2.2)).differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
        have h := (hdiff x hx).2.2.1.hasDerivAt
        have heq : deriv (deriv f) x = iteratedDeriv 2 f x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [heq] at h
      have h2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
        have h := (hdiff x hx).2.2.2.hasDerivAt
        have heq : deriv (deriv g) x = iteratedDeriv 2 g x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [heq] at h
      rw [((hM1_deriv x hx.1).fun_sub (h1.fun_sub h2)).deriv]
      linarith [(abs_le.mp (hbound x hx)).2]
    have hmono_neg : MonotoneOn (fun x => M1 x + (deriv f x - deriv g x)) (Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) (hM1_cont.add (hdf_cont.sub hdg_cont))
        (fun x hx => by
          rw [interior_Icc] at hx
          exact ((hM1_deriv x hx.1).differentiableAt.add
            ((hdiff x hx).2.2.1.sub (hdiff x hx).2.2.2)).differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      have h1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
        have h := (hdiff x hx).2.2.1.hasDerivAt
        have heq : deriv (deriv f) x = iteratedDeriv 2 f x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [heq] at h
      have h2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
        have h := (hdiff x hx).2.2.2.hasDerivAt
        have heq : deriv (deriv g) x = iteratedDeriv 2 g x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [heq] at h
      rw [((hM1_deriv x hx.1).fun_add (h1.fun_sub h2)).deriv]
      linarith [(abs_le.mp (hbound x hx)).1]
    intro x hx
    have h1 := hmono_pos (left_mem_Icc.mpr hδ.le) hx hx.1
    have h2 := hmono_neg (left_mem_Icc.mpr hδ.le) hx hx.1
    dsimp only at h1 h2
    rw [hM1_zero, hd0, sub_self, sub_zero] at h1
    rw [hM1_zero, hd0, sub_self, add_zero] at h2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hmono_pos : MonotoneOn (fun x => M x - (f x - g x)) (Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) (hM_cont.sub (hf_cont.sub hg_cont))
      (fun x hx => by
        rw [interior_Icc] at hx
        exact ((hM_deriv x hx.1).differentiableAt.sub
          ((hdiff x hx).1.sub (hdiff x hx).2.1)).differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have h1 := (hdiff x hx).1.hasDerivAt
    have h2 := (hdiff x hx).2.1.hasDerivAt
    rw [((hM_deriv x hx.1).fun_sub (h1.fun_sub h2)).deriv]
    linarith [(abs_le.mp (hstep1 x (Ioo_subset_Icc_self hx))).2]
  have hmono_neg : MonotoneOn (fun x => M x + (f x - g x)) (Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) (hM_cont.add (hf_cont.sub hg_cont))
      (fun x hx => by
        rw [interior_Icc] at hx
        exact ((hM_deriv x hx.1).differentiableAt.add
          ((hdiff x hx).1.sub (hdiff x hx).2.1)).differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have h1 := (hdiff x hx).1.hasDerivAt
    have h2 := (hdiff x hx).2.1.hasDerivAt
    rw [((hM_deriv x hx.1).fun_add (h1.fun_sub h2)).deriv]
    linarith [(abs_le.mp (hstep1 x (Ioo_subset_Icc_self hx))).1]
  intro x hx
  have h1 := hmono_pos (left_mem_Icc.mpr hδ.le) hx hx.1
  have h2 := hmono_neg (left_mem_Icc.mpr hδ.le) hx hx.1
  dsimp only at h1 h2
  rw [hM_zero, h0, sub_self, sub_zero] at h1
  rw [hM_zero, h0, sub_self, add_zero] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Algebraic Lipschitz bound for $a \mapsto a^{3/2}$ on $[1/2, 2]$. -/
private theorem abs_rpow_three_halves_sub_le {a b : ℝ}
    (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 2) :
    |a ^ ((3 : ℝ) / 2) - b ^ ((3 : ℝ) / 2)| ≤ 24 * |a - b| := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsum_ge : (1 / 2 : ℝ) ≤ a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2) := by
    have h14 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : ((1 / 4 : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg (by norm_num) _)
    have ha_ge := le_trans h14 (Real.rpow_le_rpow (by norm_num) ha1 (by norm_num))
    have hb_ge := le_trans h14 (Real.rpow_le_rpow (by norm_num) hb1 (by norm_num))
    linarith
  have hsum_pos : 0 < a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2) := by linarith
  have hprod : (a ^ ((3 : ℝ) / 2) - b ^ ((3 : ℝ) / 2)) *
      (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2)) = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
    have ha3 : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
    have hb3 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
    linear_combination ha3 - hb3
  have heq : a ^ ((3 : ℝ) / 2) - b ^ ((3 : ℝ) / 2) =
      (a - b) * (a ^ 2 + a * b + b ^ 2) / (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2)) :=
    eq_div_of_mul_eq hsum_pos.ne' hprod
  rw [heq, abs_div, abs_mul, abs_of_pos hsum_pos]
  have hquad_nonneg : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
  have hquad_le : a ^ 2 + a * b + b ^ 2 ≤ 12 := by nlinarith
  rw [abs_of_nonneg hquad_nonneg, div_le_iff₀ hsum_pos]
  nlinarith [abs_nonneg (a - b)]

private noncomputable def bakerLow (B t : ℝ) : ℝ :=
  1 - B * t ^ 2 + (4 / 3 : ℝ) * t ^ 3 - (2 * B / 5 : ℝ) * t ^ 5 + (1 / 3 : ℝ) * t ^ 6

private noncomputable def bakerHi (B t : ℝ) : ℝ :=
  (3 * B ^ 2 / 70 : ℝ) - (2 * B / 15 : ℝ) * t + ((2 / 27 : ℝ) + B ^ 3 / 252) * t ^ 2

private noncomputable def bakerQ (B t : ℝ) : ℝ :=
  1 - (3 * B / 2 : ℝ) * t ^ 2 + 2 * t ^ 3 + (3 * B ^ 2 / 8 : ℝ) * t ^ 4 -
    (8 * B / 5 : ℝ) * t ^ 5 + ((7 / 6 : ℝ) + B ^ 3 / 16) * t ^ 6

private noncomputable def bakerRemLow (B t : ℝ) : ℝ :=
  (B ^ 2 / 10) +
    (-(19 * B / 30) + 3 * B ^ 4 / 64) * t +
    ((10 / 27 : ℝ) - B ^ 3 / 4) * t ^ 2 +
    ((249 * B ^ 2 / 200) - 3 * B ^ 5 / 64) * t ^ 3 +
    (-(28 * B / 15) + B ^ 4 / 5) * t ^ 4 +
    ((3 / 4 : ℝ) - 751 * B ^ 3 / 1200 - B ^ 6 / 256) * t ^ 5 +
    (36 * B ^ 2 / 25) * t ^ 6 -
    (7 * B / 5) * t ^ 7 +
    ((4 / 9 : ℝ) - 8 * B ^ 3 / 125) * t ^ 8 +
    (4 * B ^ 2 / 25) * t ^ 9 -
    (2 * B / 15) * t ^ 10 +
    (1 / 27 : ℝ) * t ^ 11

private noncomputable def bakerRemTotal (B t : ℝ) : ℝ :=
  bakerRemLow B t +
    bakerHi B t * (3 * bakerLow B t ^ 2 + 3 * t ^ 7 * bakerLow B t * bakerHi B t +
      t ^ 14 * bakerHi B t ^ 2)

private theorem bakerLow_cube_sub_bakerQ_sq (B t : ℝ) :
    bakerLow B t ^ 3 - bakerQ B t ^ 2 = t ^ 7 * bakerRemLow B t := by
  dsimp [bakerLow, bakerQ, bakerRemLow]
  ring

private theorem bakerExpansion_eq_low_add_hi (B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    bakerExpansion B x = bakerLow B (Real.sqrt x) + Real.sqrt x ^ 7 * bakerHi B (Real.sqrt x) := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h32 : x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [bakerExpansion_apply, h32]
  dsimp [bakerLow, bakerHi]
  generalize Real.sqrt x = t at hsq ⊢
  rw [← hsq]
  ring

private theorem sqrt_mul_iteratedDeriv_two_bakerExpansion (B : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * iteratedDeriv 2 (bakerExpansion B) x = bakerQ B (Real.sqrt x) := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hcancel : Real.sqrt x * x ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  rw [iteratedDeriv_two_bakerExpansion B hx, mul_add, ← mul_assoc, hcancel, one_mul]
  dsimp [bakerQ]
  generalize Real.sqrt x = t at hsq ⊢
  rw [← hsq]
  ring

private theorem bakerExpansion_cube_sub_bakerQ_sq (B : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    bakerExpansion B x ^ 3 - bakerQ B (Real.sqrt x) ^ 2 =
      Real.sqrt x ^ 7 * bakerRemTotal B (Real.sqrt x) := by
  rw [bakerExpansion_eq_low_add_hi B hx]
  set t := Real.sqrt x
  have hlow := bakerLow_cube_sub_bakerQ_sq B t
  dsimp [bakerRemTotal]
  linear_combination hlow

/-- **Equation (2.9) residual bound**: The 8-term Baker small-$x$ representation satisfies the
Thomas-Fermi differential equation up to $O(x^3)$ as $x \to 0^+$:
$$y_{\mathrm{Baker}}''(B, x) - \frac{y_{\mathrm{Baker}}(B, x)^{3/2}}{\sqrt{x}} = O(x^3).$$ -/
theorem bakerExpansion_ode_residual_isBigO (B : ℝ) :
    (fun x => iteratedDeriv 2 (bakerExpansion B) x - thomasFermiRHS (bakerExpansion B) x)
      =O[𝓝[>] (0 : ℝ)] (fun x => x ^ (3 : ℕ)) := by
  have hcont_rem : ContinuousOn (bakerRemTotal B) (Icc 0 1) := by
    unfold bakerRemTotal bakerRemLow bakerLow bakerHi
    fun_prop
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_rem with ⟨M, hM⟩
  have hcont_B : ContinuousAt (bakerExpansion B) 0 :=
    (hasDerivAt_bakerExpansion B le_rfl).continuousAt
  have hcont_Q : ContinuousAt (fun x => bakerQ B (Real.sqrt x)) 0 := by
    have hQ : Continuous (bakerQ B) := by unfold bakerQ; fun_prop
    exact (hQ.comp Real.continuous_sqrt).continuousAt
  have hB0 : bakerExpansion B 0 = 1 := bakerExpansion_zero B
  have hQ0 : bakerQ B (Real.sqrt 0) = 1 := by
    rw [Real.sqrt_zero]
    dsimp [bakerQ]
    ring
  have hev_B : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < bakerExpansion B x :=
    nhdsWithin_le_nhds (hcont_B.eventually (lt_mem_nhds (by rw [hB0]; norm_num)))
  have hev_Q : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < bakerQ B (Real.sqrt x) :=
    nhdsWithin_le_nhds (hcont_Q.eventually (lt_mem_nhds (by dsimp only; rw [hQ0]; norm_num)))
  have hev_lt1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  refine IsBigO.of_bound (2 * max M 0) ?_
  filter_upwards [hev_B, hev_Q, hev_lt1, self_mem_nhdsWithin] with x hxB hxQ hx1 hx0
  change 0 < x at hx0
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_le1 : Real.sqrt x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx1.le
  have hM_bound : |bakerRemTotal B (Real.sqrt x)| ≤ max M 0 := by
    have h1 := hM (Real.sqrt x) ⟨hsqrt_pos.le, hsqrt_le1⟩
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left M 0)
  have hden_ge : (1 / 2 : ℝ) ≤ bakerExpansion B x ^ ((3 : ℝ) / 2) + bakerQ B (Real.sqrt x) := by
    have h1 : 0 ≤ bakerExpansion B x ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    linarith
  have hden_pos : 0 < bakerExpansion B x ^ ((3 : ℝ) / 2) + bakerQ B (Real.sqrt x) := by linarith
  have hdiff_mul :
      Real.sqrt x * (iteratedDeriv 2 (bakerExpansion B) x - thomasFermiRHS (bakerExpansion B) x) =
        bakerQ B (Real.sqrt x) - bakerExpansion B x ^ ((3 : ℝ) / 2) := by
    rw [mul_sub, sqrt_mul_iteratedDeriv_two_bakerExpansion B hx0, thomasFermiRHS_eq_div_sqrt,
      mul_div_cancel₀ _ hsqrt_pos.ne']
  have hprod : (bakerExpansion B x ^ ((3 : ℝ) / 2) - bakerQ B (Real.sqrt x)) *
      (bakerExpansion B x ^ ((3 : ℝ) / 2) + bakerQ B (Real.sqrt x)) =
      Real.sqrt x ^ 7 * bakerRemTotal B (Real.sqrt x) := by
    have hcube : (bakerExpansion B x ^ ((3 : ℝ) / 2)) ^ 2 = bakerExpansion B x ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hfac := bakerExpansion_cube_sub_bakerQ_sq B hx0.le
    linear_combination hcube + hfac
  have hquot : |bakerQ B (Real.sqrt x) - bakerExpansion B x ^ ((3 : ℝ) / 2)| =
      Real.sqrt x ^ 7 * |bakerRemTotal B (Real.sqrt x)| /
        (bakerExpansion B x ^ ((3 : ℝ) / 2) + bakerQ B (Real.sqrt x)) := by
    rw [abs_sub_comm]
    have heq : bakerExpansion B x ^ ((3 : ℝ) / 2) - bakerQ B (Real.sqrt x) =
        Real.sqrt x ^ 7 * bakerRemTotal B (Real.sqrt x) /
          (bakerExpansion B x ^ ((3 : ℝ) / 2) + bakerQ B (Real.sqrt x)) :=
      eq_div_of_mul_eq hden_pos.ne' hprod
    rw [heq, abs_div, abs_mul, abs_of_pos (pow_pos hsqrt_pos 7), abs_of_pos hden_pos]
  have hpow6 : Real.sqrt x ^ 7 / Real.sqrt x = x ^ (3 : ℕ) := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hne : Real.sqrt x ≠ 0 := hsqrt_pos.ne'
    calc
      Real.sqrt x ^ 7 / Real.sqrt x = (Real.sqrt x ^ 2) ^ 3 := by field_simp
      _ = x ^ (3 : ℕ) := by rw [hsq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx0 3)]
  have hstep : |iteratedDeriv 2 (bakerExpansion B) x - thomasFermiRHS (bakerExpansion B) x| =
      |bakerQ B (Real.sqrt x) - bakerExpansion B x ^ ((3 : ℝ) / 2)| / Real.sqrt x := by
    rw [← hdiff_mul, abs_mul, abs_of_pos hsqrt_pos, mul_div_cancel_left₀ _ hsqrt_pos.ne']
  rw [hstep, hquot, div_right_comm, mul_div_right_comm, hpow6]
  have hnum : x ^ 3 * |bakerRemTotal B (Real.sqrt x)| ≤ x ^ 3 * max M 0 :=
    mul_le_mul_of_nonneg_left hM_bound (pow_pos hx0 3).le
  rw [div_le_iff₀ hden_pos]
  have hnonneg : 0 ≤ x ^ 3 * max M 0 := mul_nonneg (pow_pos hx0 3).le (le_max_right M 0)
  have hmul_den : x ^ 3 * max M 0 ≤ 2 * max M 0 * x ^ 3 *
      (bakerExpansion B x ^ ((3 : ℝ) / 2) + bakerQ B (Real.sqrt x)) := by
    nlinarith
  exact le_trans hnum hmul_den

/-- **Equation (2.9) Main Asymptotic Theorem**: Every positive solution $y$ of the Thomas-Fermi
boundary-value problem with initial slope $y'(0) = -B$ agrees with the 8-term Baker small-$x$
representation up to $O(x^5)$ as $x \to 0^+$:
$$y(x) - y_{\mathrm{Baker}}(B, x) = O(x^5) \quad (x \to 0^+).$$ -/
theorem sub_bakerExpansion_isBigO {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) :
    (fun x => y x - bakerExpansion B x) =O[𝓝[≥] (0 : ℝ)] (fun x => x ^ (5 : ℕ)) := by
  have hres := bakerExpansion_ode_residual_isBigO B
  rcases hres.bound with ⟨C₀, hC₀_ev⟩
  set K₀ : ℝ := max C₀ 0
  have hK₀_nonneg : 0 ≤ K₀ := le_max_right _ _
  have hcont_y : ContinuousWithinAt y (Ici 0) 0 := hy.continuousOn_Ici 0 self_mem_Ici
  have hcont_B : ContinuousAt (bakerExpansion B) 0 :=
    (hasDerivAt_bakerExpansion B le_rfl).continuousAt
  have hev_y : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < y x ∧ y x < 2 := by
    have h1 := (hcont_y.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eventually
      (lt_mem_nhds (by rw [hy.boundary.1]; norm_num : (1 / 2 : ℝ) < y 0))
    have h2 := (hcont_y.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eventually
      (gt_mem_nhds (by rw [hy.boundary.1]; norm_num : y 0 < 2))
    exact h1.and h2
  have hev_B : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < bakerExpansion B x ∧ bakerExpansion B x < 2 := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < bakerExpansion B x :=
      nhdsWithin_le_nhds (hcont_B.eventually (lt_mem_nhds (by rw [bakerExpansion_zero]; norm_num)))
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), bakerExpansion B x < 2 :=
      nhdsWithin_le_nhds (hcont_B.eventually (gt_mem_nhds (by rw [bakerExpansion_zero]; norm_num)))
    exact h1.and h2
  have hev_lt1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hev_all : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      x < 1 ∧ ((1 / 2 : ℝ) < y x ∧ y x < 2) ∧
        ((1 / 2 : ℝ) < bakerExpansion B x ∧ bakerExpansion B x < 2) ∧
        ‖iteratedDeriv 2 (bakerExpansion B) x - thomasFermiRHS (bakerExpansion B) x‖ ≤
          C₀ * ‖x ^ (3 : ℕ)‖ :=
    hev_lt1.and (hev_y.and (hev_B.and hC₀_ev))
  rcases Metric.mem_nhdsWithin_iff.mp hev_all with ⟨δ₀, hδ₀, hδ₀_prop⟩
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hprop : ∀ x ∈ Ioo 0 δ,
      (1 / 2 : ℝ) ≤ y x ∧ y x ≤ 2 ∧
        (1 / 2 : ℝ) ≤ bakerExpansion B x ∧ bakerExpansion B x ≤ 2 ∧
        |iteratedDeriv 2 (bakerExpansion B) x - thomasFermiRHS (bakerExpansion B) x| ≤
          K₀ * x ^ (3 : ℝ) := by
    intro x hx
    have hball : x ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact lt_of_lt_of_le hx.2 (le_trans (min_le_left _ _) (by linarith))
    obtain ⟨_, ⟨hy1, hy2⟩, ⟨hB1, hB2⟩, hres_x⟩ := hδ₀_prop ⟨hball, hx.1⟩
    refine ⟨hy1.le, hy2.le, hB1.le, hB2.le, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hx.1 3)] at hres_x
    have hpow : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    rw [hpow]
    exact le_trans hres_x (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_pos hx.1 3).le)
  have hcont_y_Icc : ContinuousOn y (Icc 0 δ) := hy.continuousOn_Ici.mono Icc_subset_Ici_self
  have hcont_B_Icc : ContinuousOn (bakerExpansion B) (Icc 0 δ) :=
    fun x hx => (hasDerivAt_bakerExpansion B hx.1).continuousAt.continuousWithinAt
  have hdcont_y : ContinuousOn (deriv y) (Icc 0 δ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · exact hy.continuousWithinAt_deriv_zero.mono Icc_subset_Ici_self
    · exact (hy.isSolution x hpos).2.1.continuousAt.continuousWithinAt
  have hdcont_B : ContinuousOn (deriv (bakerExpansion B)) (Icc 0 δ) := by
    have hcont_rhs : ContinuousOn
        (fun x : ℝ => (-B + x ^ 2 - (8 * B / 15 : ℝ) * x ^ 3) +
          x ^ ((1 : ℝ) / 2) *
            (2 - B * x + (3 * B ^ 2 / 20 : ℝ) * x ^ 2 +
              ((1 / 3 : ℝ) + B ^ 3 / 56) * x ^ 3)) (Icc 0 δ) := by
      have h1 : ContinuousOn (fun x : ℝ => -B + x ^ 2 - (8 * B / 15 : ℝ) * x ^ 3) (Icc 0 δ) := by
        fun_prop
      have h2 : ContinuousOn (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (Icc 0 δ) :=
        continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)
      have h3 : ContinuousOn
          (fun x : ℝ => 2 - B * x + (3 * B ^ 2 / 20 : ℝ) * x ^ 2 +
            ((1 / 3 : ℝ) + B ^ 3 / 56) * x ^ 3) (Icc 0 δ) := by fun_prop
      exact h1.add (h2.mul h3)
    exact hcont_rhs.congr fun x hx => deriv_bakerExpansion B hx.1
  have hdiff_Ioo : ∀ x ∈ Ioo 0 δ, DifferentiableAt ℝ y x ∧ DifferentiableAt ℝ (bakerExpansion B) x ∧
      DifferentiableAt ℝ (deriv y) x ∧ DifferentiableAt ℝ (deriv (bakerExpansion B)) x :=
    fun x hx => ⟨(hy.isSolution x hx.1).1, (hasDerivAt_bakerExpansion B hx.1.le).differentiableAt,
      (hy.isSolution x hx.1).2.1, (hasDerivAt_deriv_bakerExpansion B hx.1).differentiableAt⟩
  have hboot : ∀ (A q p : ℝ), 0 ≤ A → 0 ≤ q → -1 < p → p ≤ q - 1 / 2 → p ≤ 3 →
      (∀ x ∈ Icc 0 δ, |y x - bakerExpansion B x| ≤ A * x ^ q) →
      ∃ A', 0 ≤ A' ∧ ∀ x ∈ Icc 0 δ, |y x - bakerExpansion B x| ≤ A' * x ^ (p + 2) := by
    intro A q p hA hq hp hpq hp3 hprev
    have hp1 : 0 < p + 1 := by linarith
    have hp2 : 0 < p + 2 := by linarith
    refine ⟨(24 * A + K₀) / ((p + 1) * (p + 2)), by positivity, ?_⟩
    refine abs_sub_le_of_iteratedDeriv_two_bound hδ_pos hp
      hcont_y_Icc hcont_B_Icc hdcont_y hdcont_B
      (by rw [hy.boundary.1, bakerExpansion_zero])
      (by rw [hB, deriv_bakerExpansion_zero]) hdiff_Ioo ?_
    intro x hx
    obtain ⟨hy1, hy2, hB1, hB2, hres_x⟩ := hprop x hx
    have hx_le1 : x ≤ 1 := le_trans hx.2.le hδ_le1
    have htri : |iteratedDeriv 2 y x - iteratedDeriv 2 (bakerExpansion B) x| ≤
        |thomasFermiRHS y x - thomasFermiRHS (bakerExpansion B) x| +
        |iteratedDeriv 2 (bakerExpansion B) x - thomasFermiRHS (bakerExpansion B) x| := by
      rw [(hy.isSolution x hx.1).2.2]
      have := abs_sub_le (thomasFermiRHS y x) (thomasFermiRHS (bakerExpansion B) x)
        (iteratedDeriv 2 (bakerExpansion B) x)
      rwa [abs_sub_comm (thomasFermiRHS (bakerExpansion B) x)] at this
    have hrhs_diff : |thomasFermiRHS y x - thomasFermiRHS (bakerExpansion B) x| ≤
        24 * A * x ^ (q - 1 / 2) := by
      rw [thomasFermiRHS_apply, thomasFermiRHS_apply, ← sub_div, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
      have hlip := abs_rpow_three_halves_sub_le hy1 hy2 hB1 hB2
      have hprev_x := hprev x (Ioo_subset_Icc_self hx)
      have hnum : |y x ^ ((3 : ℝ) / 2) - bakerExpansion B x ^ ((3 : ℝ) / 2)| ≤ 24 * A * x ^ q := by
        linarith
      calc
        |y x ^ ((3 : ℝ) / 2) - bakerExpansion B x ^ ((3 : ℝ) / 2)| / x ^ ((1 : ℝ) / 2)
          ≤ (24 * A * x ^ q) / x ^ ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hx.1 _).le
        _ = 24 * A * x ^ (q - 1 / 2) := by
            rw [mul_div_assoc, Real.rpow_sub hx.1]
    have hxp1 : x ^ (q - 1 / 2) ≤ x ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx_le1 hpq
    have hxp2 : x ^ (3 : ℝ) ≤ x ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx_le1 hp3
    calc
      |iteratedDeriv 2 y x - iteratedDeriv 2 (bakerExpansion B) x|
        ≤ 24 * A * x ^ (q - 1 / 2) + K₀ * x ^ (3 : ℝ) := by linarith
      _ ≤ 24 * A * x ^ p + K₀ * x ^ p :=
          add_le_add (mul_le_mul_of_nonneg_left hxp1 (by positivity))
            (mul_le_mul_of_nonneg_left hxp2 hK₀_nonneg)
      _ = (24 * A + K₀) * x ^ p := by ring
  have hstep0 : ∀ x ∈ Icc 0 δ, |y x - bakerExpansion B x| ≤ 4 * x ^ (0 : ℝ) := by
    intro x hx
    rw [Real.rpow_zero, mul_one]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [hy.boundary.1, bakerExpansion_zero, sub_self, abs_zero]
      norm_num
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · have hlim_le : |y δ - bakerExpansion B δ| ≤ 4 := by
          have hcont_abs : ContinuousOn (fun t => |y t - bakerExpansion B t|) (Icc 0 δ) :=
            (hcont_y_Icc.sub hcont_B_Icc).abs
          have hlim := (hcont_abs δ (right_mem_Icc.mpr hδ_pos.le)).mono_left
            (nhdsWithin_mono δ Ioo_subset_Icc_self)
          have hmem : ∀ᶠ t in 𝓝[Ioo 0 δ] δ, |y t - bakerExpansion B t| ≤ 4 := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            obtain ⟨hy1, hy2, hB1, hB2, _⟩ := hprop t ht
            rw [abs_le]; constructor <;> linarith
          have : (𝓝[Ioo 0 δ] δ).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hδ_pos.ne]
            exact right_mem_Icc.mpr hδ_pos.le
          exact le_of_tendsto hlim hmem
        exact hlim_le
      · obtain ⟨hy1, hy2, hB1, hB2, _⟩ := hprop x ⟨hx_pos, hx_lt⟩
        rw [abs_le]; constructor <;> linarith
  rcases hboot 4 0 (-(1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstep0 with ⟨A1, hA1, hstep1⟩
  have hstep1' : ∀ x ∈ Icc 0 δ, |y x - bakerExpansion B x| ≤ A1 * x ^ ((3 : ℝ) / 2) := by
    simpa [show (-(1 : ℝ) / 2 + 2 : ℝ) = (3 : ℝ) / 2 by norm_num] using hstep1
  rcases hboot A1 ((3 : ℝ) / 2) 1 hA1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstep1' with ⟨A2, hA2, hstep2⟩
  have hstep2' : ∀ x ∈ Icc 0 δ, |y x - bakerExpansion B x| ≤ A2 * x ^ (3 : ℝ) := by
    simpa [show ((1 : ℝ) + 2 : ℝ) = 3 by norm_num] using hstep2
  rcases hboot A2 3 ((5 : ℝ) / 2) hA2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstep2' with ⟨A3, hA3, hstep3⟩
  have hstep3' : ∀ x ∈ Icc 0 δ, |y x - bakerExpansion B x| ≤ A3 * x ^ ((9 : ℝ) / 2) := by
    simpa [show ((5 : ℝ) / 2 + 2 : ℝ) = (9 : ℝ) / 2 by norm_num] using hstep3
  rcases hboot A3 ((9 : ℝ) / 2) 3 hA3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstep3' with ⟨A4, _, hstep4⟩
  refine IsBigO.of_bound A4 ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ_pos),
    eventually_mem_nhdsWithin] with x hxδ hx0
  change 0 ≤ x at hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 5)]
  have h4 := hstep4 x ⟨hx0, hxδ.le⟩
  rwa [show ((3 : ℝ) + 2 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] at h4

/-- **Equation (2.24) asymptotic error**: Every positive solution $y$ of the Thomas-Fermi
boundary-value problem with initial slope $y'(0) = -B$ agrees with the truncated second Picard
iterate $y_2(B, x) = 1 - Bx + \frac{4}{3} x^{3/2} - \frac{2B}{5} x^{5/2}$ up to $O(x^3)$ as
$x \to 0^+$. -/
theorem sub_picardIterate2_isBigO {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) :
    (fun x => y x - picardIterate2 B x) =O[𝓝[≥] (0 : ℝ)] (fun x => x ^ (3 : ℕ)) := by
  have h5 := sub_bakerExpansion_isBigO hy hB
  have h5_to_3 : (fun x : ℝ => x ^ (5 : ℕ)) =O[𝓝[≥] (0 : ℝ)] (fun x : ℝ => x ^ (3 : ℕ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
      eventually_mem_nhdsWithin] with x hx1 hx0
    change 0 ≤ x at hx0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 5),
      abs_of_nonneg (pow_nonneg hx0 3)]
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    calc
      x ^ 5 = x ^ 3 * x ^ 2 := by ring
      _ ≤ x ^ 3 * 1 := mul_le_mul_of_nonneg_left hsq (pow_nonneg hx0 3)
      _ = x ^ 3 := mul_one _
  have htail : (fun x => bakerExpansion B x - picardIterate2 B x) =O[𝓝[≥] (0 : ℝ)]
      (fun x => x ^ (3 : ℕ)) := by
    set R : ℝ → ℝ := fun t => (1 / 3 : ℝ) + (3 * B ^ 2 / 70 : ℝ) * t -
      (2 * B / 15 : ℝ) * t ^ 2 + ((2 / 27 : ℝ) + B ^ 3 / 252) * t ^ 3
    have hcont_R : ContinuousOn R (Icc 0 1) := by dsimp [R]; fun_prop
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont_R with ⟨M, hM⟩
    refine IsBigO.of_bound (max M 0) ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
      eventually_mem_nhdsWithin] with x hx1 hx0
    change 0 ≤ x at hx0
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    have h32 : x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    have h52 : x ^ ((5 : ℝ) / 2) = Real.sqrt x ^ 5 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    have hfac : bakerExpansion B x - picardIterate2 B x = x ^ 3 * R (Real.sqrt x) := by
      rw [bakerExpansion_apply, picardIterate2_apply, h32, h52]
      dsimp [R]
      generalize Real.sqrt x = t at hsq ⊢
      rw [← hsq]
      ring
    have hsqrt_le1 : Real.sqrt x ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hx1.le
    have hR_le : |R (Real.sqrt x)| ≤ max M 0 := by
      have h1 := hM (Real.sqrt x) ⟨Real.sqrt_nonneg x, hsqrt_le1⟩
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 (le_max_left M 0)
    rw [hfac, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 3),
      mul_comm (x ^ 3)]
    exact mul_le_mul_of_nonneg_right hR_le (pow_nonneg hx0 3)
  have hsum := (h5.trans h5_to_3).add htail
  refine hsum.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  ring

end Papers.arxiv_2011_09889
