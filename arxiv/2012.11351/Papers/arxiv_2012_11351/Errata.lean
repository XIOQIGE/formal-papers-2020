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
public import Papers.arxiv_2012_11351.Discrete
public import Papers.arxiv_2012_11351.Existence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourth-Order Nonlinear Navier Integro-Differential Equations: Source Discrepancy Witnesses

Concrete, genuine-carrier witnesses and counterexamples documenting the formula and statement
discrepancies in `arXiv:2012.11351v1` (`Paper2toArchive.tex`).

## Main declarations

* **Printed Green's kernel (Eq. (8))**: `Papers.arxiv_2012_11351.navierGreen0Printed`,
  `Papers.arxiv_2012_11351.navierGreen0Printed_def`,
  `Papers.arxiv_2012_11351.navierGreen0Printed_integral_one`,
  `Papers.arxiv_2012_11351.navierGreen0Printed_not_navierBVP_one`,
  `Papers.arxiv_2012_11351.integral_abs_navierGreen0Printed_half`,
  `Papers.arxiv_2012_11351.integral_abs_navierGreen0Printed_half_ne`.
* **Derivative error factor in Eq. (28) (`M₂` vs `M₁`)**: `Papers.arxiv_2012_11351.errataK`,
  `Papers.arxiv_2012_11351.errataK_def`, `Papers.arxiv_2012_11351.errataF`,
  `Papers.arxiv_2012_11351.errataF_def`, `Papers.arxiv_2012_11351.errataK_contDiffOn`,
  `Papers.arxiv_2012_11351.errataF_contDiffOn`, `Papers.arxiv_2012_11351.errataF_bound`,
  `Papers.arxiv_2012_11351.errataF_sameX_lip`,
  `Papers.arxiv_2012_11351.errata_contraction_lt_one`,
  `Papers.arxiv_2012_11351.errata_satisfies_all_hypotheses`,
  `Papers.arxiv_2012_11351.thm4_printed_M2_counterexample`.
* **Lipschitz domain and positivity-cone formulations**:
  `Papers.arxiv_2012_11351.thm1_thm2_distinct_x_counterexample`,
  `Papers.arxiv_2012_11351.printed_cone_SM_not_in_posDom`,
  `Papers.arxiv_2012_11351.thm2_printed_q_omits_M0`.
* **Four-decimal rounding in Section 4 examples**:
  `Papers.arxiv_2012_11351.ex1_rounded_L0_counterexample`,
  `Papers.arxiv_2012_11351.section4_rounded_bounds_strict`.

## Source correspondence

`Paper2toArchive.tex` (`arXiv:2012.11351v1`):
* Eq. (8) and Eq. (12) (lines 167–199): `Papers.arxiv_2012_11351.navierGreen0Printed`,
  `Papers.arxiv_2012_11351.navierGreen0Printed_integral_one`,
  `Papers.arxiv_2012_11351.navierGreen0Printed_not_navierBVP_one`,
  `Papers.arxiv_2012_11351.integral_abs_navierGreen0Printed_half_ne`.
* Theorem 2.2(ii), Theorem 2.3(ii)–(iii), and `S_M` (lines 213, 246, 252–253):
  `Papers.arxiv_2012_11351.thm1_thm2_distinct_x_counterexample`,
  `Papers.arxiv_2012_11351.printed_cone_SM_not_in_posDom`,
  `Papers.arxiv_2012_11351.thm2_printed_q_omits_M0`.
* Eq. (28) in Theorem 3.5 (lines 440–447): `Papers.arxiv_2012_11351.errataK`,
  `Papers.arxiv_2012_11351.errataF`, `Papers.arxiv_2012_11351.errata_satisfies_all_hypotheses`,
  `Papers.arxiv_2012_11351.thm4_printed_M2_counterexample`.
* Section 4 Examples 1 and 2 (lines 480, 482, 550–551):
  `Papers.arxiv_2012_11351.ex1_rounded_L0_counterexample`,
  `Papers.arxiv_2012_11351.section4_rounded_bounds_strict`.

## Formalization notes

* Eq. (8) (lines 168–173) prints `(x^2 - x + s^2)` and `(s^2 - s + x^2)` in `G_0(x, s)`
  without the coefficient `2` on the linear terms; its integral against `1` violates both
  `u''(1) = 0` and `u^{(4)} = 1`, and its midpoint `L^1` norm is `1 / 576 ≠ 5 / 384`.
* Eq. (28) (line 444) writes `M_2 p_k d + O(h^2)` for `‖V_k - u'‖` in place of
  `M_1 p_k d + O(h^2)`, which fails when `k ≡ 0` (`M_2 = 0`) and `f(x, u, v, z) = 1 + u`.
* Theorem 2.2(ii) and Theorem 2.3(ii) (lines 213, 252) quantify over distinct `x_1, x_2`;
  line 246 omits `0 ≤ φ` in `S_M`; and line 253 omits `M_0` in Theorem 2.3(iii).
* Section 4 (lines 480, 482, 550–551) rounds `12.2010`, `4.7083`, `0.0130`, `0.0143`, and
  `0.0458` strictly below the exact quantities they bound.
-/

public section

open Filter MeasureTheory ODE Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2012_11351

private lemma hasDerivAt_poly4_aux {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ a₄ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
    (hf' : f' = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2 + 4 * a₄ * s ^ 3) : HasDerivAt f f' s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s :=
    ((hasDerivAt_const s a₁).fun_mul (hasDerivAt_id s)).congr_deriv (by ring)
  have h2 := (hasDerivAt_const s a₂).fun_mul (hasDerivAt_pow 2 s)
  have h3 := (hasDerivAt_const s a₃).fun_mul (hasDerivAt_pow 3 s)
  have h4 := (hasDerivAt_const s a₄).fun_mul (hasDerivAt_pow 4 s)
  convert ((((hasDerivAt_const s a₀).fun_add h1).fun_add h2).fun_add h3).fun_add h4 using 1
  exacts [funext hf, by rw [hf']; ring]

/-! ### 1. Printed Green's Kernel Discrepancy -/

section PrintedGreen

/-- Literally printed Green's kernel `G₀(x, s)` with `(x² - x + s²)` and `(s² - s + x²)`. -/
@[expose] noncomputable def navierGreen0Printed (x s : ℝ) : ℝ :=
  (1 / 6 : ℝ) * if s ≤ x then s * (x - 1) * (x ^ 2 - x + s ^ 2)
    else x * (s - 1) * (s ^ 2 - s + x ^ 2)
/-- Definitional formula for `ODE.navierGreen0Printed`. -/
theorem navierGreen0Printed_def (x s : ℝ) : navierGreen0Printed x s = (1 / 6 : ℝ) *
    if s ≤ x then s * (x - 1) * (x ^ 2 - x + s ^ 2)
    else x * (s - 1) * (s ^ 2 - s + x ^ 2) := rfl

private lemma navierGreen0Printed_of_le {x s : ℝ} (h : s ≤ x) :
    navierGreen0Printed x s = (1 / 6 : ℝ) * (s * (x - 1) * (x ^ 2 - x + s ^ 2)) := by
  simp [navierGreen0Printed, h]

private lemma navierGreen0Printed_of_ge {x s : ℝ} (h : x ≤ s) :
    navierGreen0Printed x s = (1 / 6 : ℝ) * (x * (s - 1) * (s ^ 2 - s + x ^ 2)) := by
  rcases eq_or_lt_of_le h with rfl | hlt <;> simp [navierGreen0Printed, *]

private lemma continuous_navierGreen0Printed_right (x : ℝ) :
    Continuous (navierGreen0Printed x) := by
  have hjoint : Continuous (Function.uncurry navierGreen0Printed) := by
    change Continuous fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) *
      if p.2 ≤ p.1 then p.2 * (p.1 - 1) * (p.1 ^ 2 - p.1 + p.2 ^ 2)
      else p.1 * (p.2 - 1) * (p.2 ^ 2 - p.2 + p.1 ^ 2)
    exact continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_snd continuous_fst fun p hp ↦ by simp only [hp])
  exact hjoint.comp (continuous_const.prodMk continuous_id)

/-- Integrating `ODE.navierGreen0Printed x` over `[0, 1]` yields `(5x⁴ - 6x³ + x) / 72`
for every `x ∈ [0, 1]`. -/
theorem navierGreen0Printed_integral_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, navierGreen0Printed x s = (5 * x ^ 4 - 6 * x ^ 3 + x) / 72 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_navierGreen0Printed_right x).intervalIntegrable (μ := volume) 0 x)
    ((continuous_navierGreen0Printed_right x).intervalIntegrable (μ := volume) x 1)).symm
  let gL : ℝ → ℝ := fun s ↦ (1 / 6 : ℝ) * (s * (x - 1) * (x ^ 2 - x + s ^ 2))
  let gR : ℝ → ℝ := fun s ↦ (1 / 6 : ℝ) * (x * (s - 1) * (s ^ 2 - s + x ^ 2))
  have hL : ∫ s in (0 : ℝ)..x, navierGreen0Printed x s =
      (1 / 72 : ℝ) * (x - 1) * (9 * x ^ 4 - 6 * x ^ 3) := by
    rw [intervalIntegral.integral_congr fun _ hs ↦
      navierGreen0Printed_of_le (uIcc_of_le hx.1 ▸ hs).2]
    have hd : ∀ s ∈ [[(0 : ℝ), x]], HasDerivAt
        (fun t : ℝ ↦ (1 / 6 : ℝ) * (x - 1) * ((x ^ 2 - x) * (t ^ 2 / 2) + t ^ 4 / 4))
        (gL s) s := fun s _ ↦ hasDerivAt_poly4_aux 0 0 ((1 / 12 : ℝ) * (x - 1) * (x ^ 2 - x)) 0
      ((1 / 24 : ℝ) * (x - 1)) s (fun _ ↦ by ring) (by dsimp only [gL]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous gL).intervalIntegrable (μ := volume) 0 x)]; ring
  have hR : ∫ s in x..1, navierGreen0Printed x s =
      (1 / 72 : ℝ) * x * (1 - 12 * x ^ 2 + 20 * x ^ 3 - 9 * x ^ 4) := by
    rw [intervalIntegral.integral_congr fun _ hs ↦
      navierGreen0Printed_of_ge (uIcc_of_le hx.2 ▸ hs).1]
    have hd : ∀ s ∈ [[x, (1 : ℝ)]], HasDerivAt
        (fun t : ℝ ↦ (1 / 6 : ℝ) * x *
          (t ^ 4 / 4 - 2 * t ^ 3 / 3 + (1 + x ^ 2) * (t ^ 2 / 2) - x ^ 2 * t))
        (gR s) s := fun s _ ↦ hasDerivAt_poly4_aux 0 (-(1 / 6 : ℝ) * x ^ 3)
      ((1 / 12 : ℝ) * x * (1 + x ^ 2)) (-(1 / 9 : ℝ) * x) ((1 / 24 : ℝ) * x) s
      (fun _ ↦ by ring) (by dsimp only [gR]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous gR).intervalIntegrable (μ := volume) x 1)]; ring
  rw [hsplit, hL, hR]; ring

/-- The integral `uPrinted x = ∫ s in 0..1, navierGreen0Printed x s` against `φ ≡ 1` fails both
the Navier boundary condition `u''(1) = 0` (`u''(1) = 1 / 3`) and the differential equation
`u⁽⁴⁾ = 1` (`u⁽⁴⁾(1 / 2) = 5 / 3`), so `¬ ODE.IsNavierBVPSol (fun _ ↦ 1) uPrinted`. -/
theorem navierGreen0Printed_not_navierBVP_one :
    let uPrinted : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..1, navierGreen0Printed x s
    iteratedDerivWithin 2 uPrinted (Icc 0 1) 1 = 1 / 3 ∧
      iteratedDerivWithin 4 uPrinted (Icc 0 1) (1 / 2) = 5 / 3 ∧
      ¬ IsNavierBVPSol (fun _ ↦ 1) uPrinted := by
  intro uPrinted; let p : ℝ → ℝ := fun x ↦ (5 * x ^ 4 - 6 * x ^ 3 + x) / 72
  have hEq : EqOn uPrinted p (Icc 0 1) := fun _ hx ↦ navierGreen0Printed_integral_one hx
  have hp_cd : ContDiff ℝ 4 p := by fun_prop
  have hp1 : ∀ t, deriv p t = (20 * t ^ 3 - 18 * t ^ 2 + 1) / 72 := fun t ↦
    (hasDerivAt_poly4_aux 0 (1 / 72) 0 (-6 / 72) (5 / 72) t
      (fun _ ↦ by dsimp only [p]; ring) (by ring)).deriv
  have hp2 : ∀ t, iteratedDeriv 2 p t = (60 * t ^ 2 - 36 * t) / 72 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hp1]
    exact (hasDerivAt_poly4_aux (1 / 72) 0 (-18 / 72) (20 / 72) 0 t (fun _ ↦ by ring)
      (by ring)).deriv
  have hp3 : ∀ t, iteratedDeriv 3 p t = (120 * t - 36) / 72 := fun t ↦ by
    rw [iteratedDeriv_succ, funext hp2]
    exact (hasDerivAt_poly4_aux 0 (-36 / 72) (60 / 72) 0 0 t (fun _ ↦ by ring) (by ring)).deriv
  have hp4 : ∀ t, iteratedDeriv 4 p t = 5 / 3 := fun t ↦ by
    rw [iteratedDeriv_succ, funext hp3]
    exact (hasDerivAt_poly4_aux (-36 / 72) (120 / 72) 0 0 0 t (fun _ ↦ by ring) (by ring)).deriv
  have hud := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hu2_one : iteratedDerivWithin 2 uPrinted (Icc 0 1) 1 = 1 / 3 := by
    rw [iteratedDerivWithin_congr hEq h1_mem,
      iteratedDerivWithin_eq_iteratedDeriv hud (hp_cd.contDiffAt.of_le (by norm_num)) h1_mem,
      hp2 1]; norm_num
  have hu4_half : iteratedDerivWithin 4 uPrinted (Icc 0 1) (1 / 2) = 5 / 3 := by
    rw [iteratedDerivWithin_congr hEq hhalf_mem,
      iteratedDerivWithin_eq_iteratedDeriv hud hp_cd.contDiffAt hhalf_mem, hp4 (1 / 2)]
  exact ⟨hu2_one, hu4_half, fun hsol ↦ by
    linarith [((isNavierBVPSol_iff (fun _ ↦ 1) uPrinted).mp hsol).2.2.2.2.1]⟩

/-- Exact midpoint `L¹` integral `∫ s in 0..1, |navierGreen0Printed (1 / 2) s| = 1 / 576`. -/
theorem integral_abs_navierGreen0Printed_half :
    ∫ s in (0 : ℝ)..1, |navierGreen0Printed (1 / 2) s| = 1 / 576 := by
  have hcont := (continuous_navierGreen0Printed_right (1 / 2)).abs
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  let qL : ℝ → ℝ := fun s ↦ (1 / 48 : ℝ) * s - (1 / 12 : ℝ) * s ^ 3
  let qR : ℝ → ℝ := fun s ↦
    (1 / 48 : ℝ) - (5 / 48 : ℝ) * s + (1 / 6 : ℝ) * s ^ 2 - (1 / 12 : ℝ) * s ^ 3
  have hL : ∫ s in (0 : ℝ)..(1 / 2), |navierGreen0Printed (1 / 2) s| = 1 / 768 := by
    rw [intervalIntegral.integral_congr (g := qL) fun s hs ↦ by
      obtain ⟨hs0, hs1⟩ := uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hs
      have hval := navierGreen0Printed_of_le hs1
      rw [abs_of_nonneg (by rw [hval]; nlinarith), hval]; dsimp only [qL]; ring]
    have hd : ∀ s ∈ [[(0 : ℝ), 1 / 2]],
        HasDerivAt (fun t : ℝ ↦ (1 / 96 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4) (qL s) s :=
      fun s _ ↦ hasDerivAt_poly4_aux 0 0 (1 / 96) 0 (-(1 / 48)) s
        (fun _ ↦ by ring) (by dsimp only [qL]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous qL).intervalIntegrable (μ := volume) 0 (1 / 2))]; norm_num
  have hR : ∫ s in (1 / 2 : ℝ)..1, |navierGreen0Printed (1 / 2) s| = 1 / 2304 := by
    rw [intervalIntegral.integral_congr (g := qR) fun s hs ↦ by
      obtain ⟨hs0, hs1⟩ := uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ hs
      have hval := navierGreen0Printed_of_ge hs0
      rw [abs_of_nonpos (by rw [hval]; nlinarith [sq_nonneg (s - 1 / 2)]), hval]
      dsimp only [qR]; ring]
    have hd : ∀ s ∈ [[(1 / 2 : ℝ), 1]], HasDerivAt
        (fun t : ℝ ↦ (1 / 48 : ℝ) * t - (5 / 96 : ℝ) * t ^ 2 + (1 / 18 : ℝ) * t ^ 3 -
          (1 / 48 : ℝ) * t ^ 4) (qR s) s :=
      fun s _ ↦ hasDerivAt_poly4_aux 0 (1 / 48) (-(5 / 96)) (1 / 18) (-(1 / 48)) s
        (fun _ ↦ by ring) (by dsimp only [qR]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous qR).intervalIntegrable (μ := volume) (1 / 2) 1)]; norm_num
  rw [hsplit, hL, hR]; norm_num

/-- Midpoint `L¹` norm of `ODE.navierGreen0Printed` differs from `5 / 384`. -/
theorem integral_abs_navierGreen0Printed_half_ne :
    ∫ s in (0 : ℝ)..1, |navierGreen0Printed (1 / 2) s| ≠ 5 / 384 := by
  rw [integral_abs_navierGreen0Printed_half]; norm_num

end PrintedGreen

/-! ### 2. Derivative Error Factor Discrepancy (`M₂` vs `M₁`) -/

section Theorem4Counterexample

/-- Zero integral kernel `k(x, t) = 0` for the derivative-error counterexample. -/
@[expose] def errataK : ℝ → ℝ → ℝ := fun _ _ ↦ 0
/-- Definitional formula for `ODE.errataK`. -/
theorem errataK_def : errataK = fun _ _ ↦ 0 := rfl
@[simp, grind =] theorem errataK_apply (x t : ℝ) : errataK x t = 0 := rfl

/-- Smooth affine right-hand side `f(x, u, v, z) = 1 + u` for the derivative-error
counterexample. -/
@[expose] noncomputable def errataF : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u _ _ ↦ 1 + u
/-- Definitional formula for `ODE.errataF`. -/
theorem errataF_def : errataF = fun _ u _ _ ↦ 1 + u := rfl
@[simp, grind =] theorem errataF_apply (x u v z : ℝ) : errataF x u v z = 1 + u := rfl

private lemma kernelL1Sup_errataK : kernelL1Sup errataK = 0 :=
  (kernelL1Sup_eq_zero_iff continuousOn_const).mpr fun _ _ _ _ ↦ rfl

/-- Joint `C²` smoothness of `ODE.errataK` on `[0, 1] × [0, 1]`. -/
theorem errataK_contDiffOn :
    ContDiffOn ℝ 2 (Function.uncurry errataK) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := contDiffOn_const
/-- `C²` smoothness of `ODE.errataF` on `ODE.navierIDEDom 2 (ODE.kernelL1Sup ODE.errataK)`. -/
theorem errataF_contDiffOn :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ errataF p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom 2 (kernelL1Sup errataK)) :=
  (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ × ℝ ↦ 1 + p.2.1).contDiffOn
/-- Box bound `|errataF| ≤ 2` on `ODE.navierIDEDom 2 (ODE.kernelL1Sup ODE.errataK)`. -/
theorem errataF_bound :
    ∀ p ∈ navierIDEDom 2 (kernelL1Sup errataK), |errataF p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ 2 := by
  rintro ⟨_, u, _, _⟩ hp; rw [mem_navierIDEDom_iff] at hp
  obtain ⟨hu0, hu1⟩ := abs_le.mp hp.2.2.1; rw [errataF_apply, abs_le]; constructor <;> linarith

private lemma errataF_joint_lip :
    ∀ p₁ p₂ : ℝ × ℝ × ℝ × ℝ,
      p₁ ∈ navierIDEDom 2 (kernelL1Sup errataK) → p₂ ∈ navierIDEDom 2 (kernelL1Sup errataK) →
      |errataF p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2 - errataF p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2| ≤
        1 * |p₂.2.1 - p₁.2.1| + 0 * |p₂.2.2.1 - p₁.2.2.1| + 0 * |p₂.2.2.2 - p₁.2.2.2| := by
  rintro ⟨_, u₁, _, _⟩ ⟨_, u₂, _, _⟩ _ _
  simp only [errataF_apply, one_mul, zero_mul, add_zero]; exact le_of_eq (congrArg abs (by ring))

/-- Same-`x` Lipschitz bound `(L₀, L₁, L₂) = (1, 0, 0)` for `ODE.errataF`. -/
theorem errataF_sameX_lip :
    ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom 2 (kernelL1Sup errataK) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom 2 (kernelL1Sup errataK) →
      |errataF x u₂ v₂ z₂ - errataF x u₁ v₁ z₁| ≤
        1 * |u₂ - u₁| + 0 * |v₂ - v₁| + 0 * |z₂ - z₁| :=
  fun x u₁ v₁ z₁ u₂ v₂ z₂ h₁ h₂ ↦ errataF_joint_lip (x, u₁, v₁, z₁) (x, u₂, v₂, z₂) h₁ h₂
/-- Contraction inequality `q = 5 / 384 < 1` for `(ODE.errataF, ODE.errataK)`. -/
theorem errata_contraction_lt_one :
    1 * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) + 0 * (5 / 384 : ℝ) * kernelL1Sup errataK < 1 := by
  rw [kernelL1Sup_errataK]; norm_num

private lemma errataF_posDom_bound :
    ∀ p ∈ navierIDEPosDom 2 (kernelL1Sup errataK),
      0 ≤ errataF p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ errataF p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 2 := by
  rintro ⟨_, u, _, _⟩ hp; rw [mem_navierIDEPosDom_iff] at hp; rw [errataF_apply]
  exact ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2.1]⟩

/-- The pair `(errataF, errataK)` with `M = 2` and `(L₀, L₁, L₂) = (1, 0, 0)` simultaneously
satisfies `kernelL1Sup errataK = 0`, `C²` smoothness, box and positive-cone bounds on
`navierIDEDom 2 0` and `navierIDEPosDom 2 0`, joint Lipschitz continuity, contraction factor
`q = 5 / 384 < 1`, and strict interior positivity `0 < u x` on `(0, 1)` for the unique solution
`u = ODE.navierIDESolution`. -/
theorem errata_satisfies_all_hypotheses :
    let u := navierIDESolution errataK_contDiffOn.continuousOn zero_le_two
      zero_le_one le_rfl le_rfl errataF_contDiffOn.continuousOn errataF_bound errataF_sameX_lip
      errata_contraction_lt_one
    kernelL1Sup errataK = 0 ∧
      ContDiffOn ℝ 2 (Function.uncurry errataK) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ errataF p.1 p.2.1 p.2.2.1 p.2.2.2)
        (navierIDEDom 2 0) ∧
      (∀ p ∈ navierIDEDom 2 0, |errataF p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ 2) ∧
      (∀ p₁ p₂ : ℝ × ℝ × ℝ × ℝ, p₁ ∈ navierIDEDom 2 0 → p₂ ∈ navierIDEDom 2 0 →
        |errataF p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2 - errataF p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2| ≤
          1 * |p₂.2.1 - p₁.2.1| + 0 * |p₂.2.2.1 - p₁.2.2.1| + 0 * |p₂.2.2.2 - p₁.2.2.2|) ∧
      1 * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) + 0 * (5 / 384 : ℝ) * kernelL1Sup errataK = 5 / 384 ∧
      (5 / 384 : ℝ) < 1 ∧
      (∀ p ∈ navierIDEPosDom 2 0,
        0 ≤ errataF p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ errataF p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 2) ∧
      (∀ x, errataF x 0 0 0 = 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) := by
  intro u; have hk0 := kernelL1Sup_errataK
  have hsub := navierIDEPosDom_subset_navierIDEDom 2 (kernelL1Sup errataK)
  obtain ⟨⟨u_pos, hu_sol, hu_bd, hu_strict⟩, _⟩ := thm2_positivity
    errataK_contDiffOn.continuousOn zero_lt_two zero_le_one le_rfl le_rfl
    (errataF_contDiffOn.continuousOn.mono hsub) errataF_posDom_bound
    ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
    (fun p₁ p₂ h₁ h₂ ↦ errataF_joint_lip p₁ p₂ (hsub h₁) (hsub h₂)) (by rw [hk0]; norm_num)
  have hEq : EqOn u_pos u (Icc 0 1) := navierIDESolution_unique
    errataK_contDiffOn.continuousOn zero_le_two zero_le_one le_rfl le_rfl
    errataF_contDiffOn.continuousOn errataF_bound errataF_sameX_lip errata_contraction_lt_one
    hu_sol fun x hx ↦ ⟨by rw [abs_of_nonneg (hu_bd x hx).1]; exact (hu_bd x hx).2.1,
      (hu_bd x hx).2.2⟩
  exact ⟨hk0, errataK_contDiffOn, hk0 ▸ errataF_contDiffOn, hk0 ▸ errataF_bound,
    hk0 ▸ errataF_joint_lip, by rw [hk0]; norm_num, by norm_num, hk0 ▸ errataF_posDom_bound,
    fun _ ↦ by simp, fun x hx ↦ hEq hx ▸ (hu_bd x hx).1,
    fun x hx ↦ hEq (Ioo_subset_Icc_self hx) ▸ hu_strict x hx⟩

/-- Counterexample to the printed `M₂` coefficient in the derivative error bound
`‖V_k - u'‖ ≤ M₂ p_k d + O(h²)`: at iteration `m = 0` for `(errataF, errataK)` with `q = 5 / 384`,
no `O(N⁻²)` bound holds because `kernelL1Sup errataK = 0` while `discIterV` at `x = 0` converges
to `1 / 24` and `u'(0) > 1 / 24`. -/
theorem thm4_printed_M2_counterexample :
    let u := navierIDESolution errataK_contDiffOn.continuousOn zero_le_two
      zero_le_one le_rfl le_rfl errataF_contDiffOn.continuousOn errataF_bound errataF_sameX_lip
      errata_contraction_lt_one
    let q : ℝ := 5 / 384
    ¬ ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
      |discIterV errataF errataK N 0 i - derivWithin u (Icc 0 1) (gridNode N i)| ≤
        kernelL1Sup errataK * contIterFactor q 0 * contIterRadius errataF errataK +
          C / (N : ℝ) ^ 2 := by
  intro u q; have hall := errata_satisfies_all_hypotheses
  have hk0 : kernelL1Sup errataK = 0 := hall.1
  have hu_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := hall.2.2.2.2.2.2.2.2.2.1
  have hu_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x := hall.2.2.2.2.2.2.2.2.2.2
  have hu_sol := navierIDESolution_isSol errataK_contDiffOn.continuousOn
    zero_le_two zero_le_one le_rfl le_rfl errataF_contDiffOn.continuousOn
    errataF_bound errataF_sameX_lip errata_contraction_lt_one
  obtain ⟨hu_cd, hu0, hu1, hu20, hu21, _⟩ :=
    (isFourthOrderNavierIDESol_iff errataF errataK u).mp hu_sol
  have hrhs_cont : ContinuousOn
      (fun x ↦ errataF x (u x) (derivWithin u (Icc 0 1) x)
        (∫ t in (0 : ℝ)..1, errataK x t * u t)) (Icc 0 1) := by
    rw [show (fun x ↦ errataF x (u x) (derivWithin u (Icc 0 1) x)
      (∫ t in (0 : ℝ)..1, errataK x t * u t)) = fun x ↦ 1 + u x from funext fun _ ↦ rfl]
    exact continuousOn_const.add hu_cd.continuousOn
  have hbv := (isFourthOrderNavierIDESol_iff_Icc hrhs_cont).mp hu_sol
  have hu4_eq : EqOn (iteratedDerivWithin 4 u (Icc 0 1)) (fun s ↦ 1 + u s) (Icc 0 1) :=
    ((isNavierBVPSol_iff _ u).mp hbv).2.2.2.2.2
  have hg1_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ navierGreen1 0 s := fun s hs ↦ by
    rw [navierGreen1_zero_left hs.1]; nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.2]
  have hg1_one : navierGreenDerivOp (fun _ ↦ 1) 0 = 1 / 24 := by
    rw [navierGreenDerivOp_apply, ← integral_abs_navierGreen1_zero]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [mul_one, abs_of_nonneg (hg1_nn s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs))]
  let δ : ℝ := navierGreenDerivOp u 0
  have hδ_pos : 0 < δ := by
    rw [show δ = ∫ s in (0 : ℝ)..1, navierGreen1 0 s * u s from navierGreenDerivOp_apply u 0]
    refine intervalIntegral.integral_pos zero_lt_one
      ((continuous_navierGreen1_right 0).continuousOn.mul hu_cd.continuousOn)
      (fun s hs ↦ mul_nonneg (hg1_nn s (Ioc_subset_Icc_self hs)) (hu_nn s (Ioc_subset_Icc_self hs)))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos
        (by rw [navierGreen1_zero_left (by norm_num)]; norm_num)
        (hu_pos (1 / 2) ⟨by norm_num, by norm_num⟩)⟩
  have hdu0 : derivWithin u (Icc 0 1) 0 = 1 / 24 + δ := by
    rw [eqOn_navierGreenDerivOp_of_contDiffOn hu_cd hu0 hu1 hu20 hu21
        (left_mem_Icc.mpr zero_le_one),
      navierGreenDerivOp_congr_Icc hu4_eq 0,
      navierGreenDerivOp_add intervalIntegrable_const
        (hu_cd.continuousOn.intervalIntegrable_of_Icc zero_le_one) 0, hg1_one]
  obtain ⟨C₁, _, hprop2⟩ := prop2_green_trapezoidal_error
    (contDiffOn_const (c := (1 : ℝ)) (s := Icc 0 1))
  rintro ⟨C, _, N₀, hN₀_pos, hbound⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ((C₁ + C) / δ)
  let N : ℕ := max N₀ (max 1 K)
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN_ge_N₀
  have hN_ge_1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 K).trans (le_max_right N₀ _)
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 K).trans (le_max_right N₀ _)
  have hnode0 : gridNode N 0 = 0 := by rw [gridNode_def, intervalIntegral.trapezoidalNode_zero]
  have hquad := (hprop2 N hN_pos 0 (Nat.zero_le N)).2
  have hsum_eq : (∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen1 (gridNode N 0) (gridNode N j) * 1) =
      discIterV errataF errataK N 0 0 := by
    rw [discIterV_zero]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [errataF_apply, add_zero]
  rw [hsum_eq, hnode0, hg1_one] at hquad
  have herr := hbound N hN_ge_N₀ 0 (Nat.zero_le N)
  rw [hnode0, hdu0, hk0, zero_mul, zero_mul, zero_add] at herr
  have hδ_le : δ ≤ (C₁ + C) / (N : ℝ) ^ 2 := by
    have htri := abs_add_le (1 / 24 - discIterV errataF errataK N 0 0)
      (discIterV errataF errataK N 0 0 - (1 / 24 + δ))
    rw [show (1 / 24 - discIterV errataF errataK N 0 0) +
        (discIterV errataF errataK N 0 0 - (1 / 24 + δ)) = -δ by ring,
      abs_neg, abs_of_pos hδ_pos] at htri
    exact htri.trans ((add_le_add hquad herr).trans_eq (by ring))
  have hmul_le := (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN_pos))).mp hδ_le
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  linarith [(div_lt_iff₀ hδ_pos).mp (hK.trans_le (hK_le_N.trans hN_le_sq))]

end Theorem4Counterexample

/-! ### 3. Distinct-Coordinate Lipschitz and Positivity-Cone Discrepancies -/

section DomainAndConeDiscrepancies

private lemma kernelL1Sup_ex2K_eq : kernelL1Sup ex2K = 1 / 2 := by
  have hk_cont : ContinuousOn (Function.uncurry ex2K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (show Continuous (Function.uncurry ex2K) by
      change Continuous fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.1) * p.2; fun_prop).continuousOn
  have hint_t : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have hd : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦
      hasDerivAt_poly4_aux 0 0 (1 / 2) 0 0 t (fun _ ↦ by ring) (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable (μ := volume) 0 1)]; norm_num
  rw [kernelL1Sup_def]; refine le_antisymm (Real.sSup_le ?_ (by norm_num)) ?_
  · rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (mul_le_of_le_one_right Real.pi_pos.le hx.2)
    have hc : ∫ t in (0 : ℝ)..1, |ex2K x t| = ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * x) * t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [ex2K_def, abs_of_nonneg (mul_nonneg hsin_nn (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht).1)]
    rw [hc, intervalIntegral.integral_const_mul, hint_t]; nlinarith [Real.sin_le_one (Real.pi * x)]
  · refine le_csSup (bddAbove_kernelL1Norm hk_cont) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only; refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hint_t
    rw [ex2K_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      one_mul, abs_of_nonneg (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht).1]

/-- Distinct-`x` Lipschitz counterexample on the Example 2 nonlinearity `ODE.ex2F` and kernel
`ODE.ex2K` (`kernelL1Sup ex2K = 1 / 2`, `M = 11 / 10`): both `(0, 0, 0, 0)` and `(1 / 2, 0, 0, 0)`
belong to `navierIDEPosDom (11 / 10) (1 / 2)`, yet the distinct-coordinate Lipschitz inequality
fails for every choice of `L₀, L₁, L₂ : ℝ`. -/
theorem thm1_thm2_distinct_x_counterexample :
    kernelL1Sup ex2K = 1 / 2 ∧
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ navierIDEPosDom (11 / 10) (1 / 2) ∧
      ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ navierIDEPosDom (11 / 10) (1 / 2) ∧
      ∀ L₀ L₁ L₂ : ℝ, ¬ (|ex2F (1 / 2) 0 0 0 - ex2F 0 0 0 0| ≤
        L₀ * |(0 : ℝ) - 0| + L₁ * |(0 : ℝ) - 0| + L₂ * |(0 : ℝ) - 0|) := by
  refine ⟨kernelL1Sup_ex2K_eq, by rw [mem_navierIDEPosDom_iff]; norm_num,
    by rw [mem_navierIDEPosDom_iff]; norm_num, fun L₀ L₁ L₂ hle ↦ ?_⟩
  rw [ex2F_def, ex2F_def, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    Real.sin_pi_div_two] at hle
  simp only [mul_zero, Real.sin_zero] at hle; norm_num at hle

/-- Omitting the lower bound `0 ≤ φ` in the cone `S_M = {φ ∈ C[0, 1] | ‖φ‖ ≤ M}` allows
`φ ≡ -1` (which satisfies `|φ| ≤ 2`), whose Green's integral `u = navierGreenOp φ` has
`u(1 / 2) = -5 / 384 < 0` and therefore leaves `ODE.navierIDEPosDom 2 0`. -/
theorem printed_cone_SM_not_in_posDom :
    let φ : ℝ → ℝ := fun _ ↦ -1
    (∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ 2) ∧ navierGreenOp φ (1 / 2) = -5 / 384 ∧
      ((1 / 2 : ℝ), navierGreenOp φ (1 / 2), navierGreenDerivOp φ (1 / 2), (0 : ℝ)) ∉
        navierIDEPosDom 2 0 := by
  intro φ; have hval : navierGreenOp φ (1 / 2) = -5 / 384 := by
    have hsmul := navierGreenOp_smul (-1) (fun _ ↦ (1 : ℝ)) (1 / 2)
    rw [← show (fun _ : ℝ ↦ (-1 : ℝ) * (1 : ℝ)) = φ from funext fun _ ↦ by dsimp only [φ]; ring,
      hsmul, navierGreenOp_const_one ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨fun _ _ ↦ by dsimp only [φ]; norm_num, hval, fun hmem ↦ ?_⟩
  rw [mem_navierIDEPosDom_iff, hval] at hmem; linarith [hmem.2.2.1]

/-- Genuine positive BVP (`k ≡ 2`, `f(x, u, v, z) = 1 + z / 2`, `M = 2`) where the sharp
contraction factor `L₀ M₀ + L₁ M₁ + L₂ M₀ M₂ = 5 / 384 < 1` yields a unique strictly positive
solution via `ODE.thm2_positivity_sharp`, whereas the printed quantity `L₀ M₀ + L₁ M₁ + L₂ M₂ = 1`
omitting `M₀` violates `< 1`. -/
theorem thm2_printed_q_omits_M0 :
    let k : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ z ↦ 1 + z / 2
    kernelL1Sup k = 2 ∧
      ¬ ((0 : ℝ) * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) + (1 / 2 : ℝ) * kernelL1Sup k < 1) ∧
      (0 : ℝ) * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) +
        (1 / 2 : ℝ) * (5 / 384 : ℝ) * kernelL1Sup k < 1 ∧
      ∃ u : ℝ → ℝ, IsFourthOrderNavierIDESol f k u ∧ ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x := by
  intro k f
  have hk_cont : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const
  have hk_sup : kernelL1Sup k = 2 := by
    rw [kernelL1Sup_def]; refine le_antisymm (Real.sSup_le ?_ (by norm_num)) ?_
    · rintro _ ⟨_, _, rfl⟩; dsimp only [k]; norm_num
    · refine le_csSup (bddAbove_kernelL1Norm hk_cont) ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      dsimp only [k]; norm_num
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom 2 (kernelL1Sup k)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ 1 + p.2.2.2 / 2).continuousOn
  have hf_bound : ∀ p ∈ navierIDEPosDom 2 (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 2 := by
    rintro ⟨_, _, _, z⟩ hp; rw [mem_navierIDEPosDom_iff, hk_sup] at hp
    obtain ⟨hz0, hz1⟩ := abs_le.mp hp.2.2.2.2.2; dsimp only [f]; constructor <;> linarith
  have hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEPosDom 2 (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEPosDom 2 (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤
        0 * |u₂ - u₁| + 0 * |v₂ - v₁| + (1 / 2 : ℝ) * |z₂ - z₁| := by
    intro _ _ _ z₁ _ _ z₂ _ _; dsimp only [f]
    rw [show (1 + z₂ / 2) - (1 + z₁ / 2) = (1 / 2 : ℝ) * (z₂ - z₁) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  obtain ⟨⟨u, hu_sol, _, hu_pos⟩, _⟩ := thm2_positivity_sharp hk_cont (by norm_num : (0 : ℝ) < 2)
    le_rfl le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) hf_cont hf_bound
    ⟨0, left_mem_Icc.mpr zero_le_one, by dsimp only [f]; norm_num⟩ hf_lip (by rw [hk_sup]; norm_num)
  exact ⟨hk_sup, by rw [hk_sup]; norm_num, by rw [hk_sup]; norm_num, u, hu_sol, hu_pos⟩

end DomainAndConeDiscrepancies

/-! ### 4. Four-Decimal Rounding Discrepancies in Section 4 Examples -/

section Section4Rounding

private lemma kernelL1Sup_ex1K_eq : kernelL1Sup ex1K = 2 * Real.exp 1 / Real.pi := by
  have hk_cont : ContinuousOn (Function.uncurry ex1K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (show Continuous (Function.uncurry ex1K) by
      change Continuous fun p : ℝ × ℝ ↦ Real.exp p.1 * Real.sin (Real.pi * p.2)
      fun_prop).continuousOn
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hint_sin : ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) = 2 / Real.pi := by
    have hd : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt
        (fun s : ℝ ↦ -Real.cos (Real.pi * s) / Real.pi) (Real.sin (Real.pi * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t :=
        hasDerivAt_poly4_aux 0 Real.pi 0 0 0 t (fun _ ↦ by ring) (by ring)
      exact (((Real.hasDerivAt_cos (Real.pi * t)).comp t hlin).neg.div_const Real.pi).congr_deriv
        (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t ↦ Real.sin (Real.pi * t)).intervalIntegrable
        (μ := volume) 0 1), mul_one, mul_zero, Real.cos_pi, Real.cos_zero]; ring
  have hex1_int : ∀ x, ∫ t in (0 : ℝ)..1, |ex1K x t| = 2 * Real.exp x / Real.pi := fun x ↦ by
    have hc : ∫ t in (0 : ℝ)..1, |ex1K x t| =
        ∫ t in (0 : ℝ)..1, Real.exp x * Real.sin (Real.pi * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        obtain ⟨ht0, ht1⟩ := uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
          (mul_le_of_le_one_right Real.pi_pos.le ht1)
        rw [ex1K_def, abs_of_nonneg (mul_nonneg (Real.exp_pos x).le hsin)]
    rw [hc, intervalIntegral.integral_const_mul, hint_sin]; ring
  rw [kernelL1Sup_def]; refine le_antisymm (Real.sSup_le ?_ (by positivity)) ?_
  · rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hex1_int x]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) zero_le_two) Real.pi_pos.le
  · exact le_csSup (bddAbove_kernelL1Norm hk_cont) ⟨1, right_mem_Icc.mpr zero_le_one, hex1_int 1⟩

private lemma two_exp_one_div_pi_gt :
    (2 * 2.7182818283 / 3.141593 : ℝ) < 2 * Real.exp 1 / Real.pi := by
  rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
  nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d6, Real.pi_pos]

/-- Explicit points in `ODE.navierIDEDom 113 (ODE.kernelL1Sup ODE.ex1K)` witnessing that the
4-decimal rounded constant `L₀ = 12.2010` slightly underestimates the Lipschitz constant of
`ODE.ex1F` on `𝒟₁₁₃`: at `x = 0`, `v = 113 / 24`, `z = (5 / 384) * (2e / π) * 113`,
`u₂ = (5 / 384) * 113`, and `u₁ = u₂ - 1 / 100000`, one has
`12.2010 * |u₂ - u₁| < |ex1F 0 u₂ v z - ex1F 0 u₁ v z|`. -/
theorem ex1_rounded_L0_counterexample :
    let u₂ : ℝ := (5 / 384 : ℝ) * 113
    let u₁ : ℝ := u₂ - 1 / 100000
    let v : ℝ := 113 / 24
    let z : ℝ := (5 / 384 : ℝ) * (2 * Real.exp 1 / Real.pi) * 113
    (0, u₁, v, z) ∈ navierIDEDom 113 (kernelL1Sup ex1K) ∧
      (0, u₂, v, z) ∈ navierIDEDom 113 (kernelL1Sup ex1K) ∧
      (12.2010 : ℝ) * |u₂ - u₁| < |ex1F 0 u₂ v z - ex1F 0 u₁ v z| := by
  intro u₂ u₁ v z
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hmem₁ : (0, u₁, v, z) ∈ navierIDEDom 113 (kernelL1Sup ex1K) := by
    rw [mem_navierIDEDom_iff, kernelL1Sup_ex1K_eq]
    exact ⟨le_rfl, zero_le_one, by dsimp only [u₁, u₂]; norm_num,
      by dsimp only [v]; norm_num, by rw [abs_of_pos hz_pos]⟩
  have hmem₂ : (0, u₂, v, z) ∈ navierIDEDom 113 (kernelL1Sup ex1K) := by
    rw [mem_navierIDEDom_iff, kernelL1Sup_ex1K_eq]
    exact ⟨le_rfl, zero_le_one, by dsimp only [u₂]; norm_num,
      by dsimp only [v]; norm_num, by rw [abs_of_pos hz_pos]⟩
  have hdiff : ex1F 0 u₂ v z - ex1F 0 u₁ v z = (1 / 100000 : ℝ) * ((u₂ + u₁) * z + v) := by
    rw [ex1F_def, ex1F_def]; dsimp only [u₁]; ring
  have hsub_abs : |u₂ - u₁| = 1 / 100000 := by dsimp only [u₁]; norm_num
  have hz_gt : (5 / 384 : ℝ) * (2 * 2.7182818283 / 3.141593) * 113 < z := by
    dsimp only [z]; nlinarith [two_exp_one_div_pi_gt]
  have hslope_gt : (12.2010 : ℝ) < (u₂ + u₁) * z + v := by dsimp only [u₁, u₂, v]; nlinarith
  have hrhs_pos : 0 < (1 / 100000 : ℝ) * ((u₂ + u₁) * z + v) := by nlinarith
  exact ⟨hmem₁, hmem₂, by rw [hdiff, abs_of_pos hrhs_pos, hsub_abs]; nlinarith⟩

/-- Strict inequalities showing that the 4-decimal constants `12.2010`, `4.7083`, `0.0130`,
`0.0143`, and `0.0458` in Section 4 are strictly smaller than the exact expressions they round. -/
theorem section4_rounded_bounds_strict :
    (12.2010 : ℝ) < 2 * ((5 / 384 : ℝ) * 113) *
        ((5 / 384 : ℝ) * (2 * Real.exp 1 / Real.pi) * 113) + (1 / 24 : ℝ) * 113 ∧
      (4.7083 : ℝ) < (1 / 24 : ℝ) * 113 ∧
      (0.0130 : ℝ) < 2 * (5 / 384 : ℝ) * (1 / 2 : ℝ) ∧
      (0.0143 : ℝ) < (5 / 384 : ℝ) * (11 / 10 : ℝ) ∧
      (0.0458 : ℝ) < (1 / 24 : ℝ) * (11 / 10 : ℝ) :=
  ⟨by nlinarith [two_exp_one_div_pi_gt], by norm_num, by norm_num, by norm_num, by norm_num⟩

end Section4Rounding

end Papers.arxiv_2012_11351
