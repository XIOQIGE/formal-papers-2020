module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.StaticDefs

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Set.Card

/-!
# Polar Representation and Oscillatory Monopole Solutions

Polar-variable ansatz `(W, W') = (ρ cos ω, ρ sin ω)` and local oscillatory solution theory for
both the exterior (`r > M`) and interior (`0 < r < M`) static Yang–Mills monopole equations in
extremal Reissner–Nordström black hole spacetime under standard Lean axioms.

## Main declarations
`extPolarRhsRho`, `extPolarRhsOmega`, `IsExtPolarSolOn`, `IsExtPolarSol`,
`isExtPolarSol_iff_isExtPolarSolOn`, `IsExtPolarSol.reconstruct_profile`,
`IsExtPolarSol.isExtStaticSol`, `IsExtPolarSolOn.rho_pos`, `IsExtPolarSol.rho_pos`,
`IsExtPolarSolOn.unique`, `IsExtPolarSol.even_of_omega_zero`,
`IsExtPolarSol.odd_of_omega_half_pi`, `IsExtPolarSol.deriv_omega_bounds`,
`exists_extPolarSol_small_rho`, `IsOddHalfPiMultiple`, `cos_eq_zero_iff_isOddHalfPiMultiple`,
`extPolar_zeros_of_small_rho`, `exists_extOscillatorySol_with_prescribed_zeros`,
`extPolar_at_half_pi_ne_zero`, `exists_extPolar_at_half_pi_counterexample`,
`intPolarRhsRho`, `intPolarRhsOmega`, `IsIntPolarSolOn`, `IsIntPolarSol`,
`isIntPolarSol_iff_isIntPolarSolOn`, `IsIntPolarSolOn.rho_pos`, `IsIntPolarSol.rho_pos`,
`IsIntPolarSol.reconstruct_profile`, `IsIntPolarSol.isIntStaticSol`,
`inv_tanh_half_lt_two_iff`, `inv_tanh_half_anti_on_Ioi`, `log_three_lt_neg_intConformal_iff`,
`log_three_lt_neg_log_one_sub_div_iff`, `exists_intOscillatorySol_with_prescribed_zeros`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 6, Eqs. `(6.1)`–`(6.11)`, line 681.
In Section 6 (line 681), when `b = ω(0)` is an odd multiple of `π / 2`, the initial zero of `W` at
the left endpoint of `[0, x_n]` occurs at `x = 0` (`W(0) = a cos b = 0`), giving the `(n + 1)`-
element zero set `{0, x_1, ..., x_n}`, rather than at `x = b` (`W(b) > 0` for `b = π / 2`; see
`extPolar_at_half_pi_ne_zero` and `exists_extPolar_at_half_pi_counterexample`).
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter Function
open scoped Topology

/-! ### Private analytic, ODE, and zero-counting helpers -/
section PrivateHelpers

private theorem abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_lt_one (Real.cosh_pos u), abs_lt, Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]

private theorem continuous_tanh_half : Continuous (fun x : ℝ ↦ Real.tanh (x / 2)) := by
  have heq : (fun x : ℝ ↦ Real.tanh (x / 2)) = fun x ↦ Real.sinh (x / 2) / Real.cosh (x / 2) :=
    funext fun x ↦ Real.tanh_eq_sinh_div_cosh (x / 2)
  rw [heq]
  exact Continuous.div (Real.continuous_sinh.comp (continuous_id'.div_const 2))
    (Real.continuous_cosh.comp (continuous_id'.div_const 2))
    fun x ↦ (Real.cosh_pos (x / 2)).ne'

private theorem abs_sin_mul_cos_le_half (θ : ℝ) : |Real.sin θ * Real.cos θ| ≤ 1 / 2 := by
  rw [abs_le]
  have h1 := sq_nonneg (Real.sin θ - Real.cos θ)
  have h2 := sq_nonneg (Real.sin θ + Real.cos θ)
  have h3 := Real.sin_sq_add_cos_sq θ
  constructor <;> nlinarith

private theorem cos_pow_four_le_one (θ : ℝ) : Real.cos θ ^ 4 ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one θ) 4
  rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) _), one_pow] at h
  exact h

private theorem hasDerivAt_comp_neg {f : ℝ → ℝ} {df x : ℝ} (hf : HasDerivAt f df (-x)) :
    HasDerivAt (fun t ↦ f (-t)) (-df) x := by
  have h1 := (hf.comp x (hasDerivAt_neg x)).congr_deriv (by ring : df * -1 = -df)
  exact h1.congr_of_eventuallyEq (f := fun t ↦ f (-t)) (Eventually.of_forall fun _ ↦ rfl)

private theorem hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {x : ℝ} (h : HasDerivAt γ v x) :
    HasDerivAt (fun t ↦ (γ t).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {x : ℝ} (h : HasDerivAt γ v x) :
    HasDerivAt (fun t ↦ (γ t).2) v.2 x :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h

private theorem eq_of_zero_deriv_on_Icc {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF_cont : ContinuousOn F (Icc a b)) (hF_deriv : ∀ r ∈ Ioo a b, HasDerivAt F 0 r) :
    F b = F a := by
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hab hF_cont hF_deriv
  have h0 : F b - F a = 0 :=
    (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  linarith

private theorem linear_ode_exp_factor {I : Set ℝ} (hI : I.OrdConnected) {ρ g : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ I) (hg_cont : ContinuousOn g I)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt ρ (g t * ρ t) I t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ C : ℝ, ρ b * Real.exp C = ρ a := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  let G : ℝ → ℝ := fun s ↦ g (projIcc a b hab.le s)
  have hG_cont : Continuous G :=
    (hg_cont.mono hsub).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hab.le)))
      fun s ↦ (projIcc a b hab.le s).2
  let P : ℝ → ℝ := fun r ↦ ∫ s in a..r, G s
  let F : ℝ → ℝ := fun r ↦ ρ r * Real.exp (-P r)
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun r ↦
    (hG_cont.integral_hasStrictDerivAt a r).hasDerivAt.continuousAt
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hρ_cont.mono hsub).mul (Real.continuous_exp.comp hP_cont.neg).continuousOn
  have hF_deriv : ∀ r ∈ Ioo a b, HasDerivAt F 0 r := fun r hr ↦ by
    have hr_cc : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hρ_at : HasDerivAt ρ (g r * ρ r) r :=
      ((hderiv r (hsub hr_cc)).mono hsub).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hP_at : HasDerivAt P (g r) r := by
      simpa only [G, projIcc_of_mem hab.le hr_cc] using
        (hG_cont.integral_hasStrictDerivAt a r).hasDerivAt
    have hexp_at : HasDerivAt (fun s ↦ Real.exp (-P s)) (Real.exp (-P r) * (-g r)) r :=
      ((Real.hasDerivAt_exp (-P r)).comp r hP_at.fun_neg).congr_of_eventuallyEq
        (f := fun s ↦ Real.exp (-P s)) (Eventually.of_forall fun _ ↦ rfl)
    exact (hρ_at.fun_mul hexp_at).congr_deriv (by ring)
  have hEq : F b = F a := eq_of_zero_deriv_on_Icc hab hF_cont hF_deriv
  have hFa : F a = ρ a := by simp [F, P, intervalIntegral.integral_same]
  exact ⟨-P b, hEq.trans hFa⟩

private theorem pos_of_linear_ode_on {I : Set ℝ} (hI : I.OrdConnected) {ρ g : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ I) (hg_cont : ContinuousOn g I)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt ρ (g t * ρ t) I t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hpos : 0 < ρ t₀) :
    ∀ t ∈ I, 0 < ρ t := by
  intro t ht
  rcases lt_trichotomy t t₀ with htt₀ | rfl | ht₀t
  · obtain ⟨C, hC⟩ := linear_ode_exp_factor hI hρ_cont hg_cont hderiv ht ht₀ htt₀
    rw [← hC]; exact mul_pos hpos (Real.exp_pos C)
  · exact hpos
  · obtain ⟨C, hC⟩ := linear_ode_exp_factor hI hρ_cont hg_cont hderiv ht₀ ht ht₀t
    exact pos_of_mul_pos_left (hC.symm ▸ hpos) (Real.exp_pos C).le

private def clampR (R u : ℝ) : ℝ := max (-R) (min R u)

private theorem clampR_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) : clampR R u = u := by
  rcases abs_le.mp hu with ⟨h1, h2⟩
  simp [clampR, min_eq_right h2, max_eq_right h1]

private theorem abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampR R u| ≤ R := by
  rw [clampR, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_clampR_sub_le (R u v : ℝ) : |clampR R u - clampR R v| ≤ |u - v| := by
  have h1 := le_abs_self (u - v)
  have h2 := neg_le_abs (u - v)
  have hmin : |min R u - min R v| ≤ |u - v| := by
    rcases le_total R u with hRu | huR <;> rcases le_total R v with hRv | hvR <;>
      simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;> linarith
  have hm1 := (abs_le.mp hmin).1
  have hm2 := (abs_le.mp hmin).2
  rcases le_total (-R) (min R u) with ha | ha <;> rcases le_total (-R) (min R v) with hb | hb <;>
    simp only [clampR, max_eq_left, max_eq_right, *] <;> rw [abs_le] <;> constructor <;> linarith

private theorem continuous_clampR (R : ℝ) : Continuous (clampR R) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A B La Lb d : ℝ}
    (ha : |a₁| ≤ A) (hb : |b₂| ≤ B) (hda : |a₁ - a₂| ≤ La * d) (hdb : |b₁ - b₂| ≤ Lb * d)
    (hA : 0 ≤ A) (hLa : 0 ≤ La) (hd : 0 ≤ d) :
    |a₁ * b₁ - a₂ * b₂| ≤ (A * Lb + B * La) * d := by
  have heq : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [heq]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ A * (Lb * d) + (La * d) * B :=
        add_le_add (mul_le_mul ha hdb (abs_nonneg _) hA)
          (mul_le_mul hda hb (abs_nonneg _) (mul_nonneg hLa hd))
    _ = (A * Lb + B * La) * d := by ring

private noncomputable def genPolarCutoffField (s : ℝ) (T : ℝ → ℝ) (R : ℝ) (t : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := clampR R p.1
  (T t * r * Real.sin p.2 ^ 2 + s * r ^ 3 * Real.cos p.2 ^ 3 * Real.sin p.2,
   -s + T t * Real.sin p.2 * Real.cos p.2 + s * r ^ 2 * Real.cos p.2 ^ 4)

private theorem continuousOn_genPolarCutoffField (s : ℝ) {T : ℝ → ℝ} {a b : ℝ} (R : ℝ)
    (hT : ContinuousOn T (Icc a b)) :
    ContinuousOn (uncurry (genPolarCutoffField s T R)) (Icc a b ×ˢ univ) := by
  have hT' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ T q.1) (Icc a b ×ˢ univ) :=
    hT.comp continuousOn_fst fun q hq ↦ hq.1
  have hr : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ clampR R q.2.1) (Icc a b ×ˢ univ) :=
    ((continuous_clampR R).comp (continuous_fst.comp continuous_snd)).continuousOn
  have hsin : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Real.sin q.2.2) (Icc a b ×ˢ univ) :=
    (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hcos : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Real.cos q.2.2) (Icc a b ×ˢ univ) :=
    (Real.continuous_cos.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hs_const : ContinuousOn (fun _ : ℝ × (ℝ × ℝ) ↦ s) (Icc a b ×ˢ univ) := continuousOn_const
  have hns_const : ContinuousOn (fun _ : ℝ × (ℝ × ℝ) ↦ -s) (Icc a b ×ˢ univ) := continuousOn_const
  exact ContinuousOn.prodMk
    (((hT'.mul hr).mul (hsin.pow 2)).add
      (((hs_const.mul (hr.pow 3)).mul (hcos.pow 3)).mul hsin))
    ((hns_const.add ((hT'.mul hsin).mul hcos)).add
      ((hs_const.mul (hr.pow 2)).mul (hcos.pow 4)))

private theorem norm_genPolarCutoffField_sub_le {s : ℝ} (hs : |s| ≤ 1) {T : ℝ → ℝ} {M R t : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hTt : |T t| ≤ M) (p q : ℝ × ℝ) :
    ‖genPolarCutoffField s T R t p - genPolarCutoffField s T R t q‖ ≤
      (3 * M * (R + 1) + 7 * (R + 1) ^ 3) * ‖p - q‖ := by
  let d := ‖p - q‖
  have hd : 0 ≤ d := norm_nonneg _
  let r₁ := clampR R p.1
  let r₂ := clampR R q.1
  have hr₁ : |r₁| ≤ R := abs_clampR_le hR p.1
  have hr₂ : |r₂| ≤ R := abs_clampR_le hR q.1
  have hdr : |r₁ - r₂| ≤ 1 * d := by
    rw [one_mul]; exact (abs_clampR_sub_le R p.1 q.1).trans (norm_fst_le (p - q))
  have hdω : |p.2 - q.2| ≤ 1 * d := by rw [one_mul]; exact norm_snd_le (p - q)
  have hdsin : |Real.sin p.2 - Real.sin q.2| ≤ 1 * d :=
    (Real.abs_sin_sub_sin_le p.2 q.2).trans hdω
  have hdcos : |Real.cos p.2 - Real.cos q.2| ≤ 1 * d :=
    (Real.abs_cos_sub_cos_le p.2 q.2).trans hdω
  have hs1 := Real.abs_sin_le_one p.2; have hs2 := Real.abs_sin_le_one q.2
  have hc1 := Real.abs_cos_le_one p.2; have hc2 := Real.abs_cos_le_one q.2
  have hdr2 : |r₁ ^ 2 - r₂ ^ 2| ≤ (2 * R) * d := by
    rw [sq, sq]
    exact (abs_mul_sub_mul_le hr₁ hr₂ hdr hdr hR zero_le_one hd).trans_eq (by ring)
  have hdr3 : |r₁ ^ 3 - r₂ ^ 3| ≤ (3 * R ^ 2) * d := by
    have hr1_2 : |r₁ ^ 2| ≤ R ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr₁ 2
    rw [show r₁ ^ 3 = r₁ ^ 2 * r₁ by ring, show r₂ ^ 3 = r₂ ^ 2 * r₂ by ring]
    exact (abs_mul_sub_mul_le hr1_2 hr₂ hdr2 hdr (sq_nonneg R) (by positivity) hd).trans_eq
      (by ring)
  have hdsin2 : |Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2| ≤ 2 * d := by
    rw [sq, sq]
    exact (abs_mul_sub_mul_le hs1 hs2 hdsin hdsin zero_le_one zero_le_one hd).trans_eq (by ring)
  have hdcos2 : |Real.cos p.2 ^ 2 - Real.cos q.2 ^ 2| ≤ 2 * d := by
    rw [sq, sq]
    exact (abs_mul_sub_mul_le hc1 hc2 hdcos hdcos zero_le_one zero_le_one hd).trans_eq (by ring)
  have hdcos3 : |Real.cos p.2 ^ 3 - Real.cos q.2 ^ 3| ≤ 3 * d := by
    have hc1_2 : |Real.cos p.2 ^ 2| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc1 2
    rw [show Real.cos p.2 ^ 3 = Real.cos p.2 ^ 2 * Real.cos p.2 by ring,
      show Real.cos q.2 ^ 3 = Real.cos q.2 ^ 2 * Real.cos q.2 by ring]
    exact (abs_mul_sub_mul_le hc1_2 hc2 hdcos2 hdcos zero_le_one zero_le_two hd).trans_eq (by ring)
  have hdcos4 : |Real.cos p.2 ^ 4 - Real.cos q.2 ^ 4| ≤ 4 * d := by
    have hc1_2 : |Real.cos p.2 ^ 2| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc1 2
    have hc2_2 : |Real.cos q.2 ^ 2| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc2 2
    rw [show Real.cos p.2 ^ 4 = Real.cos p.2 ^ 2 * Real.cos p.2 ^ 2 by ring,
      show Real.cos q.2 ^ 4 = Real.cos q.2 ^ 2 * Real.cos q.2 ^ 2 by ring]
    exact (abs_mul_sub_mul_le hc1_2 hc2_2 hdcos2 hdcos2 zero_le_one zero_le_two hd).trans_eq
      (by ring)
  have hterm1 : |r₁ * Real.sin p.2 ^ 2 - r₂ * Real.sin q.2 ^ 2| ≤ (2 * R + 1) * d := by
    have hs2_2 : |Real.sin q.2 ^ 2| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hs2 2
    exact (abs_mul_sub_mul_le hr₁ hs2_2 hdr hdsin2 hR zero_le_one hd).trans_eq (by ring)
  have hc3s : |Real.cos p.2 ^ 3 * Real.sin p.2 - Real.cos q.2 ^ 3 * Real.sin q.2| ≤ 4 * d := by
    have hc1_3 : |Real.cos p.2 ^ 3| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc1 3
    exact (abs_mul_sub_mul_le hc1_3 hs2 hdcos3 hdsin zero_le_one (by norm_num) hd).trans_eq
      (by ring)
  have hterm2 : |r₁ ^ 3 * (Real.cos p.2 ^ 3 * Real.sin p.2) -
      r₂ ^ 3 * (Real.cos q.2 ^ 3 * Real.sin q.2)| ≤ (4 * R ^ 3 + 3 * R ^ 2) * d := by
    have hr1_3 : |r₁ ^ 3| ≤ R ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr₁ 3
    have hc2_3 : |Real.cos q.2 ^ 3| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc2 3
    have hcs2 : |Real.cos q.2 ^ 3 * Real.sin q.2| ≤ 1 := by
      rw [abs_mul]; linarith [mul_le_mul hc2_3 hs2 (abs_nonneg _) zero_le_one]
    exact (abs_mul_sub_mul_le hr1_3 hcs2 hdr3 hc3s (pow_nonneg hR 3) (by positivity) hd).trans_eq
      (by ring)
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hR3 : 0 ≤ R ^ 3 := pow_nonneg hR 3
  have hMR : 0 ≤ M * R := mul_nonneg hM hR
  have hcomp1 : |(genPolarCutoffField s T R t p).1 - (genPolarCutoffField s T R t q).1| ≤
      (3 * M * (R + 1) + 7 * (R + 1) ^ 3) * d := by
    dsimp only [genPolarCutoffField]
    have heq : (T t * r₁ * Real.sin p.2 ^ 2 + s * r₁ ^ 3 * Real.cos p.2 ^ 3 * Real.sin p.2) -
        (T t * r₂ * Real.sin q.2 ^ 2 + s * r₂ ^ 3 * Real.cos q.2 ^ 3 * Real.sin q.2) =
        T t * (r₁ * Real.sin p.2 ^ 2 - r₂ * Real.sin q.2 ^ 2) +
          s * (r₁ ^ 3 * (Real.cos p.2 ^ 3 * Real.sin p.2) -
            r₂ ^ 3 * (Real.cos q.2 ^ 3 * Real.sin q.2)) := by ring
    rw [heq]
    calc _ ≤ |T t * (r₁ * Real.sin p.2 ^ 2 - r₂ * Real.sin q.2 ^ 2)| +
          |s * (r₁ ^ 3 * (Real.cos p.2 ^ 3 * Real.sin p.2) -
            r₂ ^ 3 * (Real.cos q.2 ^ 3 * Real.sin q.2))| := abs_add_le _ _
      _ = |T t| * |r₁ * Real.sin p.2 ^ 2 - r₂ * Real.sin q.2 ^ 2| +
          |s| * |r₁ ^ 3 * (Real.cos p.2 ^ 3 * Real.sin p.2) -
            r₂ ^ 3 * (Real.cos q.2 ^ 3 * Real.sin q.2)| := by rw [abs_mul, abs_mul]
      _ ≤ M * ((2 * R + 1) * d) + 1 * ((4 * R ^ 3 + 3 * R ^ 2) * d) :=
          add_le_add (mul_le_mul hTt hterm1 (abs_nonneg _) hM)
            (mul_le_mul hs hterm2 (abs_nonneg _) zero_le_one)
      _ = (2 * (M * R) + M + 4 * R ^ 3 + 3 * R ^ 2) * d := by ring
      _ ≤ (3 * M * (R + 1) + 7 * (R + 1) ^ 3) * d :=
          mul_le_mul_of_nonneg_right (by linarith) hd
  have hsc : |Real.sin p.2 * Real.cos p.2 - Real.sin q.2 * Real.cos q.2| ≤ 2 * d :=
    (abs_mul_sub_mul_le hs1 hc2 hdsin hdcos zero_le_one zero_le_one hd).trans_eq (by ring)
  have hr2c4 : |r₁ ^ 2 * Real.cos p.2 ^ 4 - r₂ ^ 2 * Real.cos q.2 ^ 4| ≤
      (4 * R ^ 2 + 2 * R) * d := by
    have hr1_2 : |r₁ ^ 2| ≤ R ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr₁ 2
    have hc2_4 : |Real.cos q.2 ^ 4| ≤ 1 := by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hc2 4
    exact (abs_mul_sub_mul_le hr1_2 hc2_4 hdr2 hdcos4 hR2 (by positivity) hd).trans_eq (by ring)
  have hcomp2 : |(genPolarCutoffField s T R t p).2 - (genPolarCutoffField s T R t q).2| ≤
      (3 * M * (R + 1) + 7 * (R + 1) ^ 3) * d := by
    dsimp only [genPolarCutoffField]
    have heq : (-s + T t * Real.sin p.2 * Real.cos p.2 + s * r₁ ^ 2 * Real.cos p.2 ^ 4) -
        (-s + T t * Real.sin q.2 * Real.cos q.2 + s * r₂ ^ 2 * Real.cos q.2 ^ 4) =
        T t * (Real.sin p.2 * Real.cos p.2 - Real.sin q.2 * Real.cos q.2) +
          s * (r₁ ^ 2 * Real.cos p.2 ^ 4 - r₂ ^ 2 * Real.cos q.2 ^ 4) := by ring
    rw [heq]
    calc _ ≤ |T t * (Real.sin p.2 * Real.cos p.2 - Real.sin q.2 * Real.cos q.2)| +
          |s * (r₁ ^ 2 * Real.cos p.2 ^ 4 - r₂ ^ 2 * Real.cos q.2 ^ 4)| := abs_add_le _ _
      _ = |T t| * |Real.sin p.2 * Real.cos p.2 - Real.sin q.2 * Real.cos q.2| +
          |s| * |r₁ ^ 2 * Real.cos p.2 ^ 4 - r₂ ^ 2 * Real.cos q.2 ^ 4| := by rw [abs_mul, abs_mul]
      _ ≤ M * (2 * d) + 1 * ((4 * R ^ 2 + 2 * R) * d) :=
          add_le_add (mul_le_mul hTt hsc (abs_nonneg _) hM)
            (mul_le_mul hs hr2c4 (abs_nonneg _) zero_le_one)
      _ = (2 * M + 4 * R ^ 2 + 2 * R) * d := by ring
      _ ≤ (3 * M * (R + 1) + 7 * (R + 1) ^ 3) * d :=
          mul_le_mul_of_nonneg_right (by linarith) hd
  rw [Prod.norm_def]
  exact max_le hcomp1 hcomp2

/-- Small-amplitude existence and continuous dependence for the generalized polar system. -/
private theorem exists_small_genPolarSol {s : ℝ} (hs : |s| ≤ 1) {T : ℝ → ℝ} {c d t₀ : ℝ}
    (hct₀ : c < t₀) (ht₀d : t₀ < d) (b : ℝ) {r_max : ℝ} (hr_pos : 0 < r_max) (hr_le : r_max ≤ 1)
    (hT_cont : ContinuousOn T (Icc c d)) {M : ℝ} (hM : 0 ≤ M)
    (hT_bound : ∀ t ∈ Icc c d, |T t| ≤ M) :
    ∃ a₀ > 0, ∀ a ∈ Ioc 0 a₀, ∃ ρ ω : ℝ → ℝ,
      (ρ t₀ = a ∧ ω t₀ = b) ∧
      (∀ t ∈ Icc c d, |ρ t| ≤ r_max) ∧
      ∀ t ∈ Ioo c d,
        HasDerivAt ρ
          (T t * ρ t * Real.sin (ω t) ^ 2 +
            s * ρ t ^ 3 * Real.cos (ω t) ^ 3 * Real.sin (ω t)) t ∧
        HasDerivAt ω
          (-s + T t * Real.sin (ω t) * Real.cos (ω t) + s * ρ t ^ 2 * Real.cos (ω t) ^ 4) t := by
  let F := genPolarCutoffField s T 1
  let L := 3 * M * (1 + 1) + 7 * (1 + 1) ^ 3
  have hL_pos : 0 ≤ L := by positivity
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hct₀.le, ht₀d.le⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc c d ×ˢ univ) :=
    continuousOn_genPolarCutoffField s 1 hT_cont
  have hF_lip : ∀ t ∈ Icc c d, ∀ p q, ‖F t p - F t q‖ ≤ L * ‖p - q‖ :=
    fun t ht p q ↦ norm_genPolarCutoffField_sub_le hs hM zero_le_one (hT_bound t ht) p q
  let Fω : ℝ → ℝ → ℝ := fun t ω ↦ -s + T t * Real.sin ω * Real.cos ω
  have hFω_cont : ContinuousOn (uncurry Fω) (Icc c d ×ˢ univ) := by
    have hT' : ContinuousOn (fun q : ℝ × ℝ ↦ T q.1) (Icc c d ×ˢ univ) :=
      hT_cont.comp continuousOn_fst fun q hq ↦ hq.1
    have hsin : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sin q.2) (Icc c d ×ˢ univ) :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hcos : ContinuousOn (fun q : ℝ × ℝ ↦ Real.cos q.2) (Icc c d ×ˢ univ) :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hns : ContinuousOn (fun _ : ℝ × ℝ ↦ -s) (Icc c d ×ˢ univ) := continuousOn_const
    exact hns.add ((hT'.mul hsin).mul hcos)
  have hFω_lip : ∀ t ∈ Icc c d, ∀ u v, ‖Fω t u - Fω t v‖ ≤ (2 * M) * ‖u - v‖ := by
    intro t ht u v
    have hduv : |u - v| ≤ 1 * ‖u - v‖ := by simp [Real.norm_eq_abs]
    have hds : |Real.sin u - Real.sin v| ≤ 1 * ‖u - v‖ :=
      (Real.abs_sin_sub_sin_le u v).trans hduv
    have hdc : |Real.cos u - Real.cos v| ≤ 1 * ‖u - v‖ :=
      (Real.abs_cos_sub_cos_le u v).trans hduv
    have hsc : |Real.sin u * Real.cos u - Real.sin v * Real.cos v| ≤ 2 * ‖u - v‖ :=
      (abs_mul_sub_mul_le (Real.abs_sin_le_one u) (Real.abs_cos_le_one v)
        hds hdc zero_le_one zero_le_one (norm_nonneg (u - v))).trans_eq (by ring)
    rw [Real.norm_eq_abs]
    have heq : Fω t u - Fω t v = T t * (Real.sin u * Real.cos u - Real.sin v * Real.cos v) := by
      dsimp only [Fω]; ring
    rw [heq, abs_mul]
    calc |T t| * |Real.sin u * Real.cos u - Real.sin v * Real.cos v|
        ≤ M * (2 * ‖u - v‖) := mul_le_mul (hT_bound t ht) hsc (abs_nonneg _) hM
      _ = (2 * M) * ‖u - v‖ := by ring
  let ω₀ := ODE.nonautFlow Fω c d t₀ b
  let γ₀ := ODE.nonautFlow F c d t₀ (0, b)
  have hγ₀_eq : EqOn (fun t ↦ ((0 : ℝ), ω₀ t)) γ₀ (Icc c d) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ht₀_mem hF_cont hF_lip
      (continuousOn_const.prodMk (ODE.continuousOn_nonautFlow ht₀_mem hFω_cont hFω_lip b))
      (by simp [ω₀, ODE.nonautFlow_init Fω ht₀_mem]) fun t ht ↦ ?_
    have h0 : clampR 1 (0 : ℝ) = 0 := clampR_eq_of_abs_le (by simp)
    have hFt : F t (0, ω₀ t) = (0, Fω t (ω₀ t)) := by
      simp [F, genPolarCutoffField, Fω, h0]
    rw [hFt]
    exact (hasDerivAt_const t (0 : ℝ)).prodMk
      (ODE.hasDerivAt_nonautFlow ht₀_mem hFω_cont hFω_lip b ht)
  let B := max (t₀ - c) (d - t₀)
  let a₀ := r_max * Real.exp (-L * B)
  refine ⟨a₀, mul_pos hr_pos (Real.exp_pos _), fun a ha ↦ ?_⟩
  let γ := ODE.nonautFlow F c d t₀ (a, b)
  have hdist_init : dist (a, b) ((0 : ℝ), b) = a := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ha.1, dist_self b, max_eq_left ha.1.le]
  have hr_le_rmax : ∀ t ∈ Icc c d, |(γ t).1| ≤ r_max := fun t ht ↦ by
    have hγ₀_fst : (γ₀ t).1 = 0 := by rw [← hγ₀_eq ht]
    have hdist := ODE.dist_nonautFlow_self_le ht₀_mem ht hF_cont hF_lip (a, b) (0, b)
    have habs_t : |t - t₀| ≤ B := by
      rw [abs_le]
      exact ⟨by linarith [ht.1, le_max_left (t₀ - c) (d - t₀)],
        by linarith [ht.2, le_max_right (t₀ - c) (d - t₀)]⟩
    calc |(γ t).1| = |(γ t).1 - (γ₀ t).1| := by rw [hγ₀_fst, sub_zero]
      _ ≤ ‖γ t - γ₀ t‖ := norm_fst_le (γ t - γ₀ t)
      _ = dist (γ t) (γ₀ t) := (dist_eq_norm _ _).symm
      _ ≤ dist (a, b) (0, b) * Real.exp (L * |t - t₀|) := hdist
      _ = a * Real.exp (L * |t - t₀|) := by rw [hdist_init]
      _ ≤ a₀ * Real.exp (L * B) :=
          mul_le_mul ha.2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_t hL_pos))
            (Real.exp_pos _).le (mul_pos hr_pos (Real.exp_pos _)).le
      _ = r_max := by
          dsimp only [a₀]; rw [mul_assoc, ← Real.exp_add]; simp
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, ?_, hr_le_rmax, fun t ht ↦ ?_⟩
  · have hinit := ODE.nonautFlow_init F ht₀_mem (a, b)
    exact ⟨congrArg Prod.fst hinit, congrArg Prod.snd hinit⟩
  · have ht_cc : t ∈ Icc c d := Ioo_subset_Icc_self ht
    have hclamp : clampR 1 (γ t).1 = (γ t).1 :=
      clampR_eq_of_abs_le ((hr_le_rmax t ht_cc).trans hr_le)
    have hderiv_γ := ODE.hasDerivAt_nonautFlow ht₀_mem hF_cont hF_lip (a, b) ht
    have hF_eq : F t (γ t) =
        (T t * (γ t).1 * Real.sin (γ t).2 ^ 2 +
          s * (γ t).1 ^ 3 * Real.cos (γ t).2 ^ 3 * Real.sin (γ t).2,
         -s + T t * Real.sin (γ t).2 * Real.cos (γ t).2 +
          s * (γ t).1 ^ 2 * Real.cos (γ t).2 ^ 4) := by
      simp only [F, genPolarCutoffField, hclamp]
    rw [hF_eq] at hderiv_γ
    exact ⟨hasDerivAt_fst hderiv_γ, hasDerivAt_snd hderiv_γ⟩

/-- Uniqueness on any order-connected interval `I` for the generalized polar system. -/
private theorem unique_genPolarSolOn {s : ℝ} (hs : |s| ≤ 1) {I : Set ℝ} (hI : I.OrdConnected)
    {T ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ} (hT_cont : ContinuousOn T I)
    (hρ₁ : ContinuousOn ρ₁ I) (hω₁ : ContinuousOn ω₁ I)
    (hρ₂ : ContinuousOn ρ₂ I) (hω₂ : ContinuousOn ω₂ I)
    (hd₁ : ∀ t ∈ I,
      HasDerivWithinAt ρ₁
        (T t * ρ₁ t * Real.sin (ω₁ t) ^ 2 +
          s * ρ₁ t ^ 3 * Real.cos (ω₁ t) ^ 3 * Real.sin (ω₁ t)) I t ∧
      HasDerivWithinAt ω₁
        (-s + T t * Real.sin (ω₁ t) * Real.cos (ω₁ t) + s * ρ₁ t ^ 2 * Real.cos (ω₁ t) ^ 4) I t)
    (hd₂ : ∀ t ∈ I,
      HasDerivWithinAt ρ₂
        (T t * ρ₂ t * Real.sin (ω₂ t) ^ 2 +
          s * ρ₂ t ^ 3 * Real.cos (ω₂ t) ^ 3 * Real.sin (ω₂ t)) I t ∧
      HasDerivWithinAt ω₂
        (-s + T t * Real.sin (ω₂ t) * Real.cos (ω₂ t) + s * ρ₂ t ^ 2 * Real.cos (ω₂ t) ^ 4) I t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hinit_ρ : ρ₁ t₀ = ρ₂ t₀) (hinit_ω : ω₁ t₀ = ω₂ t₀) :
    ∀ t ∈ I, ρ₁ t = ρ₂ t ∧ ω₁ t = ω₂ t := by
  intro t ht
  let a := min t₀ t
  let b := max t₀ t
  have hsub : Icc a b ⊆ I := by simpa only [uIcc, a, b] using hI.uIcc_subset ht₀ ht
  have ht₀_ab : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_ab : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨CT, hCT⟩ := isCompact_Icc.exists_bound_of_continuousOn (hT_cont.mono hsub)
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hρ₁.mono hsub)
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hρ₂.mono hsub)
  let M := max CT 0
  let R := max (max C1 C2) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hR : 0 ≤ R := le_max_right _ _
  have hT_b : ∀ τ ∈ Icc a b, |T τ| ≤ M := fun τ hτ ↦
    (Real.norm_eq_abs (T τ) ▸ hCT τ hτ).trans (le_max_left _ _)
  let F := genPolarCutoffField s T R
  let L := 3 * M * (R + 1) + 7 * (R + 1) ^ 3
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) :=
    continuousOn_genPolarCutoffField s R (hT_cont.mono hsub)
  have hF_lip : ∀ τ ∈ Icc a b, ∀ p q, ‖F τ p - F τ q‖ ≤ L * ‖p - q‖ :=
    fun τ hτ p q ↦ norm_genPolarCutoffField_sub_le hs hM hR (hT_b τ hτ) p q
  have heq₁ : EqOn (fun τ ↦ (ρ₁ τ, ω₁ τ)) (ODE.nonautFlow F a b t₀ (ρ₁ t₀, ω₁ t₀)) (Icc a b) := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀_ab hF_cont hF_lip
      ((hρ₁.mono hsub).prodMk (hω₁.mono hsub)) rfl fun τ hτ ↦ ?_
    have hr : |ρ₁ τ| ≤ R :=
      (Real.norm_eq_abs (ρ₁ τ) ▸ hC1 τ hτ).trans
        ((le_max_left C1 C2).trans (le_max_left _ 0))
    have hcl : clampR R (ρ₁ τ) = ρ₁ τ := clampR_eq_of_abs_le hr
    have hFτ : F τ (ρ₁ τ, ω₁ τ) =
        (T τ * ρ₁ τ * Real.sin (ω₁ τ) ^ 2 +
          s * ρ₁ τ ^ 3 * Real.cos (ω₁ τ) ^ 3 * Real.sin (ω₁ τ),
         -s + T τ * Real.sin (ω₁ τ) * Real.cos (ω₁ τ) +
          s * ρ₁ τ ^ 2 * Real.cos (ω₁ τ) ^ 4) := by
      simp only [F, genPolarCutoffField, hcl]
    rw [hFτ]
    exact ((hd₁ τ (hsub hτ)).1.mono hsub).prodMk ((hd₁ τ (hsub hτ)).2.mono hsub)
  have heq₂ : EqOn (fun τ ↦ (ρ₂ τ, ω₂ τ)) (ODE.nonautFlow F a b t₀ (ρ₁ t₀, ω₁ t₀)) (Icc a b) := by
    refine ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀_ab hF_cont hF_lip
      ((hρ₂.mono hsub).prodMk (hω₂.mono hsub)) (Prod.ext hinit_ρ.symm hinit_ω.symm) fun τ hτ ↦ ?_
    have hr : |ρ₂ τ| ≤ R :=
      (Real.norm_eq_abs (ρ₂ τ) ▸ hC2 τ hτ).trans
        ((le_max_right C1 C2).trans (le_max_left _ 0))
    have hcl : clampR R (ρ₂ τ) = ρ₂ τ := clampR_eq_of_abs_le hr
    have hFτ : F τ (ρ₂ τ, ω₂ τ) =
        (T τ * ρ₂ τ * Real.sin (ω₂ τ) ^ 2 +
          s * ρ₂ τ ^ 3 * Real.cos (ω₂ τ) ^ 3 * Real.sin (ω₂ τ),
         -s + T τ * Real.sin (ω₂ τ) * Real.cos (ω₂ τ) +
          s * ρ₂ τ ^ 2 * Real.cos (ω₂ τ) ^ 4) := by
      simp only [F, genPolarCutoffField, hcl]
    rw [hFτ]
    exact ((hd₂ τ (hsub hτ)).1.mono hsub).prodMk ((hd₂ τ (hsub hτ)).2.mono hsub)
  have hpt : (ρ₁ t, ω₁ t) = (ρ₂ t, ω₂ t) := (heq₁ ht_ab).trans (heq₂ ht_ab).symm
  exact ⟨congrArg Prod.fst hpt, congrArg Prod.snd hpt⟩

end PrivateHelpers

/-! ### 1. Exterior Polar Representation -/
section ExteriorPolar

/-- Radial right-hand side `tanh(x / 2) ρ sin² ω + ρ³ cos³ ω sin ω` of the exterior polar ODE
system. -/
noncomputable def extPolarRhsRho (x ρ ω : ℝ) : ℝ :=
  Real.tanh (x / 2) * ρ * Real.sin ω ^ 2 + ρ ^ 3 * Real.cos ω ^ 3 * Real.sin ω

theorem extPolarRhsRho_def : extPolarRhsRho = fun x ρ ω ↦
    Real.tanh (x / 2) * ρ * Real.sin ω ^ 2 + ρ ^ 3 * Real.cos ω ^ 3 * Real.sin ω := by rfl

@[simp, grind =] theorem extPolarRhsRho_apply (x ρ ω : ℝ) :
    extPolarRhsRho x ρ ω =
      Real.tanh (x / 2) * ρ * Real.sin ω ^ 2 + ρ ^ 3 * Real.cos ω ^ 3 * Real.sin ω := by rfl

/-- Angular right-hand side `-1 + tanh(x / 2) sin ω cos ω + ρ² cos⁴ ω` of the exterior polar ODE
system. -/
noncomputable def extPolarRhsOmega (x ρ ω : ℝ) : ℝ :=
  -1 + Real.tanh (x / 2) * Real.sin ω * Real.cos ω + ρ ^ 2 * Real.cos ω ^ 4

theorem extPolarRhsOmega_def : extPolarRhsOmega = fun x ρ ω ↦
    -1 + Real.tanh (x / 2) * Real.sin ω * Real.cos ω + ρ ^ 2 * Real.cos ω ^ 4 := by rfl

@[simp, grind =] theorem extPolarRhsOmega_apply (x ρ ω : ℝ) :
    extPolarRhsOmega x ρ ω =
      -1 + Real.tanh (x / 2) * Real.sin ω * Real.cos ω + ρ ^ 2 * Real.cos ω ^ 4 := by rfl

/-- Within-set solution predicate for the exterior polar ODE system on `I ⊆ ℝ`. -/
def IsExtPolarSolOn (I : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  ContinuousOn ρ I ∧ ContinuousOn ω I ∧
    ∀ x ∈ I, HasDerivWithinAt ρ (extPolarRhsRho x (ρ x) (ω x)) I x ∧
      HasDerivWithinAt ω (extPolarRhsOmega x (ρ x) (ω x)) I x

theorem isExtPolarSolOn_def (I : Set ℝ) (ρ ω : ℝ → ℝ) :
    IsExtPolarSolOn I ρ ω = (ContinuousOn ρ I ∧ ContinuousOn ω I ∧
      ∀ x ∈ I, HasDerivWithinAt ρ (extPolarRhsRho x (ρ x) (ω x)) I x ∧
        HasDerivWithinAt ω (extPolarRhsOmega x (ρ x) (ω x)) I x) := by rfl

@[simp, grind =] theorem isExtPolarSolOn_iff {I : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsExtPolarSolOn I ρ ω ↔ ContinuousOn ρ I ∧ ContinuousOn ω I ∧
      ∀ x ∈ I, HasDerivWithinAt ρ (extPolarRhsRho x (ρ x) (ω x)) I x ∧
        HasDerivWithinAt ω (extPolarRhsOmega x (ρ x) (ω x)) I x := by rfl

/-- Pointwise `HasDerivAt` solution predicate for the exterior polar ODE system on `I ⊆ ℝ`. -/
def IsExtPolarSol (I : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, HasDerivAt ρ (extPolarRhsRho x (ρ x) (ω x)) x ∧
    HasDerivAt ω (extPolarRhsOmega x (ρ x) (ω x)) x

theorem isExtPolarSol_def (I : Set ℝ) (ρ ω : ℝ → ℝ) :
    IsExtPolarSol I ρ ω = (∀ x ∈ I, HasDerivAt ρ (extPolarRhsRho x (ρ x) (ω x)) x ∧
      HasDerivAt ω (extPolarRhsOmega x (ρ x) (ω x)) x) := by rfl

@[simp, grind =] theorem isExtPolarSol_iff {I : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsExtPolarSol I ρ ω ↔ ∀ x ∈ I, HasDerivAt ρ (extPolarRhsRho x (ρ x) (ω x)) x ∧
      HasDerivAt ω (extPolarRhsOmega x (ρ x) (ω x)) x := by rfl

/-- Every `IsExtPolarSol` solution restricts to `IsExtPolarSolOn`. -/
theorem IsExtPolarSol.isExtPolarSolOn {I : Set ℝ} {ρ ω : ℝ → ℝ} (h : IsExtPolarSol I ρ ω) :
    IsExtPolarSolOn I ρ ω :=
  ⟨fun x hx ↦ (h x hx).1.continuousAt.continuousWithinAt,
   fun x hx ↦ (h x hx).2.continuousAt.continuousWithinAt,
   fun x hx ↦ ⟨(h x hx).1.hasDerivWithinAt, (h x hx).2.hasDerivWithinAt⟩⟩

/-- On an open set `I`, `IsExtPolarSol` and `IsExtPolarSolOn` are equivalent. -/
theorem isExtPolarSol_iff_isExtPolarSolOn {I : Set ℝ} (hI : IsOpen I) {ρ ω : ℝ → ℝ} :
    IsExtPolarSol I ρ ω ↔ IsExtPolarSolOn I ρ ω :=
  ⟨IsExtPolarSol.isExtPolarSolOn, fun h x hx ↦
    ⟨(h.2.2 x hx).1.hasDerivAt (hI.mem_nhds hx), (h.2.2 x hx).2.hasDerivAt (hI.mem_nhds hx)⟩⟩

/-- Reconstruction of a `C²` exterior static monopole profile `W(x) = ρ(x) cos(ω(x))` with
`W'(x) = ρ(x) sin(ω(x))` on any open set `I`. -/
theorem IsExtPolarSol.reconstruct_profile {I : Set ℝ} (hI : IsOpen I) {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSol I ρ ω) :
    let W := fun x ↦ ρ x * Real.cos (ω x)
    ContDiffOn ℝ 2 W I ∧
      (∀ x ∈ I, deriv W x = ρ x * Real.sin (ω x)) ∧
      ∀ x ∈ I, deriv (deriv W) x - Real.tanh (x / 2) * deriv W x + W x * (1 - W x ^ 2) = 0 := by
  intro W
  have hW_hd : ∀ x ∈ I, HasDerivAt W (ρ x * Real.sin (ω x)) x := fun x hx ↦ by
    obtain ⟨hρ, hω⟩ := hsol x hx
    have hcos : HasDerivAt (fun t ↦ Real.cos (ω t))
        (-Real.sin (ω x) * extPolarRhsOmega x (ρ x) (ω x)) x :=
      ((Real.hasDerivAt_cos (ω x)).comp x hω).congr_of_eventuallyEq
        (f := fun t ↦ Real.cos (ω t)) (Eventually.of_forall fun _ ↦ rfl)
    refine (hρ.fun_mul hcos).congr_deriv ?_
    simp only [extPolarRhsRho_apply, extPolarRhsOmega_apply]; ring
  have hdW_eq : ∀ x ∈ I, deriv W x = ρ x * Real.sin (ω x) := fun x hx ↦ (hW_hd x hx).deriv
  let W₁ : ℝ → ℝ := fun x ↦ ρ x * Real.sin (ω x)
  let W₂ : ℝ → ℝ := fun x ↦
    Real.tanh (x / 2) * ρ x * Real.sin (ω x) - ρ x * Real.cos (ω x) +
      ρ x ^ 3 * Real.cos (ω x) ^ 3
  have hW₁_hd : ∀ x ∈ I, HasDerivAt W₁ (W₂ x) x := fun x hx ↦ by
    obtain ⟨hρ, hω⟩ := hsol x hx
    have hsin : HasDerivAt (fun t ↦ Real.sin (ω t))
        (Real.cos (ω x) * extPolarRhsOmega x (ρ x) (ω x)) x :=
      ((Real.hasDerivAt_sin (ω x)).comp x hω).congr_of_eventuallyEq
        (f := fun t ↦ Real.sin (ω t)) (Eventually.of_forall fun _ ↦ rfl)
    refine (hρ.fun_mul hsin).congr_deriv ?_
    simp only [W₂, extPolarRhsRho_apply, extPolarRhsOmega_apply]
    linear_combination (Real.tanh (x / 2) * ρ x * Real.sin (ω x) +
      ρ x ^ 3 * Real.cos (ω x) ^ 3) * Real.sin_sq_add_cos_sq (ω x)
  have hd2W : ∀ x ∈ I, deriv (deriv W) x = W₂ x := fun x hx ↦ by
    have hev : deriv W =ᶠ[𝓝 x] W₁ := by
      filter_upwards [hI.mem_nhds hx] with y hy using hdW_eq y hy
    exact hev.deriv_eq.trans (hW₁_hd x hx).deriv
  have hcont_ρ : ContinuousOn ρ I := hsol.isExtPolarSolOn.1
  have hcont_ω : ContinuousOn ω I := hsol.isExtPolarSolOn.2.1
  have hW₂_cont : ContinuousOn W₂ I :=
    (((continuous_tanh_half.continuousOn.mul hcont_ρ).mul
      (Real.continuous_sin.comp_continuousOn hcont_ω)).sub
      (hcont_ρ.mul (Real.continuous_cos.comp_continuousOn hcont_ω))).add
      ((hcont_ρ.pow 3).mul ((Real.continuous_cos.comp_continuousOn hcont_ω).pow 3))
  have hC1_dW : ContDiffOn ℝ 1 (deriv W) I := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hI]
    have hd_on : DifferentiableOn ℝ (deriv W) I := fun x hx ↦ by
      have hev : deriv W =ᶠ[𝓝 x] W₁ := by
        filter_upwards [hI.mem_nhds hx] with y hy using hdW_eq y hy
      exact ((hW₁_hd x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    have h0_on : ContDiffOn ℝ 0 (deriv (deriv W)) I := by
      rw [contDiffOn_zero]
      exact hW₂_cont.congr fun x hx ↦ hd2W x hx
    exact ⟨hd_on, fun h ↦ by simp at h, h0_on⟩
  have hC2_W : ContDiffOn ℝ 2 W I := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hI]
    exact ⟨fun x hx ↦ (hW_hd x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hC1_dW⟩
  refine ⟨hC2_W, hdW_eq, fun x hx ↦ ?_⟩
  rw [hd2W x hx, hdW_eq x hx]
  dsimp only [W, W₂]; ring

/-- Full-line exterior polar solutions induce global exterior static monopole solutions. -/
theorem IsExtPolarSol.isExtStaticSol {ρ ω : ℝ → ℝ} (hsol : IsExtPolarSol univ ρ ω) :
    IsExtStaticSol (fun x ↦ ρ x * Real.cos (ω x)) := by
  obtain ⟨hC2, _, heq⟩ := hsol.reconstruct_profile isOpen_univ
  rw [isExtStaticSol_iff]
  exact ⟨contDiffOn_univ.mp hC2, fun x ↦ heq x (mem_univ x)⟩

/-- Strict positivity preservation for `ρ` on any order-connected interval `I`. -/
theorem IsExtPolarSolOn.rho_pos {I : Set ℝ} (hI : I.OrdConnected) {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSolOn I ρ ω) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hpos : 0 < ρ x₀) :
    ∀ x ∈ I, 0 < ρ x := by
  let g : ℝ → ℝ := fun x ↦
    Real.tanh (x / 2) * Real.sin (ω x) ^ 2 + ρ x ^ 2 * Real.cos (ω x) ^ 3 * Real.sin (ω x)
  have hg_cont : ContinuousOn g I :=
    (continuous_tanh_half.continuousOn.mul
      ((Real.continuous_sin.comp_continuousOn hsol.2.1).pow 2)).add
      (((hsol.1.pow 2).mul ((Real.continuous_cos.comp_continuousOn hsol.2.1).pow 3)).mul
        (Real.continuous_sin.comp_continuousOn hsol.2.1))
  refine pos_of_linear_ode_on hI hsol.1 hg_cont (fun x hx ↦ ?_) hx₀ hpos
  refine (hsol.2.2 x hx).1.congr_deriv ?_
  rw [extPolarRhsRho_apply]; dsimp only [g]; ring

/-- Open-interval positivity preservation for `IsExtPolarSol`. -/
theorem IsExtPolarSol.rho_pos {I : Set ℝ} (hI : I.OrdConnected) {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSol I ρ ω) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hpos : 0 < ρ x₀) :
    ∀ x ∈ I, 0 < ρ x :=
  hsol.isExtPolarSolOn.rho_pos hI hx₀ hpos

/-- Initial-value uniqueness for the exterior polar ODE system on any order-connected interval. -/
theorem IsExtPolarSolOn.unique {I : Set ℝ} (hI : I.OrdConnected) {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (h₁ : IsExtPolarSolOn I ρ₁ ω₁) (h₂ : IsExtPolarSolOn I ρ₂ ω₂)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hρ : ρ₁ x₀ = ρ₂ x₀) (hω : ω₁ x₀ = ω₂ x₀) :
    ∀ x ∈ I, ρ₁ x = ρ₂ x ∧ ω₁ x = ω₂ x := by
  refine unique_genPolarSolOn (s := 1) (by norm_num) hI continuous_tanh_half.continuousOn
    h₁.1 h₁.2.1 h₂.1 h₂.2.1 (fun t ht ↦ ?_) (fun t ht ↦ ?_) hx₀ hρ hω
  · obtain ⟨hr, ho⟩ := h₁.2.2 t ht
    exact ⟨hr.congr_deriv (by simp), ho.congr_deriv (by simp)⟩
  · obtain ⟨hr, ho⟩ := h₂.2.2 t ht
    exact ⟨hr.congr_deriv (by simp), ho.congr_deriv (by simp)⟩

/-- Even reflection symmetry when `ω(0) = 0`: on `(-T, T)`, `ρ(-x) = ρ(x)`, `ω(-x) = -ω(x)`, and
`W(-x) = W(x)`. -/
theorem IsExtPolarSol.even_of_omega_zero {T : ℝ} (hT : 0 < T) {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSol (Ioo (-T) T) ρ ω) (hω0 : ω 0 = 0) :
    ∀ x ∈ Ioo (-T) T, ρ (-x) = ρ x ∧ ω (-x) = -ω x ∧
      ρ (-x) * Real.cos (ω (-x)) = ρ x * Real.cos (ω x) := by
  let ρ' : ℝ → ℝ := fun x ↦ ρ (-x)
  let ω' : ℝ → ℝ := fun x ↦ -ω (-x)
  have hsol' : IsExtPolarSol (Ioo (-T) T) ρ' ω' := fun x hx ↦ by
    have hnx : -x ∈ Ioo (-T) T := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨hρ, hω⟩ := hsol (-x) hnx
    have hdρ : HasDerivAt ρ' (-extPolarRhsRho (-x) (ρ (-x)) (ω (-x))) x := hasDerivAt_comp_neg hρ
    have hdω : HasDerivAt ω' (extPolarRhsOmega (-x) (ρ (-x)) (ω (-x))) x :=
      (hasDerivAt_comp_neg hω).fun_neg.congr_deriv (neg_neg _)
    refine ⟨hdρ.congr_deriv ?_, hdω.congr_deriv ?_⟩
    · simp only [ρ', ω', extPolarRhsRho_apply, neg_div, Real.tanh_neg, Real.sin_neg,
        Real.cos_neg]; ring
    · simp only [ρ', ω', extPolarRhsOmega_apply, neg_div, Real.tanh_neg, Real.sin_neg,
        Real.cos_neg]; ring
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  have huniq := hsol'.isExtPolarSolOn.unique ordConnected_Ioo hsol.isExtPolarSolOn h0
    (by simp [ρ']) (by simp [ω', hω0])
  intro x hx
  obtain ⟨hr, ho⟩ := huniq x hx
  dsimp only [ρ', ω'] at hr ho
  have ho' : ω (-x) = -ω x := by linarith
  exact ⟨hr, ho', by rw [hr, ho', Real.cos_neg]⟩

/-- Odd reflection symmetry when `ω(0) = π / 2`: on `(-T, T)`, `ρ(-x) = ρ(x)`,
`ω(-x) = π - ω(x)`, and `W(-x) = -W(x)`. -/
theorem IsExtPolarSol.odd_of_omega_half_pi {T : ℝ} (hT : 0 < T) {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSol (Ioo (-T) T) ρ ω) (hω0 : ω 0 = Real.pi / 2) :
    ∀ x ∈ Ioo (-T) T, ρ (-x) = ρ x ∧ ω (-x) = Real.pi - ω x ∧
      ρ (-x) * Real.cos (ω (-x)) = -(ρ x * Real.cos (ω x)) := by
  let ρ' : ℝ → ℝ := fun x ↦ ρ (-x)
  let ω' : ℝ → ℝ := fun x ↦ Real.pi - ω (-x)
  have hsol' : IsExtPolarSol (Ioo (-T) T) ρ' ω' := fun x hx ↦ by
    have hnx : -x ∈ Ioo (-T) T := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨hρ, hω⟩ := hsol (-x) hnx
    have hdρ : HasDerivAt ρ' (-extPolarRhsRho (-x) (ρ (-x)) (ω (-x))) x := hasDerivAt_comp_neg hρ
    have hdω : HasDerivAt ω' (extPolarRhsOmega (-x) (ρ (-x)) (ω (-x))) x :=
      ((hasDerivAt_const x Real.pi).fun_sub (hasDerivAt_comp_neg hω)).congr_deriv (by ring)
    refine ⟨hdρ.congr_deriv ?_, hdω.congr_deriv ?_⟩
    · simp only [ρ', ω', extPolarRhsRho_apply, neg_div, Real.tanh_neg, Real.sin_pi_sub,
        Real.cos_pi_sub]; ring
    · simp only [ρ', ω', extPolarRhsOmega_apply, neg_div, Real.tanh_neg, Real.sin_pi_sub,
        Real.cos_pi_sub]; ring
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  have huniq := hsol'.isExtPolarSolOn.unique ordConnected_Ioo hsol.isExtPolarSolOn h0
    (by simp [ρ']) (by simp [ω', hω0]; ring)
  intro x hx
  obtain ⟨hr, ho⟩ := huniq x hx
  dsimp only [ρ', ω'] at hr ho
  have ho' : ω (-x) = Real.pi - ω x := by linarith
  exact ⟨hr, ho', by rw [hr, ho', Real.cos_pi_sub]; ring⟩

end ExteriorPolar

/-! ### 2. Continuous Dependence, Angular Velocity Bounds, and Prescribed Zeros -/
section ExteriorOscillatory

/-- Pointwise angular velocity bounds `-3 / 2 ≤ ω'(x) ≤ -1 / 4` whenever `|ρ(x)| ≤ 1 / 2`. -/
theorem IsExtPolarSol.deriv_omega_bounds {I : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSol I ρ ω) {x : ℝ} (hx : x ∈ I) (hρ : |ρ x| ≤ 1 / 2) :
    -3 / 2 ≤ deriv ω x ∧ deriv ω x ≤ -1 / 4 := by
  rw [(hsol x hx).2.deriv, extPolarRhsOmega_apply]
  have ht : |Real.tanh (x / 2)| ≤ 1 := (abs_tanh_lt_one (x / 2)).le
  have hsc : |Real.sin (ω x) * Real.cos (ω x)| ≤ 1 / 2 := abs_sin_mul_cos_le_half (ω x)
  have hprod : |Real.tanh (x / 2) * (Real.sin (ω x) * Real.cos (ω x))| ≤ 1 / 2 := by
    rw [abs_mul]; linarith [mul_le_mul ht hsc (abs_nonneg _) zero_le_one]
  have hprod_le := (abs_le.mp hprod).2
  have hprod_ge := (abs_le.mp hprod).1
  have hr2 : ρ x ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (ρ x)) hρ 2
    rw [sq_abs] at h; linarith
  have hc4_nonneg : 0 ≤ Real.cos (ω x) ^ 4 := Even.pow_nonneg (by decide) _
  have hc4_le : Real.cos (ω x) ^ 4 ≤ 1 := cos_pow_four_le_one (ω x)
  have hrc : 0 ≤ ρ x ^ 2 * Real.cos (ω x) ^ 4 := mul_nonneg (sq_nonneg _) hc4_nonneg
  have hrc_le : ρ x ^ 2 * Real.cos (ω x) ^ 4 ≤ 1 / 4 := by
    linarith [mul_le_mul hr2 hc4_le hc4_nonneg (by norm_num)]
  constructor <;> linarith

/-- Continuous dependence and small-amplitude bound: for every `b : ℝ` and `K₀ > 0`, there exists
`a₀ > 0` such that every `a ∈ (0, a₀]` yields a polar solution `(ρ, ω)` on `(-(K₀ + 1), K₀ + 1)`
with `ρ(0) = a`, `ω(0) = b`, `0 < ρ(x) ≤ 1 / 2` on `[-K₀, K₀]`, and `ω'(x) ≤ -1 / 4` on
`[0, K₀]`. -/
theorem exists_extPolarSol_small_rho (b : ℝ) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ a₀ > 0, ∀ a ∈ Ioc 0 a₀, ∃ ρ ω : ℝ → ℝ,
      IsExtPolarSol (Ioo (-(K₀ + 1)) (K₀ + 1)) ρ ω ∧
      ρ 0 = a ∧ ω 0 = b ∧
      (∀ x ∈ Icc (-K₀) K₀, 0 < ρ x ∧ ρ x ≤ 1 / 2) ∧
      ∀ x ∈ Icc 0 K₀, deriv ω x ≤ -1 / 4 := by
  obtain ⟨a₀, ha₀, hsol_gen⟩ := exists_small_genPolarSol (s := 1) (by norm_num)
    (c := -(K₀ + 1)) (d := K₀ + 1) (t₀ := 0) (by linarith) (by linarith) b
    (r_max := 1 / 2) (by norm_num) (by norm_num) continuous_tanh_half.continuousOn zero_le_one
    (fun t _ ↦ (abs_tanh_lt_one (t / 2)).le)
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨ρ, ω, ⟨hρ0, hω0⟩, hbound, hderiv⟩ := hsol_gen a ha
  have hsol : IsExtPolarSol (Ioo (-(K₀ + 1)) (K₀ + 1)) ρ ω := fun x hx ↦ by
    obtain ⟨hdρ, hdω⟩ := hderiv x hx
    exact ⟨hdρ.congr_deriv (by simp), hdω.congr_deriv (by simp)⟩
  have hpos_all : ∀ x ∈ Ioo (-(K₀ + 1)) (K₀ + 1), 0 < ρ x :=
    hsol.rho_pos ordConnected_Ioo ⟨by linarith, by linarith⟩ (hρ0 ▸ ha.1)
  refine ⟨ρ, ω, hsol, hρ0, hω0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_oo : x ∈ Ioo (-(K₀ + 1)) (K₀ + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_cc : x ∈ Icc (-(K₀ + 1)) (K₀ + 1) := Ioo_subset_Icc_self hx_oo
    exact ⟨hpos_all x hx_oo, (le_abs_self _).trans (hbound x hx_cc)⟩
  · have hx_oo : x ∈ Ioo (-(K₀ + 1)) (K₀ + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_cc : x ∈ Icc (-(K₀ + 1)) (K₀ + 1) := Ioo_subset_Icc_self hx_oo
    exact (hsol.deriv_omega_bounds hx_oo (hbound x hx_cc)).2

/-- Predicate expressing that `θ` is an odd integer multiple of `π / 2`. -/
def IsOddHalfPiMultiple (θ : ℝ) : Prop :=
  ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * (Real.pi / 2)

theorem isOddHalfPiMultiple_def (θ : ℝ) :
    IsOddHalfPiMultiple θ = (∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * (Real.pi / 2)) := by rfl

@[simp, grind =] theorem isOddHalfPiMultiple_iff {θ : ℝ} :
    IsOddHalfPiMultiple θ ↔ ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * (Real.pi / 2) := by rfl

/-- Exact vanishing characterization `cos θ = 0 ↔ IsOddHalfPiMultiple θ`. -/
theorem cos_eq_zero_iff_isOddHalfPiMultiple {θ : ℝ} :
    Real.cos θ = 0 ↔ IsOddHalfPiMultiple θ := by
  rw [Real.cos_eq_zero_iff, isOddHalfPiMultiple_iff]
  exact exists_congr fun k ↦ by rw [mul_div_assoc]

private theorem isOddHalfPiMultiple_neg_iff {θ : ℝ} :
    IsOddHalfPiMultiple (-θ) ↔ IsOddHalfPiMultiple θ := by
  constructor <;> rintro ⟨k, hk⟩
  · refine ⟨-k - 1, ?_⟩; push_cast; linarith
  · refine ⟨-k - 1, ?_⟩; push_cast; linarith

/-- General zero-counting lemma for any continuous strictly decreasing phase function `φ` on
`[0, K]` dropping by at least `n π`. -/
private theorem exists_strictMono_oddHalfPi_of_strictAntiOn {K : ℝ} (hK : 0 < K) {n : ℕ}
    (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc 0 K))
    (hφ_anti : StrictAntiOn φ (Icc 0 K)) (hφ_drop : φ K ≤ φ 0 - (n : ℝ) * Real.pi) :
    ∃ x : Fin n → ℝ,
      StrictMono x ∧
      (∀ i, x i ∈ Ioc 0 K) ∧
      (∀ i, IsOddHalfPiMultiple (φ (x i))) ∧
      (¬ IsOddHalfPiMultiple (φ 0) →
        {t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | IsOddHalfPiMultiple (φ t)} =
          range x) ∧
      (IsOddHalfPiMultiple (φ 0) →
        {t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | IsOddHalfPiMultiple (φ t)} =
          insert 0 (range x)) := by
  let oddAng : ℤ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * (Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  let b := φ 0
  let α := b / Real.pi - 1 / 2
  let k₀ : ℤ := ⌈α⌉ - 1
  have hlt_iff : ∀ k : ℤ, oddAng k < b ↔ k ≤ k₀ := fun k ↦ by
    have h1 : oddAng k < b ↔ (k : ℝ) < α := by
      dsimp only [oddAng, α]
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hpi]
      constructor <;> intro h <;> linarith
    rw [h1, ← Int.lt_ceil]
    omega
  have hk₀_lb : b - Real.pi ≤ oddAng k₀ := by
    have hceil : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
    have hmul : α * Real.pi ≤ (⌈α⌉ : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right hceil hpi.le
    have hαpi : α * Real.pi = b - Real.pi / 2 := by
      dsimp only [α]; field_simp [hpi.ne']
    dsimp only [oddAng, k₀]; push_cast; linarith
  let μ : Fin n → ℝ := fun i ↦ oddAng (k₀ - (i : ℤ))
  have hμ_mem : ∀ i : Fin n, μ i ∈ Icc (φ K) (φ 0) := fun i ↦ by
    have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by
      have hi1 : (i : ℕ) + 1 ≤ n := i.2
      have hi2 : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi1
      linarith
    have hμ_eq : μ i = oddAng k₀ - (i : ℝ) * Real.pi := by
      dsimp only [μ, oddAng]; push_cast; ring
    have hlt0 : oddAng k₀ < φ 0 := (hlt_iff k₀).mpr le_rfl
    have hi_nonneg : 0 ≤ (i : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg i) hpi.le
    have hin_le : (i : ℝ) * Real.pi ≤ ((n : ℝ) - 1) * Real.pi :=
      mul_le_mul_of_nonneg_right hi_le hpi.le
    exact ⟨by linarith, by linarith⟩
  have hex : ∀ i : Fin n, ∃ t ∈ Icc 0 K, φ t = μ i := fun i ↦
    intermediate_value_Icc' hK.le hφ_cont (hμ_mem i)
  let x : Fin n → ℝ := fun i ↦ Classical.choose (hex i)
  have hx_cc : ∀ i, x i ∈ Icc 0 K := fun i ↦ (Classical.choose_spec (hex i)).1
  have hx_eq : ∀ i, φ (x i) = μ i := fun i ↦ (Classical.choose_spec (hex i)).2
  have hx_ioc : ∀ i, x i ∈ Ioc 0 K := fun i ↦ by
    refine ⟨lt_of_le_of_ne (hx_cc i).1 fun h0 ↦ ?_, (hx_cc i).2⟩
    have hlt0 : oddAng k₀ < φ 0 := (hlt_iff k₀).mpr le_rfl
    have hμ_le : μ i ≤ oddAng k₀ := by
      have hi0 : 0 ≤ (i : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg i) hpi.le
      have hμ_eq : μ i = oddAng k₀ - (i : ℝ) * Real.pi := by
        dsimp only [μ, oddAng]; push_cast; ring
      linarith
    have heq0 : φ 0 = μ i := by rw [h0]; exact hx_eq i
    linarith
  have hx_mono : StrictMono x := fun i j hij ↦ by
    have hij_r : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hμ_lt : μ j < μ i := by
      dsimp only [μ, oddAng]; push_cast
      nlinarith
    rw [← hx_eq j, ← hx_eq i] at hμ_lt
    by_contra hle; push Not at hle
    exact not_le_of_gt hμ_lt (hφ_anti.antitoneOn (hx_cc j) (hx_cc i) hle)
  have hx_odd : ∀ i, IsOddHalfPiMultiple (φ (x i)) := fun i ↦
    ⟨k₀ - (i : ℤ), hx_eq i⟩
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hx_le_last : ∀ i : Fin n, x i ≤ x ilast := fun i ↦
    hx_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
  have hmem_iff : ∀ t ∈ Icc 0 (x ilast),
      IsOddHalfPiMultiple (φ t) ↔ (t = 0 ∧ IsOddHalfPiMultiple (φ 0)) ∨ t ∈ range x := by
    intro t ht
    constructor
    · rintro ⟨k, hk⟩
      rcases eq_or_ne t 0 with rfl | ht0
      · exact Or.inl ⟨rfl, ⟨k, hk⟩⟩
      · right
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
        have ht_cc : t ∈ Icc 0 K := ⟨ht.1, ht.2.trans (hx_cc ilast).2⟩
        have hφt_lt : oddAng k < b := by
          change (2 * (k : ℝ) + 1) * (Real.pi / 2) < φ 0
          rw [← hk]; exact hφ_anti ⟨le_rfl, hK.le⟩ ht_cc ht_pos
        have hk_le : k ≤ k₀ := (hlt_iff k).mp hφt_lt
        have hφ_ge : μ ilast ≤ oddAng k := by
          change μ ilast ≤ (2 * (k : ℝ) + 1) * (Real.pi / 2)
          rw [← hx_eq ilast, ← hk]
          exact hφ_anti.antitoneOn ht_cc (hx_cc ilast) ht.2
        have hk_ge : k₀ - (ilast : ℤ) ≤ k := by
          dsimp only [μ, oddAng] at hφ_ge
          have hreal : ((k₀ - (ilast : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by nlinarith
          exact_mod_cast hreal
        have hm_lt : (k₀ - k).toNat < n := by
          have hil : (ilast : ℤ) = (n - 1 : ℕ) := rfl
          omega
        let idx : Fin n := ⟨(k₀ - k).toNat, hm_lt⟩
        have hk_eq : k₀ - (idx : ℤ) = k := by
          change k₀ - (((k₀ - k).toNat : ℕ) : ℤ) = k
          omega
        have hφ_eq : φ t = φ (x idx) := by
          rw [hx_eq idx]; dsimp only [μ, oddAng]; rw [hk_eq, ← hk]
        exact ⟨idx, (hφ_anti.injOn ht_cc (hx_cc idx) hφ_eq).symm⟩
    · rintro (⟨rfl, h0⟩ | ⟨i, rfl⟩)
      · exact h0
      · exact hx_odd i
  refine ⟨x, hx_mono, hx_ioc, hx_odd, fun hnb ↦ ?_, fun hb0 ↦ ?_⟩
  · ext t; simp only [mem_sep_iff, mem_range]
    constructor
    · rintro ⟨ht, hodd⟩
      rcases (hmem_iff t ht).mp hodd with ⟨rfl, h0⟩ | hmem
      · exact absurd h0 hnb
      · exact hmem
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(hx_ioc i).1.le, hx_le_last i⟩, hx_odd i⟩
  · ext t; simp only [mem_sep_iff, mem_insert_iff, mem_range]
    constructor
    · rintro ⟨ht, hodd⟩
      rcases (hmem_iff t ht).mp hodd with ⟨rfl, _⟩ | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨le_rfl, (hx_ioc ilast).1.le⟩, hb0⟩
      · exact ⟨⟨(hx_ioc i).1.le, hx_le_last i⟩, hx_odd i⟩

/-- Existence of `n` strictly increasing zeros in `(0, 4 n π]` and exact zero-set characterization
on `[0, x_{n-1}]` for any exterior polar solution satisfying `0 < ρ(x) ≤ 1 / 2` on `[0, 4 n π]`. -/
theorem extPolar_zeros_of_small_rho {I : Set ℝ} {ρ ω : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hsol : IsExtPolarSol I ρ ω) (hsub : Icc 0 (4 * (n : ℝ) * Real.pi) ⊆ I)
    (hρ : ∀ x ∈ Icc 0 (4 * (n : ℝ) * Real.pi), 0 < ρ x ∧ ρ x ≤ 1 / 2) :
    let K₀ := 4 * (n : ℝ) * Real.pi
    let W := fun t ↦ ρ t * Real.cos (ω t)
    StrictAntiOn ω (Icc 0 K₀) ∧
      ω K₀ ≤ ω 0 - (n : ℝ) * Real.pi ∧
      ∃ x : Fin n → ℝ,
        StrictMono x ∧
        (∀ i, x i ∈ Ioc 0 K₀) ∧
        (∀ i, IsOddHalfPiMultiple (ω (x i))) ∧
        (∀ i, W (x i) = 0) ∧
        (¬ IsOddHalfPiMultiple (ω 0) →
          {t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0} = range x ∧
          ({t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0}).ncard = n) ∧
        (IsOddHalfPiMultiple (ω 0) →
          W 0 = 0 ∧
          {t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0} = insert 0 (range x) ∧
          ({t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0}).ncard = n + 1) := by
  intro K₀ W
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  have hω_cont : ContinuousOn ω (Icc 0 K₀) := hsol.isExtPolarSolOn.2.1.mono hsub
  have hdω_le : ∀ x ∈ Icc 0 K₀, deriv ω x ≤ -1 / 4 := fun x hx ↦
    (hsol.deriv_omega_bounds (hsub hx)
      (by rw [abs_of_pos (hρ x hx).1]; exact (hρ x hx).2)).2
  have hω_anti : StrictAntiOn ω (Icc 0 K₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 K₀) hω_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    linarith [hdω_le x (Ioo_subset_Icc_self hx)]
  have hω_drop : ω K₀ ≤ ω 0 - (n : ℝ) * Real.pi := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ω (deriv ω) hK₀ hω_cont
      fun x hx ↦ (hsol x (hsub (Ioo_subset_Icc_self hx))).2.congr_deriv
        (hsol x (hsub (Ioo_subset_Icc_self hx))).2.deriv.symm
    have hle := hdω_le ξ (Ioo_subset_Icc_self hξ)
    rw [hslope, div_le_iff₀ (sub_pos.mpr hK₀)] at hle
    dsimp only [K₀] at hle ⊢; linarith
  obtain ⟨x, hx_mono, hx_ioc, hx_odd, h_not_odd, h_is_odd⟩ :=
    exists_strictMono_oddHalfPi_of_strictAntiOn hK₀ hn hω_cont hω_anti hω_drop
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hW_zero_iff : ∀ t ∈ Icc 0 (x ilast), W t = 0 ↔ IsOddHalfPiMultiple (ω t) := by
    intro t ht
    have htK : t ∈ Icc 0 K₀ := ⟨ht.1, ht.2.trans (hx_ioc ilast).2⟩
    have hρ_ne : ρ t ≠ 0 := (hρ t htK).1.ne'
    dsimp only [W]
    rw [mul_eq_zero, or_iff_right hρ_ne, cos_eq_zero_iff_isOddHalfPiMultiple]
  have hset_eq : {t ∈ Icc 0 (x ilast) | W t = 0} =
      {t ∈ Icc 0 (x ilast) | IsOddHalfPiMultiple (ω t)} := by
    ext t; simp only [mem_sep_iff]
    exact and_congr_right fun ht ↦ hW_zero_iff t ht
  have hcard_range : (range x).ncard = n := by
    rw [Set.ncard_range_of_injective hx_mono.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h0_not_mem : (0 : ℝ) ∉ range x := by
    rintro ⟨i, hi⟩; linarith [(hx_ioc i).1]
  refine ⟨hω_anti, hω_drop, x, hx_mono, hx_ioc, hx_odd, fun i ↦ ?_, fun hnb ↦ ?_, fun hb0 ↦ ?_⟩
  · dsimp only [W]
    rw [cos_eq_zero_iff_isOddHalfPiMultiple.mpr (hx_odd i), mul_zero]
  · have hs := hset_eq.trans (h_not_odd hnb)
    exact ⟨hs, by rw [hs, hcard_range]⟩
  · have hs := hset_eq.trans (h_is_odd hb0)
    have hW0 : W 0 = 0 := (hW_zero_iff 0 ⟨le_rfl, (hx_ioc ilast).1.le⟩).mpr hb0
    have hnc : (insert (0 : ℝ) (range x)).ncard = n + 1 := by
      rw [Set.ncard_insert_of_notMem h0_not_mem (Set.finite_range x), hcard_range]
    exact ⟨hW0, hs, by rw [hs, hnc]⟩

/-- Construction of local exterior static monopole solutions with `n` prescribed zeros in
`(0, 4 n π]` and exact zero count (`n` or `n + 1`) on `[0, x_{n-1}]`. -/
theorem exists_extOscillatorySol_with_prescribed_zeros (b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let K₀ := 4 * (n : ℝ) * Real.pi
    ∃ a₀ > 0, ∀ a ∈ Ioc 0 a₀, ∃ ρ ω : ℝ → ℝ, ∃ x : Fin n → ℝ,
      let W := fun t ↦ ρ t * Real.cos (ω t)
      IsExtPolarSol (Ioo (-(K₀ + 1)) (K₀ + 1)) ρ ω ∧
      ContDiffOn ℝ 2 W (Ioo (-(K₀ + 1)) (K₀ + 1)) ∧
      (∀ t ∈ Ioo (-(K₀ + 1)) (K₀ + 1),
        deriv (deriv W) t - Real.tanh (t / 2) * deriv W t + W t * (1 - W t ^ 2) = 0) ∧
      ρ 0 = a ∧ ω 0 = b ∧
      (∀ t ∈ Icc (-K₀) K₀, 0 < ρ t ∧ ρ t ≤ 1 / 2) ∧
      (∀ t ∈ Icc 0 K₀, deriv ω t ≤ -1 / 4) ∧
      StrictMono x ∧
      (∀ i, x i ∈ Ioc 0 K₀) ∧
      (∀ i, IsOddHalfPiMultiple (ω (x i)) ∧ W (x i) = 0) ∧
      (¬ IsOddHalfPiMultiple b →
        {t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0} = range x ∧
        ({t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0}).ncard = n) ∧
      (IsOddHalfPiMultiple b →
        W 0 = 0 ∧
        {t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0} = insert 0 (range x) ∧
        ({t ∈ Icc 0 (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) | W t = 0}).ncard = n + 1) := by
  intro K₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  obtain ⟨a₀, ha₀, hex⟩ := exists_extPolarSol_small_rho b hK₀
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨ρ, ω, hsol, hρ0, hω0, hρ_bound, hdω⟩ := hex a ha
  have hsub : Icc 0 K₀ ⊆ Ioo (-(K₀ + 1)) (K₀ + 1) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hρ_pos : ∀ t ∈ Icc 0 K₀, 0 < ρ t ∧ ρ t ≤ 1 / 2 := fun t ht ↦
    hρ_bound t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨_, _, x, hx_mono, hx_ioc, hx_odd, hx_W0, h_not, h_is⟩ :=
    extPolar_zeros_of_small_rho hn hsol hsub hρ_pos
  obtain ⟨hC2, _, heq⟩ := hsol.reconstruct_profile isOpen_Ioo
  rw [hω0] at h_not h_is
  exact ⟨ρ, ω, x, hsol, hC2, heq, hρ0, hω0, hρ_bound, hdω, hx_mono, hx_ioc,
    fun i ↦ ⟨hx_odd i, hx_W0 i⟩, h_not, h_is⟩

/-- For `b = π / 2` (an odd multiple of `π / 2`), any exterior polar solution with `ω(0) = π / 2`
and `0 < ρ ≤ 1 / 2` on `[0, π / 2]` satisfies `W(0) = 0` whereas `W(π / 2) > 0` (so `x = b` is not
a zero of `W`, whereas `x = 0` is). -/
theorem extPolar_at_half_pi_ne_zero {I : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsExtPolarSol I ρ ω) (hsub : Icc 0 (Real.pi / 2) ⊆ I)
    (hω0 : ω 0 = Real.pi / 2)
    (hρ : ∀ x ∈ Icc 0 (Real.pi / 2), 0 < ρ x ∧ ρ x ≤ 1 / 2) :
    IsOddHalfPiMultiple (Real.pi / 2) ∧
      ρ 0 * Real.cos (ω 0) = 0 ∧
      0 < ρ (Real.pi / 2) * Real.cos (ω (Real.pi / 2)) := by
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hodd : IsOddHalfPiMultiple (Real.pi / 2) := ⟨0, by simp⟩
  have hW0 : ρ 0 * Real.cos (ω 0) = 0 := by rw [hω0, Real.cos_pi_div_two, mul_zero]
  have hω_cont : ContinuousOn ω (Icc 0 (Real.pi / 2)) := hsol.isExtPolarSolOn.2.1.mono hsub
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ω (deriv ω) hpi2 hω_cont
    fun x hx ↦ (hsol x (hsub (Ioo_subset_Icc_self hx))).2.congr_deriv
      (hsol x (hsub (Ioo_subset_Icc_self hx))).2.deriv.symm
  have hξ_cc : ξ ∈ Icc 0 (Real.pi / 2) := Ioo_subset_Icc_self hξ
  have hbds := hsol.deriv_omega_bounds (hsub hξ_cc)
    (by rw [abs_of_pos (hρ ξ hξ_cc).1]; exact (hρ ξ hξ_cc).2)
  have hdiff : ω (Real.pi / 2) - Real.pi / 2 = deriv ω ξ * (Real.pi / 2) := by
    rw [hω0, sub_zero, eq_div_iff hpi2.ne'] at hslope
    linarith
  have hω_mem : ω (Real.pi / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [hbds.1, hpi2], by nlinarith [hbds.2, hpi2]⟩
  have hcos_pos : 0 < Real.cos (ω (Real.pi / 2)) := Real.cos_pos_of_mem_Ioo hω_mem
  have hρ_pos : 0 < ρ (Real.pi / 2) := (hρ (Real.pi / 2) ⟨hpi2.le, le_rfl⟩).1
  exact ⟨hodd, hW0, mul_pos hρ_pos hcos_pos⟩

/-- Unconditional existence of an exterior polar solution realizing `ω(0) = π / 2` with `W(0) = 0`
and `W(π / 2) > 0`. -/
theorem exists_extPolar_at_half_pi_counterexample :
    ∃ ρ ω : ℝ → ℝ,
      IsExtPolarSol (Ioo (-(Real.pi / 2 + 1)) (Real.pi / 2 + 1)) ρ ω ∧
      0 < ρ 0 ∧ ω 0 = Real.pi / 2 ∧
      ρ 0 * Real.cos (ω 0) = 0 ∧
      0 < ρ (Real.pi / 2) * Real.cos (ω (Real.pi / 2)) := by
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  obtain ⟨a₀, ha₀, hex⟩ := exists_extPolarSol_small_rho (Real.pi / 2) hpi2
  obtain ⟨ρ, ω, hsol, hρ0, hω0, hρ_bd, _⟩ := hex a₀ ⟨ha₀, le_rfl⟩
  have hsub : Icc 0 (Real.pi / 2) ⊆ Ioo (-(Real.pi / 2 + 1)) (Real.pi / 2 + 1) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hρ_sub : ∀ x ∈ Icc 0 (Real.pi / 2), 0 < ρ x ∧ ρ x ≤ 1 / 2 := fun x hx ↦
    hρ_bd x ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨_, hW0, hWpos⟩ := extPolar_at_half_pi_ne_zero hsol hsub hω0 hρ_sub
  exact ⟨ρ, ω, hsol, hρ0 ▸ ha₀, hω0, hW0, hWpos⟩

end ExteriorOscillatory

/-! ### 3. Interior Polar Representation and Oscillatory Solutions -/
section InteriorOscillatory

/-- Radial right-hand side `coth(y / 2) ρ sin² ω - ρ³ cos³ ω sin ω` of the interior polar ODE
system in the flipped conformal coordinate `y = -x > 0`. -/
noncomputable def intPolarRhsRho (y ρ ω : ℝ) : ℝ :=
  (Real.tanh (y / 2))⁻¹ * ρ * Real.sin ω ^ 2 - ρ ^ 3 * Real.cos ω ^ 3 * Real.sin ω

theorem intPolarRhsRho_def : intPolarRhsRho = fun y ρ ω ↦
    (Real.tanh (y / 2))⁻¹ * ρ * Real.sin ω ^ 2 - ρ ^ 3 * Real.cos ω ^ 3 * Real.sin ω := by rfl

@[simp, grind =] theorem intPolarRhsRho_apply (y ρ ω : ℝ) :
    intPolarRhsRho y ρ ω =
      (Real.tanh (y / 2))⁻¹ * ρ * Real.sin ω ^ 2 - ρ ^ 3 * Real.cos ω ^ 3 * Real.sin ω := by rfl

/-- Angular right-hand side `1 + coth(y / 2) sin ω cos ω - ρ² cos⁴ ω` of the interior polar ODE
system in the flipped conformal coordinate `y = -x > 0`. -/
noncomputable def intPolarRhsOmega (y ρ ω : ℝ) : ℝ :=
  1 + (Real.tanh (y / 2))⁻¹ * Real.sin ω * Real.cos ω - ρ ^ 2 * Real.cos ω ^ 4

theorem intPolarRhsOmega_def : intPolarRhsOmega = fun y ρ ω ↦
    1 + (Real.tanh (y / 2))⁻¹ * Real.sin ω * Real.cos ω - ρ ^ 2 * Real.cos ω ^ 4 := by rfl

@[simp, grind =] theorem intPolarRhsOmega_apply (y ρ ω : ℝ) :
    intPolarRhsOmega y ρ ω =
      1 + (Real.tanh (y / 2))⁻¹ * Real.sin ω * Real.cos ω - ρ ^ 2 * Real.cos ω ^ 4 := by rfl

/-- Within-set solution predicate for the interior polar ODE system on `J ⊆ (0, ∞)`. -/
def IsIntPolarSolOn (J : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  J ⊆ Ioi 0 ∧ ContinuousOn ρ J ∧ ContinuousOn ω J ∧
    ∀ y ∈ J, HasDerivWithinAt ρ (intPolarRhsRho y (ρ y) (ω y)) J y ∧
      HasDerivWithinAt ω (intPolarRhsOmega y (ρ y) (ω y)) J y

theorem isIntPolarSolOn_def (J : Set ℝ) (ρ ω : ℝ → ℝ) :
    IsIntPolarSolOn J ρ ω = (J ⊆ Ioi 0 ∧ ContinuousOn ρ J ∧ ContinuousOn ω J ∧
      ∀ y ∈ J, HasDerivWithinAt ρ (intPolarRhsRho y (ρ y) (ω y)) J y ∧
        HasDerivWithinAt ω (intPolarRhsOmega y (ρ y) (ω y)) J y) := by rfl

@[simp, grind =] theorem isIntPolarSolOn_iff {J : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsIntPolarSolOn J ρ ω ↔ J ⊆ Ioi 0 ∧ ContinuousOn ρ J ∧ ContinuousOn ω J ∧
      ∀ y ∈ J, HasDerivWithinAt ρ (intPolarRhsRho y (ρ y) (ω y)) J y ∧
        HasDerivWithinAt ω (intPolarRhsOmega y (ρ y) (ω y)) J y := by rfl

/-- Pointwise `HasDerivAt` solution predicate for the interior polar ODE system on `J ⊆ (0, ∞)`. -/
def IsIntPolarSol (J : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  J ⊆ Ioi 0 ∧ ∀ y ∈ J, HasDerivAt ρ (intPolarRhsRho y (ρ y) (ω y)) y ∧
    HasDerivAt ω (intPolarRhsOmega y (ρ y) (ω y)) y

theorem isIntPolarSol_def (J : Set ℝ) (ρ ω : ℝ → ℝ) :
    IsIntPolarSol J ρ ω = (J ⊆ Ioi 0 ∧ ∀ y ∈ J, HasDerivAt ρ (intPolarRhsRho y (ρ y) (ω y)) y ∧
      HasDerivAt ω (intPolarRhsOmega y (ρ y) (ω y)) y) := by rfl

@[simp, grind =] theorem isIntPolarSol_iff {J : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsIntPolarSol J ρ ω ↔ J ⊆ Ioi 0 ∧ ∀ y ∈ J, HasDerivAt ρ (intPolarRhsRho y (ρ y) (ω y)) y ∧
      HasDerivAt ω (intPolarRhsOmega y (ρ y) (ω y)) y := by rfl

/-- Every `IsIntPolarSol` solution restricts to `IsIntPolarSolOn`. -/
theorem IsIntPolarSol.isIntPolarSolOn {J : Set ℝ} {ρ ω : ℝ → ℝ} (h : IsIntPolarSol J ρ ω) :
    IsIntPolarSolOn J ρ ω :=
  ⟨h.1, fun y hy ↦ (h.2 y hy).1.continuousAt.continuousWithinAt,
   fun y hy ↦ (h.2 y hy).2.continuousAt.continuousWithinAt,
   fun y hy ↦ ⟨(h.2 y hy).1.hasDerivWithinAt, (h.2 y hy).2.hasDerivWithinAt⟩⟩

/-- On an open subset `J ⊆ (0, ∞)`, `IsIntPolarSol` and `IsIntPolarSolOn` are equivalent. -/
theorem isIntPolarSol_iff_isIntPolarSolOn {J : Set ℝ} (hJ : IsOpen J) {ρ ω : ℝ → ℝ} :
    IsIntPolarSol J ρ ω ↔ IsIntPolarSolOn J ρ ω :=
  ⟨IsIntPolarSol.isIntPolarSolOn, fun h ↦
    ⟨h.1, fun y hy ↦ ⟨(h.2.2.2 y hy).1.hasDerivAt (hJ.mem_nhds hy),
      (h.2.2.2 y hy).2.hasDerivAt (hJ.mem_nhds hy)⟩⟩⟩

private theorem tanh_half_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.tanh (y / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)

private theorem continuousOn_inv_tanh_half {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    ContinuousOn (fun y : ℝ ↦ (Real.tanh (y / 2))⁻¹) S :=
  continuous_tanh_half.continuousOn.inv₀ fun _y hy ↦ (tanh_half_pos_of_pos (hS hy)).ne'

/-- Strict positivity preservation for the interior radius `ρ` on any order-connected `J ⊆ (0, ∞)`.
-/
theorem IsIntPolarSolOn.rho_pos {J : Set ℝ} (hJ : J.OrdConnected) {ρ ω : ℝ → ℝ}
    (hsol : IsIntPolarSolOn J ρ ω) {y₀ : ℝ} (hy₀ : y₀ ∈ J) (hpos : 0 < ρ y₀) :
    ∀ y ∈ J, 0 < ρ y := by
  let g : ℝ → ℝ := fun y ↦
    (Real.tanh (y / 2))⁻¹ * Real.sin (ω y) ^ 2 - ρ y ^ 2 * Real.cos (ω y) ^ 3 * Real.sin (ω y)
  have hg_cont : ContinuousOn g J :=
    ((continuousOn_inv_tanh_half hsol.1).mul
      ((Real.continuous_sin.comp_continuousOn hsol.2.2.1).pow 2)).sub
      (((hsol.2.1.pow 2).mul ((Real.continuous_cos.comp_continuousOn hsol.2.2.1).pow 3)).mul
        (Real.continuous_sin.comp_continuousOn hsol.2.2.1))
  refine pos_of_linear_ode_on hJ hsol.2.1 hg_cont (fun y hy ↦ ?_) hy₀ hpos
  refine (hsol.2.2.2 y hy).1.congr_deriv ?_
  rw [intPolarRhsRho_apply]; dsimp only [g]; ring

/-- Open-set positivity preservation for `IsIntPolarSol`. -/
theorem IsIntPolarSol.rho_pos {J : Set ℝ} (hJ : J.OrdConnected) {ρ ω : ℝ → ℝ}
    (hsol : IsIntPolarSol J ρ ω) {y₀ : ℝ} (hy₀ : y₀ ∈ J) (hpos : 0 < ρ y₀) :
    ∀ y ∈ J, 0 < ρ y :=
  hsol.isIntPolarSolOn.rho_pos hJ hy₀ hpos

/-- Flipped-variable reconstruction (`x = -y < 0`) of a `C²` interior static monopole profile
`W(x) = ρ(-x) cos(ω(-x))` with `W'(x) = ρ(-x) sin(ω(-x))` on `{x | -x ∈ J}`. -/
theorem IsIntPolarSol.reconstruct_profile {J : Set ℝ} (hJ : IsOpen J) {ρ ω : ℝ → ℝ}
    (hsol : IsIntPolarSol J ρ ω) :
    let W := fun x ↦ ρ (-x) * Real.cos (ω (-x))
    ContDiffOn ℝ 2 W {x | -x ∈ J} ∧
      (∀ x, -x ∈ J → deriv W x = ρ (-x) * Real.sin (ω (-x))) ∧
      ∀ x, -x ∈ J →
        deriv (deriv W) x - (Real.tanh (x / 2))⁻¹ * deriv W x + W x * (1 - W x ^ 2) = 0 := by
  intro W
  let U : Set ℝ := {x | -x ∈ J}
  have hU : IsOpen U := hJ.preimage continuous_neg
  have hW_hd : ∀ x ∈ U, HasDerivAt W (ρ (-x) * Real.sin (ω (-x))) x := fun x hx ↦ by
    obtain ⟨hρ, hω⟩ := hsol.2 (-x) hx
    have hρn := hasDerivAt_comp_neg hρ
    have hωn := hasDerivAt_comp_neg hω
    have hcos : HasDerivAt (fun t ↦ Real.cos (ω (-t)))
        (-Real.sin (ω (-x)) * (-intPolarRhsOmega (-x) (ρ (-x)) (ω (-x)))) x :=
      ((Real.hasDerivAt_cos (ω (-x))).comp x hωn).congr_of_eventuallyEq
        (f := fun t ↦ Real.cos (ω (-t))) (Eventually.of_forall fun _ ↦ rfl)
    refine (hρn.fun_mul hcos).congr_deriv ?_
    simp only [intPolarRhsRho_apply, intPolarRhsOmega_apply]; ring
  have hdW_eq : ∀ x ∈ U, deriv W x = ρ (-x) * Real.sin (ω (-x)) := fun x hx ↦ (hW_hd x hx).deriv
  let W₁ : ℝ → ℝ := fun x ↦ ρ (-x) * Real.sin (ω (-x))
  let W₂ : ℝ → ℝ := fun x ↦
    (Real.tanh (x / 2))⁻¹ * ρ (-x) * Real.sin (ω (-x)) - ρ (-x) * Real.cos (ω (-x)) +
      ρ (-x) ^ 3 * Real.cos (ω (-x)) ^ 3
  have hW₁_hd : ∀ x ∈ U, HasDerivAt W₁ (W₂ x) x := fun x hx ↦ by
    obtain ⟨hρ, hω⟩ := hsol.2 (-x) hx
    have hρn := hasDerivAt_comp_neg hρ
    have hωn := hasDerivAt_comp_neg hω
    have hsin : HasDerivAt (fun t ↦ Real.sin (ω (-t)))
        (Real.cos (ω (-x)) * (-intPolarRhsOmega (-x) (ρ (-x)) (ω (-x)))) x :=
      ((Real.hasDerivAt_sin (ω (-x))).comp x hωn).congr_of_eventuallyEq
        (f := fun t ↦ Real.sin (ω (-t))) (Eventually.of_forall fun _ ↦ rfl)
    refine (hρn.fun_mul hsin).congr_deriv ?_
    have hcoth_neg : (Real.tanh (-x / 2))⁻¹ = -(Real.tanh (x / 2))⁻¹ := by
      rw [neg_div, Real.tanh_neg, inv_neg]
    simp only [W₂, intPolarRhsRho_apply, intPolarRhsOmega_apply, hcoth_neg]
    linear_combination ((Real.tanh (x / 2))⁻¹ * ρ (-x) * Real.sin (ω (-x)) +
      ρ (-x) ^ 3 * Real.cos (ω (-x)) ^ 3) * Real.sin_sq_add_cos_sq (ω (-x))
  have hd2W : ∀ x ∈ U, deriv (deriv W) x = W₂ x := fun x hx ↦ by
    have hev : deriv W =ᶠ[𝓝 x] W₁ := by
      filter_upwards [hU.mem_nhds hx] with z hz using hdW_eq z hz
    exact hev.deriv_eq.trans (hW₁_hd x hx).deriv
  have hcont_ρ : ContinuousOn (fun x ↦ ρ (-x)) U :=
    hsol.isIntPolarSolOn.2.1.comp continuousOn_neg fun x hx ↦ hx
  have hcont_ω : ContinuousOn (fun x ↦ ω (-x)) U :=
    hsol.isIntPolarSolOn.2.2.1.comp continuousOn_neg fun x hx ↦ hx
  have hcont_coth : ContinuousOn (fun x : ℝ ↦ (Real.tanh (x / 2))⁻¹) U := by
    have hneg : ContinuousOn (fun x : ℝ ↦ -((Real.tanh (-x / 2))⁻¹)) U :=
      ((continuousOn_inv_tanh_half hsol.1).comp continuousOn_neg fun x hx ↦ hx).neg
    refine hneg.congr fun x _ ↦ ?_
    dsimp only
    rw [neg_div, Real.tanh_neg, inv_neg, neg_neg]
  have hW₂_cont : ContinuousOn W₂ U :=
    (((hcont_coth.mul hcont_ρ).mul (Real.continuous_sin.comp_continuousOn hcont_ω)).sub
      (hcont_ρ.mul (Real.continuous_cos.comp_continuousOn hcont_ω))).add
      ((hcont_ρ.pow 3).mul ((Real.continuous_cos.comp_continuousOn hcont_ω).pow 3))
  have hC1_dW : ContDiffOn ℝ 1 (deriv W) U := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU]
    have hd_on : DifferentiableOn ℝ (deriv W) U := fun x hx ↦ by
      have hev : deriv W =ᶠ[𝓝 x] W₁ := by
        filter_upwards [hU.mem_nhds hx] with z hz using hdW_eq z hz
      exact ((hW₁_hd x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    have h0_on : ContDiffOn ℝ 0 (deriv (deriv W)) U := by
      rw [contDiffOn_zero]
      exact hW₂_cont.congr fun x hx ↦ hd2W x hx
    exact ⟨hd_on, fun h ↦ by simp at h, h0_on⟩
  have hC2_W : ContDiffOn ℝ 2 W U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨fun x hx ↦ (hW_hd x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hC1_dW⟩
  refine ⟨hC2_W, fun x hx ↦ hdW_eq x hx, fun x hx ↦ ?_⟩
  rw [hd2W x hx, hdW_eq x hx]
  dsimp only [W, W₂]; ring

/-- Half-line interior polar solutions on `(0, ∞)` induce interior static monopole solutions on
`(-∞, 0)`. -/
theorem IsIntPolarSol.isIntStaticSol {ρ ω : ℝ → ℝ} (hsol : IsIntPolarSol (Ioi 0) ρ ω) :
    IsIntStaticSol (fun x ↦ ρ (-x) * Real.cos (ω (-x))) := by
  obtain ⟨hC2, _, heq⟩ := hsol.reconstruct_profile isOpen_Ioi
  have hdom : {x : ℝ | -x ∈ Ioi (0 : ℝ)} = Iio 0 := by ext x; simp
  rw [hdom] at hC2
  rw [isIntStaticSol_iff]
  exact ⟨hC2, fun x hx ↦ heq x (by simpa using hx)⟩

private theorem inv_tanh_half_eq_exp {y : ℝ} :
    (Real.tanh (y / 2))⁻¹ = (Real.exp y + 1) / (Real.exp y - 1) := by
  have he_half : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
    rw [← Real.exp_add, add_halves]
  have he_neg : Real.exp (-(y / 2)) * Real.exp (y / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have htanh : Real.tanh (y / 2) = (Real.exp y - 1) / (Real.exp y + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : (Real.exp (y / 2) - Real.exp (-(y / 2))) / 2 * (2 * Real.exp (y / 2)) =
        Real.exp y - 1 := by linear_combination he_half - he_neg
    have h2 : (Real.exp (y / 2) + Real.exp (-(y / 2))) / 2 * (2 * Real.exp (y / 2)) =
        Real.exp y + 1 := by linear_combination he_half + he_neg
    have hpos : 2 * Real.exp (y / 2) ≠ 0 := mul_ne_zero two_ne_zero (Real.exp_pos _).ne'
    calc _ = ((Real.exp (y / 2) - Real.exp (-(y / 2))) / 2 * (2 * Real.exp (y / 2))) /
          ((Real.exp (y / 2) + Real.exp (-(y / 2))) / 2 * (2 * Real.exp (y / 2))) :=
          (mul_div_mul_right _ _ hpos).symm
      _ = (Real.exp y - 1) / (Real.exp y + 1) := by rw [h1, h2]
  rw [htanh, inv_div]

/-- Interior threshold equivalence: for `y > 0`, `coth(y / 2) < 2 ↔ log 3 < y`. -/
theorem inv_tanh_half_lt_two_iff {y : ℝ} (hy : 0 < y) :
    (Real.tanh (y / 2))⁻¹ < 2 ↔ Real.log 3 < y := by
  rw [inv_tanh_half_eq_exp]
  have he_pos : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  rw [div_lt_iff₀ he_pos, Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
  constructor <;> intro h <;> linarith

/-- Monotone decrease of `y ↦ coth(y / 2)` on `(0, ∞)`. -/
theorem inv_tanh_half_anti_on_Ioi {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hle : y₁ ≤ y₂) :
    (Real.tanh (y₂ / 2))⁻¹ ≤ (Real.tanh (y₁ / 2))⁻¹ := by
  have hy₂ : 0 < y₂ := hy₁.trans_le hle
  rw [inv_tanh_half_eq_exp, inv_tanh_half_eq_exp]
  have hp1 : 0 < Real.exp y₁ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₁)
  have hp2 : 0 < Real.exp y₂ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₂)
  rw [div_le_div_iff₀ hp2 hp1]
  have hexp : Real.exp y₁ ≤ Real.exp y₂ := Real.exp_le_exp.mpr hle
  nlinarith

/-- Radial interior threshold equivalence: for `0 < M`, `x : Fin 4 → ℝ` with `x 1 < M`,
`log 3 < -(intFromRN M x 1) ↔ 2 * M / 3 < x 1`. -/
theorem log_three_lt_neg_intConformal_iff {M : ℝ} (hM : 0 < M) {x : Fin 4 → ℝ}
    (hxM : x 1 < M) :
    Real.log 3 < -intFromRN M x 1 ↔ 2 * M / 3 < x 1 := by
  have h1mr : 0 < 1 - x 1 / M := sub_pos.mpr ((div_lt_one hM).mpr hxM)
  rw [intFromRN_one, lt_neg, ← Real.log_inv 3,
    Real.log_lt_log_iff h1mr (by norm_num : (0 : ℝ) < 3⁻¹)]
  have hdiv : 1 - x 1 / M < 3⁻¹ ↔ 2 / 3 < x 1 / M := by constructor <;> intro h <;> linarith
  rw [hdiv, lt_div_iff₀ hM]
  constructor <;> intro h <;> linarith

/-- Scalar interior threshold equivalence: for `0 < M` and `r < M`,
`log 3 < -log(1 - r / M) ↔ 2 * M / 3 < r`. -/
theorem log_three_lt_neg_log_one_sub_div_iff {M r : ℝ} (hM : 0 < M) (hrM : r < M) :
    Real.log 3 < -Real.log (1 - r / M) ↔ 2 * M / 3 < r := by
  simpa only [intFromRN_one, mkSpacetimePt_one] using
    log_three_lt_neg_intConformal_iff hM (x := mkSpacetimePt 0 r 0 0)
      (by rwa [mkSpacetimePt_one])

/-- Existence of interior oscillatory static monopole solutions in the region `y > log 3`
(`2 M / 3 < r < M`) possessing `n` strictly decreasing zeros in `[-(y₀ + K₀), -y₀)`. -/
theorem exists_intOscillatorySol_with_prescribed_zeros {y₀ : ℝ} (hy₀ : Real.log 3 < y₀) (b : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    let M₀ := (Real.tanh (y₀ / 2))⁻¹
    let δ₀ := (2 - M₀) / 4
    let K₀ := (n : ℝ) * Real.pi / δ₀
    let J := Ioo (Real.log 3) (y₀ + K₀ + 1)
    0 < δ₀ ∧ 0 < K₀ ∧
      ∃ a₀ > 0, ∀ a ∈ Ioc 0 a₀, ∃ ρ ω : ℝ → ℝ, ∃ x : Fin n → ℝ,
        let W := fun t ↦ ρ (-t) * Real.cos (ω (-t))
        IsIntPolarSol J ρ ω ∧
        ρ y₀ = a ∧ ω y₀ = b ∧
        (∀ y ∈ Icc y₀ (y₀ + K₀), 0 < ρ y ∧ ρ y ^ 2 ≤ δ₀ ∧ δ₀ ≤ deriv ω y) ∧
        ContDiffOn ℝ 2 W (Ioo (-(y₀ + K₀ + 1)) (-Real.log 3)) ∧
        (∀ t ∈ Ioo (-(y₀ + K₀ + 1)) (-Real.log 3),
          deriv (deriv W) t - (Real.tanh (t / 2))⁻¹ * deriv W t + W t * (1 - W t ^ 2) = 0) ∧
        StrictAnti x ∧
        (∀ i, x i ∈ Ico (-(y₀ + K₀)) (-y₀)) ∧
        (∀ i, IsOddHalfPiMultiple (ω (-x i)) ∧ W (x i) = 0) := by
  intro M₀ δ₀ K₀ J
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hy₀_pos : 0 < y₀ := hlog3_pos.trans hy₀
  have hM₀_lt : M₀ < 2 := (inv_tanh_half_lt_two_iff hy₀_pos).mpr hy₀
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hK₀_pos : 0 < K₀ := div_pos (mul_pos hn_pos Real.pi_pos) hδ₀_pos
  let c := Real.log 3 / 2
  let d := y₀ + K₀ + 1
  have hc_pos : 0 < c := half_pos hlog3_pos
  have hcy₀ : c < y₀ := by dsimp only [c]; linarith
  have hy₀d : y₀ < d := by dsimp only [d]; linarith
  have hsub_pos : Icc c d ⊆ Ioi 0 := fun y hy ↦ hc_pos.trans_le hy.1
  have hT_cont : ContinuousOn (fun y : ℝ ↦ (Real.tanh (y / 2))⁻¹) (Icc c d) :=
    continuousOn_inv_tanh_half hsub_pos
  let Mc := (Real.tanh (c / 2))⁻¹
  have hMc_pos : 0 ≤ Mc := (inv_pos.mpr (tanh_half_pos_of_pos hc_pos)).le
  have hT_bd : ∀ y ∈ Icc c d, |(Real.tanh (y / 2))⁻¹| ≤ Mc := fun y hy ↦ by
    rw [abs_of_pos (inv_pos.mpr (tanh_half_pos_of_pos (hc_pos.trans_le hy.1)))]
    exact inv_tanh_half_anti_on_Ioi hc_pos hy.1
  let r_max := min (1 / 2) (Real.sqrt δ₀)
  have hr_pos : 0 < r_max := lt_min (by norm_num) (Real.sqrt_pos.mpr hδ₀_pos)
  have hr_le : r_max ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨a₀, ha₀, hsol_gen⟩ := exists_small_genPolarSol (s := -1) (by norm_num)
    hcy₀ hy₀d b hr_pos hr_le hT_cont hMc_pos hT_bd
  refine ⟨hδ₀_pos, hK₀_pos, a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨ρ, ω, ⟨hρ0, hω0⟩, hbound, hderiv⟩ := hsol_gen a ha
  have hJ_sub_cd : J ⊆ Ioo c d := fun y hy ↦ ⟨by dsimp only [c]; linarith [hy.1], hy.2⟩
  have hsol : IsIntPolarSol J ρ ω := ⟨fun y hy ↦ hlog3_pos.trans hy.1, fun y hy ↦ by
    obtain ⟨hdρ, hdω⟩ := hderiv y (hJ_sub_cd hy)
    exact ⟨hdρ.congr_deriv (by simp [intPolarRhsRho_apply]; ring),
      hdω.congr_deriv (by simp [intPolarRhsOmega_apply]; ring)⟩⟩
  have hpos_J : ∀ y ∈ J, 0 < ρ y :=
    hsol.rho_pos ordConnected_Ioo ⟨hy₀, by linarith⟩ (hρ0 ▸ ha.1)
  have hIcc_sub_J : Icc y₀ (y₀ + K₀) ⊆ J := fun y hy ↦
    ⟨hy₀.trans_le hy.1, by linarith [hy.2]⟩
  have hests : ∀ y ∈ Icc y₀ (y₀ + K₀), 0 < ρ y ∧ ρ y ^ 2 ≤ δ₀ ∧ δ₀ ≤ deriv ω y := by
    intro y hy
    have hyJ : y ∈ J := hIcc_sub_J hy
    have hy_cd : y ∈ Icc c d := Ioo_subset_Icc_self (hJ_sub_cd hyJ)
    have hr_abs : |ρ y| ≤ Real.sqrt δ₀ := (hbound y hy_cd).trans (min_le_right _ _)
    have hr_sq : ρ y ^ 2 ≤ δ₀ := by
      have h1 := pow_le_pow_left₀ (abs_nonneg (ρ y)) hr_abs 2
      rwa [sq_abs, Real.sq_sqrt hδ₀_pos.le] at h1
    have hcoth_le : (Real.tanh (y / 2))⁻¹ ≤ M₀ := inv_tanh_half_anti_on_Ioi hy₀_pos hy.1
    have hcoth_pos : 0 ≤ (Real.tanh (y / 2))⁻¹ :=
      (inv_pos.mpr (tanh_half_pos_of_pos (hy₀_pos.trans_le hy.1))).le
    have hterm1 : -(M₀ / 2) ≤ (Real.tanh (y / 2))⁻¹ * Real.sin (ω y) * Real.cos (ω y) := by
      have habs : |(Real.tanh (y / 2))⁻¹ * (Real.sin (ω y) * Real.cos (ω y))| ≤ M₀ * (1 / 2) := by
        rw [abs_mul, abs_of_nonneg hcoth_pos]
        exact mul_le_mul hcoth_le (abs_sin_mul_cos_le_half (ω y)) (abs_nonneg _)
          (hcoth_pos.trans hcoth_le)
      linarith [(abs_le.mp habs).1]
    have hc4_le : Real.cos (ω y) ^ 4 ≤ 1 := cos_pow_four_le_one (ω y)
    have hterm2 : ρ y ^ 2 * Real.cos (ω y) ^ 4 ≤ δ₀ := by
      have hc4_0 : 0 ≤ Real.cos (ω y) ^ 4 := Even.pow_nonneg (by decide) _
      linarith [mul_le_mul hr_sq hc4_le hc4_0 hδ₀_pos.le]
    have hdω_eq := (hsol.2 y hyJ).2.deriv
    rw [intPolarRhsOmega_apply] at hdω_eq
    refine ⟨hpos_J y hyJ, hr_sq, ?_⟩
    rw [hdω_eq]; dsimp only [δ₀] at hterm2 ⊢; linarith
  let φ : ℝ → ℝ := fun s ↦ -ω (y₀ + s)
  have hω_cont_sub : ContinuousOn ω (Icc y₀ (y₀ + K₀)) :=
    hsol.isIntPolarSolOn.2.2.1.mono hIcc_sub_J
  have hφ_cont : ContinuousOn φ (Icc 0 K₀) :=
    (hω_cont_sub.comp ((continuous_const.fun_add continuous_id').continuousOn)
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).neg
  have hω_mono : StrictMonoOn ω (Icc y₀ (y₀ + K₀)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc y₀ (y₀ + K₀)) hω_cont_sub fun y hy ↦ ?_
    rw [interior_Icc] at hy
    exact hδ₀_pos.trans_le (hests y (Ioo_subset_Icc_self hy)).2.2
  have hφ_anti : StrictAntiOn φ (Icc 0 K₀) := fun s₁ hs₁ s₂ hs₂ hlt ↦
    neg_lt_neg (hω_mono ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ (by linarith))
  have hφ_drop : φ K₀ ≤ φ 0 - (n : ℝ) * Real.pi := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ω (deriv ω)
      (by linarith : y₀ < y₀ + K₀) hω_cont_sub fun y hy ↦
        (hsol.2 y (hIcc_sub_J (Ioo_subset_Icc_self hy))).2.congr_deriv
          (hsol.2 y (hIcc_sub_J (Ioo_subset_Icc_self hy))).2.deriv.symm
    have hge := (hests ξ (Ioo_subset_Icc_self hξ)).2.2
    rw [hslope, le_div_iff₀ (by linarith : 0 < y₀ + K₀ - y₀)] at hge
    have hprod : δ₀ * (y₀ + K₀ - y₀) = (n : ℝ) * Real.pi := by
      have h1 : y₀ + K₀ - y₀ = K₀ := by ring
      rw [h1]; dsimp only [K₀]; exact mul_div_cancel₀ _ hδ₀_pos.ne'
    dsimp only [φ]; rw [add_zero]; linarith
  obtain ⟨s, hs_mono, hs_ioc, hs_odd, _, _⟩ :=
    exists_strictMono_oddHalfPi_of_strictAntiOn hK₀_pos hn hφ_cont hφ_anti hφ_drop
  let x : Fin n → ℝ := fun i ↦ -(y₀ + s i)
  obtain ⟨hC2, _, heq⟩ := hsol.reconstruct_profile isOpen_Ioo
  have hdom : {t : ℝ | -t ∈ J} = Ioo (-(y₀ + K₀ + 1)) (-Real.log 3) := by
    ext t; simp only [mem_ofPred_eq, J, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [hdom] at hC2
  refine ⟨ρ, ω, x, hsol, hρ0, hω0, hests, hC2, fun t ht ↦ heq t (by rw [← hdom] at ht; exact ht),
    fun i j hij ↦ by dsimp only [x]; linarith [hs_mono hij],
    fun i ↦ ⟨by dsimp only [x]; linarith [(hs_ioc i).2],
      by dsimp only [x]; linarith [(hs_ioc i).1]⟩,
    fun i ↦ ?_⟩
  have hnx : -x i = y₀ + s i := by dsimp only [x]; ring
  have hodd_i : IsOddHalfPiMultiple (ω (-x i)) := by
    rw [hnx]; exact isOddHalfPiMultiple_neg_iff.mp (hs_odd i)
  exact ⟨hodd_i, by simp only [cos_eq_zero_iff_isOddHalfPiMultiple.mpr hodd_i, mul_zero]⟩

end InteriorOscillatory

end Papers.arxiv_2012_12452
