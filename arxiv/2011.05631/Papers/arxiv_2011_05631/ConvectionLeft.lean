module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05631.Defs
public import Papers.arxiv_2011_05631.Mesh
public import Papers.arxiv_2011_05631.FiniteElement

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elementwise Convection Linß Decomposition and Smooth Convection Error (Term `III`)

Elementwise Linß-identity decomposition with variable convection coefficient `b ∈ C¹([0, 1])`,
telescoping boundary estimates, finite-element cell `L²` norm bridges, and the supercloseness bound
on the Bakhvalov-type mesh for the smooth convection term `III` (Eq. (25)).

## Main declarations

- `convection_element_linss_bound`: elementwise Linß identity plus integration-by-parts bound for
  variable `b ∈ C¹([0, 1])`.
- `sum_telescoping_boundary`, `abs_sum_linss_cells_le`: telescoping boundary summation identities.
- `termIII_smooth_convection_le`: smooth convection error bound `|III| ≤ C √ε₂ N⁻² √(ln N) ‖χ‖_E`
  (Eq. (25)).

## Source correspondence

Corresponds to Section 4 of Jin Zhang and Yanhui Lv, *Supercloseness of finite element method on a
Bakhvalov-type mesh for a singularly perturbed problem with two parameters*, `arXiv:2011.05631`
(Eqs. (25)–(26)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set

/-! ### Shared calculus, Cauchy–Schwarz, and telescoping helpers -/

private lemma contDiffOn_iteratedDerivWithin_Icc {n k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Icc (0 : ℝ) 1)) (hkn : k ≤ n) :
    ContDiffOn ℝ (n - k : ℕ) (iteratedDerivWithin k g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => simpa [iteratedDerivWithin_zero] using hg
  | succ k ih =>
    have h1 := ih (Nat.le_of_succ_le hkn)
    have h2 : (n - k : ℕ) = (n - (k + 1) : ℕ) + 1 := by omega
    rw [h2, Nat.cast_add, Nat.cast_one] at h1
    simpa [iteratedDerivWithin_succ] using
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h1).2.2

/-- On `[a, b] ⊆ [0, 1]` (`a < b`), `iteratedDerivWithin k g (Icc a b)` agrees with
`iteratedDerivWithin k g (Icc 0 1)` for `g ∈ Cⁿ([0, 1])` and `k ≤ n`. -/
theorem iteratedDerivWithin_Icc_eq_unit {n k : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) (hg : ContDiffOn ℝ n g (Icc (0 : ℝ) 1))
    (hkn : k ≤ n) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin k g (Icc a b) t = iteratedDerivWithin k g (Icc (0 : ℝ) 1) t := by
  induction k generalizing t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    have hprev : EqOn (iteratedDerivWithin k g (Icc a b))
        (iteratedDerivWithin k g (Icc (0 : ℝ) 1)) (Icc a b) :=
      fun s hs ↦ ih (Nat.le_of_succ_le hkn) hs
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr hprev (hprev ht)]
    have hcd : ContDiffOn ℝ 1 (iteratedDerivWithin k g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      (contDiffOn_iteratedDerivWithin_Icc hg (Nat.le_of_succ_le hkn)).of_le
        (by exact_mod_cast (by omega : 1 ≤ n - k))
    exact ((hcd.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt.mono hsub).derivWithin
      (uniqueDiffOn_Icc hab t ht)

/-- On `(a, b) ⊆ [0, 1]`, `iteratedDeriv k g t = iteratedDerivWithin k g (Icc 0 1) t`. -/
theorem iteratedDeriv_eq_iteratedDerivWithin_unit {k : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hsub : Ioo a b ⊆ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo a b) :
    iteratedDeriv k g t = iteratedDerivWithin k g (Icc (0 : ℝ) 1) t := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedDerivWithin_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDerivWithin_succ]
    have hev : iteratedDeriv k g =ᶠ[nhds t] iteratedDerivWithin k g (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ih hs
    rw [hev.deriv_eq,
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hsub)]

/-- Cauchy–Schwarz on `[a, b]`: `∫_a^b |f(t)| dt ≤ √(b - a) * √(∫_a^b f(t)² dt)`. -/
theorem integral_abs_le_sqrt_mul_sqrt_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∫ t in a..b, |f t| ≤ Real.sqrt (b - a) * Real.sqrt (∫ t in a..b, (f t) ^ 2) := by
  have hfab : IntervalIntegrable (fun t ↦ |f t|) volume a b :=
    ((continuous_abs.comp_continuousOn hf).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hfsq : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
    ((hf.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  set A : ℝ := ∫ t in a..b, (f t) ^ 2
  set B : ℝ := ∫ t in a..b, |f t|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  suffices hsq : B ^ 2 ≤ (b - a) * A by
    rw [← Real.sqrt_mul hL]; exact Real.le_sqrt_of_sq_le hsq
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * B + (b - a) := fun r ↦ by
    have hnn : 0 ≤ ∫ t in a..b, (r * |f t| - 1) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : ∫ t in a..b, (r * |f t| - 1) ^ 2 = r ^ 2 * A - 2 * r * B + (b - a) := by
      rw [show (fun t ↦ (r * |f t| - 1) ^ 2) = fun t ↦ (r ^ 2 * (f t) ^ 2 - 2 * r * |f t|) + 1 by
          ext t; rw [sub_sq, mul_pow, sq_abs]; ring,
        intervalIntegral.integral_add ((hfsq.const_mul (r ^ 2)).sub (hfab.const_mul (2 * r)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hfsq.const_mul (r ^ 2)) (hfab.const_mul (2 * r)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  by_cases hA0 : A = 0
  · by_contra hgt
    have hBpos : 0 < B := by
      have : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _; nlinarith
    have hq := hquad ((b - a + 1) / (2 * B))
    rw [hA0, mul_zero, zero_sub] at hq
    have hc : -(2 * ((b - a + 1) / (2 * B)) * B) + (b - a) = -1 := by field_simp [hBpos.ne']; ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := mul_nonneg (hquad (B / A)) hApos.le
    have hc : ((B / A) ^ 2 * A - 2 * (B / A) * B + (b - a)) * A = (b - a) * A - B ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- Discrete Cauchy–Schwarz inequality for finite sums in square-root form. -/
theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)

/-- Uniform-bound Cauchy–Schwarz on a subset `s ⊆ range N`. -/
theorem sum_mul_le_const_sqrt_N {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range N)
    {a b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ B) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤ B * Real.sqrt (N : ℝ) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have h1 : ∑ i ∈ s, a i * b i ≤ ∑ i ∈ s, B * b i :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (ha i hi).2 (hb i hi)
  have hcard : (s.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans_eq (Finset.card_range N)
  have hsqrtB : Real.sqrt (∑ _i ∈ s, B ^ 2) ≤ B * Real.sqrt (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard) hB
  exact (h1.trans (sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ B) b)).trans
    (mul_le_mul_of_nonneg_right hsqrtB (Real.sqrt_nonneg _))

theorem rpow_five_halves_eq {h : ℝ} (hh : 0 ≤ h) : h ^ (5 / 2 : ℝ) = h ^ 2 * Real.sqrt h := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  · rw [show (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]

theorem one_le_sqrt_log_of_ge_sixteen {N : ℕ} (hN : 16 ≤ N) :
    1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith))
  simpa using Real.sqrt_le_sqrt hlog

theorem rpow_neg_five_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 2 : ℝ)) = (Real.sqrt x)⁻¹ * x ^ (-2 : ℤ) := by
  rw [Real.rpow_neg hx.le, rpow_five_halves_eq hx.le, mul_inv, mul_comm, zpow_neg,
    show x ^ (2 : ℤ) = x ^ (2 : ℕ) from zpow_natCast x 2]

/-- Telescoping summation identity for boundary differences over `0 ≤ i ≤ M`. -/
theorem sum_telescoping_boundary (M : ℕ) (d f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (M + 1), d i * (f (i + 1) - f i) =
      d M * f (M + 1) - d 0 * f 0 +
        ∑ i ∈ Finset.range M, (d i - d (i + 1)) * f (i + 1) := by
  induction M with
  | zero => simp; ring
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma abs_sub_le_of_derivWithin_le_lt {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    {M : ℝ} (hb' : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) t| ≤ M)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    |b t - b s| ≤ M * (t - s) := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope b hst (hb.continuousOn.mono hsub)
    ((hb.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub))
  have hcb : deriv b c = derivWithin b (Icc (0 : ℝ) 1) c :=
    (derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt hs.1 hc.1)
      (lt_of_lt_of_le hc.2 ht.2))).symm
  rw [show b t - b s = derivWithin b (Icc (0 : ℝ) 1) c * (t - s) by
      rw [← hcb, hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne')],
    abs_mul, abs_of_pos (sub_pos.mpr hst)]
  exact mul_le_mul_of_nonneg_right (hb' c (hsub (Ioo_subset_Icc_self hc))) (sub_pos.mpr hst).le

/-- Lipschitz bound on `[0, 1]` from a uniform bound on `derivWithin b (Icc 0 1)`. -/
theorem abs_sub_le_of_derivWithin_le {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    {M : ℝ} (hb' : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) t| ≤ M)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |b t - b s| ≤ M * |t - s| := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_of_pos (sub_pos.mpr hst)]
    exact abs_sub_le_of_derivWithin_le_lt hb hb' hs ht hst
  · simp
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_pos (sub_pos.mpr hts)]
    exact abs_sub_le_of_derivWithin_le_lt hb hb' ht hs hts

/-- Bound `|∫_a^b f|` by `(b - a) * C` when `|f(t)| ≤ C` on `[a, b]`. -/
lemma abs_integral_le_const_mul {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hbd : ∀ t ∈ Icc a b, |f t| ≤ C) :
    |∫ t in a..b, f t| ≤ (b - a) * C := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_abs.comp_continuousOn hf).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    intervalIntegrable_const hbd
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

/-- Bound `|∫_a^b f * w|` by `C * ∫_a^b |w|` when `|f(t)| ≤ C` on `[a, b]`. -/
lemma abs_integral_mul_le_const_l1 {a b C : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hbd : ∀ t ∈ Icc a b, |f t| ≤ C) :
    |∫ t in a..b, f t * w t| ≤ C * ∫ t in a..b, |w t| := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have h1 : IntervalIntegrable (fun t ↦ |f t * w t|) volume a b :=
    ((show ContinuousOn (fun t ↦ |f t * w t|) (Icc a b) from
      continuous_abs.comp_continuousOn (hf.mul hw)).mono
      (by rw [uIcc_of_le hab])).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ C * |w t|) volume a b :=
    ((show ContinuousOn (fun t ↦ C * |w t|) (Icc a b) from
      continuousOn_const.mul (continuous_abs.comp_continuousOn hw)).mono
      (by rw [uIcc_of_le hab])).intervalIntegrable
  have h := intervalIntegral.integral_mono_on (μ := volume) hab h1 h2 fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd t ht) (abs_nonneg _)
  rwa [intervalIntegral.integral_const_mul] at h

/-- Elementwise convection decomposition via the Linß identity and integration by parts for
variable `b ∈ C¹([0, 1])`. -/
theorem convection_element_linss_bound {a b_end M_b M_b' M₂ M₃ : ℝ}
    (hab : a < b_end) (hsub : Icc a b_end ⊆ Icc (0 : ℝ) 1)
    {b g : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 3 g (Icc (0 : ℝ) 1))
    (hMb : 0 ≤ M_b) (hMb' : 0 ≤ M_b') (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hb_bd : ∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ M_b)
    (hb'_bd : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) t| ≤ M_b')
    (hg₂_bd : ∀ t ∈ Icc a b_end, |iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) t| ≤ M₂)
    (hg₃_bd : ∀ t ∈ Icc a b_end, |iteratedDerivWithin 3 g (Icc (0 : ℝ) 1) t| ≤ M₃)
    (w₀ w₁ : ℝ) :
    |(∫ t in a..b_end, b t * ((g b_end - g a) / (b_end - a) - deriv g t) *
          (w₀ + ((w₁ - w₀) / (b_end - a)) * (t - a))) +
        ((b_end - a) ^ 2 / 12) * b a *
          (iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) b_end * w₁ -
            iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) a * w₀)| ≤
      ((1 / 6) * M_b * M₃ + (5 / 8) * M_b' * M₂) * (b_end - a) ^ 2 * Real.sqrt (b_end - a) *
        Real.sqrt (∫ t in a..b_end, (w₀ + ((w₁ - w₀) / (b_end - a)) * (t - a)) ^ 2) := by
  set h : ℝ := b_end - a
  set s : ℝ := (w₁ - w₀) / h
  set w : ℝ → ℝ := fun t ↦ w₀ + s * (t - a)
  have hh_pos : 0 < h := sub_pos.mpr hab
  have hh_ne : h ≠ 0 := hh_pos.ne'
  set wL2 : ℝ := Real.sqrt (∫ t in a..b_end, (w t) ^ 2)
  have hw_cont : ContinuousOn w (Icc a b_end) := by fun_prop
  have hw_l1 : ∫ t in a..b_end, |w t| ≤ Real.sqrt h * wL2 :=
    integral_abs_le_sqrt_mul_sqrt_sq hab.le hw_cont
  have hslope_bd : h * Real.sqrt h * |s| ≤ 4 * wL2 := by
    have hinv := affine_slope_sq_le_inv_h_sq hab w₀ w₁
    have hmul : h ^ 3 * s ^ 2 ≤ 12 * ∫ t in a..b_end, (w t) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hinv (sq_nonneg h)
      have hr : h ^ 2 * (12 / h ^ 2 * ∫ t in a..b_end, (w t) ^ 2) =
          12 * ∫ t in a..b_end, (w t) ^ 2 := by field_simp [hh_ne]
      linarith [show h ^ 2 * (h * s ^ 2) = h ^ 3 * s ^ 2 by ring]
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hab.le
      fun (t : ℝ) _ ↦ sq_nonneg (w t)
    have hsq : (h * Real.sqrt h * |s|) ^ 2 ≤ (4 * wL2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hh_pos.le, sq_abs, mul_pow, Real.sq_sqrt hnn]
      nlinarith [show h ^ 2 * h * s ^ 2 = h ^ 3 * s ^ 2 by ring]
    have hwL2_nn : 0 ≤ wL2 := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hh_pos.le (Real.sqrt_nonneg h)) (abs_nonneg s)]
  have hg1_cont : ContinuousOn (derivWithin g (Icc a b_end)) (Icc a b_end) :=
    ((hg.mono hsub).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuousOn_derivWithin
      (uniqueDiffOn_Icc hab) le_rfl
  have hne_b : ∀ᵐ t ∂volume, t ≠ b_end := by rw [ae_iff]; simp
  have hae_dg : ∀ᵐ t ∂volume, t ∈ uIoc a b_end → deriv g t = derivWithin g (Icc a b_end) t := by
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htb))).symm
  have hae_g3 : ∀ᵐ t ∂volume, t ∈ uIoc a b_end →
      iteratedDeriv 3 g t = iteratedDerivWithin 3 g (Icc (0 : ℝ) 1) t := by
    filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    exact iteratedDeriv_eq_iteratedDerivWithin_unit (Ioo_subset_Icc_self.trans hsub)
      ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hint_const : IntervalIntegrable
      (fun t ↦ b a * ((g b_end - g a) / h - deriv g t) * w t) volume a b_end :=
    IntervalIntegrable.congr_ae
      ((show ContinuousOn (fun t ↦ b a * ((g b_end - g a) / h - derivWithin g (Icc a b_end) t) *
          w t) (uIcc a b_end) by
        rw [uIcc_of_le hab.le]
        exact (continuousOn_const.mul (continuousOn_const.sub hg1_cont)).mul
          hw_cont).intervalIntegrable)
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae_dg] with t ht hmem; rw [ht hmem]))
  have hint_rem : IntervalIntegrable
      (fun t ↦ (b t - b a) * ((g b_end - g a) / h - deriv g t) * w t) volume a b_end :=
    IntervalIntegrable.congr_ae
      ((show ContinuousOn (fun t ↦ (b t - b a) *
          ((g b_end - g a) / h - derivWithin g (Icc a b_end) t) * w t) (uIcc a b_end) by
        rw [uIcc_of_le hab.le]
        exact (((hb.continuousOn.mono hsub).sub continuousOn_const).mul
          (continuousOn_const.sub hg1_cont)).mul hw_cont).intervalIntegrable)
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae_dg] with t ht hmem; rw [ht hmem]))
  set K : ℝ → ℝ := fun t ↦ 2 * ((1 / 2) * (t - a) * (t - b_end)) * (t - (a + b_end) / 2)
  set I1 : ℝ := ∫ t in a..b_end, iteratedDeriv 3 g t * K t * s
  set I2 : ℝ := ∫ t in a..b_end, iteratedDeriv 3 g t * w t
  set R : ℝ := ∫ t in a..b_end, (b t - b a) * ((g b_end - g a) / h - deriv g t) * w t
  have hcomb : (∫ t in a..b_end, b t * ((g b_end - g a) / h - deriv g t) * w t) +
      (h ^ 2 / 12) * b a *
        (iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) b_end * w₁ -
          iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) a * w₀) =
      -(1 / 6) * b a * I1 + (h ^ 2 / 12) * b a * I2 + R := by
    have hsplit : ∫ t in a..b_end, b t * ((g b_end - g a) / h - deriv g t) * w t =
        -b a * (∫ t in a..b_end, (deriv g t - (g b_end - g a) / h) * w t) + R := by
      rw [show (fun t ↦ b t * ((g b_end - g a) / h - deriv g t) * w t) =
            fun t ↦ b a * ((g b_end - g a) / h - deriv g t) * w t +
              (b t - b a) * ((g b_end - g a) / h - deriv g t) * w t by ext t; ring,
        intervalIntegral.integral_add hint_const hint_rem]
      congr 1; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hlinss := linss_integral_identity hab (hg.mono hsub) w₀ s
    have hwb : w₀ + s * h = w₁ := by simp only [s]; field_simp [hh_ne]; ring
    have hg₂_b := iteratedDerivWithin_Icc_eq_unit (k := 2) hab hsub hg (by norm_num)
      (right_mem_Icc.mpr hab.le)
    have hg₂_a := iteratedDerivWithin_Icc_eq_unit (k := 2) hab hsub hg (by norm_num)
      (left_mem_Icc.mpr hab.le)
    have hcoef : (1 / 3 : ℝ) * (h / 2) ^ 2 = h ^ 2 / 12 := by ring
    have hl' : ∫ t in a..b_end, (deriv g t - (g b_end - g a) / h) * w t =
        (1 / 6) * I1 - (h ^ 2 / 12) * I2 +
          (h ^ 2 / 12) * (iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) b_end * w₁ -
            iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) a * w₀) := by
      simpa only [h, K, I1, I2, w, hwb, hg₂_b, hg₂_a, hcoef] using hlinss
    rw [hsplit, hl']; ring
  have hg3_cont : ContinuousOn (iteratedDerivWithin 3 g (Icc (0 : ℝ) 1)) (Icc a b_end) :=
    (contDiffOn_zero.mp (contDiffOn_iteratedDerivWithin_Icc hg le_rfl)).mono hsub
  have hI1_bd : |I1| ≤ M₃ * (h ^ 4 / 8) * |s| := by
    rw [show I1 = ∫ t in a..b_end, iteratedDerivWithin 3 g (Icc (0 : ℝ) 1) t * K t * s from
      intervalIntegral.integral_congr_ae (by filter_upwards [hae_g3] with t ht hm; rw [ht hm])]
    have h1 := abs_integral_le_const_mul hab.le
      (show ContinuousOn (fun t ↦ iteratedDerivWithin 3 g (Icc (0 : ℝ) 1) t * K t * s)
        (Icc a b_end) from (hg3_cont.mul (by fun_prop)).mul continuousOn_const)
      (C := M₃ * (h ^ 3 / 8) * |s|) fun t ht ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hg₃_bd t ht) (linss_kernel_abs_le ht) (abs_nonneg _) hM₃) (abs_nonneg _)
    linarith [show h * (M₃ * (h ^ 3 / 8) * |s|) = M₃ * (h ^ 4 / 8) * |s| by ring]
  have hI2_bd : |I2| ≤ M₃ * Real.sqrt h * wL2 := by
    rw [show I2 = ∫ t in a..b_end, iteratedDerivWithin 3 g (Icc (0 : ℝ) 1) t * w t from
      intervalIntegral.integral_congr_ae (by filter_upwards [hae_g3] with t ht hm; rw [ht hm])]
    exact (abs_integral_mul_le_const_l1 hab.le hg3_cont hw_cont hg₃_bd).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw_l1 hM₃)
  -- Integration by parts on variable-b remainder R
  set e : ℝ → ℝ := fun t ↦ g a + ((g b_end - g a) / h) * (t - a) - g t
  have he_bd : ∀ t ∈ Icc a b_end, |e t| ≤ (1 / 8) * h ^ 2 * M₂ := fun t ht ↦ by
    have h1 := abs_sub_endpointLinearInterp_le hab ((hg.mono hsub).of_le (by norm_num))
      (fun r hr ↦ by
        rw [iteratedDeriv_eq_iteratedDerivWithin_unit (Ioo_subset_Icc_self.trans hsub) hr]
        exact hg₂_bd r (Ioo_subset_Icc_self hr)) ht
    rwa [abs_sub_comm] at h1
  have hb'_cont : ContinuousOn (derivWithin b (Icc (0 : ℝ) 1)) (Icc a b_end) :=
    (hb.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono hsub
  have he_cont : ContinuousOn e (Icc a b_end) :=
    (by fun_prop : ContinuousOn (fun t ↦ g a + ((g b_end - g a) / h) * (t - a)) (Icc a b_end)).sub
      (hg.continuousOn.mono hsub)
  have hR_ibp : R = -(∫ t in a..b_end, derivWithin b (Icc (0 : ℝ) 1) t * e t * w t) -
      (∫ t in a..b_end, (b t - b a) * e t * s) := by
    set F : ℝ → ℝ := fun t ↦ (b t - b a) * e t * w t
    have hF_cont : ContinuousOn F (Icc a b_end) :=
      (((hb.continuousOn.mono hsub).sub continuousOn_const).mul he_cont).mul hw_cont
    have hF_deriv : ∀ t ∈ Ioo a b_end, HasDerivAt F
        (derivWithin b (Icc (0 : ℝ) 1) t * e t * w t +
          (b t - b a) * ((g b_end - g a) / h - derivWithin g (Icc a b_end) t) * w t +
          (b t - b a) * e t * s) t := fun t ht ↦ by
      have hopen01 : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hsub (left_mem_Icc.mpr hab.le)).1.trans_lt ht.1,
         ht.2.trans_le (hsub (right_mem_Icc.mpr hab.le)).2⟩
      have hdb : HasDerivAt (fun r ↦ b r - b a) (derivWithin b (Icc (0 : ℝ) 1) t) t :=
        (((hb.differentiableOn one_ne_zero t (Ioo_subset_Icc_self hopen01)).hasDerivWithinAt
          ).hasDerivAt (Icc_mem_nhds hopen01.1 hopen01.2)).sub_const (b a)
      have hdg : HasDerivAt g (derivWithin g (Icc a b_end) t) t :=
        (((hg.mono hsub).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hlin : HasDerivAt (fun r ↦ g a + ((g b_end - g a) / h) * (r - a))
          ((g b_end - g a) / h) t := by
        simpa only [mul_one] using
          (((hasDerivAt_id' t).sub_const a).const_mul ((g b_end - g a) / h)).const_add (g a)
      have hde : HasDerivAt e ((g b_end - g a) / h - derivWithin g (Icc a b_end) t) t :=
        hlin.sub hdg
      have hdw : HasDerivAt w s t := by
        simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul s).const_add w₀
      convert (hdb.mul hde).mul hdw using 1; dsimp only [Pi.mul_apply]; ring
    have hint1 : IntervalIntegrable
        (fun t ↦ derivWithin b (Icc (0 : ℝ) 1) t * e t * w t) volume a b_end :=
      (((hb'_cont.mul he_cont).mul hw_cont).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun t ↦ (b t - b a) * ((g b_end - g a) / h - derivWithin g (Icc a b_end) t) * w t)
        volume a b_end :=
      (((((hb.continuousOn.mono hsub).sub continuousOn_const).mul
        (continuousOn_const.sub hg1_cont)).mul hw_cont).mono
        (by rw [uIcc_of_le hab.le])).intervalIntegrable
    have hint3 : IntervalIntegrable (fun t ↦ (b t - b a) * e t * s) volume a b_end :=
      (((((hb.continuousOn.mono hsub).sub continuousOn_const).mul he_cont).mul
        continuousOn_const).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont
      hF_deriv ((hint1.add hint2).add hint3)
    have hFb : F b_end = 0 := by
      have : e b_end = 0 := by simp only [e]; rw [div_mul_cancel₀ _ hh_ne]; ring
      simp [F, this]
    rw [show F a = 0 by simp [F], hFb, sub_self,
      intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2] at hftc
    have hR_eq : R = ∫ t in a..b_end,
        (b t - b a) * ((g b_end - g a) / h - derivWithin g (Icc a b_end) t) * w t :=
      intervalIntegral.integral_congr_ae (by filter_upwards [hae_dg] with t ht hm; rw [ht hm])
    linarith
  have hR1_bd : |∫ t in a..b_end, derivWithin b (Icc (0 : ℝ) 1) t * e t * w t| ≤
      (1 / 8) * M_b' * M₂ * h ^ 2 * Real.sqrt h * wL2 := by
    have h1 := abs_integral_mul_le_const_l1 hab.le
      (show ContinuousOn (fun t ↦ derivWithin b (Icc (0 : ℝ) 1) t * e t) (Icc a b_end) from
        hb'_cont.mul he_cont) hw_cont
      (C := M_b' * ((1 / 8) * h ^ 2 * M₂)) fun t ht ↦ by
        rw [abs_mul]; exact mul_le_mul (hb'_bd t (hsub ht)) (he_bd t ht) (abs_nonneg _) hMb'
    have h2 := mul_le_mul_of_nonneg_left hw_l1 (by positivity : 0 ≤ M_b' * ((1 / 8) * h ^ 2 * M₂))
    linarith [h1.trans h2]
  have hR2_bd : |∫ t in a..b_end, (b t - b a) * e t * s| ≤
      (1 / 2) * M_b' * M₂ * h ^ 2 * Real.sqrt h * wL2 := by
    have h1 := abs_integral_le_const_mul hab.le
      (show ContinuousOn (fun t ↦ (b t - b a) * e t * s) (Icc a b_end) from
        (((hb.continuousOn.mono hsub).sub continuousOn_const).mul he_cont).mul continuousOn_const)
      (C := (M_b' * h) * ((1 / 8) * h ^ 2 * M₂) * |s|) fun t ht ↦ by
        rw [abs_mul, abs_mul]
        have hbt : |b t - b a| ≤ M_b' * h := by
          have hlip := abs_sub_le_of_derivWithin_le hb hb'_bd
            (hsub (left_mem_Icc.mpr hab.le)) (hsub ht)
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hlip
          exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hMb')
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hbt (he_bd t ht) (abs_nonneg _) (by positivity)) (abs_nonneg _)
    have h2 : h * ((M_b' * h) * ((1 / 8) * h ^ 2 * M₂) * |s|) =
        ((1 / 8) * M_b' * M₂ * h ^ 2 * Real.sqrt h) * (h * Real.sqrt h * |s|) := by
      linear_combination (1 / 8) * M_b' * M₂ * h ^ 3 * |s| * (Real.mul_self_sqrt hh_pos.le).symm
    have h3 := mul_le_mul_of_nonneg_left hslope_bd
      (by positivity : 0 ≤ (1 / 8) * M_b' * M₂ * h ^ 2 * Real.sqrt h)
    linarith
  have hba : |b a| ≤ M_b := hb_bd a (hsub (left_mem_Icc.mpr hab.le))
  have hP1 : |-(1 / 6) * b a * I1| ≤ (1 / 12) * M_b * M₃ * h ^ 2 * Real.sqrt h * wL2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hba (by norm_num : (0 : ℝ) ≤ 1 / 6))
      hI1_bd (abs_nonneg _) (by positivity)
    have h2 : (1 / 6) * M_b * (M₃ * (h ^ 4 / 8) * |s|) =
        ((1 / 48) * M_b * M₃ * h ^ 2 * Real.sqrt h) * (h * Real.sqrt h * |s|) := by
      linear_combination (1 / 48) * M_b * M₃ * h ^ 3 * |s| * (Real.mul_self_sqrt hh_pos.le).symm
    have h3 := mul_le_mul_of_nonneg_left hslope_bd
      (by positivity : 0 ≤ (1 / 48) * M_b * M₃ * h ^ 2 * Real.sqrt h)
    linarith
  have hP2 : |(h ^ 2 / 12) * b a * I2| ≤ (1 / 12) * M_b * M₃ * h ^ 2 * Real.sqrt h * wL2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 12)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ h ^ 2 / 12))
      hI2_bd (abs_nonneg _) (by positivity)
    linarith
  have hR_bd : |R| ≤ (5 / 8) * M_b' * M₂ * h ^ 2 * Real.sqrt h * wL2 := by
    rw [hR_ibp]
    have htri := abs_sub (-(∫ t in a..b_end, derivWithin b (Icc (0 : ℝ) 1) t * e t * w t))
      (∫ t in a..b_end, (b t - b a) * e t * s)
    rw [abs_neg] at htri; linarith
  rw [hcomb]
  linarith [abs_add_le (-(1 / 6) * b a * I1 + (h ^ 2 / 12) * b a * I2) R,
    abs_add_le (-(1 / 6) * b a * I1) ((h ^ 2 / 12) * b a * I2)]

/-! ### Finite-element cell representatives, norms, and Bakhvalov bridges -/

/-- Continuous representative of `χ ∈ H¹₀(0, 1)` extended to `ℝ` via `projIcc`. -/
@[expose] def chiVal (χ : H10Unit) (t : ℝ) : ℝ :=
  contRep (χ : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)

/-- Unfolding lemma for `chiVal`. -/
theorem chiVal_def (χ : H10Unit) (t : ℝ) :
    chiVal χ t = contRep (χ : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t) := rfl

@[simp]
theorem chiVal_zero (χ : H10Unit) : chiVal χ 0 = 0 := by
  simp only [chiVal, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one), Set.Icc.mk_zero,
    contRep_h10_zero]

@[simp]
theorem chiVal_one (χ : H10Unit) : chiVal χ 1 = 0 := by
  simp only [chiVal, projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one), Set.Icc.mk_one,
    contRep_h10_one]

/-- Cell `L²` norm of `χ` on mesh cell `i` (`0` for `i ≥ N`). -/
@[expose] def cellChiL2 {N : ℕ} (x : Fin (N + 1) → ℝ) (χ : H10Unit) (i : ℕ) : ℝ :=
  if hi : i < N then
    Real.sqrt (∫ t in x ⟨i, by omega⟩..x ⟨i + 1, by omega⟩,
      (chiVal χ (x ⟨i, by omega⟩) +
        ((chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) /
          (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩)) * (t - x ⟨i, by omega⟩)) ^ 2)
  else 0

/-- Unfolding lemma for `cellChiL2`. -/
theorem cellChiL2_def {N : ℕ} (x : Fin (N + 1) → ℝ) (χ : H10Unit) (i : ℕ) :
    cellChiL2 x χ i = if hi : i < N then
      Real.sqrt (∫ t in x ⟨i, by omega⟩..x ⟨i + 1, by omega⟩,
        (chiVal χ (x ⟨i, by omega⟩) +
          ((chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) /
            (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩)) * (t - x ⟨i, by omega⟩)) ^ 2)
    else 0 := rfl

theorem cellChiL2_nonneg {N : ℕ} (x : Fin (N + 1) → ℝ) (χ : H10Unit) (i : ℕ) :
    0 ≤ cellChiL2 x χ i := by unfold cellChiL2; split_ifs <;> positivity

theorem ae_uIoc_of_ae_Ioo {a b : ℝ} (hab : a ≤ b) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), p t) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → p t := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

theorem intervalIntegrable_cont_mul_lp {a f g : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ a t * f t * g t) volume 0 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have haf : MemLp (fun t ↦ a t * f t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hf.norm.const_mul (max M 0)).mono'
      (((ha.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (haf.integrable_mul hg)

theorem sum_cellChiL2_sq_eq {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
    (hx1 : x (Fin.last N) = 1) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1) :
    ∑ i ∈ Finset.range N, (cellChiL2 x χ i) ^ 2 = l2NormSq (χ : H1Unit) := by
  rw [l2NormSq_eq_sum_mesh hx hx0 hx1, ← Fin.sum_univ_eq_sum_range (fun i ↦ (cellChiL2 x χ i) ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x ⟨k.1, by omega⟩ < x ⟨k.1 + 1, by omega⟩ :=
    hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
     ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hval : TauCeti.W1p.value (χ : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      lagrangeInterp x (chiVal χ) := by
    rw [mem_feSpace_eq_lagrangeInterp hx hx0 hx1 hχ]
    exact value_lagrangeInterpH1_ae hx hx0 hx1 (chiVal χ)
  rw [cellChiL2, dite_eq_left k.isLt,
    Real.sq_sqrt (intervalIntegral.integral_nonneg (μ := volume) hlt.le fun _ _ ↦ sq_nonneg _)]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hlt.le ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hval,
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, lagrangeInterp_eq_on_Icc hx (chiVal χ) k (Ioo_subset_Icc_self hmem)]; rfl

theorem sqrt_sum_cellChiL2_sq_le {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
    (hx1 : x (Fin.last N) = 1) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1)
    {s : Finset ℕ} (hs : s ⊆ Finset.range N) :
    Real.sqrt (∑ i ∈ s, (cellChiL2 x χ i) ^ 2) ≤ l2Norm (χ : H1Unit) := by
  have hle : ∑ i ∈ s, (cellChiL2 x χ i) ^ 2 ≤ ∑ i ∈ Finset.range N, (cellChiL2 x χ i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ sq_nonneg _
  rw [sum_cellChiL2_sq_eq hx hx0 hx1 hχ, l2NormSq_eq_sq] at hle
  simpa [Real.sqrt_sq (l2Norm_nonneg (χ : H1Unit))] using Real.sqrt_le_sqrt hle

theorem cellChiL2_le_l2Norm {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
    (hx1 : x (Fin.last N) = 1) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1)
    {i : ℕ} (hi : i < N) : cellChiL2 x χ i ≤ l2Norm (χ : H1Unit) := by
  have h := sqrt_sum_cellChiL2_sq_le hx hx0 hx1 hχ (s := {i})
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi))
  simpa [Real.sqrt_sq (cellChiL2_nonneg x χ i)] using h

theorem abs_chiVal_node_le_of_cell {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (χ : H10Unit) {i : ℕ} (hi : i < N) :
    |chiVal χ (x ⟨i, by omega⟩)| ≤
        (2 / Real.sqrt (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩)) * cellChiL2 x χ i ∧
      |chiVal χ (x ⟨i + 1, by omega⟩)| ≤
        (2 / Real.sqrt (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩)) * cellChiL2 x χ i := by
  set h := x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩
  have hlt : x ⟨i, by omega⟩ < x ⟨i + 1, by omega⟩ := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  have hh : 0 < h := sub_pos.mpr hlt
  have hsq_eq : (cellChiL2 x χ i) ^ 2 =
      ∫ s in x ⟨i, by omega⟩..x ⟨i + 1, by omega⟩,
        (chiVal χ (x ⟨i, by omega⟩) +
          ((chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) / h) *
            (s - x ⟨i, by omega⟩)) ^ 2 := by
    rw [cellChiL2, dite_eq_left hi,
      Real.sq_sqrt (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _)]
  have hbound : ∀ {t : ℝ}, t ∈ Icc (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) →
      |chiVal χ (x ⟨i, by omega⟩) +
        ((chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) / h) *
          (t - x ⟨i, by omega⟩)| ≤ (2 / Real.sqrt h) * cellChiL2 x χ i := fun ht ↦ by
    have h1 := affine_eval_sq_le_inv_h hlt (chiVal χ (x ⟨i, by omega⟩))
      (chiVal χ (x ⟨i + 1, by omega⟩)) ht
    rw [← hsq_eq, show (4 / h) * (cellChiL2 x χ i) ^ 2 = ((2 / Real.sqrt h) * cellChiL2 x χ i) ^ 2
      by rw [mul_pow, div_pow, Real.sq_sqrt hh.le]; norm_num] at h1
    exact abs_le_of_sq_le_sq h1 (mul_nonneg (by positivity) (cellChiL2_nonneg x χ i))
  exact ⟨by simpa using hbound (left_mem_Icc.mpr hlt.le),
    by have hR := hbound (right_mem_Icc.mpr hlt.le)
       rwa [div_mul_cancel₀ _ hh.ne', add_sub_cancel] at hR⟩

theorem convection_integral_eq_sum_cells {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {b g : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1))
    {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1) :
    ∫ t in (0 : ℝ)..1,
      b t * TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 g - contDiffOn_toH1 hg) t *
        TauCeti.W1p.value (χ : H1Unit) t =
      ∑ i ∈ Finset.range N, if hi : i < N then
        ∫ t in x ⟨i, by omega⟩..x ⟨i + 1, by omega⟩,
          b t * ((g (x ⟨i + 1, by omega⟩) - g (x ⟨i, by omega⟩)) /
              (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) - deriv g t) *
            (chiVal χ (x ⟨i, by omega⟩) +
              ((chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) /
                (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩)) * (t - x ⟨i, by omega⟩))
      else 0 := by
  set eH1 : H1Unit := lagrangeInterpH1 hx hx0 hx1 g - contDiffOn_toH1 hg
  rw [integral_zero_one_eq_sum_mesh hx hx0 hx1 (intervalIntegrable_cont_mul_lp hb
      (Lp.memLp (TauCeti.W1p.gradient eH1)) (Lp.memLp (TauCeti.W1p.value (χ : H1Unit)))),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
     ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hge : TauCeti.W1p.gradient eH1 =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun t ↦ (g (x k.succ) - g (x k.castSucc)) / (x k.succ - x k.castSucc) - deriv g t := by
    have hsg : TauCeti.W1p.gradient eH1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ TauCeti.W1p.gradient (lagrangeInterpH1 hx hx0 hx1 g) t -
          TauCeti.W1p.gradient (contDiffOn_toH1 hg) t := by
      simp only [eH1, TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsg,
      gradient_lagrangeInterpH1_ae_on_Ioo hx hx0 hx1 g k,
      ae_restrict_of_ae_restrict_of_subset hsub (gradient_contDiffOn_toH1_ae hg)] with t h1 h2 h3
    rw [h1, h2, h3]
  have hval : TauCeti.W1p.value (χ : H1Unit) =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun t ↦ chiVal χ (x k.castSucc) +
        ((chiVal χ (x k.succ) - chiVal χ (x k.castSucc)) / (x k.succ - x k.castSucc)) *
          (t - x k.castSucc) := by
    have hv : TauCeti.W1p.value (χ : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        lagrangeInterp x (chiVal χ) := by
      rw [mem_feSpace_eq_lagrangeInterp hx hx0 hx1 hχ]
      exact value_lagrangeInterpH1_ae hx hx0 hx1 (chiVal χ)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, lagrangeInterp_eq_on_Icc hx (chiVal χ) k (Ioo_subset_Icc_self hmem)]
  rw [dite_eq_left k.isLt]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hlt.le ?_)
  filter_upwards [hge, hval] with t h1 h2; rw [h1, h2]; rfl

theorem bakhvalovNode_mem_Icc {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) (hi : i ≤ N) :
    bakhvalovNode τ p μ₀ μ₁ N i ∈ Icc (0 : ℝ) 1 := by
  simpa only [bakhvalovFin_apply] using mesh_node_mem_Icc
    (bakhvalovFin_strictMono hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
    (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) ⟨i, by omega⟩

theorem abs_chiVal_bakhvalov_le {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) (χ : H10Unit) (hi : i < N) :
    |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i)| ≤
        (2 / Real.sqrt (meshSize τ p μ₀ μ₁ N i)) * cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ i ∧
      |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
        (2 / Real.sqrt (meshSize τ p μ₀ μ₁ N i)) * cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ i := by
  simpa only [bakhvalovFin_apply, ← meshSize_def] using
    abs_chiVal_node_le_of_cell
      (bakhvalovFin_strictMono hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁) χ hi

/-! ### 1. Smooth Convection Error (Term `III`, Eq. (25)) -/

theorem exists_c1_bounds {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) :
    ∃ M_b M_b' : ℝ, 0 < M_b ∧ 0 < M_b' ∧ (∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ M_b) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) t| ≤ M_b') := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  refine ⟨max M0 1, max M1 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hM0 t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  · have h := hM1 t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)

theorem abs_sum_linss_cells_le {M : ℕ} (I d f E : ℕ → ℝ)
    (hcell : ∀ i ≤ M, |I i + (1 / 12) * d i * (f (i + 1) - f i)| ≤ E i) :
    |∑ i ∈ Finset.range (M + 1), I i| ≤
      (∑ i ∈ Finset.range (M + 1), E i) +
        (1 / 12) * |d M * f (M + 1) - d 0 * f 0 +
          ∑ i ∈ Finset.range M, (d i - d (i + 1)) * f (i + 1)| := by
  have h1 : ∑ i ∈ Finset.range (M + 1), I i =
      (∑ i ∈ Finset.range (M + 1), (I i + (1 / 12) * d i * (f (i + 1) - f i))) -
        (1 / 12) * ∑ i ∈ Finset.range (M + 1), d i * (f (i + 1) - f i) := by
    rw [Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum]; ring
  rw [h1, sum_telescoping_boundary]
  have htri := abs_sub
    (∑ i ∈ Finset.range (M + 1), (I i + (1 / 12) * d i * (f (i + 1) - f i)))
    ((1 / 12) * (d M * f (M + 1) - d 0 * f 0 +
      ∑ i ∈ Finset.range M, (d i - d (i + 1)) * f (i + 1)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at htri
  have hsum : |∑ i ∈ Finset.range (M + 1), (I i + (1 / 12) * d i * (f (i + 1) - f i))| ≤
      ∑ i ∈ Finset.range (M + 1), E i :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi ↦ hcell i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  linarith

private lemma sum_sq_diff_mul_le_cube {K : ℕ} {h : ℕ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (h0 : 0 ≤ h 0) (hmono : ∀ i < K, h i ≤ h (i + 1)) (hub : h K ≤ H) :
    ∑ i ∈ Finset.range K, (h (i + 1) - h i) ^ 2 * h (i + 1) ≤ H ^ 3 := by
  have hm : ∀ k j, j + k ≤ K → h j ≤ h (j + k) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro j hjk
      exact (ih j (by omega)).trans (hmono (j + k) (by omega))
  have hle_K : ∀ j ≤ K, h j ≤ H := fun j hj ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    exact (hm k j (by omega)).trans (hk ▸ hub)
  have hnn : ∀ j ≤ K, 0 ≤ h j := fun j hj ↦ by
    simpa using h0.trans (hm j 0 (by omega))
  have h1 : ∑ i ∈ Finset.range K, (h (i + 1) - h i) ^ 2 * h (i + 1) ≤
      ∑ i ∈ Finset.range K, H ^ 2 * (h (i + 1) - h i) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.mp hi
    have hd0 : 0 ≤ h (i + 1) - h i := sub_nonneg.mpr (hmono i hiK)
    have hh1_0 : 0 ≤ h (i + 1) := hnn (i + 1) (by omega)
    have hdH : h (i + 1) - h i ≤ H := by linarith [hle_K (i + 1) (by omega), hnn i (by omega)]
    have hhH : h (i + 1) ≤ H := hle_K (i + 1) (by omega)
    nlinarith [mul_le_mul hdH hhH hh1_0 hH]
  have htel : ∑ i ∈ Finset.range K, (h (i + 1) - h i) = h K - h 0 :=
    Finset.sum_range_sub h K
  rw [← Finset.mul_sum, htel] at h1
  nlinarith [sq_nonneg H]


private lemma termIII_bdiff_sum_le {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    {χ : H10Unit} (hχ : χ ∈ feSpace
      (bakhvalovFin_strictMono hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN)) :
    ∑ i ∈ Finset.range (N - 1),
      meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
        |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      2 * (max 2 (4 * τ / p)) ^ 2 * Real.sqrt (max 2 (4 * τ / p)) * (N : ℝ) ^ (-2 : ℤ) *
        l2Norm (χ : H1Unit) := by
  set M_h : ℝ := max 2 (4 * τ / p)
  have hMh : 0 < M_h := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set cL2 := cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ
  have hterm : ∀ i ∈ Finset.range (N - 1),
      meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
        |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      (2 * M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-(5 / 2 : ℝ))) * cL2 (i + 1) := by
    intro i hi
    have hi1 : i + 1 < N := by have := Finset.mem_range.mp hi; omega
    have hh0_pos := meshSize_pos (i := i) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hh1_pos := meshSize_pos (i := i + 1) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hh0_ub := meshSize_le_inv_N hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      (by omega : i < N)
    have hh1_ub := meshSize_le_inv_N hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi1
    have hchi := (abs_chiVal_bakhvalov_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ hi1).1
    have hstep1 : meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
        (2 / Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1))) =
        2 * meshSize τ p μ₀ μ₁ N i * meshSize τ p μ₀ μ₁ N (i + 1) *
          Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) := by
      have hsq := Real.mul_self_sqrt hh1_pos.le
      have hne : Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr hh1_pos).ne'
      field_simp [hne]; nlinarith [hsq]
    have hub_prod : 2 * meshSize τ p μ₀ μ₁ N i * meshSize τ p μ₀ μ₁ N (i + 1) *
        Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) ≤
        2 * M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have hsq1 : Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) ≤
          Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
        calc Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1))
          _ ≤ Real.sqrt (M_h * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hh1_ub
          _ = Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
            rw [Real.sqrt_mul hMh.le, Real.sqrt_inv]
      have hp12 : 2 * meshSize τ p μ₀ μ₁ N i * meshSize τ p μ₀ μ₁ N (i + 1) ≤
          2 * (M_h * (N : ℝ)⁻¹) * (M_h * (N : ℝ)⁻¹) := by
        have hm1 := mul_le_mul hh0_ub hh1_ub hh1_pos.le (by positivity)
        linarith
      have hp123 := mul_le_mul hp12 hsq1 (Real.sqrt_nonneg _) (by positivity)
      refine hp123.trans_eq ?_
      rw [rpow_neg_five_halves_eq hN_pos, zpow_neg,
        show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2]
      ring
    calc meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
          |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))|
      _ ≤ meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
          ((2 / Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1))) * cL2 (i + 1)) :=
        mul_le_mul_of_nonneg_left hchi (by positivity)
      _ = (2 * meshSize τ p μ₀ μ₁ N i * meshSize τ p μ₀ μ₁ N (i + 1) *
          Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1))) * cL2 (i + 1) := by
        rw [← mul_assoc, hstep1]
      _ ≤ (2 * M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-(5 / 2 : ℝ))) * cL2 (i + 1) :=
        mul_le_mul_of_nonneg_right hub_prod (cellChiL2_nonneg _ _ _)
  set B := 2 * M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-(5 / 2 : ℝ))
  have hB : 0 ≤ B := by positivity
  have hsum1 : ∑ i ∈ Finset.range (N - 1),
      meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
        |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      ∑ i ∈ Finset.range (N - 1), B * cL2 (i + 1) :=
    Finset.sum_le_sum hterm
  have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.range (N - 1)) (fun _ ↦ B) (fun i ↦ cL2 (i + 1))
  have hB_sq : Real.sqrt (∑ _i ∈ Finset.range (N - 1), B ^ 2) ≤ B * Real.sqrt (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hB, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le N 1))) hB
  have hcL2_sq : Real.sqrt (∑ i ∈ Finset.range (N - 1), (cL2 (i + 1)) ^ 2) ≤
      l2Norm (χ : H1Unit) := by
    have himg : ∑ i ∈ Finset.range (N - 1), (cL2 (i + 1)) ^ 2 =
        ∑ j ∈ (Finset.range (N - 1)).image (· + 1), (cL2 j) ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    rw [himg]
    refine sqrt_sum_cellChiL2_sq_le _ _ _ hχ fun j hj ↦ ?_
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  have hBN : B * Real.sqrt (N : ℝ) = 2 * M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-2 : ℤ) := by
    simp only [B, rpow_neg_five_halves_eq hN_pos]
    have hsqN : (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne'
    linear_combination 2 * M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-2 : ℤ) * hsqN
  exact hsum1.trans (hcs.trans ((mul_le_mul hB_sq hcL2_sq (Real.sqrt_nonneg _)
    (by positivity)).trans_eq (by rw [hBN])))

private lemma termIII_hdiff_single_le {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    {χ : H10Unit} (hχ : χ ∈ feSpace
      (bakhvalovFin_strictMono hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN))
    (hi : i + 1 < N) :
    |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| *
        |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      2 * max 2 (4 * τ / p) * Real.sqrt (max 2 (4 * τ / p)) *
        ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * l2Norm (χ : H1Unit) := by
  set h₀ := meshSize τ p μ₀ μ₁ N i
  set h₁ := meshSize τ p μ₀ μ₁ N (i + 1)
  set M_h := max 2 (4 * τ / p)
  have hMh : 0 < M_h := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hh₀ : 0 < h₀ := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hh₁ : 0 < h₁ := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hub₀ : h₀ ≤ M_h * (N : ℝ)⁻¹ :=
    meshSize_le_inv_N hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)
  have hub₁ : h₁ ≤ M_h * (N : ℝ)⁻¹ :=
    meshSize_le_inv_N hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi
  rcases le_total h₀ h₁ with hle | hge
  · have hsq_le : |h₀ ^ 2 - h₁ ^ 2| ≤ h₁ ^ 2 := by
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
    have hchi := ((abs_chiVal_bakhvalov_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ hi).1).trans
      (mul_le_mul_of_nonneg_left (cellChiL2_le_l2Norm _ _ _ hχ hi) (by positivity))
    have h1 := mul_le_mul hsq_le hchi (abs_nonneg _) (sq_nonneg _)
    have hsimp : h₁ ^ 2 * (2 / Real.sqrt h₁ * l2Norm (χ : H1Unit)) =
        2 * h₁ * Real.sqrt h₁ * l2Norm (χ : H1Unit) := by
      have hne : Real.sqrt h₁ ≠ 0 := (Real.sqrt_pos.mpr hh₁).ne'
      field_simp [hne]; rw [Real.sq_sqrt hh₁.le]
    rw [hsimp] at h1
    have hsqrt1 : Real.sqrt h₁ ≤ Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
      calc Real.sqrt h₁ ≤ Real.sqrt (M_h * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hub₁
        _ = Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
          rw [Real.sqrt_mul hMh.le, Real.sqrt_inv]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hub₁ zero_le_two) hsqrt1
      (Real.sqrt_nonneg _) (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_right hprod (l2Norm_nonneg _)).trans_eq (by ring))
  · have hsq_le : |h₀ ^ 2 - h₁ ^ 2| ≤ h₀ ^ 2 := by
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    have hchi := ((abs_chiVal_bakhvalov_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ
      (by omega : i < N)).2).trans
      (mul_le_mul_of_nonneg_left (cellChiL2_le_l2Norm _ _ _ hχ (by omega : i < N)) (by positivity))
    have h1 := mul_le_mul hsq_le hchi (abs_nonneg _) (sq_nonneg _)
    have hsimp : h₀ ^ 2 * (2 / Real.sqrt h₀ * l2Norm (χ : H1Unit)) =
        2 * h₀ * Real.sqrt h₀ * l2Norm (χ : H1Unit) := by
      have hne : Real.sqrt h₀ ≠ 0 := (Real.sqrt_pos.mpr hh₀).ne'
      field_simp [hne]; rw [Real.sq_sqrt hh₀.le]
    rw [hsimp] at h1
    have hsqrt0 : Real.sqrt h₀ ≤ Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
      calc Real.sqrt h₀ ≤ Real.sqrt (M_h * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hub₀
        _ = Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
          rw [Real.sqrt_mul hMh.le, Real.sqrt_inv]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hub₀ zero_le_two) hsqrt0
      (Real.sqrt_nonneg _) (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_right hprod (l2Norm_nonneg _)).trans_eq (by ring))

private lemma termIII_hdiff_graded_le {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    {χ : H10Unit} (hχ : χ ∈ feSpace
      (bakhvalovFin_strictMono hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN)) :
    (∑ i ∈ Finset.range (N / 4 - 2),
        |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| *
          |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))|) +
      (∑ i ∈ Finset.Ico (3 * N / 4 + 1) (N - 1),
        |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| *
          |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))|) ≤
      8 * (τ / p) * Real.sqrt (τ / p) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
        l2Norm (χ : H1Unit) := by
  set h := meshSize τ p μ₀ μ₁ N
  set cL2 := cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ
  have hL : ∑ i ∈ Finset.range (N / 4 - 2),
      |h i ^ 2 - h (i + 1) ^ 2| * |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      4 * (τ / p) * Real.sqrt (τ / p) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
        l2Norm (χ : H1Unit) := by
    have hterm : ∀ i ∈ Finset.range (N / 4 - 2),
        |h i ^ 2 - h (i + 1) ^ 2| * |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
        (4 * (h (i + 1) - h i) * Real.sqrt (h (i + 1))) * cL2 (i + 1) := by
      intro i hi
      have hi_lt : i < N / 4 - 2 := Finset.mem_range.mp hi
      have hle : h i ≤ h (i + 1) := meshSize_mono_left hp (by linarith) hN hμ₀ hinv₀ (by omega)
      have hh0 : 0 < h i := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      have hh1 : 0 < h (i + 1) := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      have hsq_le : |h i ^ 2 - h (i + 1) ^ 2| ≤ 2 * (h (i + 1) - h i) * h (i + 1) := by
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      have hchi := (abs_chiVal_bakhvalov_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ
        (by omega : i + 1 < N)).1
      have h1 := mul_le_mul hsq_le hchi (abs_nonneg _) (by nlinarith)
      refine h1.trans_eq ?_
      change 2 * (h (i + 1) - h i) * h (i + 1) * (2 / Real.sqrt (h (i + 1)) * cL2 (i + 1)) = _
      have hne : Real.sqrt (h (i + 1)) ≠ 0 := (Real.sqrt_pos.mpr hh1).ne'
      field_simp [hne]; rw [Real.sq_sqrt hh1.le]; ring
    have hcs := (Finset.sum_le_sum hterm).trans
      (sum_mul_le_sqrt_mul_sqrt (Finset.range (N / 4 - 2))
        (fun i ↦ 4 * (h (i + 1) - h i) * Real.sqrt (h (i + 1))) (fun i ↦ cL2 (i + 1)))
    have hcube : ∑ i ∈ Finset.range (N / 4 - 2),
        (4 * (h (i + 1) - h i) * Real.sqrt (h (i + 1))) ^ 2 ≤
        16 * ((τ / p) * (N : ℝ)⁻¹) ^ 3 := by
      have heq : ∑ i ∈ Finset.range (N / 4 - 2),
          (4 * (h (i + 1) - h i) * Real.sqrt (h (i + 1))) ^ 2 =
          16 * ∑ i ∈ Finset.range (N / 4 - 2), (h (i + 1) - h i) ^ 2 * h (i + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hh1 := meshSize_pos (i := i + 1) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        rw [mul_pow, mul_pow, Real.sq_sqrt hh1.le]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left (sum_sq_diff_mul_le_cube (by positivity)
        (meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁).le
        (fun i hi ↦ meshSize_mono_left hp (by linarith) hN hμ₀ hinv₀ (by omega)) ?_)
        (by norm_num)
      exact (meshSize_quarter_sub_two_bounds hp (by linarith) hN hdiv4 hμ₀ hinv₀).2.trans
        (mul_le_mul_of_nonneg_left hinv₀ (by positivity))
    have hsq1 : Real.sqrt (∑ i ∈ Finset.range (N / 4 - 2),
        (4 * (h (i + 1) - h i) * Real.sqrt (h (i + 1))) ^ 2) ≤
        4 * (τ / p) * Real.sqrt (τ / p) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) := by
      refine (Real.sqrt_le_sqrt hcube).trans_eq ?_
      have hN_nn : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have hc_nn : 0 ≤ τ / p := by positivity
      rw [show 16 * ((τ / p) * (N : ℝ)⁻¹) ^ 3 =
          (4 * (τ / p) * (N : ℝ)⁻¹) ^ 2 * ((τ / p) * (N : ℝ)⁻¹) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hc_nn,
        Real.sqrt_inv]
      ring
    have hsq2 : Real.sqrt (∑ i ∈ Finset.range (N / 4 - 2), (cL2 (i + 1)) ^ 2) ≤
        l2Norm (χ : H1Unit) := by
      rw [show ∑ i ∈ Finset.range (N / 4 - 2), (cL2 (i + 1)) ^ 2 =
          ∑ j ∈ (Finset.range (N / 4 - 2)).image (· + 1), (cL2 j) ^ 2 by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]]
      refine sqrt_sum_cellChiL2_sq_le _ _ _ hχ fun j hj ↦ ?_
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    exact hcs.trans ((mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  -- Right graded region: reindex j = N - 2 - k for k ∈ range (N / 4 - 2)
  have hR : ∑ i ∈ Finset.Ico (3 * N / 4 + 1) (N - 1),
      |h i ^ 2 - h (i + 1) ^ 2| * |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      4 * (τ / p) * Real.sqrt (τ / p) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
        l2Norm (χ : H1Unit) := by
    set K := N / 4 - 2
    have hK_eq : N - 1 - (3 * N / 4 + 1) = K := by omega
    set hr : ℕ → ℝ := fun k ↦ h (N - 1 - k)
    have hbij : ∑ i ∈ Finset.Ico (3 * N / 4 + 1) (N - 1),
        |h i ^ 2 - h (i + 1) ^ 2| * |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| =
        ∑ k ∈ Finset.range K,
          |hr (k + 1) ^ 2 - hr k ^ 2| *
            |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (N - 1 - k))| := by
      refine Finset.sum_bij (fun i _ ↦ N - 2 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro k hk
        have hkK : k < K := Finset.mem_range.mp hk
        refine ⟨N - 2 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have h1 : N - 1 - (N - 2 - i + 1) = i := by omega
        have h2 : N - 1 - (N - 2 - i) = i + 1 := by omega
        simp only [hr, h1, h2]
    rw [hbij]
    have hhr_mono : ∀ k < K, hr k ≤ hr (k + 1) := fun k hk ↦ by
      have hk' : k < N / 4 - 2 := hk
      have hidx : N - 1 - k = (N - 1 - (k + 1)) + 1 := by omega
      simp only [hr, hidx]
      exact meshSize_anti_right hp (by linarith) hN hdiv4 hμ₁ hinv₁ (by omega) (by omega)
    have hterm : ∀ k ∈ Finset.range K,
        |hr (k + 1) ^ 2 - hr k ^ 2| *
          |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (N - 1 - k))| ≤
        (4 * (hr (k + 1) - hr k) * Real.sqrt (hr (k + 1))) * cL2 (N - 1 - (k + 1)) := by
      intro k hk
      have hkK : k < K := Finset.mem_range.mp hk
      have hle : hr k ≤ hr (k + 1) := hhr_mono k hkK
      have hh0 : 0 < hr k := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      have hh1 : 0 < hr (k + 1) := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      have hsq_le : |hr (k + 1) ^ 2 - hr k ^ 2| ≤ 2 * (hr (k + 1) - hr k) * hr (k + 1) := by
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hidx : N - 1 - k = (N - 1 - (k + 1)) + 1 := by omega
      have hchi : |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (N - 1 - k))| ≤
          (2 / Real.sqrt (hr (k + 1))) * cL2 (N - 1 - (k + 1)) := by
        rw [hidx]
        exact (abs_chiVal_bakhvalov_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ
          (by omega : N - 1 - (k + 1) < N)).2
      have h1 := mul_le_mul hsq_le hchi (abs_nonneg _) (by nlinarith)
      refine h1.trans_eq ?_
      have hne : Real.sqrt (hr (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr hh1).ne'
      field_simp [hne]; rw [Real.sq_sqrt hh1.le]; ring
    have hcs := (Finset.sum_le_sum hterm).trans
      (sum_mul_le_sqrt_mul_sqrt (Finset.range K)
        (fun k ↦ 4 * (hr (k + 1) - hr k) * Real.sqrt (hr (k + 1)))
        (fun k ↦ cL2 (N - 1 - (k + 1))))
    have hcube : ∑ k ∈ Finset.range K,
        (4 * (hr (k + 1) - hr k) * Real.sqrt (hr (k + 1))) ^ 2 ≤
        16 * ((τ / p) * (N : ℝ)⁻¹) ^ 3 := by
      have heq : ∑ k ∈ Finset.range K,
          (4 * (hr (k + 1) - hr k) * Real.sqrt (hr (k + 1))) ^ 2 =
          16 * ∑ k ∈ Finset.range K, (hr (k + 1) - hr k) ^ 2 * hr (k + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hh1 : 0 < hr (k + 1) := meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        rw [mul_pow, mul_pow, Real.sq_sqrt hh1.le]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left (sum_sq_diff_mul_le_cube (by positivity)
        (meshSize_pos hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁).le hhr_mono ?_)
        (by norm_num)
      have hKN : N - 1 - K = 3 * N / 4 + 1 := by omega
      simp only [hr, hKN]
      exact (meshSize_three_quarters_add_one_bounds hp (by linarith) hN hdiv4 hμ₁ hinv₁).2.trans
        (mul_le_mul_of_nonneg_left hinv₁ (by positivity))
    have hsq1 : Real.sqrt (∑ k ∈ Finset.range K,
        (4 * (hr (k + 1) - hr k) * Real.sqrt (hr (k + 1))) ^ 2) ≤
        4 * (τ / p) * Real.sqrt (τ / p) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) := by
      refine (Real.sqrt_le_sqrt hcube).trans_eq ?_
      have hc_nn : 0 ≤ τ / p := by positivity
      rw [show 16 * ((τ / p) * (N : ℝ)⁻¹) ^ 3 =
          (4 * (τ / p) * (N : ℝ)⁻¹) ^ 2 * ((τ / p) * (N : ℝ)⁻¹) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hc_nn,
        Real.sqrt_inv]
      ring
    have hsq2 : Real.sqrt (∑ k ∈ Finset.range K, (cL2 (N - 1 - (k + 1))) ^ 2) ≤
        l2Norm (χ : H1Unit) := by
      have himg : ∑ k ∈ Finset.range K, (cL2 (N - 1 - (k + 1))) ^ 2 =
          ∑ j ∈ (Finset.range K).image (fun k ↦ N - 1 - (k + 1)), (cL2 j) ^ 2 := by
        rw [Finset.sum_image]
        intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        have hk1' : k₁ < N / 4 - 2 := Finset.mem_range.mp hk₁
        have hk2' : k₂ < N / 4 - 2 := Finset.mem_range.mp hk₂
        omega
      rw [himg]
      refine sqrt_sum_cellChiL2_sq_le _ _ _ hχ fun j hj ↦ ?_
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      have hk' : k < N / 4 - 2 := Finset.mem_range.mp hk
      exact Finset.mem_range.mpr (by omega)
    exact hcs.trans ((mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  linarith

private lemma termIII_hdiff_sum_le {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    {χ : H10Unit} (hχ : χ ∈ feSpace
      (bakhvalovFin_strictMono hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN)) :
    ∑ i ∈ Finset.range (N - 1),
      |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| *
        |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      (8 * (τ / p) * Real.sqrt (τ / p) +
        8 * max 2 (4 * τ / p) * Real.sqrt (max 2 (4 * τ / p))) *
        ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * l2Norm (χ : H1Unit) := by
  set F : ℕ → ℝ := fun i ↦
    |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| *
      |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))|
  have hsplit1 : ∑ i ∈ Finset.range (N - 1), F i =
      (∑ i ∈ Finset.range (N / 4 - 2), F i) +
      (∑ i ∈ Finset.Ico (N / 4 - 2) (N / 4), F i) +
      (∑ i ∈ Finset.Ico (N / 4) (3 * N / 4 - 1), F i) +
      (∑ i ∈ Finset.Ico (3 * N / 4 - 1) (3 * N / 4 + 1), F i) +
      (∑ i ∈ Finset.Ico (3 * N / 4 + 1) (N - 1), F i) := by
    have c1 := Finset.sum_Ico_consecutive F (by omega : 0 ≤ N / 4 - 2)
      (by omega : N / 4 - 2 ≤ N / 4)
    have c2 := Finset.sum_Ico_consecutive F (by omega : 0 ≤ N / 4)
      (by omega : N / 4 ≤ 3 * N / 4 - 1)
    have c3 := Finset.sum_Ico_consecutive F (by omega : 0 ≤ 3 * N / 4 - 1)
      (by omega : 3 * N / 4 - 1 ≤ 3 * N / 4 + 1)
    have c4 := Finset.sum_Ico_consecutive F (by omega : 0 ≤ 3 * N / 4 + 1)
      (by omega : 3 * N / 4 + 1 ≤ N - 1)
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    linarith
  rw [hsplit1]
  -- Middle uniform region vanishes identically
  have hmid : ∑ i ∈ Finset.Ico (N / 4) (3 * N / 4 - 1), F i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h_eq : ∀ j, N / 4 ≤ j → j + 1 ≤ 3 * N / 4 →
        meshSize τ p μ₀ μ₁ N j = 2 * (1 - sigma τ p μ₀ - sigma τ p μ₁) * (N : ℝ)⁻¹ :=
      fun j hj1 hj2 ↦ by
        rw [meshSize_def, bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 hj1 (by omega),
          bakhvalovNode_eq_middle_of_mem τ p μ₀ μ₁ hN hdiv4 (by omega) hj2]
        push_cast; field_simp [hN_pos.ne']; ring
    simp only [F, h_eq i hi.1 (by omega), h_eq (i + 1) (by omega) (by omega), sub_self, abs_zero,
      zero_mul]
  -- 4 transition cells
  have htwo : ∀ a : ℕ, ∑ i ∈ Finset.Ico a (a + 2), F i = F a + F (a + 1) := fun a ↦ by
    rw [show a + 2 = (a + 1) + 1 from rfl, Finset.sum_Ico_succ_top (Nat.le_succ a),
      Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
  have htr1 : ∑ i ∈ Finset.Ico (N / 4 - 2) (N / 4), F i =
      F (N / 4 - 2) + F (N / 4 - 1) := by
    have h := htwo (N / 4 - 2)
    rwa [show N / 4 - 2 + 2 = N / 4 by omega, show N / 4 - 2 + 1 = N / 4 - 1 by omega] at h
  have htr2 : ∑ i ∈ Finset.Ico (3 * N / 4 - 1) (3 * N / 4 + 1), F i =
      F (3 * N / 4 - 1) + F (3 * N / 4) := by
    have h := htwo (3 * N / 4 - 1)
    rwa [show 3 * N / 4 - 1 + 2 = 3 * N / 4 + 1 by omega,
      show 3 * N / 4 - 1 + 1 = 3 * N / 4 by omega] at h
  have hs1 := termIII_hdiff_single_le (i := N / 4 - 2) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
    hσ₀ hσ₁ hχ (by omega)
  have hs2 := termIII_hdiff_single_le (i := N / 4 - 1) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
    hσ₀ hσ₁ hχ (by omega)
  have hs3 := termIII_hdiff_single_le (i := 3 * N / 4 - 1) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
    hσ₀ hσ₁ hχ (by omega)
  have hs4 := termIII_hdiff_single_le (i := 3 * N / 4) hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
    hσ₀ hσ₁ hχ (by omega)
  have hgrad := termIII_hdiff_graded_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hχ
  rw [hmid, htr1, htr2]
  linarith

/-- **Smooth Convection Error** (Term `III`, Eq. (25)): under `τ ≥ 5/2`, `b ∈ C¹([0, 1])`,
`S ∈ C³([0, 1])` with bounded derivatives up to order `3`, and `ε₂ ≤ C_e2 N⁻¹`,
`|ε₂ ∫₀¹ b (S^I - S)' χ| ≤ C √ε₂ N⁻² √(ln N) ‖χ‖_E` for all `χ ∈ V^N`. -/
theorem termIII_smooth_convection_le {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    {p τ C_S C_e2 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hCS : 0 < C_S) (hCe2 : 0 < C_e2) :
    ∃ C > 0, ∀ {ε₁ ε₂ μ₀ μ₁ : ℝ} {N : ℕ} {S : ℝ → ℝ}
      (hS : ContDiffOn ℝ 3 S (Icc (0 : ℝ) 1)) {χ : H10Unit},
      0 < ε₁ → 0 < ε₂ → ∀ (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
      (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hμ₁₀ : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      ε₂ ≤ C_e2 * (N : ℝ)⁻¹ →
      (∀ k ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin k S (Icc (0 : ℝ) 1) x| ≤ C_S) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ₁₀.trans hinv₀)
          hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N)
        (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      |ε₂ * ∫ t in (0 : ℝ)..1,
          b t * TauCeti.W1p.gradient
            (lagrangeInterpH1
              (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ₁₀.trans hinv₀)
                hσ₀ hσ₁)
              (bakhvalovFin_zero τ p μ₀ μ₁ N)
              (bakhvalovFin_last τ p μ₀ μ₁ hN) S -
              contDiffOn_toH1 (hS.of_le (by norm_num))) t *
            TauCeti.W1p.value (χ : H1Unit) t| ≤
        C * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) *
          energyNorm ε₁ (χ : H1Unit) := by
  obtain ⟨M_b, M_b', hMb, hMb', hb_bd, hb'_bd⟩ := exists_c1_bounds hb
  set M_h : ℝ := max 2 (4 * τ / p)
  have hMh : 0 < M_h := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  set C_vol : ℝ := ((1 / 6) * M_b + (5 / 8) * M_b') * C_S * M_h ^ 2 * Real.sqrt M_h
  set C_bd : ℝ := (1 / 12) * C_S *
    (M_b * (8 * (τ / p) * Real.sqrt (τ / p) + 8 * M_h * Real.sqrt M_h) +
      2 * M_b' * M_h ^ 2 * Real.sqrt M_h)
  refine ⟨Real.sqrt C_e2 * (C_vol + C_bd), by positivity, ?_⟩
  intro ε₁ ε₂ μ₀ μ₁ N S hS χ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hε₂_le hS_bd hχ
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ₁₀.trans hinv₀
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N
  set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  rw [convection_integral_eq_sum_cells hx hx0 hx1 hb.continuousOn (hS.of_le (by norm_num)) hχ]
  set Icell : ℕ → ℝ := fun i ↦ if hi : i < N then
    ∫ t in xF ⟨i, by omega⟩..xF ⟨i + 1, by omega⟩,
      b t * ((S (xF ⟨i + 1, by omega⟩) - S (xF ⟨i, by omega⟩)) /
          (xF ⟨i + 1, by omega⟩ - xF ⟨i, by omega⟩) - deriv S t) *
        (chiVal χ (xF ⟨i, by omega⟩) +
          ((chiVal χ (xF ⟨i + 1, by omega⟩) - chiVal χ (xF ⟨i, by omega⟩)) /
            (xF ⟨i + 1, by omega⟩ - xF ⟨i, by omega⟩)) * (t - xF ⟨i, by omega⟩))
    else 0
  set d : ℕ → ℝ := fun i ↦ (meshSize τ p μ₀ μ₁ N i) ^ 2 * b (bakhvalovNode τ p μ₀ μ₁ N i)
  set f : ℕ → ℝ := fun j ↦
    iteratedDerivWithin 2 S (Icc (0 : ℝ) 1) (bakhvalovNode τ p μ₀ μ₁ N j) *
      chiVal χ (bakhvalovNode τ p μ₀ μ₁ N j)
  set E : ℕ → ℝ := fun i ↦
    (((1 / 6) * M_b + (5 / 8) * M_b') * C_S * (meshSize τ p μ₀ μ₁ N i) ^ 2 *
      Real.sqrt (meshSize τ p μ₀ μ₁ N i)) * cellChiL2 xF χ i
  have hNM : N = (N - 1) + 1 := by omega
  have hcell_bd : ∀ i ≤ N - 1, |Icell i + (1 / 12) * d i * (f (i + 1) - f i)| ≤ E i := by
    intro i hi
    have hiN : i < N := by omega
    have hlt : bakhvalovNode τ p μ₀ μ₁ N i < bakhvalovNode τ p μ₀ μ₁ N (i + 1) := by
      have hm := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      rw [meshSize_def] at hm; linarith
    have hsub : Icc (bakhvalovNode τ p μ₀ μ₁ N i) (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) ⊆
        Icc (0 : ℝ) 1 :=
      Icc_subset_Icc
        (bakhvalovNode_mem_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)).1
        (bakhvalovNode_mem_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)).2
    have hlin := convection_element_linss_bound hlt hsub hb hS hMb.le hMb'.le hCS.le hCS.le
      hb_bd hb'_bd (fun t ht ↦ hS_bd 2 (by norm_num) t (hsub ht))
      (fun t ht ↦ hS_bd 3 le_rfl t (hsub ht))
      (chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i)) (chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1)))
    have hI : Icell i = ∫ t in bakhvalovNode τ p μ₀ μ₁ N i..bakhvalovNode τ p μ₀ μ₁ N (i + 1),
        b t * ((S (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) - S (bakhvalovNode τ p μ₀ μ₁ N i)) /
            (bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i) - deriv S t) *
          (chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i) +
            ((chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) -
              chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i)) /
              (bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i)) *
              (t - bakhvalovNode τ p μ₀ μ₁ N i)) := by
      simp only [Icell, dite_eq_left hiN, xF, bakhvalovFin_apply]
    have hc : cellChiL2 xF χ i = Real.sqrt
        (∫ t in bakhvalovNode τ p μ₀ μ₁ N i..bakhvalovNode τ p μ₀ μ₁ N (i + 1),
          (chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i) +
            ((chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) -
              chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i)) /
              (bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i)) *
              (t - bakhvalovNode τ p μ₀ μ₁ N i)) ^ 2) := by
      simp only [cellChiL2, dite_eq_left hiN, xF, bakhvalovFin_apply]
    have heq1 : (1 / 12) * d i * (f (i + 1) - f i) =
        ((bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i) ^ 2 / 12) *
          b (bakhvalovNode τ p μ₀ μ₁ N i) * (f (i + 1) - f i) := by
      simp only [d, meshSize_def]; ring
    rw [hI, heq1]
    exact hlin.trans_eq (by simp only [E, hc, meshSize_def]; ring)
  have hsum_split : |∑ i ∈ Finset.range N, Icell i| ≤
      (∑ i ∈ Finset.range N, E i) +
        (1 / 12) * |d (N - 1) * f N - d 0 * f 0 +
          ∑ i ∈ Finset.range (N - 1), (d i - d (i + 1)) * f (i + 1)| := by
    have h := abs_sum_linss_cells_le (M := N - 1) Icell d f E hcell_bd
    rwa [← hNM] at h
  -- Endpoint terms vanish: f 0 = 0 and f N = 0
  have hf0 : f 0 = 0 := by simp [f, bakhvalovNode_zero, chiVal_zero]
  have hfN : f N = 0 := by simp [f, bakhvalovNode_N τ p μ₀ μ₁ hN, chiVal_one]
  -- Bound volume sum ∑ E i
  have hE_sum : ∑ i ∈ Finset.range N, E i ≤
      C_vol * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) := by
    have hcs := sum_mul_le_const_sqrt_N (Finset.Subset.refl (Finset.range N))
      (B := ((1 / 6) * M_b + (5 / 8) * M_b') * C_S * M_h ^ 2 * Real.sqrt M_h *
        (N : ℝ) ^ (-(5 / 2 : ℝ))) (by positivity)
      (a := fun i ↦ ((1 / 6) * M_b + (5 / 8) * M_b') * C_S * (meshSize τ p μ₀ μ₁ N i) ^ 2 *
        Real.sqrt (meshSize τ p μ₀ μ₁ N i))
      (b := cellChiL2 xF χ)
      (fun i hi ↦ by
        have hiN := Finset.mem_range.mp hi
        have hh_pos := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        have hh_ub := meshSize_le_inv_N hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hiN
        refine ⟨by positivity, ?_⟩
        rw [mul_assoc (((1 / 6) * M_b + (5 / 8) * M_b') * C_S), ← rpow_five_halves_eq hh_pos.le]
        have hrp := Real.rpow_le_rpow hh_pos.le hh_ub (by norm_num : (0 : ℝ) ≤ 5 / 2)
        have hrhs : (M_h * (N : ℝ)⁻¹) ^ (5 / 2 : ℝ) =
            M_h ^ 2 * Real.sqrt M_h * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
          rw [Real.mul_rpow hMh.le (by positivity), rpow_five_halves_eq hMh.le,
            Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
        rw [hrhs] at hrp
        exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (by ring))
      (fun i _ ↦ cellChiL2_nonneg _ _ i)
    have hBN : ((1 / 6) * M_b + (5 / 8) * M_b') * C_S * M_h ^ 2 * Real.sqrt M_h *
        (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (N : ℝ) = C_vol * (N : ℝ) ^ (-2 : ℤ) := by
      rw [rpow_neg_five_halves_eq hN_pos]
      have hsqN : (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ) = 1 :=
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne'
      linear_combination C_vol * (N : ℝ) ^ (-2 : ℤ) * hsqN
    exact hcs.trans ((mul_le_mul_of_nonneg_left
      (sqrt_sum_cellChiL2_sq_le hx hx0 hx1 hχ (Finset.Subset.refl _))
      (by positivity)).trans_eq (by rw [hBN]))
  -- Bound boundary telescoping sum
  have hbd_sum : (1 / 12) * |d (N - 1) * f N - d 0 * f 0 +
        ∑ i ∈ Finset.range (N - 1), (d i - d (i + 1)) * f (i + 1)| ≤
      C_bd * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * l2Norm (χ : H1Unit) := by
    rw [hf0, hfN, mul_zero, mul_zero, sub_self, zero_add]
    have hpt : ∀ i ∈ Finset.range (N - 1),
        |(d i - d (i + 1)) * f (i + 1)| ≤
        C_S * (M_b * (|(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| *
            |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))|) +
          M_b' * (meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
            |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))|)) := by
      intro i hi
      have hi0 : i ≤ N := by have := Finset.mem_range.mp hi; omega
      have hiN : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
      have hsplit_d : d i - d (i + 1) =
          b (bakhvalovNode τ p μ₀ μ₁ N i) *
            ((meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2) +
          (b (bakhvalovNode τ p μ₀ μ₁ N i) - b (bakhvalovNode τ p μ₀ μ₁ N (i + 1))) *
            (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 := by simp only [d]; ring
      have hbi : |b (bakhvalovNode τ p μ₀ μ₁ N i)| ≤ M_b :=
        hb_bd _ (bakhvalovNode_mem_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi0)
      have hblip : |b (bakhvalovNode τ p μ₀ μ₁ N i) - b (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
          M_b' * meshSize τ p μ₀ μ₁ N i := by
        rw [abs_sub_comm]
        have hl := abs_sub_le_of_derivWithin_le hb hb'_bd
          (bakhvalovNode_mem_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi0)
          (bakhvalovNode_mem_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hiN)
        rwa [← meshSize_def,
          abs_of_pos (meshSize_pos hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)] at hl
      have hd_abs : |d i - d (i + 1)| ≤
          M_b * |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| +
            M_b' * meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 := by
        rw [hsplit_d]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbi (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (sq_nonneg (meshSize τ p μ₀ μ₁ N (i + 1)))]
          exact mul_le_mul_of_nonneg_right hblip (sq_nonneg _)
      have hf_abs : |f (i + 1)| ≤ C_S * |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| := by
        simp only [f, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hS_bd 2 (by norm_num) _
            (bakhvalovNode_mem_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hiN))
          (abs_nonneg _)
      have hd_nn : 0 ≤ M_b * |(meshSize τ p μ₀ μ₁ N i) ^ 2 - (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2| +
          M_b' * meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 :=
        (abs_nonneg _).trans hd_abs
      rw [abs_mul]
      exact (mul_le_mul hd_abs hf_abs (abs_nonneg _) hd_nn).trans_eq (by ring)
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have hhdiff := termIII_hdiff_sum_le hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hχ
    have hbdiff := termIII_bdiff_sum_le hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hχ
    have hN2_le : (N : ℝ) ^ (-2 : ℤ) ≤ (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹ := by
      have h1N : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
      have hinv_le : (N : ℝ)⁻¹ ≤ (Real.sqrt (N : ℝ))⁻¹ := by
        rw [inv_le_inv₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
        nlinarith [Real.mul_self_sqrt hN_pos.le, h1N]
      rw [zpow_neg, show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2,
        sq, mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hbdiff' := hbdiff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN2_le (by positivity)) (l2Norm_nonneg _))
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hhdiff hMb.le)
      (mul_le_mul_of_nonneg_left hbdiff' hMb'.le)
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcomb hCS.le))
      (by norm_num : (0 : ℝ) ≤ 1 / 12)).trans_eq (by simp only [C_bd, M_h]; ring)
  -- Combine volume and boundary, multiply by ε₂ ≤ C_e2 N⁻¹
  have hN2_le_32 : (N : ℝ) ^ (-2 : ℤ) ≤ (N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹ := by
    have h1N : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    rw [zpow_neg, show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2,
      sq, mul_inv]
    refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ hN_pos (Real.sqrt_pos.mpr hN_pos)).mpr ?_)
      (by positivity)
    nlinarith [Real.mul_self_sqrt hN_pos.le]
  have htot : |∑ i ∈ Finset.range N, Icell i| ≤
      (C_vol + C_bd) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * l2Norm (χ : H1Unit) := by
    have hE' := hE_sum.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN2_le_32 (by positivity)) (l2Norm_nonneg _))
    linarith [hsum_split]
  have heps2 : ε₂ ≤ Real.sqrt C_e2 * Real.sqrt ε₂ * (Real.sqrt (N : ℝ))⁻¹ := by
    have h1 : Real.sqrt ε₂ ≤ Real.sqrt C_e2 * (Real.sqrt (N : ℝ))⁻¹ := by
      calc Real.sqrt ε₂ ≤ Real.sqrt (C_e2 * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hε₂_le
        _ = Real.sqrt C_e2 * (Real.sqrt (N : ℝ))⁻¹ := by
          rw [Real.sqrt_mul hCe2.le, Real.sqrt_inv]
    calc ε₂ = Real.sqrt ε₂ * Real.sqrt ε₂ := (Real.mul_self_sqrt hε₂.le).symm
      _ ≤ (Real.sqrt C_e2 * (Real.sqrt (N : ℝ))⁻¹) * Real.sqrt ε₂ :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt C_e2 * Real.sqrt ε₂ * (Real.sqrt (N : ℝ))⁻¹ := by ring
  rw [abs_mul, abs_of_pos hε₂]
  have hm := mul_le_mul heps2 htot (abs_nonneg _) (by positivity)
  have hN_ident : (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) =
      (N : ℝ) ^ (-2 : ℤ) := by
    rw [zpow_neg, show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2,
      sq, mul_inv]
    have hsq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
    linear_combination (N : ℝ)⁻¹ * hsq
  have hm' : (Real.sqrt C_e2 * Real.sqrt ε₂ * (Real.sqrt (N : ℝ))⁻¹) *
      ((C_vol + C_bd) * ((N : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) * l2Norm (χ : H1Unit)) =
      (Real.sqrt C_e2 * (C_vol + C_bd)) * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * 1 *
        l2Norm (χ : H1Unit) := by
    linear_combination (Real.sqrt C_e2 * (C_vol + C_bd)) * Real.sqrt ε₂ *
      l2Norm (χ : H1Unit) * hN_ident
  rw [hm'] at hm
  exact hm.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (one_le_sqrt_log_of_ge_sixteen hN) (by positivity))
    (l2Norm_le_energyNorm hε₁.le (χ : H1Unit)) (l2Norm_nonneg _) (by positivity))

/-! ### 4. Auxiliary Exponential, Power, and Cell-Integral Helpers for Layer Bounds -/

lemma mu_ge_sixteen_of_inv_le {μ : ℝ} {N : ℕ} (hN : 16 ≤ N)
    (hμ : 0 < μ) (hinv : μ⁻¹ ≤ (N : ℝ)⁻¹) : 16 ≤ μ :=
  (by exact_mod_cast hN : (16 : ℝ) ≤ (N : ℝ)).trans
    ((inv_le_inv₀ hμ (by exact_mod_cast (by omega : 0 < N))).mp hinv)

lemma exists_bound_pos_on_Icc {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1)) :
    ∃ M_b > 0, ∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ M_b := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  exact ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ by
    have h := hM0 t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)⟩

lemma bakhvalov_cell_subset_Icc {τ p μ₀ μ₁ : ℝ} {N i : ℕ}
    (hp : 0 < p) (hτ : 1 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4) (hi : i < N) :
    Icc (bakhvalovNode τ p μ₀ μ₁ N i) (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc
    (bakhvalovNode_mem_Icc hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)).1
    (bakhvalovNode_mem_Icc hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)).2

lemma integral_mul_sub_deriv_eq_derivWithin {b g w : ℝ → ℝ} {a b_end s : ℝ} (hab : a ≤ b_end) :
    ∫ t in a..b_end, b t * (s - deriv g t) * w t =
      ∫ t in a..b_end, b t * (s - derivWithin g (Icc a b_end) t) * w t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ b_end)] with t htb ht
  rw [uIoc_of_le hab] at ht
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htb))]

lemma rpow_neg_five_halves_le_zpow_neg_two {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(5 / 2 : ℝ)) ≤ x ^ (-2 : ℤ) := by
  have hx0 : 0 < x := by linarith
  rw [rpow_neg_five_halves_eq hx0]
  have hsq1 : (Real.sqrt x)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.sqrt_pos.mpr hx0), ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  nlinarith [show (0 : ℝ) ≤ x ^ (-2 : ℤ) from zpow_nonneg hx0.le _]

lemma sq_mul_rpow_neg_five_halves {μ : ℝ} (hμ : 0 < μ) :
    μ ^ 2 * μ ^ (-(5 / 2 : ℝ)) = (Real.sqrt μ)⁻¹ := by
  rw [rpow_neg_five_halves_eq hμ, zpow_neg,
    show μ ^ (2 : ℤ) = μ ^ (2 : ℕ) from zpow_natCast μ 2]; field_simp [hμ.ne']

lemma rpow_neg_five_halves_mul_sqrt {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (-2 : ℤ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [rpow_neg_five_halves_eq hN_pos]; field_simp [(Real.sqrt_pos.mpr hN_pos).ne']

lemma mul_le_mul_sqrt_log {N : ℕ} (hN : 16 ≤ N) {A B : ℝ} (hAB : A ≤ B) (hB : 0 ≤ B) :
    A ≤ B * Real.sqrt (Real.log (N : ℝ)) :=
  hAB.trans (le_mul_of_one_le_right hB (one_le_sqrt_log_of_ge_sixteen hN))

lemma continuousOn_mul_const_intervalIntegrable {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun t ↦ f t * c) volume a b :=
  ((hf.mul continuousOn_const).mono (by rw [uIcc_of_le hab])).intervalIntegrable

end Papers.arxiv_2011_05631
