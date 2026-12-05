module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Parabolic Smoothing for Analytic $C_0$-Semigroups

Establishes the uniform discrete parabolic smoothing estimate `(3.5)` of Vu Thai Luan,
*"Efficient exponential Runge--Kutta methods of high order: construction and implementation"*
(`arXiv:2009.12714v1`, BIT Numer. Math. 61 (2021), DOI `10.1007/s10543-020-00834-z`): for any
complex-linear analytic $C_0$-semigroup $S(t) = e^{tA}$ on a complex Banach space $X$ and any
horizon $T_0 > 0$, there exists $C > 0$ such that
$\|h A \sum_{j=1}^n e^{j h A}\|_{X \leftarrow X} \le C$ uniformly for all $n \ge 1$ and $h > 0$
satisfying $n h \le T_0$.

Provides both the partial-sum operator family (`exists_discrete_parabolic_smoothing_seq`) and
the direct `(3.5)` bound (`exists_discrete_parabolic_smoothing`), together with `ℝ`-linear
`restrictScalars ℝ` versions.
-/

public section

namespace Papers.arxiv_2009_12714

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti.Semigroups
open scoped BigOperators Interval NNReal Real

/-! ### 1. Elementary Exponential, Geometric Sum, and Abel Summation Helpers -/

section Helpers

private lemma abs_exp_sub_one_le (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hy))]
    have h1 : (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-y)]) (Real.exp_pos y).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith
  · rw [abs_of_neg hy, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hy.le))]
    have h2 : -y ≤ -y * Real.exp (-y) :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
    linarith [Real.add_one_le_exp y]

private lemma geom_sum_Icc_one (n : ℕ) (z : ℂ) (hz : Complex.exp z ≠ 1) :
    ∑ j ∈ Finset.Icc 1 n, z * Complex.exp (-((j : ℂ) * z)) =
      (z / (Complex.exp z - 1)) * (1 - Complex.exp (-((n : ℂ) * z))) := by
  have hne : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr hz
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hexp : Complex.exp z * Complex.exp (-(z * ((k + 1 : ℕ) : ℂ))) =
        Complex.exp (-(z * (k : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    field_simp [hne]; rw [sub_mul, one_mul, hexp]; ring

private lemma norm_exp_sub_one_ge_re {z : ℂ} : z.re ≤ ‖Complex.exp z - 1‖ := by
  have h2 : Real.exp z.re - 1 ≤ ‖Complex.exp z - 1‖ := by
    simpa [Complex.norm_exp] using sub_le_iff_le_add.mpr (norm_add_le (Complex.exp z - 1) 1)
  linarith [Real.add_one_le_exp z.re]

private lemma abel_summation_CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℕ → ℂ) (d : ℕ → E) (hd0 : d 0 = 0) :
    ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, a j • (d j - d (j - 1)) =
      a n • d n - ∑ j ∈ Finset.Icc 1 (n - 1), (a (j + 1) - a j) • d j
  | 0 => by simp [hd0]
  | 1 => by simp [hd0]
  | k + 2 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), abel_summation_CLM a d hd0 (k + 1)]
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have ha : a (k + 1 + 1) = a (k + 2) := rfl
    have hd : d (k + 1 + 1) = d (k + 2) := rfl
    rw [ha, hd]; simp only [smul_sub, sub_smul]; abel

private lemma sum_diff_Icc_one {E : Type*} [AddCommGroup E] (f : ℕ → E) (hf0 : f 0 = 0) :
    ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (f j - f (j - 1)) = f n
  | 0 => by simp [hf0]
  | n + 1 => by rw [Finset.sum_Icc_succ_top (by omega), sum_diff_Icc_one f hf0 n]; simp

end Helpers

/-! ### 2. Hankel Contour Helpers and Polar Cauchy Estimate for the Resolvent -/

section ContourHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private abbrev arcPt (ρ φ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

private abbrev hankelRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (γ t : ℝ) : E :=
  Complex.exp (-(γ : ℂ) * Complex.I) • g (Complex.sectorRay (-γ) t) -
    Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t)

private abbrev hankelArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (ρ φ : ℝ) : E :=
  (Complex.I * arcPt ρ φ) • g (arcPt ρ φ)

private lemma polar_sector_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hg : ∀ r ∈ [[r₁, r₂]], ∀ φ ∈ [[a, b]], DifferentiableAt ℂ g (arcPt r φ)) :
    (∫ t in r₁..r₂, Complex.exp ((a : ℂ) * Complex.I) • g (Complex.sectorRay a t)) -
      (∫ t in r₁..r₂, Complex.exp ((b : ℂ) * Complex.I) • g (Complex.sectorRay b t)) =
      (∫ φ in a..b, hankelArc g r₁ φ) - (∫ φ in a..b, hankelArc g r₂ φ) := by
  let h : ℂ → E := fun ζ ↦ Complex.exp ζ • g (Complex.exp ζ)
  have hh_diff : DifferentiableOn ℂ h ([[Real.log r₁, Real.log r₂]] ×ℂ [[a, b]]) := fun ζ hζ ↦ by
    have hm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : Real.log x ≤ ζ.re)
        (h2 : ζ.re ≤ Real.log y) : x ≤ Real.exp ζ.re ∧ Real.exp ζ.re ≤ y :=
      ⟨by simpa [Real.exp_log hx] using Real.exp_le_exp.mpr h1,
       by simpa [Real.exp_log hy] using Real.exp_le_exp.mpr h2⟩
    have hre := Set.mem_uIcc.mpr ((Set.mem_uIcc.mp hζ.1).imp
      (fun h ↦ hm hr₁ hr₂ h.1 h.2) (fun h ↦ hm hr₂ hr₁ h.1 h.2))
    have hexp : Complex.exp ζ = arcPt (Real.exp ζ.re) ζ.im := by
      conv_lhs => rw [← Complex.re_add_im ζ]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
    exact (Complex.differentiableAt_exp.smul
      ((hexp ▸ hg _ hre _ hζ.2).comp ζ Complex.differentiableAt_exp)).differentiableWithinAt
  have hside (γ : ℝ) :
      (∫ s in Real.log r₁..Real.log r₂, h ((s : ℂ) + (γ : ℂ) * Complex.I)) =
        ∫ t in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t) := by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp) (a := Real.log r₁) (b := Real.log r₂)
      (g := fun t : ℝ ↦ Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t))
      Real.continuous_exp.continuousOn (fun s _ ↦ Real.hasDerivAt_exp s)
      (fun s _ ↦ (Real.exp_pos s).le)
    rw [Real.exp_log hr₁, Real.exp_log hr₂] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    dsimp only [h, Function.comp_apply]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.sectorRay_def, ← Complex.real_smul,
      smul_assoc]
  have harc {r : ℝ} (hr : 0 < r) :
      Complex.I • (∫ φ in a..b, h ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)) =
        ∫ φ in a..b, hankelArc g r φ := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    dsimp only [h, hankelArc, arcPt]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, smul_smul]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    (⟨Real.log r₁, a⟩ : ℂ) (⟨Real.log r₂, b⟩ : ℂ) hh_diff
  simp only [hside a, hside b, harc hr₂, harc hr₁] at hrect
  exact eq_of_sub_eq_zero (by rw [← hrect]; abel)

private lemma exp_sub_two_pi_mul_I (φ : ℝ) :
    Complex.exp (((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [show ((φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (φ : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

private lemma exp_two_pi_sub_mul_I (γ : ℝ) :
    Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(γ : ℂ) * Complex.I) := by
  rw [← exp_sub_two_pi_mul_I (2 * Real.pi - γ), sub_sub_cancel_left, Complex.ofReal_neg]

private lemma continuous_sectorRay (σ : ℝ) : Continuous (Complex.sectorRay σ) := by
  rw [show Complex.sectorRay σ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) from
    funext (Complex.sectorRay_def σ)]
  fun_prop

private lemma re_sectorRay_eq (γ t : ℝ) : (Complex.sectorRay γ t).re = t * Real.cos γ := by
  simp only [Complex.sectorRay_def, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma notMem_closedSector_of_arc {ω γ ρ φ : ℝ} (hω : 0 ≤ ω) (hωγ : ω < γ)
    (hγπ : γ < Real.pi) (hρ : 0 < ρ) (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) :
    arcPt ρ φ ∉ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [Complex.arg_real_mul _ hρ]
  rcases le_or_gt φ Real.pi with hle | hgt
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [hφ.1, Real.pi_pos], hle⟩,
      abs_of_pos (lt_of_le_of_lt hω hωγ |>.trans_le hφ.1)]
    linarith [hφ.1]
  · rw [← exp_sub_two_pi_mul_I φ, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hφ.2, hγπ, hω, hωγ]⟩,
      abs_of_neg (by linarith [hφ.2, hω, hωγ])]
    linarith [hφ.2, hωγ]

private lemma sectorRay_mem_resolventSet {A : X →ₗ.[ℂ] X} {ω γ t σ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (ht : 0 < t) (hσ : |σ| = γ) : Complex.sectorRay σ t ∈ A.resolventSet :=
  hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector ht (by rw [hσ]; exact hωγ)
    (by rw [hσ]; linarith [Real.pi_pos]))

private lemma norm_hankelRay_smul_resolvent_le {A : X →ₗ.[ℂ] X} {ω γ K t C : ℝ}
    (hγ0 : 0 < γ) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (ht : 0 < t)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K)
    {f : ℂ → ℂ} (hf : ∀ σ : ℝ, |σ| = γ → ‖f (Complex.sectorRay σ t)‖ * (K / t) ≤ C) :
    ‖hankelRay (fun w ↦ f w • A.resolvent w) γ t‖ ≤ 2 * C := by
  have hterm (σ : ℝ) (hσ : |σ| = γ) :
      ‖Complex.exp ((σ : ℂ) * Complex.I) •
        (f (Complex.sectorRay σ t) • A.resolvent (Complex.sectorRay σ t))‖ ≤ C := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul]
    have hres := hbound _ (Complex.sectorRay_notMem_closedSector ht (by rw [hσ]; linarith)
      (by rw [hσ]; linarith [Real.pi_pos]))
    rw [norm_smul, Complex.norm_sectorRay σ ht.le] at hres
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mpr (by linarith))
      (norm_nonneg _)).trans (hf σ hσ)
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact (norm_sub_le _ _).trans (by linarith [h1, hterm γ (abs_of_pos hγ0)])

private lemma intervalIntegrable_hankelRay_smul_resolvent [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} {ω γ r₁ r₂ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) {f : ℂ → ℂ}
    (hf : ∀ σ : ℝ, |σ| = γ → ∀ t ∈ Set.Icc r₁ r₂,
      ContinuousAt (fun u : ℝ ↦ f (Complex.sectorRay σ u)) t) :
    IntervalIntegrable (hankelRay (fun w ↦ f w • A.resolvent w) γ) volume r₁ r₂ := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.uIcc_of_le hle] at ht
  have hterm : ∀ σ : ℝ, |σ| = γ → ContinuousAt (fun u : ℝ ↦
      Complex.exp ((σ : ℂ) * Complex.I) • (f (Complex.sectorRay σ u) •
        A.resolvent (Complex.sectorRay σ u))) t := fun σ hσ ↦
    ((hf σ hσ t ht).smul ((A.analyticOnNhd_resolvent _
      (sectorRay_mem_resolventSet hA hωγ hγπ (lt_of_lt_of_le hr₁ ht.1) hσ)).continuousAt.comp
      (continuous_sectorRay σ).continuousAt)).const_smul (Complex.exp ((σ : ℂ) * Complex.I))
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact (h1.sub (hterm γ (abs_of_pos hγ0))).continuousWithinAt

private lemma norm_integral_hankelRay_resolvent_le [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} {ω γ K r₁ r₂ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K) :
    ‖∫ t in r₁..r₂, hankelRay A.resolvent γ t‖ ≤ 2 * (2 * Real.pi - 2 * γ) * K := by
  have hγ_le : γ ≤ 2 * Real.pi - γ := by linarith [Real.pi_pos]
  have hdiff : ∀ r ∈ [[r₁, r₂]], ∀ φ ∈ [[γ, 2 * Real.pi - γ]],
      DifferentiableAt ℂ A.resolvent (arcPt r φ) := fun r hr φ hφ ↦ by
    rw [Set.uIcc_of_le hle] at hr; rw [Set.uIcc_of_le hγ_le] at hφ
    exact (A.analyticOnNhd_resolvent _ (hA.mem_resolventSet
      (notMem_closedSector_of_arc hA.nonneg hωγ (by linarith [Real.pi_pos])
        (lt_of_lt_of_le hr₁ hr.1) hφ))).differentiableAt
  have hray_int (φ : ℝ) (hφ : φ ∈ Set.Icc γ (2 * Real.pi - γ)) : IntervalIntegrable (fun t ↦
      Complex.exp ((φ : ℂ) * Complex.I) • A.resolvent (Complex.sectorRay φ t)) volume r₁ r₂ :=
    ContinuousOn.intervalIntegrable fun t ht ↦ (((by
      rw [Complex.sectorRay_def]
      exact (hdiff t ht φ (Set.uIcc_of_le hγ_le ▸ hφ)).continuousAt :
        ContinuousAt A.resolvent (Complex.sectorRay φ t)).comp
      (continuous_sectorRay φ).continuousAt).const_smul
      (Complex.exp ((φ : ℂ) * Complex.I))).continuousWithinAt
  have hsplit : (∫ t in r₁..r₂, hankelRay A.resolvent γ t) =
      (∫ φ in γ..(2 * Real.pi - γ), hankelArc A.resolvent r₂ φ) -
        ∫ φ in γ..(2 * Real.pi - γ), hankelArc A.resolvent r₁ φ := by
    have hsub : (∫ t in r₁..r₂, hankelRay A.resolvent γ t) =
        (∫ t in r₁..r₂, Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) •
          A.resolvent (Complex.sectorRay (2 * Real.pi - γ) t)) -
        ∫ t in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) •
          A.resolvent (Complex.sectorRay γ t) := by
      rw [← intervalIntegral.integral_sub
        (hray_int _ ⟨hγ_le, le_rfl⟩) (hray_int _ ⟨le_rfl, hγ_le⟩)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [hankelRay]; rw [exp_two_pi_sub_mul_I]; congr 2
      rw [Complex.sectorRay_def, Complex.sectorRay_def, exp_two_pi_sub_mul_I, Complex.ofReal_neg]
    rw [hsub]
    simpa only [neg_sub] using
      congrArg Neg.neg (polar_sector_cauchy hr₁ (lt_of_lt_of_le hr₁ hle) hdiff)
  have harc_bound {r : ℝ} (hr : 0 < r) :
      ‖∫ φ in γ..(2 * Real.pi - γ), hankelArc A.resolvent r φ‖ ≤ (2 * Real.pi - 2 * γ) * K :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun φ hφ ↦ by
      rw [Set.uIoc_of_le hγ_le] at hφ
      rw [show hankelArc A.resolvent r φ = Complex.I • (arcPt r φ • A.resolvent (arcPt r φ))
          from by dsimp only [hankelArc]; rw [smul_smul], norm_smul, Complex.norm_I, one_mul]
      exact hbound _ (notMem_closedSector_of_arc (by linarith [hA.nonneg]) (by linarith)
        (by linarith [Real.pi_pos]) hr ⟨hφ.1.le, hφ.2⟩)).trans_eq
      (by rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring)
  rw [hsplit]
  exact (norm_sub_le _ _).trans
    (by linarith [harc_bound hr₁, harc_bound (lt_of_lt_of_le hr₁ hle)])

end ContourHelpers

/-! ### 3. Uniform Discrete Smoothing for Sectorial Bounded Analytic Semigroups -/

section SectorialDiscreteSmoothing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private noncomputable def sectorialDiscreteSum (A : X →ₗ.[ℂ] X) (γ : ℝ) (n : ℕ) (h : ℝ) :
    X →L[ℂ] X :=
  if n = 0 then 0
  else ∑ j ∈ Finset.Icc 1 n, (h : ℂ) • deriv (A.dunfordSemigroupOp γ) (((j : ℝ) * h : ℝ) : ℂ)

private lemma sectorialDiscreteSum_zero (A : X →ₗ.[ℂ] X) (γ h : ℝ) :
    sectorialDiscreteSum A γ 0 h = 0 := by simp [sectorialDiscreteSum]

private lemma sectorialDiscreteSum_sub (A : X →ₗ.[ℂ] X) (γ : ℝ) {j : ℕ} (hj : 1 ≤ j) (h : ℝ) :
    sectorialDiscreteSum A γ j h - sectorialDiscreteSum A γ (j - 1) h =
      (h : ℂ) • deriv (A.dunfordSemigroupOp γ) (((j : ℝ) * h : ℝ) : ℂ) := by
  match j with
  | 0 => omega
  | 1 => simp [sectorialDiscreteSum]
  | k + 2 =>
    have h1 : k + 2 - 1 = k + 1 := by omega
    simp only [sectorialDiscreteSum, h1, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), add_sub_cancel_left]

private lemma sectorialDiscreteSum_eq_rayIntegral [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} {ω γ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    let sn : ℂ → ℂ := fun w ↦
      ∑ j ∈ Finset.Icc 1 n, (h : ℂ) * w * Complex.exp (-((j : ℂ) * (h : ℂ) * w))
    let G : ℂ → X →L[ℂ] X := fun w ↦ sn w • A.resolvent w
    IntegrableOn (hankelRay G γ) (Set.Ioi 0) volume ∧
      sectorialDiscreteSum A γ n h =
        -((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), hankelRay G γ t) := by
  intro sn G
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  let term : ℕ → ℝ → X →L[ℂ] X := fun j t ↦
    (h : ℂ) • hankelRay (fun w ↦
      (w * Complex.exp (-((j : ℂ) * (h : ℂ) * w))) • A.resolvent w) γ t
  have hterm_int (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      IntegrableOn (term j) (Set.Ioi 0) volume := by
    have hcont : ContinuousOn (term j) (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
      have hpart (σ : ℝ) (hσ : |σ| = γ) : ContinuousAt (fun u : ℝ ↦
          Complex.exp ((σ : ℂ) * Complex.I) •
            ((Complex.sectorRay σ u *
              Complex.exp (-((j : ℂ) * (h : ℂ) * Complex.sectorRay σ u))) •
              A.resolvent (Complex.sectorRay σ u))) t := by
        have hray := continuous_sectorRay σ
        have hf : Continuous fun u : ℝ ↦ Complex.sectorRay σ u *
            Complex.exp (-((j : ℂ) * (h : ℂ) * Complex.sectorRay σ u)) := by fun_prop
        exact (hf.continuousAt.smul ((A.analyticOnNhd_resolvent _
          (sectorRay_mem_resolventSet hA hωγ hγπ ht hσ)).continuousAt.comp
          hray.continuousAt)).const_smul (Complex.exp ((σ : ℂ) * Complex.I))
      have h1 := hpart (-γ) (by rw [abs_neg, abs_of_pos hγ0])
      simp only [Complex.ofReal_neg] at h1
      exact ((h1.sub (hpart γ (abs_of_pos hγ0))).const_smul (h : ℂ)).continuousWithinAt
    refine ((integrableOn_exp_mul_Ioi (a := -((j : ℝ) * h * Real.cos γ))
      (by nlinarith [mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) hh]) 0).const_mul
      (2 * h * K)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hray : ‖hankelRay (fun w ↦
        (w * Complex.exp (-((j : ℂ) * (h : ℂ) * w))) • A.resolvent w) γ t‖ ≤
        2 * (Real.exp (-((j : ℝ) * h * Real.cos γ) * t) * K) := by
      refine norm_hankelRay_smul_resolvent_le hγ0 hωγ hγπ ht hbound fun σ hσ ↦ ?_
      have hre : (-((j : ℂ) * (h : ℂ) * Complex.sectorRay σ t)).re =
          -((j : ℝ) * h * Real.cos γ) * t := by
        rw [Complex.neg_re, show ((j : ℂ) * (h : ℂ) * Complex.sectorRay σ t) =
            ((((j : ℝ) * h : ℝ) : ℂ) * Complex.sectorRay σ t) by push_cast; ring,
          Complex.re_ofReal_mul, re_sectorRay_eq, ← Real.cos_abs σ, hσ]; ring
      rw [norm_mul, Complex.norm_sectorRay σ ht.le, Complex.norm_exp, hre]
      exact le_of_eq (by field_simp [ht.ne'])
    dsimp only [term]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact (mul_le_mul_of_nonneg_left hray hh.le).trans_eq (by ring)
  have hsum_eq (t : ℝ) : hankelRay G γ t = ∑ j ∈ Finset.Icc 1 n, term j t := by
    dsimp only [hankelRay, G, sn, term]
    simp only [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]; congr 1 <;> · simp only [smul_smul]; congr 1; ring
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ hterm_int)
    (fun t _ ↦ (hsum_eq t).symm) measurableSet_Ioi, ?_⟩
  rw [sectorialDiscreteSum, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
  have hderiv (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      (h : ℂ) • deriv (A.dunfordSemigroupOp γ) (((j : ℝ) * h : ℝ) : ℂ) =
        -((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), term j t) := by
    have hz := Complex.ofReal_mem_openSector
      (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) hh) (by linarith : 0 < Real.pi / 2 - γ)
    rw [LinearPMap.deriv_dunfordSemigroupOp_eq_rayIntegral hA hωγ hγπ hz, smul_neg, smul_comm,
      ← integral_smul]
    congr 3; refine funext fun t ↦ ?_; dsimp only [term, hankelRay]
    congr 2 <;> · simp only [smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]; congr 1; ring
  rw [Finset.sum_congr rfl hderiv, Finset.sum_neg_distrib, ← Finset.smul_sum,
    ← integral_finsetSum _ hterm_int]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (hsum_eq t).symm

private lemma norm_sectorialDiscreteSum_le [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} {ω γ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) :
    ∃ C₀ > 0, ∀ (k : ℕ) (h : ℝ), 0 < h → ‖sectorialDiscreteSum A γ k h‖ ≤ C₀ := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  let c : ℝ := Real.cos γ
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγπ⟩
  have h1ec : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  let C₁ : ℝ := 2 * K; let C₂₁ : ℝ := 4 * K / c; let C₂₂ : ℝ := 2 * K / c
  let C₂₃ : ℝ := 2 * (2 * Real.pi - 2 * γ) * K
  let C₃ : ℝ := (4 * K / (1 - Real.exp (-c))) * (Real.exp (-c) / c)
  let C₀ : ℝ := (2 * Real.pi)⁻¹ * (C₁ + (C₂₁ + C₂₂ + C₂₃) + C₃)
  have hC₀ : 0 < C₀ := by
    have h2pi : 0 < 2 * Real.pi - 2 * γ := by linarith [Real.pi_pos]
    dsimp only [C₀, C₁, C₂₁, C₂₂, C₂₃, C₃]; positivity
  refine ⟨C₀, hC₀, fun k h hh ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rw [sectorialDiscreteSum_zero, norm_zero]; exact hC₀.le
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let sn : ℂ → ℂ := fun w ↦
    ∑ j ∈ Finset.Icc 1 k, (h : ℂ) * w * Complex.exp (-((j : ℂ) * (h : ℂ) * w))
  let G : ℂ → X →L[ℂ] X := fun w ↦ sn w • A.resolvent w
  obtain ⟨hintG, hB_eq⟩ := sectorialDiscreteSum_eq_rayIntegral hA hωγ hγπ hk1 hh
  rw [hB_eq, norm_neg, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let r₁ : ℝ := ((k : ℝ) * h)⁻¹; let r₂ : ℝ := h⁻¹
  have hr₁ : 0 < r₁ := inv_pos.mpr (mul_pos hk_pos hh)
  have hr₂ : 0 < r₂ := inv_pos.mpr hh
  have hr₁₂ : r₁ ≤ r₂ := inv_anti₀ hh (le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hk1))
  have hint_r₁ := hintG.mono_set (Set.Ioi_subset_Ioi hr₁.le)
  have hsplit_int : (∫ t in Set.Ioi (0 : ℝ), hankelRay G γ t) =
      (∫ t in Set.Ioc 0 r₁, hankelRay G γ t) + (∫ t in Set.Ioc r₁ r₂, hankelRay G γ t) +
        ∫ t in Set.Ioi r₂, hankelRay G γ t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hr₁.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hintG.mono_set Set.Ioc_subset_Ioi_self) hint_r₁,
      ← Set.Ioc_union_Ioi_eq_Ioi hr₁₂, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint_r₁.mono_set Set.Ioc_subset_Ioi_self)
        (hint_r₁.mono_set (Set.Ioi_subset_Ioi hr₁₂)), add_assoc]
  rw [hsplit_int]
  have hz_re {t σ : ℝ} (hσ : |σ| = γ) : ((h : ℂ) * Complex.sectorRay σ t).re = c * h * t := by
    rw [Complex.re_ofReal_mul, re_sectorRay_eq, ← Real.cos_abs σ, hσ]; dsimp only [c]; ring
  have hjz_re (j : ℕ) {t σ : ℝ} (hσ : |σ| = γ) :
      ((j : ℂ) * ((h : ℂ) * Complex.sectorRay σ t)).re = (j : ℝ) * (c * h * t) := by
    rw [show (j : ℂ) = ((j : ℝ) : ℂ) from Complex.ofReal_natCast j,
      Complex.re_ofReal_mul, hz_re hσ]
  have hznorm {t : ℝ} (σ : ℝ) (ht0 : 0 ≤ t) : ‖(h : ℂ) * Complex.sectorRay σ t‖ = h * t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_sectorRay σ ht0]
  have hnum_ub {t σ : ℝ} (hσ : |σ| = γ) (ht0 : 0 ≤ t) :
      ‖1 - Complex.exp (-((k : ℂ) * ((h : ℂ) * Complex.sectorRay σ t)))‖ ≤ 2 := by
    have hkre : 0 ≤ ((k : ℂ) * ((h : ℂ) * Complex.sectorRay σ t)).re := by
      rw [hjz_re k hσ]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hc.le hh.le) ht0)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp, Complex.neg_re]
    linarith [Real.exp_le_one_iff.mpr (by linarith : -((k : ℂ) * _).re ≤ 0)]
  have hsn_geom {t σ : ℝ} (hexp : Complex.exp ((h : ℂ) * Complex.sectorRay σ t) ≠ 1) :
      sn (Complex.sectorRay σ t) = (((h : ℂ) * Complex.sectorRay σ t) /
        (Complex.exp ((h : ℂ) * Complex.sectorRay σ t) - 1)) *
        (1 - Complex.exp (-((k : ℂ) * ((h : ℂ) * Complex.sectorRay σ t)))) := by
    rw [show sn (Complex.sectorRay σ t) = ∑ j ∈ Finset.Icc 1 k,
        ((h : ℂ) * Complex.sectorRay σ t) *
          Complex.exp (-((j : ℂ) * ((h : ℂ) * Complex.sectorRay σ t))) from
      Finset.sum_congr rfl fun j _ ↦ by ring_nf]
    exact geom_sum_Icc_one k _ hexp
  have hbound_1 : ‖∫ t in Set.Ioc 0 r₁, hankelRay G γ t‖ ≤ C₁ := by
    rw [← intervalIntegral.integral_of_le hr₁.le]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ((k : ℝ) * h * K))
      fun t ht ↦ ?_).trans_eq (by
        rw [sub_zero, abs_of_pos hr₁]; dsimp only [C₁, r₁]; field_simp [hk_pos.ne', hh.ne'])
    rw [Set.uIoc_of_le hr₁.le] at ht
    refine norm_hankelRay_smul_resolvent_le hγ0 hωγ hγπ ht.1 hbound fun σ hσ ↦ ?_
    have hsn_le : ‖sn (Complex.sectorRay σ t)‖ ≤ (k : ℝ) * h * t := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : ℕ) (_ : j ∈ Finset.Icc 1 k) : ‖(h : ℂ) * Complex.sectorRay σ t *
          Complex.exp (-((j : ℂ) * (h : ℂ) * Complex.sectorRay σ t))‖ ≤ h * t := by
        have hjre : 0 ≤ ((j : ℂ) * (h : ℂ) * Complex.sectorRay σ t).re := by
          rw [mul_assoc, hjz_re j hσ]
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hc.le hh.le) ht.1.le)
        rw [norm_mul, ← hznorm σ ht.1.le, Complex.norm_exp, Complex.neg_re]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
      exact (Finset.sum_le_sum hterm).trans_eq (by simp [Nat.card_Icc]; ring)
    exact (mul_le_mul_of_nonneg_right hsn_le (div_nonneg hK.le ht.1.le)).trans_eq
      (by field_simp [ht.1.ne'])
  have hbound_3 : ‖∫ t in Set.Ioi r₂, hankelRay G γ t‖ ≤ C₃ := by
    have hdom_int := (integrableOn_exp_mul_Ioi (a := -(c * h)) (by nlinarith) r₂).const_mul
      ((4 * K / (1 - Real.exp (-c))) * h)
    refine (norm_integral_le_of_norm_le hdom_int ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : r₂ < t)
      have ht0 : 0 < t := lt_trans hr₂ ht
      have h1_lt : 1 < h * t := (by dsimp only [r₂]; field_simp [hh.ne'] :
        (1 : ℝ) = h * r₂).trans_lt (mul_lt_mul_of_pos_left ht hh)
      refine (norm_hankelRay_smul_resolvent_le hγ0 hωγ hγπ ht0 hbound
        (C := (2 * K / (1 - Real.exp (-c))) * h * Real.exp (-(c * h) * t))
        fun σ hσ ↦ ?_).trans_eq (by ring)
      let z : ℂ := (h : ℂ) * Complex.sectorRay σ t
      have hzre_gt : c < z.re := by dsimp only [z]; rw [hz_re hσ]; nlinarith
      have hexp_ne : Complex.exp z ≠ 1 := fun h1 ↦ by
        have hnorm := congrArg norm h1; rw [Complex.norm_exp, norm_one] at hnorm
        linarith [Real.one_lt_exp_iff.mpr (lt_trans hc hzre_gt)]
      have hden_lb : (1 - Real.exp (-c)) * Real.exp (c * h * t) ≤ ‖Complex.exp z - 1‖ := by
        have hsub : Real.exp (c * h * t) - 1 ≤ ‖Complex.exp z - 1‖ := by
          simpa [z, Complex.norm_exp, hz_re hσ] using
            sub_le_iff_le_add.mpr (norm_add_le (Complex.exp z - 1) 1)
        refine ((mul_le_mul_of_nonneg_right
          (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith : -(c * h * t) ≤ -c)) 1)
          (Real.exp_pos _).le).trans_eq ?_).trans hsub
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsn_le : ‖sn (Complex.sectorRay σ t)‖ ≤
          (2 * h * t) / ((1 - Real.exp (-c)) * Real.exp (c * h * t)) := by
        rw [hsn_geom hexp_ne, norm_mul, norm_div, hznorm σ ht0.le]
        exact (mul_le_mul (div_le_div_of_nonneg_left (mul_nonneg hh.le ht0.le)
          (mul_pos h1ec (Real.exp_pos _)) hden_lb) (hnum_ub hσ ht0.le)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_right hsn_le (div_nonneg hK.le ht0.le)).trans_eq ?_
      rw [show -(c * h) * t = -(c * h * t) by ring, Real.exp_neg (c * h * t)]
      field_simp [ht0.ne', h1ec.ne', (Real.exp_pos _).ne']
    · rw [integral_const_mul, integral_exp_mul_Ioi (a := -(c * h)) (by nlinarith) r₂]
      dsimp only [C₃, r₂]; rw [show -(c * h) * h⁻¹ = -c by field_simp [hh.ne'] ]
      field_simp [hc.ne', hh.ne', h1ec.ne']
  have hbound_2 : ‖∫ t in Set.Ioc r₁ r₂, hankelRay G γ t‖ ≤ C₂₁ + C₂₂ + C₂₃ := by
    rw [← intervalIntegral.integral_of_le hr₁₂]
    let f₁ : ℂ → ℂ := fun w ↦
      (((h : ℂ) * w) / (Complex.exp ((h : ℂ) * w) - 1) - 1) *
        (1 - Complex.exp (-((k : ℂ) * ((h : ℂ) * w))))
    let f₂ : ℂ → ℂ := fun w ↦ -Complex.exp (-((k : ℂ) * ((h : ℂ) * w)))
    let g₁ : ℂ → X →L[ℂ] X := fun w ↦ f₁ w • A.resolvent w
    let g₂ : ℂ → X →L[ℂ] X := fun w ↦ f₂ w • A.resolvent w
    have hcont_exp (σ : ℝ) (hσ : |σ| = γ) (t : ℝ) (ht : t ∈ Set.Icc r₁ r₂) :
        Complex.exp ((h : ℂ) * Complex.sectorRay σ t) - 1 ≠ 0 := fun h0 ↦ by
      have hnorm : 1 < ‖Complex.exp ((h : ℂ) * Complex.sectorRay σ t)‖ := by
        rw [Complex.norm_exp, hz_re hσ]
        exact Real.one_lt_exp_iff.mpr (mul_pos (mul_pos hc hh) (lt_of_lt_of_le hr₁ ht.1))
      rw [sub_eq_zero.mp h0, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    have hi₁ := intervalIntegrable_hankelRay_smul_resolvent hA hωγ hγπ hr₁ hr₁₂ (f := f₁)
      fun σ hσ t ht ↦ by
        have hray := continuous_sectorRay σ
        exact (((Continuous.continuousAt (by fun_prop : Continuous fun u : ℝ ↦
            (h : ℂ) * Complex.sectorRay σ u)).div (Continuous.continuousAt (by fun_prop :
              Continuous fun u : ℝ ↦ Complex.exp ((h : ℂ) * Complex.sectorRay σ u) - 1))
            (hcont_exp σ hσ t ht)).sub continuousAt_const).mul
          (Continuous.continuousAt (by fun_prop : Continuous fun u : ℝ ↦
            1 - Complex.exp (-((k : ℂ) * ((h : ℂ) * Complex.sectorRay σ u)))))
    have hi₂ := intervalIntegrable_hankelRay_smul_resolvent hA hωγ hγπ hr₁ hr₁₂ (f := f₂)
      fun σ _ _ _ ↦ by
        have hray := continuous_sectorRay σ; exact Continuous.continuousAt (by fun_prop)
    have hi₃ : IntervalIntegrable (hankelRay A.resolvent γ) volume r₁ r₂ := by
      simpa only [one_smul] using intervalIntegrable_hankelRay_smul_resolvent
        hA hωγ hγπ hr₁ hr₁₂ (f := fun _ ↦ 1) fun _ _ _ _ ↦ continuousAt_const
    have hcongr : (∫ t in r₁..r₂, hankelRay G γ t) =
        (∫ t in r₁..r₂, hankelRay g₁ γ t) + (∫ t in r₁..r₂, hankelRay g₂ γ t) +
          ∫ t in r₁..r₂, hankelRay A.resolvent γ t := by
      rw [← intervalIntegral.integral_add hi₁ hi₂,
        ← intervalIntegral.integral_add (hi₁.add hi₂) hi₃]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hr₁₂] at ht
      have hterm_eq {σ : ℝ} (hσ : |σ| = γ) : G (Complex.sectorRay σ t) =
          g₁ (Complex.sectorRay σ t) + g₂ (Complex.sectorRay σ t) +
            A.resolvent (Complex.sectorRay σ t) := by
        have hsn_eq : sn (Complex.sectorRay σ t) =
            f₁ (Complex.sectorRay σ t) + f₂ (Complex.sectorRay σ t) + 1 := by
          rw [hsn_geom (sub_ne_zero.mp (hcont_exp σ hσ t ht))]; dsimp only [f₁, f₂]; ring
        dsimp only [G, g₁, g₂]; rw [hsn_eq, add_smul, add_smul, one_smul]
      dsimp only [hankelRay]
      rw [hterm_eq (by rw [abs_neg, abs_of_pos hγ0]), hterm_eq (abs_of_pos hγ0)]
      simp only [smul_add]; abel
    rw [hcongr]
    have hb₁ : ‖∫ t in r₁..r₂, hankelRay g₁ γ t‖ ≤ C₂₁ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ((2 * K / c) * h))
        fun t ht ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le hr₁₂] at ht
        have ht0 : 0 < t := lt_trans hr₁ ht.1
        refine norm_hankelRay_smul_resolvent_le hγ0 hωγ hγπ ht0 hbound fun σ hσ ↦ ?_
        let z : ℂ := (h : ℂ) * Complex.sectorRay σ t
        have hzle1 : ‖z‖ ≤ 1 := hznorm σ ht0.le ▸
          (mul_le_mul_of_nonneg_left (ht.2 : t ≤ h⁻¹) hh.le).trans_eq (mul_inv_cancel₀ hh.ne')
        have hexp_ne : Complex.exp z - 1 ≠ 0 := hcont_exp σ hσ t ⟨ht.1.le, ht.2⟩
        have hfrac_le : ‖z / (Complex.exp z - 1) - 1‖ ≤ h * t / c := by
          rw [show z / (Complex.exp z - 1) - 1 =
              -(Complex.exp z - 1 - z) / (Complex.exp z - 1) by field_simp [hexp_ne]; ring,
            norm_div, norm_neg]
          have hden : c * (h * t) ≤ ‖Complex.exp z - 1‖ := by
            rw [show c * (h * t) = z.re by dsimp only [z]; rw [hz_re hσ]; ring]
            exact norm_exp_sub_one_ge_re
          exact (div_le_div₀ (sq_nonneg _) (Complex.norm_exp_sub_one_sub_id_le hzle1)
            (mul_pos hc (mul_pos hh ht0)) hden).trans_eq
            (by rw [hznorm σ ht0.le]; field_simp [hc.ne', hh.ne', ht0.ne'])
        have hmul := mul_le_mul hfrac_le (hnum_ub hσ ht0.le) (norm_nonneg _) (by positivity)
        have hprod := mul_le_mul_of_nonneg_right hmul (div_nonneg hK.le ht0.le)
        dsimp only [f₁, z]; rw [norm_mul]
        exact hprod.trans_eq (by field_simp [hc.ne', ht0.ne'])
      · rw [abs_of_nonneg (sub_nonneg.mpr hr₁₂)]
        exact (mul_le_mul_of_nonneg_left (by dsimp only [r₂]; linarith : r₂ - r₁ ≤ h⁻¹)
          (by positivity)).trans_eq (by dsimp only [C₂₁]; field_simp [hh.ne']; ring)
    have hb₂ : ‖∫ t in r₁..r₂, hankelRay g₂ γ t‖ ≤ C₂₂ := by
      let a : ℝ := (k : ℝ) * c * h
      have ha_pos : 0 < a := mul_pos (mul_pos hk_pos hc) hh
      refine (intervalIntegral.norm_integral_le_of_norm_le hr₁₂ ?_
        ((by fun_prop : Continuous fun t : ℝ ↦
          (2 * (K * (k : ℝ) * h)) * Real.exp (-(a * t))).intervalIntegrable r₁ r₂)).trans ?_
      · refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have ht0 : 0 < t := lt_trans hr₁ ht.1
        refine (norm_hankelRay_smul_resolvent_le hγ0 hωγ hγπ ht0 hbound
          (C := (K * (k : ℝ) * h) * Real.exp (-(a * t))) fun σ hσ ↦ ?_).trans_eq (by ring)
        dsimp only [g₂, f₂]
        rw [norm_neg, Complex.norm_exp, Complex.neg_re, hjz_re k hσ,
          show (k : ℝ) * (c * h * t) = a * t by dsimp only [a]; ring, div_eq_mul_inv]
        have htin : t⁻¹ ≤ (k : ℝ) * h := by simpa [r₁] using inv_anti₀ hr₁ ht.1.le
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htin hK.le)
          (Real.exp_nonneg _)).trans_eq (by ring)
      · have hint_exp : (∫ t in r₁..r₂, Real.exp (-(a * t))) =
            (Real.exp (-(a * r₁)) - Real.exp (-(a * r₂))) / a := by
          have hcomp := intervalIntegral.integral_comp_mul_left (a := r₁) (b := r₂)
            Real.exp (neg_ne_zero.mpr ha_pos.ne')
          simp only [neg_mul] at hcomp
          rw [hcomp, integral_exp, smul_eq_mul]; field_simp [ha_pos.ne']; ring
        rw [intervalIntegral.integral_const_mul, hint_exp]
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by linarith [Real.exp_le_one_iff.mpr
                (by linarith [mul_pos ha_pos hr₁] : -(a * r₁) ≤ 0),
              Real.exp_nonneg (-(a * r₂))] :
            Real.exp (-(a * r₁)) - Real.exp (-(a * r₂)) ≤ 1) ha_pos.le)
          (by positivity)).trans_eq
          (by dsimp only [C₂₂, a]; field_simp [hk_pos.ne', hc.ne', hh.ne'])
    have hb₃ : ‖∫ t in r₁..r₂, hankelRay A.resolvent γ t‖ ≤ C₂₃ :=
      norm_integral_hankelRay_resolvent_le hA hωγ hγπ hr₁ hr₁₂ hbound
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃)
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hbound_1 hbound_2)) hbound_3)

end SectorialDiscreteSmoothing

/-! ### 4. Main Theorems: Discrete Parabolic Smoothing (Equation `(3.5)`) -/

section DiscreteSmoothingTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- For any complex-linear analytic $C_0$-semigroup `S` on a complex Banach space `X`,
$S(t) x \in D(A)$ for every $t > 0$ and $x \in X$. -/
theorem isAnalyticSemigroup_realOperator_mem_domain
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (ha : S.IsAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t) (x : X) :
    S.realOperator t x ∈ S.domain := by
  obtain ⟨r, hba₀⟩ := (S.isAnalyticSemigroup_iff hS).mp ha
  let S₀ : StronglyContinuousSemigroup X := S.expShift r
  have hmem₀ : S₀.realOperator t x ∈ S₀.domain := by
    have hmem := hba₀.realOperator_mem_complexDomain ht x
    rwa [S₀.complexGenerator_domain (hS.expShift r), S₀.mem_complexDomain_iff (hS.expShift r)]
      at hmem
  have hdom_eq : S₀.domain = S.domain := by
    rw [← S₀.generator_domain, ← S.generator_domain]
    change (S.expShift r).generator.domain = S.generator.domain
    rw [S.generator_expShift r, LinearPMap.subScalar_domain]
  rw [show S.realOperator t x = Real.exp (r * t) • S₀.realOperator t x by
    rw [S.expShift_realOperator_apply_of_nonneg r t ht.le x, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul] ]
  exact S.domain.smul_mem _ (hdom_eq ▸ hmem₀)

omit [CompleteSpace X] in
private lemma generator_sum_eq
    (S : StronglyContinuousSemigroup X) (s : Finset ℕ) (v f : ℕ → X)
    (hv : ∀ j ∈ s, ∃ hmem : v j ∈ S.domain,
      S.generator ⟨v j, S.generator_domain.symm ▸ hmem⟩ = f j) :
    ∃ hmem : (∑ j ∈ s, v j) ∈ S.domain,
      S.generator ⟨∑ j ∈ s, v j, S.generator_domain.symm ▸ hmem⟩ = ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨S.domain.zero_mem, by simp only [Finset.sum_empty]; exact S.generator.map_zero⟩
  | @insert a s has ih =>
    obtain ⟨ha_mem, ha_eq⟩ := hv a (Finset.mem_insert_self a s)
    obtain ⟨hs_mem, hs_eq⟩ := ih (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))
    have hmem : (∑ j ∈ insert a s, v j) ∈ S.domain := by
      rw [Finset.sum_insert has]; exact S.domain.add_mem ha_mem hs_mem
    refine ⟨hmem, ?_⟩
    have hsplit : (⟨∑ j ∈ insert a s, v j, S.generator_domain.symm ▸ hmem⟩ : S.generator.domain) =
        ⟨v a, S.generator_domain.symm ▸ ha_mem⟩ +
          ⟨∑ j ∈ s, v j, S.generator_domain.symm ▸ hs_mem⟩ := Subtype.ext (Finset.sum_insert has)
    rw [hsplit, S.generator.map_add, ha_eq, hs_eq, Finset.sum_insert has]

omit [CompleteSpace X] in
private lemma linearPMap_apply_eq_of_eq {A B : X →ₗ.[ℝ] X} (hAB : A = B) {y : X}
    (hyA : y ∈ A.domain) (hyB : y ∈ B.domain) : A ⟨y, hyA⟩ = B ⟨y, hyB⟩ := by
  subst hAB; rfl

private lemma expShift_generator_rel
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {r ω γ t : ℝ}
    (hA₀ : (-((S.expShift r).complexGenerator (hS.expShift r))).IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (ht : 0 < t) (x : X)
    (hmem : S.realOperator t x ∈ S.domain) :
    S.generator ⟨S.realOperator t x, S.generator_domain.symm ▸ hmem⟩ =
      Real.exp (r * t) • deriv
        ((-((S.expShift r).complexGenerator (hS.expShift r))).dunfordSemigroupOp γ) (t : ℂ) x +
        r • S.realOperator t x := by
  let S₀ : StronglyContinuousSemigroup X := S.expShift r
  have hS₀ : S₀.IsComplexLinear := hS.expShift r
  let A₀ : X →ₗ.[ℂ] X := -S₀.complexGenerator hS₀
  have hz := Complex.ofReal_mem_openSector ht (by linarith : 0 < Real.pi / 2 - γ)
  have hmemA₀ := LinearPMap.dunfordSemigroupOp_apply_mem_domain hA₀ hωγ hγπ hz x
  have heq₀ : A₀.dunfordSemigroupOp γ (t : ℂ) x = S₀.realOperator t x := by
    rw [LinearPMap.dunfordSemigroupOp_eq_complexLinearOperator hA₀ hωγ hγπ ht,
      S₀.complexLinearOperator_apply hS₀, ← S₀.realOperator_def]
  have hmem₀_dom : S₀.realOperator t x ∈ S₀.generator.domain := by
    have hmem' : S₀.realOperator t x ∈ A₀.domain := heq₀ ▸ hmemA₀
    dsimp only [A₀] at hmem'
    rw [LinearPMap.neg_domain, S₀.complexGenerator_domain hS₀] at hmem'
    rwa [S₀.generator_domain, ← S₀.mem_complexDomain_iff hS₀]
  have hmem₀_S : S₀.realOperator t x ∈ S.generator.domain := by
    have hm : S₀.realOperator t x ∈ (S.expShift r).generator.domain := hmem₀_dom
    rwa [S.generator_expShift r, LinearPMap.subScalar_domain] at hm
  have hgen₀ : S₀.generator ⟨S₀.realOperator t x, hmem₀_dom⟩ =
      deriv (A₀.dunfordSemigroupOp γ) (t : ℂ) x := by
    have hneg_lhs : A₀ ⟨A₀.dunfordSemigroupOp γ (t : ℂ) x, hmemA₀⟩ =
        -S₀.generator ⟨S₀.realOperator t x, hmem₀_dom⟩ := by
      change (-S₀.complexGenerator hS₀) ⟨_, hmemA₀⟩ = _
      rw [LinearPMap.neg_apply, S₀.complexGenerator_apply hS₀]
      exact congrArg (fun v ↦ -S₀.generator v) (Subtype.ext heq₀)
    exact neg_inj.mp (hneg_lhs.symm.trans
      (LinearPMap.apply_dunfordSemigroupOp_eq_neg_deriv hA₀ hωγ hγπ hz x))
  have hshift : S.generator ⟨S₀.realOperator t x, hmem₀_S⟩ =
      deriv (A₀.dunfordSemigroupOp γ) (t : ℂ) x + r • S₀.realOperator t x := by
    have h1 := linearPMap_apply_eq_of_eq (S.generator_expShift r) hmem₀_dom
      ((LinearPMap.subScalar_domain S.generator r).symm ▸ hmem₀_S)
    rw [LinearPMap.subScalar_apply] at h1
    exact eq_add_of_sub_eq (h1.symm.trans hgen₀)
  have hrel : S.realOperator t x = Real.exp (r * t) • S₀.realOperator t x := by
    rw [S.expShift_realOperator_apply_of_nonneg r t ht.le x, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  have hmk : (⟨S.realOperator t x, S.generator_domain.symm ▸ hmem⟩ : S.generator.domain) =
      Real.exp (r * t) • ⟨S₀.realOperator t x, hmem₀_S⟩ := Subtype.ext hrel
  rw [hmk, S.generator.map_smul, hshift, smul_add, smul_comm (Real.exp (r * t)) r, ← hrel]

private noncomputable def unshiftedDiscreteSum
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B₀ : ℕ → ℝ → X →L[ℂ] X) (r : ℝ) (n : ℕ) (h : ℝ) : X →L[ℂ] X :=
  if n = 0 then 0
  else ∑ j ∈ Finset.Icc 1 n,
    ((Real.exp (r * ((j : ℝ) * h)) : ℂ) • (B₀ j h - B₀ (j - 1) h) +
      ((r * h : ℝ) : ℂ) • S.complexLinearOperator hS ((j : ℝ) * h).toNNReal)

omit [CompleteSpace X] in
private lemma unshiftedDiscreteSum_sub
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (B₀ : ℕ → ℝ → X →L[ℂ] X) (r : ℝ) {j : ℕ} (hj : 1 ≤ j) (h : ℝ) :
    unshiftedDiscreteSum S hS B₀ r j h - unshiftedDiscreteSum S hS B₀ r (j - 1) h =
      (Real.exp (r * ((j : ℝ) * h)) : ℂ) • (B₀ j h - B₀ (j - 1) h) +
        ((r * h : ℝ) : ℂ) • S.complexLinearOperator hS ((j : ℝ) * h).toNNReal := by
  match j with
  | 0 => omega
  | 1 => simp [unshiftedDiscreteSum]
  | m + 2 =>
    have hm : m + 2 - 1 = m + 1 := by omega
    simp only [unshiftedDiscreteSum, hm, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), add_sub_cancel_left,
      Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl]

/-- Partial-sum discrete parabolic smoothing family for a complex-linear analytic
$C_0$-semigroup `S` on $(0, T_0]$: yields $C > 0$ and `B : ℕ → ℝ → X →L[ℂ] X` with
$\|B_k(h)\| \le C$ for $0 < h$ and $k h \le T_0$, $B_0(h) = 0$, and
$h A S(j h) x = (B_j(h) - B_{j-1}(h)) x$ for $1 \le j$ and $j h \le T_0$. -/
theorem exists_discrete_parabolic_smoothing_seq
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (ha : S.IsAnalyticSemigroup hS) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ (C : ℝ) (B : ℕ → ℝ → X →L[ℂ] X), 0 < C ∧
      (∀ (k : ℕ) (h : ℝ), 0 < h → (k : ℝ) * h ≤ T₀ → ‖B k h‖ ≤ C) ∧
      (∀ (h : ℝ), B 0 h = 0) ∧
      (∀ (j : ℕ) (h : ℝ) (x : X), 1 ≤ j → 0 < h → (j : ℝ) * h ≤ T₀ →
        ∃ hmem : S.realOperator ((j : ℝ) * h) x ∈ S.domain,
          h • S.generator ⟨S.realOperator ((j : ℝ) * h) x,
            S.generator_domain.symm ▸ hmem⟩ = (B j h - B (j - 1) h) x) := by
  obtain ⟨r, ω, ⟨_, hωπ⟩, hA⟩ :=
    (S.isAnalyticSemigroup_iff_exists_isSectorialOfAngle hS).mp ha
  let S₀ : StronglyContinuousSemigroup X := S.expShift r
  have hS₀ : S₀.IsComplexLinear := hS.expShift r
  let A₀ : X →ₗ.[ℂ] X := -S₀.complexGenerator hS₀
  have hA₀ : A₀.IsSectorialOfAngle ω := by
    simpa only [A₀, S₀, S.complexGenerator_expShift hS r] using hA
  let γ : ℝ := (ω + Real.pi / 2) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγπ : γ < Real.pi / 2 := by dsimp only [γ]; linarith
  obtain ⟨C₀, hC₀, hB₀_bound⟩ := norm_sectorialDiscreteSum_le hA₀ hωγ hγπ
  obtain ⟨ω_S, M_S, hb_S⟩ := S.existsGrowthBound
  let B₀ : ℕ → ℝ → X →L[ℂ] X := sectorialDiscreteSum A₀ γ
  let B : ℕ → ℝ → X →L[ℂ] X := unshiftedDiscreteSum S hS B₀ r
  let C : ℝ := Real.exp (max r 0 * T₀) * C₀ +
    Real.exp (max r 0 * T₀) * |r| * Real.exp (|r| * T₀) * T₀ * C₀ +
    |r| * T₀ * M_S * Real.exp (max ω_S 0 * T₀)
  have hM_nonneg : 0 ≤ M_S := zero_le_one.trans hb_S.one_le
  have hC : 0 < C := by
    have h1 : 0 < Real.exp (max r 0 * T₀) * C₀ := mul_pos (Real.exp_pos _) hC₀
    dsimp only [C]; positivity
  refine ⟨C, B, hC, ?_, fun h ↦ by simp [B, unshiftedDiscreteSum], ?_⟩
  · intro k h hh hkh
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [B, unshiftedDiscreteSum, ↓reduceIte, norm_zero]; exact hC.le
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    dsimp only [B, unshiftedDiscreteSum]; simp only [hk, ↓reduceIte, Finset.sum_add_distrib]
    let a : ℕ → ℂ := fun j ↦ (Real.exp (r * ((j : ℝ) * h)) : ℂ)
    have habel := abel_summation_CLM a (fun j ↦ B₀ j h) (sectorialDiscreteSum_zero A₀ γ h) k
    have hre_le {j : ℕ} (hj : (j : ℝ) * h ≤ T₀) : r * ((j : ℝ) * h) ≤ max r 0 * T₀ :=
      (mul_le_mul_of_nonneg_right (le_max_left r 0) (mul_nonneg (Nat.cast_nonneg _) hh.le)).trans
        (mul_le_mul_of_nonneg_left hj (le_max_right r 0))
    have hterm1 : ‖a k • B₀ k h‖ ≤ Real.exp (max r 0 * T₀) * C₀ := by
      dsimp only [a]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (hre_le hkh)) (hB₀_bound k h hh)
        (norm_nonneg _) (Real.exp_pos _).le
    have hterm2 : ‖∑ j ∈ Finset.Icc 1 (k - 1), (a (j + 1) - a j) • B₀ j h‖ ≤
        Real.exp (max r 0 * T₀) * |r| * Real.exp (|r| * T₀) * T₀ * C₀ := by
      refine (norm_sum_le _ _).trans ?_
      have hper (j : ℕ) (hj : j ∈ Finset.Icc 1 (k - 1)) : ‖(a (j + 1) - a j) • B₀ j h‖ ≤
          Real.exp (max r 0 * T₀) * |r| * Real.exp (|r| * T₀) * C₀ * h := by
        have hj_le : (j : ℝ) * h ≤ T₀ :=
          (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) hh.le).trans hkh
        have hdiff_eq : a (j + 1) - a j =
            ((Real.exp (r * ((j : ℝ) * h)) * (Real.exp (r * h) - 1) : ℝ) : ℂ) := by
          dsimp only [a]; rw [← Complex.ofReal_sub]; congr 1
          push_cast; rw [mul_sub, mul_one, ← Real.exp_add,
            show r * ((j : ℝ) * h) + r * h = r * (((j : ℝ) + 1) * h) by ring]
        have hrh : |r| * h ≤ |r| * T₀ := mul_le_mul_of_nonneg_left
          ((le_mul_of_one_le_left hh.le (Nat.one_le_cast.mpr hk1)).trans hkh) (abs_nonneg r)
        have hdiff_norm : ‖a (j + 1) - a j‖ ≤
            Real.exp (max r 0 * T₀) * (|r| * h * Real.exp (|r| * T₀)) := by
          rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul (Real.exp_le_exp.mpr (hre_le hj_le))
            ((abs_exp_sub_one_le (r * h)).trans (by
              rw [abs_mul, abs_of_pos hh]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrh) (by positivity)))
            (abs_nonneg _) (Real.exp_pos _).le
        rw [norm_smul]
        exact (mul_le_mul hdiff_norm (hB₀_bound j h hh) (norm_nonneg _) (by positivity)).trans_eq
          (by ring)
      refine (Finset.sum_le_sum hper).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : (((k - 1 + 1 - 1 : ℕ) : ℝ) * h) ≤ T₀ :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans hkh
      have hnn : 0 ≤ Real.exp (max r 0 * T₀) * |r| * Real.exp (|r| * T₀) * C₀ := by positivity
      nlinarith
    have hterm3 : ‖∑ j ∈ Finset.Icc 1 k,
        ((r * h : ℝ) : ℂ) • S.complexLinearOperator hS ((j : ℝ) * h).toNNReal‖ ≤
        |r| * T₀ * M_S * Real.exp (max ω_S 0 * T₀) := by
      refine (norm_sum_le _ _).trans ?_
      have hper (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
          ‖((r * h : ℝ) : ℂ) • S.complexLinearOperator hS ((j : ℝ) * h).toNNReal‖ ≤
            |r| * M_S * Real.exp (max ω_S 0 * T₀) * h := by
        have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        have hjT₀ : (j : ℝ) * h ≤ T₀ :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hh.le).trans hkh
        have hop : ‖S.complexLinearOperator hS ((j : ℝ) * h).toNNReal‖ ≤
            M_S * Real.exp (max ω_S 0 * T₀) :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
            rw [S.complexLinearOperator_apply hS, ← S.realOperator_def]
            exact ((S.realOperator _).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hb_S.norm_le_mul_exp_max_zero_mul_of_le hj0 hjT₀)
                (norm_nonneg x))
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
        exact (mul_le_mul_of_nonneg_left hop (by positivity)).trans_eq (by ring)
      refine (Finset.sum_le_sum hper).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hnn : 0 ≤ |r| * M_S * Real.exp (max ω_S 0 * T₀) := by positivity
      nlinarith
    refine (norm_add_le _ _).trans ?_
    rw [habel]; exact (add_le_add (norm_sub_le _ _) le_rfl).trans (by dsimp only [C]; linarith)
  · intro j h x hj hh _
    have ht_pos : 0 < (j : ℝ) * h := mul_pos (Nat.cast_pos.mpr hj) hh
    have hmem : S.realOperator ((j : ℝ) * h) x ∈ S.domain :=
      isAnalyticSemigroup_realOperator_mem_domain ha ht_pos x
    refine ⟨hmem, ?_⟩
    have hS_gen := expShift_generator_rel (hS := hS) hA₀ hωγ hγπ ht_pos x hmem
    dsimp only [B]
    rw [hS_gen, unshiftedDiscreteSum_sub S hS B₀ r hj h, add_apply, smul_apply, smul_apply,
      sectorialDiscreteSum_sub A₀ γ hj h, smul_apply, S.complexLinearOperator_apply hS,
      ← S.realOperator_def, smul_add, smul_comm h (Real.exp (r * ((j : ℝ) * h))), smul_smul,
      smul_smul, mul_comm h r]
    dsimp only [A₀, S₀]; simp only [Complex.coe_smul, smul_smul]

/-- Equation `(3.5)`: uniform discrete parabolic smoothing bound
$\|h A \sum_{j=1}^n e^{j h A}\|_{X \leftarrow X} \le C$ for all $n \ge 1$ and $h > 0$ with
$n h \le T_0$. -/
theorem exists_discrete_parabolic_smoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (ha : S.IsAnalyticSemigroup hS) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C > 0, ∀ (n : ℕ) (h : ℝ), 1 ≤ n → 0 < h → (n : ℝ) * h ≤ T₀ →
      ∃ B : X →L[ℂ] X,
        ‖B‖ ≤ C ∧
        ∀ x : X,
          (∀ j ∈ Finset.Icc 1 n, S.realOperator ((j : ℝ) * h) x ∈ S.domain) ∧
          ∃ hmem : (∑ j ∈ Finset.Icc 1 n, S.realOperator ((j : ℝ) * h) x) ∈ S.domain,
            h • S.generator ⟨∑ j ∈ Finset.Icc 1 n, S.realOperator ((j : ℝ) * h) x,
              S.generator_domain.symm ▸ hmem⟩ = B x := by
  obtain ⟨C, B, hC, hB_norm, hB0, hB_step⟩ :=
    exists_discrete_parabolic_smoothing_seq S hS ha hT₀
  refine ⟨C, hC, fun n h hn hh hnh ↦ ⟨B n h, hB_norm n h hh hnh, fun x ↦ ?_⟩⟩
  have hstep_all (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      ∃ hmem : S.realOperator ((j : ℝ) * h) x ∈ S.domain,
        S.generator ⟨S.realOperator ((j : ℝ) * h) x, S.generator_domain.symm ▸ hmem⟩ =
          h⁻¹ • (B j h - B (j - 1) h) x := by
    have hm := Finset.mem_Icc.mp hj
    obtain ⟨hmem_j, hstep⟩ := hB_step j h x hm.1 hh
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.2) hh.le).trans hnh)
    exact ⟨hmem_j, by rw [← hstep, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]⟩
  obtain ⟨hmem_sum, hsum_eq⟩ := generator_sum_eq S (Finset.Icc 1 n)
    (fun j ↦ S.realOperator ((j : ℝ) * h) x) (fun j ↦ h⁻¹ • (B j h - B (j - 1) h) x) hstep_all
  refine ⟨fun j hj ↦ (hstep_all j hj).1, hmem_sum, ?_⟩
  rw [hsum_eq, Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦
    by rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul],
    ← sum_apply, sum_diff_Icc_one (fun j ↦ B j h) (hB0 h) n]

/-- `ℝ`-linear version of `exists_discrete_parabolic_smoothing_seq` via
`ContinuousLinearMap.restrictScalars ℝ`. -/
theorem exists_discrete_parabolic_smoothing_seq_real
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (ha : S.IsAnalyticSemigroup hS) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ (C : ℝ) (B : ℕ → ℝ → X →L[ℝ] X), 0 < C ∧
      (∀ (k : ℕ) (h : ℝ), 0 < h → (k : ℝ) * h ≤ T₀ → ‖B k h‖ ≤ C) ∧
      (∀ (h : ℝ), B 0 h = 0) ∧
      (∀ (j : ℕ) (h : ℝ) (x : X), 1 ≤ j → 0 < h → (j : ℝ) * h ≤ T₀ →
        ∃ hmem : S.realOperator ((j : ℝ) * h) x ∈ S.domain,
          h • S.generator ⟨S.realOperator ((j : ℝ) * h) x,
            S.generator_domain.symm ▸ hmem⟩ = (B j h - B (j - 1) h) x) := by
  obtain ⟨C, B, hC, hB_norm, hB0, hB_step⟩ :=
    exists_discrete_parabolic_smoothing_seq S hS ha hT₀
  exact ⟨C, fun k h ↦ (B k h).restrictScalars ℝ, hC,
    fun k h hh hkh ↦ (ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (B k h)).symm ▸
      hB_norm k h hh hkh,
    fun h ↦ by ext x; simp [hB0 h], hB_step⟩

/-- `ℝ`-linear version of `exists_discrete_parabolic_smoothing` (equation `(3.5)`). -/
theorem exists_discrete_parabolic_smoothing_real
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (ha : S.IsAnalyticSemigroup hS) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C > 0, ∀ (n : ℕ) (h : ℝ), 1 ≤ n → 0 < h → (n : ℝ) * h ≤ T₀ →
      ∃ B : X →L[ℝ] X,
        ‖B‖ ≤ C ∧
        ∀ x : X,
          (∀ j ∈ Finset.Icc 1 n, S.realOperator ((j : ℝ) * h) x ∈ S.domain) ∧
          ∃ hmem : (∑ j ∈ Finset.Icc 1 n, S.realOperator ((j : ℝ) * h) x) ∈ S.domain,
            h • S.generator ⟨∑ j ∈ Finset.Icc 1 n, S.realOperator ((j : ℝ) * h) x,
              S.generator_domain.symm ▸ hmem⟩ = B x := by
  obtain ⟨C, hC, hmain⟩ := exists_discrete_parabolic_smoothing S hS ha hT₀
  exact ⟨C, hC, fun n h hn hh hnh ↦ let ⟨B, hBn, hBe⟩ := hmain n h hn hh hnh
    ⟨B.restrictScalars ℝ,
      (ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) B).symm ▸ hBn, hBe⟩⟩

end DiscreteSmoothingTheorems

end

end Papers.arxiv_2009_12714
