/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.Defs
public import Papers.arxiv_2003_09250.PeakonSystem

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Peakon Regularity, Fourier Coefficients, and Exact `(1 - ∂_x²) ψ` Pairings

Establishes $L^3(\mathbb{T})$ regularity and `HasPeriodicWeakDeriv` for single- and two-peakon
spatial profiles on `AddCircle (2 * π)`, computes the exact Fourier coefficients of
`circlePeakonKernel` and `circlePeakonProfile`, introduces the cubic integration-by-parts
antiderivative `abAntideriv`, and evaluates the exact distributional pairings of single-peakon
profiles and of `abSpatialOp` on two-peakon profiles against `(1 - ∂_x²) ψ` (`ψ ∈ H³(𝕋)`) for
Rajan Puri, *Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.memLp_three_circlePeakonProfile`,
  `Papers.arxiv_2003_09250.memLp_three_circlePeakonProfileDeriv`,
  `Papers.arxiv_2003_09250.memLp_three_circleTwoPeakonProfile`,
  `Papers.arxiv_2003_09250.memLp_three_circleTwoPeakonProfileDeriv`: $L^3(\mathbb{T})$ bounds for
  single- and two-peakon profiles and their spatial weak derivatives.
* `Papers.arxiv_2003_09250.hasPeriodicWeakDeriv_circlePeakonProfile`,
  `Papers.arxiv_2003_09250.hasPeriodicWeakDeriv_circleTwoPeakonProfile`: periodic spatial weak
  derivative identities on `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.fourierCoeff_circlePeakonKernel`,
  `Papers.arxiv_2003_09250.fourierCoeff_circlePeakonProfile`: exact Fourier coefficients on
  `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.abAntideriv`: cubic integration-by-parts antiderivative on smooth
  intervals where $u' = u_x$ and $u_x' = u$.
* `Papers.arxiv_2003_09250.circlePairing_circlePeakonProfile_sub_deriv_two`: exact pairing of a
  single periodic peakon against $(1 - \partial_x^2)\psi$.
* `Papers.arxiv_2003_09250.circlePairing_abSpatialOp_twoPeakon_sub_deriv_two`,
  `Papers.arxiv_2003_09250.circlePairing_abSpatialOp_peakon_sub_deriv_two`: exact pairings of
  `abSpatialOp` on non-colliding periodic two-peakon and single-peakon profiles against
  $(1 - \partial_x^2)\psi$ in terms of the `4 × 4` ODE right-hand sides.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Section 2 Eqs. (4)–(5) (lines 148–162): distributional evaluation of the
    periodic two-peakon ansatz in the `ab`-family equation.
  * Section 2.1 proof of the $H^s$ limit lemma (lines 440–444): Fourier coefficients of periodic
    single- and two-peakon profiles.

## Formalization notes

* In lines 440–444, the unnormalized Fourier transform formulas carry a factor $2\sinh\pi$, whereas
  normalized `AddCircle (2 * π)` Haar Fourier coefficients carry the factor $(\sinh\pi)/\pi$.
* See `## Formalization Notes` in `README.md` for details.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter intervalIntegral MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

local instance instFactTwoPiPosPairing : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-! ### `MemLp` (`p = 3`) and `HasPeriodicWeakDeriv` for 1-peakon and 2-peakon profiles -/

private lemma continuous_circlePeakonProfile (c q : ℝ) :
    Continuous (circlePeakonProfile c q) := by
  have heq : circlePeakonProfile c q =
      fun x ↦ c * circlePeakonKernel (x - (q : AddCircle (2 * Real.pi))) := by
    ext x; exact circlePeakonProfile_def c q x
  rw [heq]
  fun_prop

private lemma measurable_circlePeakonDerivKernel :
    Measurable circlePeakonDerivKernel := by
  have heq : circlePeakonDerivKernel = fun z : AddCircle (2 * Real.pi) ↦
      Real.sinh (((AddCircle.measurableEquivIco (2 * Real.pi) 0 z :
        Set.Ico (0 : ℝ) (0 + 2 * Real.pi)) : ℝ) - Real.pi) := by
    ext z
    set y := AddCircle.measurableEquivIco (2 * Real.pi) 0 z
    have hy_coe : ((y : ℝ) : AddCircle (2 * Real.pi)) = z :=
      (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply z
    have hy0 : 0 ≤ (y : ℝ) := y.2.1
    have hy2 : (y : ℝ) < 2 * Real.pi := by linarith [y.2.2]
    rw [← hy_coe, circlePeakonDerivKernel_coe, peakonDerivKernel_def, periodicWrap_eq_self hy0 hy2]
  rw [heq]
  exact Real.continuous_sinh.measurable.comp
    ((measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).sub
      measurable_const)

private lemma measurable_circlePeakonProfileDeriv (c q : ℝ) :
    Measurable (circlePeakonProfileDeriv c q) := by
  have heq : circlePeakonProfileDeriv c q =
      fun x ↦ c * circlePeakonDerivKernel (x - (q : AddCircle (2 * Real.pi))) := by
    ext x; exact circlePeakonProfileDeriv_def c q x
  rw [heq]
  exact measurable_const.mul
    (measurable_circlePeakonDerivKernel.comp (measurable_id.sub measurable_const))

/-- Every single-peakon spatial profile belongs to $L^3(\mathbb{T})$ with respect to normalized
Haar measure. -/
theorem memLp_three_circlePeakonProfile (c q : ℝ) :
    MemLp (circlePeakonProfile c q) 3 AddCircle.haarAddCircle := by
  refine MemLp.of_bound (continuous_circlePeakonProfile c q).aestronglyMeasurable
    (|c| * Real.cosh Real.pi) (.of_forall fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circlePeakonProfile_coe, Real.norm_eq_abs, abs_mul,
    abs_of_pos (peakonKernel_pos (y - q))]
  exact mul_le_mul_of_nonneg_left (peakonKernel_le_cosh_pi (y - q)) (abs_nonneg c)

/-- The spatial weak derivative of every single-peakon profile belongs to $L^3(\mathbb{T})$ with
respect to normalized Haar measure. -/
theorem memLp_three_circlePeakonProfileDeriv (c q : ℝ) :
    MemLp (circlePeakonProfileDeriv c q) 3 AddCircle.haarAddCircle := by
  refine MemLp.of_bound (measurable_circlePeakonProfileDeriv c q).aestronglyMeasurable
    (|c| * Real.sinh Real.pi) (.of_forall fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circlePeakonProfileDeriv_coe, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_peakonDerivKernel_le_sinh_pi (y - q)) (abs_nonneg c)

/-- Every two-peakon spatial profile belongs to $L^3(\mathbb{T})$ at each time `t`. -/
theorem memLp_three_circleTwoPeakonProfile (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) :
    MemLp (circleTwoPeakonProfile q₁ q₂ p₁ p₂ t) 3 AddCircle.haarAddCircle := by
  have heq : circleTwoPeakonProfile q₁ q₂ p₁ p₂ t =
      circlePeakonProfile (p₁ t) (q₁ t) + circlePeakonProfile (p₂ t) (q₂ t) := by
    ext x; exact circleTwoPeakonProfile_def q₁ q₂ p₁ p₂ t x
  rw [heq]
  exact (memLp_three_circlePeakonProfile (p₁ t) (q₁ t)).add
    (memLp_three_circlePeakonProfile (p₂ t) (q₂ t))

/-- The spatial weak derivative of every two-peakon profile belongs to $L^3(\mathbb{T})$ at each
time `t`. -/
theorem memLp_three_circleTwoPeakonProfileDeriv (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) :
    MemLp (circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t) 3 AddCircle.haarAddCircle := by
  have heq : circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t =
      circlePeakonProfileDeriv (p₁ t) (q₁ t) + circlePeakonProfileDeriv (p₂ t) (q₂ t) := by
    ext x; exact circleTwoPeakonProfileDeriv_def q₁ q₂ p₁ p₂ t x
  rw [heq]
  exact (memLp_three_circlePeakonProfileDeriv (p₁ t) (q₁ t)).add
    (memLp_three_circlePeakonProfileDeriv (p₂ t) (q₂ t))

private lemma ae_uIoc_of_Ioo {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (h : ∀ x ∈ Set.Ioo a b, P x) : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → P x := by
  have hsub : {x : ℝ | ¬(x ∈ Set.uIoc a b → P x)} ⊆ {b} := by
    intro x hx
    rw [Set.mem_ofPred, not_imp] at hx
    rw [Set.uIoc_of_le hab.le, Set.mem_Ioc] at hx
    by_contra hxb
    exact hx.2 (h x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hxb⟩)
  exact mem_ae_iff.mpr (measure_mono_null hsub (measure_singleton b))

private lemma hasDerivAt_cosh_sub_const (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (y - c)) (Real.sinh (x - c)) x := by
  have hd := (Real.hasDerivAt_cosh (x - c)).comp x ((hasDerivAt_id' x).sub_const c)
  rwa [mul_one] at hd

private lemma hasDerivAt_sinh_sub_const (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (y - c)) (Real.cosh (x - c)) x := by
  have hd := (Real.hasDerivAt_sinh (x - c)).comp x ((hasDerivAt_id' x).sub_const c)
  rwa [mul_one] at hd

/-- `circlePeakonProfileDeriv c q` is the periodic spatial weak derivative of
`circlePeakonProfile c q` on `AddCircle (2 * π)`. -/
theorem hasPeriodicWeakDeriv_circlePeakonProfile (c q : ℝ) :
    HasPeriodicWeakDeriv (circlePeakonProfile c q) (circlePeakonProfileDeriv c q) := by
  rw [hasPeriodicWeakDeriv_def]
  refine ⟨(memLp_three_circlePeakonProfile c q).integrable (by norm_num),
    (memLp_three_circlePeakonProfileDeriv c q).integrable (by norm_num),
    fun ψ hper hψ ↦ ?_⟩
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) q]
  let g : ℝ → ℝ := fun t ↦
    deriv ψ t * (c * Real.cosh (t - (q + Real.pi))) +
      ψ t * (c * Real.sinh (t - (q + Real.pi)))
  let G : ℝ → ℝ := fun t ↦ ψ t * (c * Real.cosh (t - (q + Real.pi)))
  have hcongr : ∫ t in q..(q + 2 * Real.pi),
      (hper.deriv.lift (t : AddCircle (2 * Real.pi)) *
          circlePeakonProfile c q (t : AddCircle (2 * Real.pi)) +
        hper.lift (t : AddCircle (2 * Real.pi)) *
          circlePeakonProfileDeriv c q (t : AddCircle (2 * Real.pi))) =
      ∫ t in q..(q + 2 * Real.pi), g t := by
    refine intervalIntegral.integral_congr_ae
      (ae_uIoc_of_Ioo (lt_add_of_pos_right q two_pi_pos) fun t ht ↦ ?_)
    have ht0 : 0 ≤ t - q := sub_nonneg.mpr ht.1.le
    have ht2 : t - q < 2 * Real.pi := by linarith [ht.2]
    rw [hper.deriv.lift_coe, hper.lift_coe, circlePeakonProfile_coe, circlePeakonProfileDeriv_coe,
      peakonKernel_def, peakonDerivKernel_def, periodicWrap_eq_self ht0 ht2]
    dsimp [g]
    rw [sub_sub]
  have hg_cont : Continuous g := by
    have hdψ : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
    have hcψ : Continuous ψ := hψ.continuous
    dsimp [g]
    fun_prop
  have hG_deriv : ∀ t ∈ Set.uIcc q (q + 2 * Real.pi), HasDerivAt G (g t) t := by
    intro t _
    have hdψ : HasDerivAt ψ (deriv ψ t) t :=
      (hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt
    exact hdψ.fun_mul ((hasDerivAt_cosh_sub_const (q + Real.pi) t).const_mul c)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hg_cont.intervalIntegrable _ _)]
  have hsub : G (q + 2 * Real.pi) - G q = 0 := by
    dsimp [G]
    rw [hper q, show q + 2 * Real.pi - (q + Real.pi) = Real.pi by ring,
      show q - (q + Real.pi) = -Real.pi by ring, Real.cosh_neg, sub_self]
  rw [hsub, smul_zero]

/-- `circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t` is the periodic spatial weak derivative of
`circleTwoPeakonProfile q₁ q₂ p₁ p₂ t` on `AddCircle (2 * π)`. -/
theorem hasPeriodicWeakDeriv_circleTwoPeakonProfile (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) :
    HasPeriodicWeakDeriv (circleTwoPeakonProfile q₁ q₂ p₁ p₂ t)
      (circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t) := by
  have hu : circleTwoPeakonProfile q₁ q₂ p₁ p₂ t =
      circlePeakonProfile (p₁ t) (q₁ t) + circlePeakonProfile (p₂ t) (q₂ t) := by
    ext x; exact circleTwoPeakonProfile_def q₁ q₂ p₁ p₂ t x
  have hux : circleTwoPeakonProfileDeriv q₁ q₂ p₁ p₂ t =
      circlePeakonProfileDeriv (p₁ t) (q₁ t) + circlePeakonProfileDeriv (p₂ t) (q₂ t) := by
    ext x; exact circleTwoPeakonProfileDeriv_def q₁ q₂ p₁ p₂ t x
  rw [hu, hux]
  exact (hasPeriodicWeakDeriv_circlePeakonProfile (p₁ t) (q₁ t)).add
    (hasPeriodicWeakDeriv_circlePeakonProfile (p₂ t) (q₂ t))

/-! ### Exact Fourier coefficients of `circlePeakonKernel` and `circlePeakonProfile` -/

private lemma fourier_neg_coe_two_pi (n : ℤ) (x : ℝ) :
    fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * n * x) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Exact normalized Fourier coefficients of `circlePeakonKernel` on `AddCircle (2 * π)`:
`fourierCoeff circlePeakonKernel n = (sinh π / π) * (1 + n²)⁻¹`. -/
theorem fourierCoeff_circlePeakonKernel (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (circlePeakonKernel x : ℂ)) n =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * n * x) * (Real.cosh (x - Real.pi) : ℂ)
  let F : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * n * x) *
    ((Real.sinh (x - Real.pi) : ℂ) + Complex.I * n * (Real.cosh (x - Real.pi) : ℂ))
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
        (circlePeakonKernel (x : AddCircle (2 * Real.pi)) : ℂ)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_Ioo two_pi_pos fun x hx ↦ ?_)
    rw [fourier_neg_coe_two_pi, circlePeakonKernel_coe, peakonKernel_def,
      periodicWrap_eq_self hx.1.le hx.2, smul_eq_mul]
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (((1 + (n : ℝ) ^ 2 : ℝ) : ℂ) * f x) x := by
    intro x _
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * n * (y : ℂ)))
        ((-Complex.I * n) * Complex.exp (-Complex.I * n * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -Complex.I * n * (y : ℂ))
          ((-Complex.I * n) * (1 : ℂ)) x :=
        (hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I * n)
      exact hlin.cexp.congr_deriv (by ring)
    have hsh : HasDerivAt (fun y : ℝ ↦ (Real.sinh (y - Real.pi) : ℂ))
        (Real.cosh (x - Real.pi) : ℂ) x :=
      (hasDerivAt_sinh_sub_const Real.pi x).ofReal_comp
    have hch : HasDerivAt (fun y : ℝ ↦ Complex.I * n * (Real.cosh (y - Real.pi) : ℂ))
        (Complex.I * n * (Real.sinh (x - Real.pi) : ℂ)) x :=
      (hasDerivAt_cosh_sub_const Real.pi x).ofReal_comp.const_mul (Complex.I * n)
    refine (hexp.fun_mul (hsh.fun_add hch)).congr_deriv ?_
    dsimp [f]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      -Complex.exp (-Complex.I * n * x) * Complex.cosh (x - Real.pi) * (n : ℂ) ^ 2 * hI
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hf_cont.intervalIntegrable _ _ |>.const_mul ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ))
  rw [intervalIntegral.integral_const_mul] at hint
  have hF_sub : F (2 * Real.pi) - F 0 = 2 * (Real.sinh Real.pi : ℂ) := by
    have hexp2pi : Complex.exp (-Complex.I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * n * ((2 * Real.pi : ℝ) : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    dsimp [F]
    rw [hexp2pi]
    simp only [mul_zero, Complex.exp_zero, one_mul, zero_sub,
      Real.sinh_neg, Real.cosh_neg, Complex.ofReal_neg]
    rw [show (2 * Real.pi - Real.pi : ℝ) = Real.pi by ring]
    ring
  rw [hF_sub] at hint
  have h1n_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have h1n_ne : ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1n_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf_val : ∫ x in (0 : ℝ)..(2 * Real.pi), f x =
      2 * (Real.sinh Real.pi : ℂ) / ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [eq_div_iff h1n_ne, mul_comm]
    exact hint
  rw [hcongr, hf_val, Complex.real_smul]
  push_cast
  field_simp [h1n_ne, hpi_ne]

/-- Exact normalized Fourier coefficients of `circlePeakonProfile c q` on `AddCircle (2 * π)`:
`fourierCoeff (circlePeakonProfile c q) n = (c * sinh π / π) * (1 + n²)⁻¹ * exp(-i n q)`. -/
theorem fourierCoeff_circlePeakonProfile (c q : ℝ) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (circlePeakonProfile c q x : ℂ)) n =
      ((c * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) * ((1 + (n : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) *
        Complex.exp (-Complex.I * n * q) := by
  rw [fourierCoeff_eq_intervalIntegral _ n q]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x : ℝ ↦ fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
      (circlePeakonProfile c q (x : AddCircle (2 * Real.pi)) : ℂ)) q
    (a := 0) (b := 2 * Real.pi)
  rw [zero_add, add_comm (2 * Real.pi) q] at hshift
  rw [← hshift]
  have hrew : (fun x : ℝ ↦
      fourier (T := 2 * Real.pi) (-n) ((x + q : ℝ) : AddCircle (2 * Real.pi)) •
        (circlePeakonProfile c q ((x + q : ℝ) : AddCircle (2 * Real.pi)) : ℂ)) =
      fun x : ℝ ↦ ((c : ℂ) * Complex.exp (-Complex.I * n * q)) *
        (fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
          (circlePeakonKernel (x : AddCircle (2 * Real.pi)) : ℂ)) := by
    ext x
    rw [fourier_neg_coe_two_pi, fourier_neg_coe_two_pi, circlePeakonProfile_coe,
      circlePeakonKernel_coe, add_sub_cancel_right, smul_eq_mul, smul_eq_mul]
    push_cast
    rw [show -Complex.I * n * (x + q) = (-Complex.I * n * x) + (-Complex.I * n * q) by ring,
      Complex.exp_add]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, Complex.real_smul]
  have hk := fourierCoeff_eq_intervalIntegral
    (fun x : AddCircle (2 * Real.pi) ↦ (circlePeakonKernel x : ℂ)) n 0
  rw [zero_add, Complex.real_smul] at hk
  have hmul : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (((c : ℂ) * Complex.exp (-Complex.I * n * q)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
            (circlePeakonKernel (x : AddCircle (2 * Real.pi)) : ℂ)) =
      ((c : ℂ) * Complex.exp (-Complex.I * n * q)) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
              (circlePeakonKernel (x : AddCircle (2 * Real.pi)) : ℂ)) := by ring
  rw [hmul, ← hk, fourierCoeff_circlePeakonKernel]
  push_cast
  ring

/-! ### Exact `(1 - ∂_x²) ψ` pairings for 1-peakon and `abSpatialOp` on 2-peakons -/

/-- Pairing a single periodic peakon `circlePeakonProfile c q` against `(1 - ∂_x²) ψ` (`ψ ∈ H³(𝕋)`)
evaluates `ψ` at the peak location `q`:
`<circlePeakonProfile c q, (1 - ∂_x²) ψ> = (c * sinh π / π) * ψ(q)`. -/
theorem circlePairing_circlePeakonProfile_sub_deriv_two (c q : ℝ)
    (ψ : TauCeti.CircleSobolev 3 ℂ) :
    circlePairing
        (circleL1ToSobolev ((memLp_three_circlePeakonProfile c q).integrable (by norm_num)))
        (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      ((c * Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
          (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ)
          (q : AddCircle (2 * Real.pi)) := by
  rw [circlePairing_apply, TauCeti.CircleSobolev.toContinuousMap_apply, ← (Equiv.neg ℤ).tsum_eq]
  have hψ_sum : Summable (fun n : ℤ ↦ ‖(TauCeti.CircleSobolev.inclusion
      (by norm_num : (1 : ℝ) ≤ 3) ψ).coeff n‖) :=
    TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) _
  have hsum : Summable (fun n : ℤ ↦ fourier (T := 2 * Real.pi) n (q : AddCircle (2 * Real.pi)) •
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ).coeff n) :=
    hψ_sum.of_norm_bounded fun n ↦ by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  rw [← hsum.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, neg_neg]
  rw [coeff_circleL1ToSobolev, fourierCoeff_circlePeakonProfile,
    coeff_circleHelmholtzOp, TauCeti.CircleSobolev.coeff_inclusion, Complex.real_smul,
    smul_eq_mul]
  have hfour : fourier (T := 2 * Real.pi) n (q : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * (-n : ℤ) * q) := by
    simpa [neg_neg] using fourier_neg_coe_two_pi (-n) q
  rw [hfour]
  have hsq : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
  have h1n_pos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have h1n_ne : (1 + (n : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1n_pos.ne'
  rw [hsq]
  push_cast
  field_simp [h1n_ne]

/-- Cubic integration-by-parts antiderivative for `abSpatialOp` paired against `(1 - ∂_x²) ψ` on
smooth intervals where `u' = ux` and `ux' = u`. -/
def abAntideriv (a b u ux : ℝ) (ψv ψ'v : ℂ) : ℂ :=
  (((3 - b) / 3 * u ^ 3 + (b - 2) / 2 * u * ux ^ 2 : ℝ) : ℂ) * ψv -
    ((u ^ 2 * ux - a * ux ^ 3 : ℝ) : ℂ) * ψ'v

theorem abAntideriv_def (a b u ux : ℝ) (ψv ψ'v : ℂ) :
    abAntideriv a b u ux ψv ψ'v =
      (((3 - b) / 3 * u ^ 3 + (b - 2) / 2 * u * ux ^ 2 : ℝ) : ℂ) * ψv -
        ((u ^ 2 * ux - a * ux ^ 3 : ℝ) : ℂ) * ψ'v :=
  (rfl)

private lemma hasDerivAt_abAntideriv (a b : ℝ) {u v : ℝ → ℝ} {ψf ψ'f ψ''f : ℝ → ℂ} {x : ℝ}
    (hu : HasDerivAt u (v x) x) (hv : HasDerivAt v (u x) x)
    (hψ : HasDerivAt ψf (ψ'f x) x) (hψ' : HasDerivAt ψ'f (ψ''f x) x) :
    HasDerivAt (fun y ↦ abAntideriv a b (u y) (v y) (ψf y) (ψ'f y))
      (((u x ^ 2 * v x - a * v x ^ 3 : ℝ) : ℂ) * (ψf x - ψ''f x) -
        ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * v x ^ 2 : ℝ) : ℂ) * ψ'f x +
        (((2 * a + b - 2) / 2 * v x ^ 3 : ℝ) : ℂ) * ψf x) x := by
  have hu2 : HasDerivAt (fun y ↦ u y ^ 2) (2 * u x * v x) x := by
    simpa only [sq] using (hu.fun_mul hu).congr_deriv (by ring)
  have hu3 : HasDerivAt (fun y ↦ u y ^ 3) (3 * u x ^ 2 * v x) x := by
    simpa only [pow_succ, pow_zero, one_mul] using (hu2.fun_mul hu).congr_deriv (by ring)
  have hv2 : HasDerivAt (fun y ↦ v y ^ 2) (2 * v x * u x) x := by
    simpa only [sq] using (hv.fun_mul hv).congr_deriv (by ring)
  have hv3 : HasDerivAt (fun y ↦ v y ^ 3) (3 * v x ^ 2 * u x) x := by
    simpa only [pow_succ, pow_zero, one_mul] using (hv2.fun_mul hv).congr_deriv (by ring)
  have hg1 : HasDerivAt (fun y ↦ (3 - b) / 3 * u y ^ 3 + (b - 2) / 2 * (u y * v y ^ 2))
      ((3 - b) / 3 * (3 * u x ^ 2 * v x) +
        (b - 2) / 2 * (v x * v x ^ 2 + u x * (2 * v x * u x))) x :=
    (hu3.const_mul ((3 - b) / 3)).fun_add ((hu.fun_mul hv2).const_mul ((b - 2) / 2))
  have hg2 : HasDerivAt (fun y ↦ u y ^ 2 * v y - a * v y ^ 3)
      ((2 * u x * v x * v x + u x ^ 2 * u x) - a * (3 * v x ^ 2 * u x)) x :=
    (hu2.fun_mul hv).fun_sub (hv3.const_mul a)
  have hd := (hg1.ofReal_comp.fun_mul hψ).fun_sub (hg2.ofReal_comp.fun_mul hψ')
  have hfun : (fun y ↦ (((3 - b) / 3 * u y ^ 3 + (b - 2) / 2 * (u y * v y ^ 2) : ℝ) : ℂ) * ψf y -
      ((u y ^ 2 * v y - a * v y ^ 3 : ℝ) : ℂ) * ψ'f y) =
      fun y ↦ abAntideriv a b (u y) (v y) (ψf y) (ψ'f y) := by
    ext y; rw [abAntideriv_def]; ring_nf
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  push_cast
  ring

private lemma abAntideriv_jump (a b p₁ p₂ δ : ℝ) (ψv ψ'v : ℂ) :
    abAntideriv a b (p₁ * Real.cosh Real.pi + p₂ * peakonKernel δ)
        (p₂ * peakonDerivKernel δ + p₁ * Real.sinh Real.pi) ψv ψ'v -
      abAntideriv a b (p₁ * Real.cosh Real.pi + p₂ * peakonKernel δ)
        (p₂ * peakonDerivKernel δ - p₁ * Real.sinh Real.pi) ψv ψ'v =
      -(2 * (Real.sinh Real.pi : ℂ)) *
        ((((2 - b) * p₁ * p₂ * peakonDerivKernel δ *
            (p₁ * Real.cosh Real.pi + p₂ * peakonKernel δ) : ℝ) : ℂ) * ψv +
          ((p₁ * (p₁ ^ 2 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) +
            2 * p₁ * p₂ * Real.cosh Real.pi * peakonKernel δ +
            p₂ ^ 2 * (1 + (1 - 3 * a) * peakonDerivKernel δ ^ 2)) : ℝ) : ℂ) * ψ'v) := by
  have hc : (Real.cosh Real.pi : ℂ) ^ 2 = 1 + (Real.sinh Real.pi : ℂ) ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq Real.pi
    have hc_real : Real.cosh Real.pi ^ 2 = 1 + Real.sinh Real.pi ^ 2 := by linarith
    exact_mod_cast hc_real
  have hk : (peakonKernel δ : ℂ) ^ 2 = 1 + (peakonDerivKernel δ : ℂ) ^ 2 := by
    have h := peakonKernel_sq_sub_deriv_sq δ
    have hk_real : peakonKernel δ ^ 2 = 1 + peakonDerivKernel δ ^ 2 := by linarith
    exact_mod_cast hk_real
  rw [abAntideriv_def, abAntideriv_def]
  push_cast at hc hk ⊢
  linear_combination
    -(2 * Complex.sinh Real.pi * p₁ ^ 3 * ψ'v) * hc -
      (2 * Complex.sinh Real.pi * p₁ * p₂ ^ 2 * ψ'v) * hk

private lemma circleHelmholtzOp_toContinuousMap_derivs (ψ : TauCeti.CircleSobolev 3 ℂ) :
    let dψ := TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ
    let ddψ := TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2) dψ
    let ψc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ)
    let ψ'c := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) dψ)
    let ψ''c := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) ddψ
    let φc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (circleHelmholtzOp 1 3 (by norm_num) ψ)
    (∀ x : AddCircle (2 * Real.pi), φc x = ψc x - ψ''c x) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ψc (y : AddCircle (2 * Real.pi)))
        (ψ'c (x : AddCircle (2 * Real.pi))) x) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ψ'c (y : AddCircle (2 * Real.pi)))
        (ψ''c (x : AddCircle (2 * Real.pi))) x) := by
  set ψ₁ : TauCeti.CircleSobolev 1 ℂ :=
    TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ
  set dψ : TauCeti.CircleSobolev 2 ℂ :=
    TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ
  set ddψ : TauCeti.CircleSobolev 1 ℂ :=
    TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2) dψ
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [TauCeti.CircleSobolev.toContinuousMap_apply,
      TauCeti.CircleSobolev.toContinuousMap_apply,
      TauCeti.CircleSobolev.toContinuousMap_apply,
      ← Summable.tsum_sub
        ((TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) ψ₁).of_norm_bounded
          fun n ↦ by rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul])
        ((TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) ddψ).of_norm_bounded
          fun n ↦ by rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul])]
    refine tsum_congr fun n ↦ ?_
    simp only [ψ₁, dψ, coeff_circleHelmholtzOp, TauCeti.CircleSobolev.coeff_inclusion,
      TauCeti.CircleSobolev.coeff_derivative, Complex.real_smul, smul_eq_mul]
    have hfac : (2 * (Real.pi : ℂ) * Complex.I * n / ↑(2 * Real.pi) : ℂ) = Complex.I * n := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [hfac]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination fourier (T := 2 * Real.pi) n x * (n : ℂ) ^ 2 * ψ.coeff n * hI
  · rw [TauCeti.CircleSobolev.toContinuousMap_inclusion (2 * Real.pi) (by norm_num)
        (by norm_num : (1 : ℝ) ≤ 3) ψ,
      TauCeti.CircleSobolev.toContinuousMap_inclusion (2 * Real.pi) (by norm_num)
        (by norm_num : (1 : ℝ) ≤ 2) dψ]
    exact TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi)
      (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ x
  · rw [TauCeti.CircleSobolev.toContinuousMap_inclusion (2 * Real.pi) (by norm_num)
        (by norm_num : (1 : ℝ) ≤ 2) dψ]
    exact TauCeti.CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) dψ x

private lemma intervalIntegral_twoPeakon_branch (a b p₁ p₂ c₁ c₂ α β : ℝ)
    (hαβ : α < β) {J ψf ψ'f ψ''f : ℝ → ℂ}
    (hψc : Continuous ψf) (hψ'c : Continuous ψ'f) (hψ''c : Continuous ψ''f)
    (hdψ : ∀ x, HasDerivAt ψf (ψ'f x) x) (hdψ' : ∀ x, HasDerivAt ψ'f (ψ''f x) x)
    (hJ : ∀ x ∈ Set.Ioo α β, J x =
      (((p₁ * Real.cosh (x - c₁) + p₂ * Real.cosh (x - c₂)) ^ 2 *
            (p₁ * Real.sinh (x - c₁) + p₂ * Real.sinh (x - c₂)) -
          a * (p₁ * Real.sinh (x - c₁) + p₂ * Real.sinh (x - c₂)) ^ 3 : ℝ) : ℂ) *
        (ψf x - ψ''f x) -
      ((b / 3 * (p₁ * Real.cosh (x - c₁) + p₂ * Real.cosh (x - c₂)) ^ 3 +
          (6 - 6 * a - b) / 2 * (p₁ * Real.cosh (x - c₁) + p₂ * Real.cosh (x - c₂)) *
            (p₁ * Real.sinh (x - c₁) + p₂ * Real.sinh (x - c₂)) ^ 2 : ℝ) : ℂ) * ψ'f x +
      (((2 * a + b - 2) / 2 *
          (p₁ * Real.sinh (x - c₁) + p₂ * Real.sinh (x - c₂)) ^ 3 : ℝ) : ℂ) * ψf x) :
    IntervalIntegrable J volume α β ∧
      (∫ x in α..β, J x) =
        abAntideriv a b (p₁ * Real.cosh (β - c₁) + p₂ * Real.cosh (β - c₂))
          (p₁ * Real.sinh (β - c₁) + p₂ * Real.sinh (β - c₂)) (ψf β) (ψ'f β) -
        abAntideriv a b (p₁ * Real.cosh (α - c₁) + p₂ * Real.cosh (α - c₂))
          (p₁ * Real.sinh (α - c₁) + p₂ * Real.sinh (α - c₂)) (ψf α) (ψ'f α) := by
  let ub : ℝ → ℝ := fun x ↦ p₁ * Real.cosh (x - c₁) + p₂ * Real.cosh (x - c₂)
  let vb : ℝ → ℝ := fun x ↦ p₁ * Real.sinh (x - c₁) + p₂ * Real.sinh (x - c₂)
  let Jb : ℝ → ℂ := fun x ↦
    ((ub x ^ 2 * vb x - a * vb x ^ 3 : ℝ) : ℂ) * (ψf x - ψ''f x) -
      ((b / 3 * ub x ^ 3 + (6 - 6 * a - b) / 2 * ub x * vb x ^ 2 : ℝ) : ℂ) * ψ'f x +
      (((2 * a + b - 2) / 2 * vb x ^ 3 : ℝ) : ℂ) * ψf x
  let Fb : ℝ → ℂ := fun x ↦ abAntideriv a b (ub x) (vb x) (ψf x) (ψ'f x)
  have hJb_cont : Continuous Jb := by dsimp [Jb, ub, vb]; fun_prop
  have hae : Jb =ᵐ[volume.restrict (Set.uIoc α β)] J :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_Ioo hαβ fun x hx ↦ (hJ x hx).symm)
  have hii : IntervalIntegrable J volume α β :=
    (hJb_cont.intervalIntegrable α β).congr_ae hae
  have hdFb : ∀ x ∈ Set.uIcc α β, HasDerivAt Fb (Jb x) x := fun x _ ↦
    hasDerivAt_abAntideriv a b
      (((hasDerivAt_cosh_sub_const c₁ x).const_mul p₁).fun_add
        ((hasDerivAt_cosh_sub_const c₂ x).const_mul p₂))
      (((hasDerivAt_sinh_sub_const c₁ x).const_mul p₁).fun_add
        ((hasDerivAt_sinh_sub_const c₂ x).const_mul p₂))
      (hdψ x) (hdψ' x)
  refine ⟨hii, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_Ioo hαβ hJ),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdFb (hJb_cont.intervalIntegrable α β)]

/-- Exact evaluation of `abSpatialOp` on a non-colliding periodic two-peakon profile
(`q₂ - q₁ ∉ 2πℤ`) paired against `(1 - ∂_x²) ψ` (`ψ ∈ H³(𝕋)`) in terms of `twoPeakonP1RHS`,
`twoPeakonQ1RHS`, `twoPeakonP2RHS`, and `twoPeakonQ2RHS`. -/
theorem circlePairing_abSpatialOp_twoPeakon_sub_deriv_two (a b q₁ q₂ p₁ p₂ : ℝ)
    (hne : ∀ k : ℤ, q₂ - q₁ ≠ 2 * Real.pi * k) (ψ : TauCeti.CircleSobolev 3 ℂ) :
    let ψc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ)
    let ψ'c := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ))
    circlePairing
        (abSpatialOp a b
          (memLp_three_circleTwoPeakonProfile (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0)
          (memLp_three_circleTwoPeakonProfileDeriv (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁)
            (fun _ ↦ p₂) 0))
        (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        (-((twoPeakonP1RHS b q₁ q₂ p₁ p₂ : ℂ) * ψc (q₁ : AddCircle (2 * Real.pi)) +
          (p₁ * twoPeakonQ1RHS a q₁ q₂ p₁ p₂ : ℂ) * ψ'c (q₁ : AddCircle (2 * Real.pi)) +
          (twoPeakonP2RHS b q₁ q₂ p₁ p₂ : ℂ) * ψc (q₂ : AddCircle (2 * Real.pi)) +
          (p₂ * twoPeakonQ2RHS a q₁ q₂ p₁ p₂ : ℂ) * ψ'c (q₂ : AddCircle (2 * Real.pi)))) := by
  set hu := memLp_three_circleTwoPeakonProfile
    (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0
  set hux := memLp_three_circleTwoPeakonProfileDeriv
    (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0
  set u := circleTwoPeakonProfile (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0
  set ux := circleTwoPeakonProfileDeriv (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0
  obtain ⟨hφc_eq, hd_ψc, hd_ψ'c⟩ := circleHelmholtzOp_toContinuousMap_derivs ψ
  rw [abSpatialOp_apply_sub_deriv_two a b hu hux ψ]
  generalize hψc_gen : TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
    (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ) = ψc at hφc_eq hd_ψc ⊢
  generalize hψ'c_gen : TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
    (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
      (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ)) = ψ'c
    at hd_ψc hd_ψ'c ⊢
  generalize hψ''c_gen : TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
    (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ)) = ψ''c
    at hφc_eq hd_ψ'c
  generalize hφc_gen : TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
    (circleHelmholtzOp 1 3 (by norm_num) ψ) = φc at hφc_eq ⊢
  clear hψc_gen hψ'c_gen hψ''c_gen hφc_gen ψ
  -- Combine the three Haar integrals into a single Haar integral
  have hiA : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((u x ^ 2 * ux x - a * ux x ^ 3 : ℝ) : ℂ) * φc x) AddCircle.haarAddCircle :=
    MeasureTheory.Integrable.mul_bdd (c := ‖φc‖)
      ((integrable_sq_mul hu hux).sub ((integrable_cube hux).const_mul a)).ofReal
      φc.continuous.aestronglyMeasurable (.of_forall fun x ↦ φc.norm_coe_le_norm x)
  have hiB : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2 : ℝ) : ℂ) * ψ'c x)
      AddCircle.haarAddCircle := by
    have hreal : Integrable (fun x : AddCircle (2 * Real.pi) ↦
        b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2) AddCircle.haarAddCircle :=
      ((integrable_cube hu).const_mul (b / 3)).add
        (((integrable_mul_sq hu hux).const_mul ((6 - 6 * a - b) / 2)).congr
          (.of_forall fun x ↦ by dsimp; ring))
    exact MeasureTheory.Integrable.mul_bdd (c := ‖ψ'c‖) hreal.ofReal
      ψ'c.continuous.aestronglyMeasurable (.of_forall fun x ↦ ψ'c.norm_coe_le_norm x)
  have hiC : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      (((2 * a + b - 2) / 2 * ux x ^ 3 : ℝ) : ℂ) * ψc x) AddCircle.haarAddCircle :=
    MeasureTheory.Integrable.mul_bdd (c := ‖ψc‖)
      ((integrable_cube hux).const_mul ((2 * a + b - 2) / 2)).ofReal
      ψc.continuous.aestronglyMeasurable (.of_forall fun x ↦ ψc.norm_coe_le_norm x)
  have hiAB : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((u x ^ 2 * ux x - a * ux x ^ 3 : ℝ) : ℂ) * φc x -
        ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2 : ℝ) : ℂ) * ψ'c x)
      AddCircle.haarAddCircle := hiA.sub hiB
  dsimp only
  rw [← integral_sub hiA hiB, ← integral_add hiAB hiC]
  set d := periodicWrap (q₂ - q₁)
  have hd_ne : d ≠ 0 := by
    intro hd0
    obtain ⟨k, hk⟩ := (periodicWrap_eq_zero_iff (q₂ - q₁)).1 hd0
    exact hne k hk
  have hd_pos : 0 < d := lt_of_le_of_ne (periodicWrap_nonneg (q₂ - q₁)) hd_ne.symm
  have hd_lt : d < 2 * Real.pi := periodicWrap_lt_two_pi (q₂ - q₁)
  set k : ℤ := ⌊(q₂ - q₁) / (2 * Real.pi)⌋
  have hq₂_eq : q₂ = q₁ + d + 2 * Real.pi * k := by
    have hd_eq : d = q₂ - q₁ - 2 * Real.pi * k := periodicWrap_def (q₂ - q₁)
    linarith
  have hcoe_q₂ : ((q₁ + d : ℝ) : AddCircle (2 * Real.pi)) = (q₂ : AddCircle (2 * Real.pi)) := by
    rw [addCircle_coe_eq_coe_iff]
    exact ⟨-k, by push_cast; linarith [hq₂_eq]⟩
  have hcoe_q₁ : ((q₁ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      (q₁ : AddCircle (2 * Real.pi)) := by
    rw [addCircle_coe_eq_coe_iff]
    exact ⟨1, by push_cast; ring⟩
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) q₁]
  let J : ℝ → ℂ := fun x ↦
    (((u (x : AddCircle (2 * Real.pi)) ^ 2 * ux (x : AddCircle (2 * Real.pi)) -
        a * ux (x : AddCircle (2 * Real.pi)) ^ 3 : ℝ) : ℂ) *
      φc (x : AddCircle (2 * Real.pi)) -
      ((b / 3 * u (x : AddCircle (2 * Real.pi)) ^ 3 +
          (6 - 6 * a - b) / 2 * u (x : AddCircle (2 * Real.pi)) *
            ux (x : AddCircle (2 * Real.pi)) ^ 2 : ℝ) : ℂ) *
        ψ'c (x : AddCircle (2 * Real.pi))) +
      (((2 * a + b - 2) / 2 * ux (x : AddCircle (2 * Real.pi)) ^ 3 : ℝ) : ℂ) *
        ψc (x : AddCircle (2 * Real.pi))
  have hbranch₁ := intervalIntegral_twoPeakon_branch a b p₁ p₂ (q₁ + Real.pi) (q₁ + d - Real.pi)
    q₁ (q₁ + d) (lt_add_of_pos_right q₁ hd_pos) (J := J)
    (ψf := fun x ↦ ψc (x : AddCircle (2 * Real.pi)))
    (ψ'f := fun x ↦ ψ'c (x : AddCircle (2 * Real.pi)))
    (ψ''f := fun x ↦ ψ''c (x : AddCircle (2 * Real.pi)))
    (ψc.continuous.comp continuous_quotient_mk')
    (ψ'c.continuous.comp continuous_quotient_mk')
    (ψ''c.continuous.comp continuous_quotient_mk') hd_ψc hd_ψ'c fun x hx ↦ by
      have hx1_0 : 0 ≤ x - q₁ := by linarith [hx.1]
      have hx1_2 : x - q₁ < 2 * Real.pi := by linarith [hx.2, hd_lt]
      have hx2_shift : x - q₂ = (x - q₁ - d + 2 * Real.pi) + 2 * Real.pi * (-k - 1 : ℤ) := by
        push_cast; linarith [hq₂_eq]
      have hx2_0 : 0 ≤ x - q₁ - d + 2 * Real.pi := by linarith [hx.1, hd_lt]
      have hx2_2 : x - q₁ - d + 2 * Real.pi < 2 * Real.pi := by linarith [hx.2]
      have hw2 : periodicWrap (x - q₂) - Real.pi = x - (q₁ + d - Real.pi) := by
        rw [hx2_shift, periodicWrap_add_two_pi_mul_int, periodicWrap_eq_self hx2_0 hx2_2]
        ring
      have hu_x : u (x : AddCircle (2 * Real.pi)) =
          p₁ * Real.cosh (x - (q₁ + Real.pi)) + p₂ * Real.cosh (x - (q₁ + d - Real.pi)) := by
        dsimp [u]
        rw [circleTwoPeakonProfile_def, circlePeakonProfile_coe, circlePeakonProfile_coe,
          peakonKernel_def, peakonKernel_def, periodicWrap_eq_self hx1_0 hx1_2, hw2, sub_sub]
      have hux_x : ux (x : AddCircle (2 * Real.pi)) =
          p₁ * Real.sinh (x - (q₁ + Real.pi)) + p₂ * Real.sinh (x - (q₁ + d - Real.pi)) := by
        dsimp [ux]
        rw [circleTwoPeakonProfileDeriv_def, circlePeakonProfileDeriv_coe,
          circlePeakonProfileDeriv_coe, peakonDerivKernel_def, peakonDerivKernel_def,
          periodicWrap_eq_self hx1_0 hx1_2, hw2, sub_sub]
      dsimp [J]
      rw [hu_x, hux_x, hφc_eq]
  have hbranch₂ := intervalIntegral_twoPeakon_branch a b p₁ p₂ (q₁ + Real.pi) (q₁ + d + Real.pi)
    (q₁ + d) (q₁ + 2 * Real.pi) (by linarith) (J := J)
    (ψf := fun x ↦ ψc (x : AddCircle (2 * Real.pi)))
    (ψ'f := fun x ↦ ψ'c (x : AddCircle (2 * Real.pi)))
    (ψ''f := fun x ↦ ψ''c (x : AddCircle (2 * Real.pi)))
    (ψc.continuous.comp continuous_quotient_mk')
    (ψ'c.continuous.comp continuous_quotient_mk')
    (ψ''c.continuous.comp continuous_quotient_mk') hd_ψc hd_ψ'c fun x hx ↦ by
      have hx1_0 : 0 ≤ x - q₁ := by linarith [hx.1, hd_pos]
      have hx1_2 : x - q₁ < 2 * Real.pi := by linarith [hx.2]
      have hx2_shift : x - q₂ = (x - q₁ - d) + 2 * Real.pi * (-k : ℤ) := by
        push_cast; linarith [hq₂_eq]
      have hx2_0 : 0 ≤ x - q₁ - d := by linarith [hx.1]
      have hx2_2 : x - q₁ - d < 2 * Real.pi := by linarith [hx.2, hd_pos]
      have hw2 : periodicWrap (x - q₂) - Real.pi = x - (q₁ + d + Real.pi) := by
        rw [hx2_shift, periodicWrap_add_two_pi_mul_int, periodicWrap_eq_self hx2_0 hx2_2]
        ring
      have hu_x : u (x : AddCircle (2 * Real.pi)) =
          p₁ * Real.cosh (x - (q₁ + Real.pi)) + p₂ * Real.cosh (x - (q₁ + d + Real.pi)) := by
        dsimp [u]
        rw [circleTwoPeakonProfile_def, circlePeakonProfile_coe, circlePeakonProfile_coe,
          peakonKernel_def, peakonKernel_def, periodicWrap_eq_self hx1_0 hx1_2, hw2, sub_sub]
      have hux_x : ux (x : AddCircle (2 * Real.pi)) =
          p₁ * Real.sinh (x - (q₁ + Real.pi)) + p₂ * Real.sinh (x - (q₁ + d + Real.pi)) := by
        dsimp [ux]
        rw [circleTwoPeakonProfileDeriv_def, circlePeakonProfileDeriv_coe,
          circlePeakonProfileDeriv_coe, peakonDerivKernel_def, peakonDerivKernel_def,
          periodicWrap_eq_self hx1_0 hx1_2, hw2, sub_sub]
      dsimp [J]
      rw [hu_x, hux_x, hφc_eq]
  change (2 * Real.pi)⁻¹ • (∫ x in q₁..(q₁ + 2 * Real.pi), J x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hbranch₁.1 hbranch₂.1,
    hbranch₁.2, hbranch₂.2]
  set F₁_hi := abAntideriv a b
    (p₁ * Real.cosh (q₁ + d - (q₁ + Real.pi)) + p₂ * Real.cosh (q₁ + d - (q₁ + d - Real.pi)))
    (p₁ * Real.sinh (q₁ + d - (q₁ + Real.pi)) + p₂ * Real.sinh (q₁ + d - (q₁ + d - Real.pi)))
    (ψc ((q₁ + d : ℝ) : AddCircle (2 * Real.pi))) (ψ'c ((q₁ + d : ℝ) : AddCircle (2 * Real.pi)))
  set F₁_lo := abAntideriv a b
    (p₁ * Real.cosh (q₁ - (q₁ + Real.pi)) + p₂ * Real.cosh (q₁ - (q₁ + d - Real.pi)))
    (p₁ * Real.sinh (q₁ - (q₁ + Real.pi)) + p₂ * Real.sinh (q₁ - (q₁ + d - Real.pi)))
    (ψc (q₁ : AddCircle (2 * Real.pi))) (ψ'c (q₁ : AddCircle (2 * Real.pi)))
  set F₂_hi := abAntideriv a b
    (p₁ * Real.cosh (q₁ + 2 * Real.pi - (q₁ + Real.pi)) +
      p₂ * Real.cosh (q₁ + 2 * Real.pi - (q₁ + d + Real.pi)))
    (p₁ * Real.sinh (q₁ + 2 * Real.pi - (q₁ + Real.pi)) +
      p₂ * Real.sinh (q₁ + 2 * Real.pi - (q₁ + d + Real.pi)))
    (ψc ((q₁ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)))
    (ψ'c ((q₁ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)))
  set F₂_lo := abAntideriv a b
    (p₁ * Real.cosh (q₁ + d - (q₁ + Real.pi)) + p₂ * Real.cosh (q₁ + d - (q₁ + d + Real.pi)))
    (p₁ * Real.sinh (q₁ + d - (q₁ + Real.pi)) + p₂ * Real.sinh (q₁ + d - (q₁ + d + Real.pi)))
    (ψc ((q₁ + d : ℝ) : AddCircle (2 * Real.pi))) (ψ'c ((q₁ + d : ℝ) : AddCircle (2 * Real.pi)))
  rw [show (F₁_hi - F₁_lo) + (F₂_hi - F₂_lo) = (F₂_hi - F₁_lo) + (F₁_hi - F₂_lo) by ring]
  have hk12 : peakonKernel (q₁ - q₂) = Real.cosh (Real.pi - d) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonKernel_neg, peakonKernel_def,
      ← Real.cosh_neg]
    congr 1; dsimp [d]; ring
  have hd12 : peakonDerivKernel (q₁ - q₂) = Real.sinh (Real.pi - d) := by
    rw [show q₁ - q₂ = -(q₂ - q₁) by ring, peakonDerivKernel_neg hne, peakonDerivKernel_def,
      ← Real.sinh_neg]
    congr 1; dsimp [d]; ring
  have hk21 : peakonKernel (q₂ - q₁) = Real.cosh (d - Real.pi) := peakonKernel_def (q₂ - q₁)
  have hd21 : peakonDerivKernel (q₂ - q₁) = Real.sinh (d - Real.pi) :=
    peakonDerivKernel_def (q₂ - q₁)
  have hjump1 : F₂_hi - F₁_lo =
      -(2 * (Real.sinh Real.pi : ℂ)) *
        ((twoPeakonP1RHS b q₁ q₂ p₁ p₂ : ℂ) * ψc (q₁ : AddCircle (2 * Real.pi)) +
          (p₁ * twoPeakonQ1RHS a q₁ q₂ p₁ p₂ : ℂ) * ψ'c (q₁ : AddCircle (2 * Real.pi))) := by
    dsimp only [F₂_hi, F₁_lo]
    rw [hcoe_q₁,
      show q₁ + 2 * Real.pi - (q₁ + Real.pi) = Real.pi by ring,
      show q₁ + 2 * Real.pi - (q₁ + d + Real.pi) = Real.pi - d by ring,
      show q₁ - (q₁ + Real.pi) = -Real.pi by ring,
      show q₁ - (q₁ + d - Real.pi) = Real.pi - d by ring,
      Real.cosh_neg, Real.sinh_neg, ← hk12, ← hd12,
      show p₁ * Real.sinh Real.pi + p₂ * peakonDerivKernel (q₁ - q₂) =
        p₂ * peakonDerivKernel (q₁ - q₂) + p₁ * Real.sinh Real.pi by ring,
      show p₁ * -Real.sinh Real.pi + p₂ * peakonDerivKernel (q₁ - q₂) =
        p₂ * peakonDerivKernel (q₁ - q₂) - p₁ * Real.sinh Real.pi by ring,
      abAntideriv_jump, twoPeakonP1RHS_def, twoPeakonQ1RHS_def]
    push_cast
    ring
  have hjump2 : F₁_hi - F₂_lo =
      -(2 * (Real.sinh Real.pi : ℂ)) *
        ((twoPeakonP2RHS b q₁ q₂ p₁ p₂ : ℂ) * ψc (q₂ : AddCircle (2 * Real.pi)) +
          (p₂ * twoPeakonQ2RHS a q₁ q₂ p₁ p₂ : ℂ) * ψ'c (q₂ : AddCircle (2 * Real.pi))) := by
    dsimp only [F₁_hi, F₂_lo]
    rw [hcoe_q₂,
      show q₁ + d - (q₁ + Real.pi) = d - Real.pi by ring,
      show q₁ + d - (q₁ + d - Real.pi) = Real.pi by ring,
      show q₁ + d - (q₁ + d + Real.pi) = -Real.pi by ring,
      Real.cosh_neg, Real.sinh_neg, ← hk21, ← hd21,
      show p₁ * peakonKernel (q₂ - q₁) + p₂ * Real.cosh Real.pi =
        p₂ * Real.cosh Real.pi + p₁ * peakonKernel (q₂ - q₁) by ring,
      show p₁ * peakonDerivKernel (q₂ - q₁) + p₂ * -Real.sinh Real.pi =
        p₁ * peakonDerivKernel (q₂ - q₁) - p₂ * Real.sinh Real.pi by ring,
      abAntideriv_jump, twoPeakonP2RHS_def, twoPeakonQ2RHS_def]
    push_cast
    ring
  rw [hjump1, hjump2, Complex.real_smul]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi_ne]
  ring

/-- Exact evaluation of `abSpatialOp` on a single periodic peakon profile `circlePeakonProfile c q`
paired against `(1 - ∂_x²) ψ` (`ψ ∈ H³(𝕋)`). -/
theorem circlePairing_abSpatialOp_peakon_sub_deriv_two (a b c q : ℝ)
    (ψ : TauCeti.CircleSobolev 3 ℂ) :
    let ψ'c := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ))
    circlePairing
        (abSpatialOp a b (memLp_three_circlePeakonProfile c q)
          (memLp_three_circlePeakonProfileDeriv c q))
        (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      ((Real.sinh Real.pi / Real.pi : ℝ) : ℂ) *
        (-((c ^ 3 * (1 + (1 - a) * Real.sinh Real.pi ^ 2) : ℝ) : ℂ) *
          ψ'c (q : AddCircle (2 * Real.pi))) := by
  have hne : ∀ k : ℤ, (q + Real.pi) - q ≠ 2 * Real.pi * k := by
    intro k hk
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk' : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      nlinarith [Real.pi_pos]
    · have hk1 : 1 ≤ k := hk0
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [Real.pi_pos]
  have hop := abSpatialOp_congr_ae a b
    (memLp_three_circlePeakonProfile c q)
    (memLp_three_circleTwoPeakonProfile
      (fun _ ↦ q) (fun _ ↦ q + Real.pi) (fun _ ↦ c) (fun _ ↦ 0) 0)
    (memLp_three_circlePeakonProfileDeriv c q)
    (memLp_three_circleTwoPeakonProfileDeriv
      (fun _ ↦ q) (fun _ ↦ q + Real.pi) (fun _ ↦ c) (fun _ ↦ 0) 0)
    (.of_forall fun x ↦ by simp [circleTwoPeakonProfile_def])
    (.of_forall fun x ↦ by simp [circleTwoPeakonProfileDeriv_def])
  dsimp only
  rw [hop, circlePairing_abSpatialOp_twoPeakon_sub_deriv_two a b q (q + Real.pi) c 0 hne ψ,
    twoPeakonP1RHS_def, twoPeakonQ1RHS_def, twoPeakonP2RHS_def]
  push_cast
  ring

end Papers.arxiv_2003_09250

end
