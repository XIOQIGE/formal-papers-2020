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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2011_05631.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Regularity, Maximum Principle, and Differentiated ODE Tools

One-dimensional elliptic regularity and weak/classical equivalence for the two-parameter
singularly perturbed boundary value problem
`-ε₁ u'' + ε₂ b(x) u' + c(x) u = f(x)` on `(0, 1)`, `u(0) = u(1) = 0`,
together with the classical maximum principle, two-sided barrier comparison, differentiated
higher-order ODEs, integrating-factor formula, and uniformly elliptic `C^q([0, 1])` a priori
derivative bounds.

## Main declarations

- `weakSolution_isClassicalSolution`: every weak solution `u ∈ H¹₀(0, 1)` with continuous data
  has a `C²([0, 1])` continuous representative solving the classical boundary value problem.
- `classicalSolution_derivWithin_two`: closed-interval second-derivative ODE identity on `[0, 1]`.
- `classicalSolution_contDiffOn_add_two`: `C^q([0, 1])` data boosts any classical solution to
  `C^{q+2}([0, 1])`.
- `classicalSolution_isWeakSolution`, `classicalSolution_exists_weakSolution`: every classical
  solution defines a weak solution in `H¹₀(0, 1)` whose continuous representative agrees with it.
- `classical_max_principle`, `barrier_comparison_abs`: classical minimum principle and two-sided
  barrier comparison on `[0, 1]`.
- `classicalSolution_abs_le`: uniform `L^∞([0, 1])` bound `|u(x)| ≤ M_f / β`.
- `iteratedDerivWithin_Icc_eq_iteratedDeriv`, `iteratedDerivWithin_Icc_contDiffOn`,
  `deriv_iteratedDerivWithin_Icc`, `deriv_deriv_iteratedDerivWithin_Icc`, `supNormOn_deriv_nonneg`,
  `exists_all_deriv_bound`, `eps2_mul_iteratedDerivWithin_b_bound`, `abs_finset_sum_mul_le`,
  `pow_le_one_add_pow`, `hasDerivAt_exp_affine`, `deriv_exp_affine`, `deriv_deriv_exp_affine`,
  `integral_exp_affine`: closed-interval iterated derivative and exponential calculus lemmas.
- `classicalSolution_diff_ode`, `integrating_factor_ftc`, `abs_derivWithin_zero_le_of_exp`,
  `abs_derivWithin_one_le_of_exp`, `mvt_endpoint_step`, `gtil_ode_setup`, `exp_shift_ode`:
  differentiated ODE, integrating factor, boundary slope, and exponential weight shift identities.
- `classicalSolution_deriv_bounds_uniformly_elliptic`: `C^q([0, 1])` a priori derivative bounds
  in the uniformly elliptic regime `ε₁ > ε₁₀`, `0 < ε₂ ≤ ε₂_max`.

## Source correspondence

Corresponds to Sections 1 and 2.1 of Jin Zhang and Yanhui Lv,
*Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly perturbed
problem with two parameters*, `arXiv:2011.05631` (Eqs. (1)–(3), Lemma 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped Distributions

/-! ### 1. 1D Elliptic Regularity and Weak/Classical Equivalence -/

private theorem integrableOn_mul_of_continuousOn {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hh : IntegrableOn h (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ g t * h t) (Ioo (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.bdd_mul (c := M) hh
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

private theorem intervalIntegral_eq_setIntegral_Ioo {g : ℝ → ℝ} :
    ∫ t in (0 : ℝ)..1, g t = ∫ t in Ioo (0 : ℝ) 1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private theorem intervalIntegral_congr_ae_Ioo {g₁ g₂ : ℝ → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g₂) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in a..b, g₁ t = ∫ t in a..b, g₂ t := by
  apply intervalIntegral.integral_congr_ae_restrict
  have hsub : uIoc a b ⊆ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  exact ae_restrict_of_ae_restrict_of_subset hsub (by rwa [← restrict_Ioo_eq_restrict_Icc])

private theorem testFunction_integral_eq_intervalIntegral (φ : 𝓓(unitOpen, ℝ)) (g : ℝ → ℝ) :
    ∫ t, (φ : ℝ → ℝ) t • g t = ∫ t in (0 : ℝ)..1, (φ : ℝ → ℝ) t * g t := by
  rw [intervalIntegral_eq_setIntegral_Ioo]
  have hsupp : Function.support (fun t ↦ (φ : ℝ → ℝ) t * g t) ⊆ Ioo (0 : ℝ) 1 :=
    (Function.support_mul_subset_left _ _).trans ((subset_tsupport _).trans φ.tsupport_subset)
  simp only [smul_eq_mul]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo, indicator_eq_self.mpr hsupp]

private theorem testFunction_lineDeriv_integral_eq_intervalIntegral (φ : 𝓓(unitOpen, ℝ))
    (g : ℝ → ℝ) :
    ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t =
      ∫ t in (0 : ℝ)..1, deriv (φ : ℝ → ℝ) t * g t := by
  rw [intervalIntegral_eq_setIntegral_Ioo]
  have hsupp : Function.support (fun t ↦ deriv (φ : ℝ → ℝ) t * g t) ⊆ Ioo (0 : ℝ) 1 :=
    (Function.support_mul_subset_left _ _).trans
      (support_deriv_subset.trans φ.tsupport_subset)
  have hpt : ∀ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t = deriv (φ : ℝ → ℝ) t * g t := fun t ↦ by
    simp [smul_eq_mul]
  simp_rw [hpt]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo, indicator_eq_self.mpr hsupp]

private theorem hasDerivWithinAt_integral_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {a x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∫ t in a..y, g t) (g x) (Icc (0 : ℝ) 1) x := by
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.intervalIntegrable_of_Icc zero_le_one).mono_set
      (uIcc_subset_uIcc (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha)
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)))
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hg x hx)

/-- Every weak solution `u ∈ H¹₀(0, 1)` of `-ε₁ u'' + ε₂ b u' + c u = f` with continuous
coefficients `b, c, f` on `[0, 1]` and `0 < ε₁` has a `C²([0, 1])` continuous representative
satisfying the classical boundary value problem. -/
theorem weakSolution_isClassicalSolution {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c f : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {u : H10Unit} (hu : IsWeakSolution ε₁ ε₂ b c f u) :
    IsClassicalSolution ε₁ ε₂ b c f
      (fun t ↦ contRep (u : H1Unit) (Set.projIcc 0 1 zero_le_one t)) := by
  rw [isWeakSolution_iff] at hu
  rw [isClassicalSolution_iff]
  have : IsFiniteMeasure (volume.restrict (unitOpen : Set ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; change volume (Ioo (0 : ℝ) 1) < ⊤; simp⟩
  set u_cl : ℝ → ℝ := fun t ↦ contRep (u : H1Unit) (Set.projIcc 0 1 zero_le_one t)
  set ug : ℝ → ℝ := fun t ↦ TauCeti.W1p.gradient (u : H1Unit) t
  set uv : ℝ → ℝ := fun t ↦ TauCeti.W1p.value (u : H1Unit) t
  have hug_int : IntegrableOn ug (Ioo (0 : ℝ) 1) :=
    (Lp.memLp (TauCeti.W1p.gradient (u : H1Unit))).integrable one_le_two
  have huv_int : IntegrableOn uv (Ioo (0 : ℝ) 1) :=
    (Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable one_le_two
  have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  -- Boundary values vanish by trace characterization of `H¹₀(0, 1)`.
  have htrace : TauCeti.W1p.intervalTraceL zero_lt_one (u : H1Unit) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.property
  have htrace' := htrace
  rw [TauCeti.W1p.intervalTraceL_apply (u := (u : H1Unit))] at htrace'
  have hu0 : u_cl 0 = 0 := by
    have h0 := congrArg Prod.fst htrace'
    simpa [u_cl, contRep_def, Set.projIcc_left] using h0
  have hu1 : u_cl 1 = 0 := by
    have h1 := congrArg Prod.snd htrace'
    simpa [u_cl, contRep_def, Set.projIcc_right] using h1
  -- The weak derivative of `ε₁ u'` is `h = ε₂ b u' + c u - f`.
  set h : ℝ → ℝ := fun t ↦ ε₂ * b t * ug t + c t * uv t - f t
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun t ↦ (ε₂ * b t) * ug t) (Ioo (0 : ℝ) 1) :=
      integrableOn_mul_of_continuousOn (continuousOn_const.mul hb) hug_int
    have h2 : IntegrableOn (fun t ↦ c t * uv t) (Ioo (0 : ℝ) 1) :=
      integrableOn_mul_of_continuousOn hc huv_int
    exact (h1.add h2).sub hf_int
  have hwd : TauCeti.HasWeakLineDerivOn volume unitOpen (fun t ↦ ε₁ * ug t) h 1 := by
    have hεug_int : IntegrableOn (fun t ↦ ε₁ * ug t) (Ioo (0 : ℝ) 1) := hug_int.const_mul ε₁
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
      hεug_int.locallyIntegrableOn, hh_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    let v : H10Unit :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume unitOpen 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hv_val : TauCeti.W1p.value (v : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (φ : ℝ → ℝ) :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae φ
    have hv_grad : TauCeti.W1p.gradient (v : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        deriv (φ : ℝ → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := unitOpen)
        2 φ] with t ht
      rw [ht, gradient_eq_deriv']
    have hweak := hu v
    rw [bilinearFormRaw_def] at hweak
    have hI1 : ∫ x in (0 : ℝ)..1, ug x * TauCeti.W1p.gradient (v : H1Unit) x =
        ∫ x in (0 : ℝ)..1, ug x * deriv (φ : ℝ → ℝ) x :=
      intervalIntegral_congr_ae_Ioo (hv_grad.mono fun t ht ↦ by rw [ht])
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hI2 : ∫ x in (0 : ℝ)..1, b x * ug x * TauCeti.W1p.value (v : H1Unit) x =
        ∫ x in (0 : ℝ)..1, b x * ug x * (φ : ℝ → ℝ) x :=
      intervalIntegral_congr_ae_Ioo (hv_val.mono fun t ht ↦ by rw [ht])
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hI3 : ∫ x in (0 : ℝ)..1, c x * uv x * TauCeti.W1p.value (v : H1Unit) x =
        ∫ x in (0 : ℝ)..1, c x * uv x * (φ : ℝ → ℝ) x :=
      intervalIntegral_congr_ae_Ioo (hv_val.mono fun t ht ↦ by rw [ht])
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hI4 : ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (v : H1Unit) x =
        ∫ x in (0 : ℝ)..1, f x * (φ : ℝ → ℝ) x :=
      intervalIntegral_congr_ae_Ioo (hv_val.mono fun t ht ↦ by rw [ht])
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [hI1, hI2, hI3, hI4] at hweak
    have hφ_cont : ContinuousOn (φ : ℝ → ℝ) (Icc (0 : ℝ) 1) := φ.contDiff.continuous.continuousOn
    have h2_int : IntervalIntegrable (fun x ↦ ε₂ * b x * ug x * (φ : ℝ → ℝ) x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have := integrableOn_mul_of_continuousOn
        ((continuousOn_const (c := ε₂)).mul hb |>.mul hφ_cont) hug_int
      exact this.congr_fun (fun t _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioo
    have h3_int : IntervalIntegrable (fun x ↦ c x * uv x * (φ : ℝ → ℝ) x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have := integrableOn_mul_of_continuousOn (hc.mul hφ_cont) huv_int
      exact this.congr_fun (fun t _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioo
    have h4_int : IntervalIntegrable (fun x ↦ f x * (φ : ℝ → ℝ) x) volume 0 1 :=
      (hf.mul hφ_cont).intervalIntegrable_of_Icc zero_le_one
    rw [testFunction_lineDeriv_integral_eq_intervalIntegral,
      testFunction_integral_eq_intervalIntegral]
    have hLHS : ∫ t in (0 : ℝ)..1, deriv (φ : ℝ → ℝ) t * (ε₁ * ug t) =
        ε₁ * ∫ x in (0 : ℝ)..1, ug x * deriv (φ : ℝ → ℝ) x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hRHS : ∫ t in (0 : ℝ)..1, (φ : ℝ → ℝ) t * h t =
        ε₂ * (∫ x in (0 : ℝ)..1, b x * ug x * (φ : ℝ → ℝ) x) +
          (∫ x in (0 : ℝ)..1, c x * uv x * (φ : ℝ → ℝ) x) -
          ∫ x in (0 : ℝ)..1, f x * (φ : ℝ → ℝ) x := by
      have hcongr : ∫ t in (0 : ℝ)..1, (φ : ℝ → ℝ) t * h t =
          ∫ t in (0 : ℝ)..1,
            (ε₂ * b t * ug t * (φ : ℝ → ℝ) t + c t * uv t * (φ : ℝ → ℝ) t -
              f t * (φ : ℝ → ℝ) t) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp only [h]; ring
      rw [hcongr, intervalIntegral.integral_sub (h2_int.add h3_int) h4_int,
        intervalIntegral.integral_add h2_int h3_int]
      have hmul : ∫ t in (0 : ℝ)..1, ε₂ * b t * ug t * (φ : ℝ → ℝ) t =
          ε₂ * ∫ t in (0 : ℝ)..1, b t * ug t * (φ : ℝ → ℝ) t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hmul]
    rw [hLHS, hRHS]
    linarith
  -- By 1D du Bois-Reymond, `ε₁ u' =ᵐ C₀ + ∫_0^x h`.
  obtain ⟨C₀, hC₀⟩ := hwd.exists_ae_eq_add_intervalIntegral_left hh_int
  set v₁ : ℝ → ℝ := fun x ↦ ε₁⁻¹ * (C₀ + ∫ t in (0 : ℝ)..x, h t)
  have hug_ae : ug =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v₁ := by
    filter_upwards [hC₀] with t ht
    have hne : ε₁ ≠ 0 := hε₁.ne'
    simp only [v₁]
    rw [← ht]
    field_simp
  have hG_cont : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, h t) (Icc (0 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hh_int
      (left_mem_Icc.2 zero_le_one)
  have hv₁_cont : ContinuousOn v₁ (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.add hG_cont)
  have hu_cl_cont : ContinuousOn u_cl (Icc (0 : ℝ) 1) :=
    ((contRep (u : H1Unit)).continuous.comp continuous_projIcc).continuousOn
  -- `u_cl` is the primitive of `v₁`, hence `C¹([0, 1])` with derivative `v₁`.
  have hu_cl_eq : ∀ x ∈ Icc (0 : ℝ) 1, u_cl x = ∫ t in (0 : ℝ)..x, v₁ t := fun x hx ↦ by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (u : H1Unit) ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
    have h0' : TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit)
        ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.fst htrace'
    rw [h0', sub_zero] at hftc
    have hproj : u_cl x = TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit) ⟨x, hx⟩ := by
      simp [u_cl, contRep_def, Set.projIcc_of_mem zero_le_one hx]
    rw [hproj, ← hftc]
    exact intervalIntegral_congr_ae_Ioo hug_ae (left_mem_Icc.2 zero_le_one) hx
  have hu_cl_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u_cl (v₁ x) (Icc (0 : ℝ) 1) x := by
    intro x hx
    exact (hasDerivWithinAt_integral_Icc hv₁_cont (left_mem_Icc.2 zero_le_one) hx).congr
      hu_cl_eq (hu_cl_eq x hx)
  -- Replace `ug, uv` in `h` by `v₁, u_cl`, making the integrand continuous on `[0, 1]`.
  set h_cont : ℝ → ℝ := fun t ↦ ε₂ * b t * v₁ t + c t * u_cl t - f t
  have hh_cont : ContinuousOn h_cont (Icc (0 : ℝ) 1) :=
    (((continuousOn_const.mul hb).mul hv₁_cont).add (hc.mul hu_cl_cont)).sub hf
  have huv_ae : uv =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u_cl := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (u : H1Unit)]
      with t ht
    rw [show u_cl t = TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit)
      (Set.projIcc 0 1 zero_le_one t) by simp only [u_cl, contRep_def]]
    exact ht
  have hh_ae : h =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h_cont := by
    filter_upwards [hug_ae, huv_ae] with t hgt hvt
    simp only [h, h_cont, hgt, hvt]
  have hv₁_eq : ∀ x ∈ Icc (0 : ℝ) 1, v₁ x = ε₁⁻¹ * (C₀ + ∫ t in (0 : ℝ)..x, h_cont t) := by
    intro x hx
    simp only [v₁]
    rw [intervalIntegral_congr_ae_Ioo hh_ae (left_mem_Icc.2 zero_le_one) hx]
  have hv₁_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt v₁ (ε₁⁻¹ * h_cont x) (Icc (0 : ℝ) 1) x := by
    intro x hx
    have hI := hasDerivWithinAt_integral_Icc hh_cont (left_mem_Icc.2 zero_le_one) hx
    have hI2 : HasDerivWithinAt (fun y ↦ ε₁⁻¹ * (C₀ + ∫ t in (0 : ℝ)..y, h_cont t))
        (ε₁⁻¹ * h_cont x) (Icc (0 : ℝ) 1) x := by
      simpa using (hI.const_add C₀).const_mul ε₁⁻¹
    exact hI2.congr hv₁_eq (hv₁_eq x hx)
  -- Conclude `ContDiffOn ℝ 2 u_cl (Icc 0 1)` and the pointwise ODE on `(0, 1)`.
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hv₁_cd1 : ContDiffOn ℝ 1 v₁ (Icc (0 : ℝ) 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun x hx ↦ (hv₁_deriv x hx).differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuousOn_const.mul hh_cont).congr fun x hx ↦
      (hv₁_deriv x hx).derivWithin (hud x hx)
  have hu_cd2 : ContDiffOn ℝ 2 u_cl (Icc (0 : ℝ) 1) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun x hx ↦ (hu_cl_deriv x hx).differentiableWithinAt, by simp, ?_⟩
    exact hv₁_cd1.congr fun x hx ↦ (hu_cl_deriv x hx).derivWithin (hud x hx)
  refine ⟨hu_cd2, hu0, hu1, fun x hx ↦ ?_⟩
  have hmem : Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  have hd1 : ∀ y ∈ Ioo (0 : ℝ) 1, deriv u_cl y = v₁ y := fun y hy ↦
    ((hu_cl_deriv y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
  have hd2 : deriv (deriv u_cl) x = ε₁⁻¹ * h_cont x := by
    have hev : deriv u_cl =ᶠ[nhds x] v₁ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hd1
    rw [hev.deriv_eq, ((hv₁_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt hmem).deriv]
  rw [hd2, hd1 x hx]
  simp only [h_cont]
  have hne : ε₁ ≠ 0 := hε₁.ne'
  field_simp
  ring

/-- Closed-interval second-derivative ODE identity for a classical solution on `[0, 1]`. -/
theorem classicalSolution_derivWithin_two {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c f u : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hu : IsClassicalSolution ε₁ ε₂ b c f u) :
    EqOn (derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (fun x ↦ ε₁⁻¹ * (ε₂ * b x * derivWithin u (Icc (0 : ℝ) 1) x + c x * u x - f x))
      (Icc (0 : ℝ) 1) := by
  rw [isClassicalSolution_iff] at hu
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu1 : ContDiffOn ℝ 1 (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hu.1).2.2
  have hL_cont : ContinuousOn (derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) :=
    contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin hud).mp hu1).2.2
  have hR_cont : ContinuousOn
      (fun x ↦ ε₁⁻¹ * (ε₂ * b x * derivWithin u (Icc (0 : ℝ) 1) x + c x * u x - f x))
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((((continuousOn_const.mul hb).mul hu1.continuousOn).add
        (hc.mul hu.1.continuousOn)).sub hf)
  have hIoo : EqOn (derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (fun x ↦ ε₁⁻¹ * (ε₂ * b x * derivWithin u (Icc (0 : ℝ) 1) x + c x * u x - f x))
      (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hmem : Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hd1 : derivWithin u (Icc (0 : ℝ) 1) x = deriv u x := derivWithin_of_mem_nhds hmem
    have hev : derivWithin u (Icc (0 : ℝ) 1) =ᶠ[nhds x] deriv u :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hd2 : derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
        deriv (deriv u) x := by
      rw [derivWithin_of_mem_nhds hmem, hev.deriv_eq]
    dsimp only
    rw [hd2, hd1]
    have hode := hu.2.2.2 x hx
    have hne : ε₁ ≠ 0 := hε₁.ne'
    field_simp
    linarith
  exact hIoo.of_subset_closure hL_cont hR_cont Ioo_subset_Icc_self
    (closure_Ioo zero_ne_one).ge

/-- Bootstrapping regularity: if `b, c, f ∈ C^q([0, 1])` and `0 < ε₁`, then every classical
solution of `-ε₁ u'' + ε₂ b u' + c u = f` belongs to `C^{q+2}([0, 1])`. -/
theorem classicalSolution_contDiffOn_add_two {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c f u : ℝ → ℝ}
    {q : ℕ} (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1))
    (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1))
    (hu : IsClassicalSolution ε₁ ε₂ b c f u) :
    ContDiffOn ℝ (q + 2 : ℕ) u (Icc (0 : ℝ) 1) := by
  induction q with
  | zero => exact (isClassicalSolution_iff ..).mp hu |>.1
  | succ q ih =>
    have hb_le : ContDiffOn ℝ q b (Icc (0 : ℝ) 1) := hb.of_le (by exact_mod_cast Nat.le_succ q)
    have hc_le : ContDiffOn ℝ q c (Icc (0 : ℝ) 1) := hc.of_le (by exact_mod_cast Nat.le_succ q)
    have hf_le : ContDiffOn ℝ q f (Icc (0 : ℝ) 1) := hf.of_le (by exact_mod_cast Nat.le_succ q)
    have hu_prev : ContDiffOn ℝ (q + 2 : ℕ) u (Icc (0 : ℝ) 1) := ih hb_le hc_le hf_le
    have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hu_d1 : ContDiffOn ℝ (q + 1 : ℕ) (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      have hcast : ((q + 2 : ℕ) : WithTop ℕ∞) = ((q + 1 : ℕ) : WithTop ℕ∞) + 1 := by
        push_cast; ring
      exact ((contDiffOn_succ_iff_derivWithin hud).mp (hcast ▸ hu_prev)).2.2
    have hRHS : ContDiffOn ℝ (q + 1 : ℕ)
        (fun x ↦ ε₁⁻¹ * (ε₂ * b x * derivWithin u (Icc (0 : ℝ) 1) x + c x * u x - f x))
        (Icc (0 : ℝ) 1) :=
      contDiffOn_const.mul
        ((((contDiffOn_const.mul hb).mul hu_d1).add
          (hc.mul (hu_prev.of_le (by exact_mod_cast Nat.le_succ (q + 1))))).sub hf)
    have hu_d2 : ContDiffOn ℝ (q + 1 : ℕ)
        (derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hRHS.congr (classicalSolution_derivWithin_two hε₁ hb.continuousOn hc.continuousOn
        hf.continuousOn hu)
    have hu_d1_next : ContDiffOn ℝ (q + 2 : ℕ)
        (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      rw [show ((q + 2 : ℕ) : WithTop ℕ∞) = ((q + 1 : ℕ) : WithTop ℕ∞) + 1 by
        push_cast; ring, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨hu_d1.differentiableOn (by simp), by simp, hu_d2⟩
    rw [show ((q + 1 + 2 : ℕ) : WithTop ℕ∞) = ((q + 2 : ℕ) : WithTop ℕ∞) + 1 by
      push_cast; ring, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨hu_prev.differentiableOn (by simp), by simp, hu_d1_next⟩

/-- Every classical solution of `-ε₁ u'' + ε₂ b u' + c u = f` whose continuous representative
matches `u : H¹₀(0, 1)` is a weak solution. -/
theorem classicalSolution_isWeakSolution {ε₁ ε₂ : ℝ} {b c f u_cl : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hu_cl : IsClassicalSolution ε₁ ε₂ b c f u_cl)
    {u : H10Unit} (hrep : ∀ t : Icc (0 : ℝ) 1, contRep (u : H1Unit) t = u_cl t.1) :
    IsWeakSolution ε₁ ε₂ b c f u := by
  rw [isClassicalSolution_iff] at hu_cl
  rw [isWeakSolution_iff]
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu1 : ContDiffOn ℝ 1 (derivWithin u_cl (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hu_cl.1).2.2
  have hu2_cont : ContinuousOn (derivWithin (derivWithin u_cl (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) :=
    contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin hud).mp hu1).2.2
  -- Lift `u_cl'` into `H¹(0, 1)` so we can apply TauCeti's Sobolev integration by parts.
  set du : ℝ → ℝ := derivWithin u_cl (Icc (0 : ℝ) 1)
  have hdu_ac : AbsolutelyContinuousOnInterval du 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu1.continuousOn) countable_empty ?_
      (hu2_cont.intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
        max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using ht.1
    have hdiff : DifferentiableWithinAt ℝ du (Icc (0 : ℝ) 1) t :=
      (hu1.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self htIoo)
    exact (hdiff.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
  have hdu_memLp : MemLp (deriv du) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmem : MemLp (derivWithin du (Icc (0 : ℝ) 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hu2_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    refine hmem.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨duW, hduW_val, hduW_grad⟩ := hdu_ac.exists_w1p_value_gradient_ae_eq hdu_memLp
  -- Identify `value u =ᵐ u_cl` and `gradient u =ᵐ du` on `(0, 1)`.
  have hu_val : TauCeti.W1p.value (u : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u_cl := by
    have hval := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (u : H1Unit)
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hmem' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    have ht' : TauCeti.W1p.value (u : H1Unit) t =
        contRep (u : H1Unit) (Set.projIcc 0 1 zero_le_one t) := by
      rw [contRep_def]; exact ht
    rw [ht', Set.projIcc_of_mem zero_le_one hmem', hrep ⟨t, hmem'⟩]
  have hu_grad : TauCeti.W1p.gradient (u : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] du := by
    filter_upwards [ae_restrict_of_ae
      (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one (u : H1Unit)),
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hderiv := ht (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Ioo_subset_Ioc_self hmem)
    have heq : (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one (u : H1Unit)
        (Set.projIcc 0 1 zero_le_one s)) =ᶠ[nhds t] u_cl :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) fun s hs ↦ by
        rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs), ← contRep_def,
          hrep ⟨s, Ioo_subset_Icc_self hs⟩]
    have hderiv_u : HasDerivAt u_cl (TauCeti.W1p.gradient (u : H1Unit) t) t :=
      hderiv.congr_of_eventuallyEq heq.symm
    change TauCeti.W1p.gradient (u : H1Unit) t = du t
    rw [← hderiv_u.deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)]
  -- Also identify `intervalRepresentativeL duW` with `du`.
  have hduW_rep : ∀ t : Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one duW t = du t.1 := by
    let w : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ du t.1, hu1.continuousOn.domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL zero_lt_one duW = w := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one duW w).mpr
      filter_upwards [hduW_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      change TauCeti.W1p.value duW t = du (Set.projIcc 0 1 zero_le_one t).1
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
      exact ht
    intro t
    exact congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) heq
  intro v
  set v_cl : ℝ → ℝ := fun t ↦ contRep (v : H1Unit) (Set.projIcc 0 1 zero_le_one t)
  have hv_cont : ContinuousOn v_cl (Icc (0 : ℝ) 1) :=
    ((contRep (v : H1Unit)).continuous.comp continuous_projIcc).continuousOn
  have hv_val : TauCeti.W1p.value (v : H1Unit) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v_cl := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (v : H1Unit)]
      with t ht
    rw [show v_cl t = TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : H1Unit)
      (Set.projIcc 0 1 zero_le_one t) by simp only [v_cl, contRep_def]]
    exact ht
  have hv_trace : TauCeti.W1p.intervalTraceL zero_lt_one (v : H1Unit) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.property
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one
    duW (v : H1Unit)
  have hv_tr1 : (TauCeti.W1p.intervalTraceL zero_lt_one (v : H1Unit)).1 = 0 := by
    rw [hv_trace]; rfl
  have hv_tr2 : (TauCeti.W1p.intervalTraceL zero_lt_one (v : H1Unit)).2 = 0 := by
    rw [hv_trace]; rfl
  rw [hv_tr1, hv_tr2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hI1 : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.gradient (v : H1Unit) x =
      -∫ x in (0 : ℝ)..1, deriv (deriv u_cl) x * v_cl x := by
    have hL : ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.gradient (v : H1Unit) x =
        ∫ x in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one duW (Set.projIcc 0 1 zero_le_one x) *
            TauCeti.W1p.gradient (v : H1Unit) x := by
      refine intervalIntegral_congr_ae_Ioo ?_ (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one)
      filter_upwards [hu_grad, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem), hduW_rep]
    have hR : ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient duW x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : H1Unit)
            (Set.projIcc 0 1 zero_le_one x) =
        ∫ x in (0 : ℝ)..1, deriv (deriv u_cl) x * v_cl x := by
      refine intervalIntegral_congr_ae_Ioo ?_ (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one)
      filter_upwards [hduW_grad, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      have hev : du =ᶠ[nhds t] deriv u_cl :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) fun s hs ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      have hv_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : H1Unit)
          (Set.projIcc 0 1 zero_le_one t) = v_cl t := by
        simp only [v_cl, contRep_def]
      rw [ht, hev.deriv_eq, hv_eq]
    calc ∫ x in (0 : ℝ)..1,
            TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.gradient (v : H1Unit) x
        = ∫ x in (0 : ℝ)..1,
            TauCeti.W1p.intervalRepresentativeL zero_lt_one duW (Set.projIcc 0 1 zero_le_one x) *
              TauCeti.W1p.gradient (v : H1Unit) x := hL
      _ = -∫ x in (0 : ℝ)..1,
            TauCeti.W1p.gradient duW x *
              TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : H1Unit)
                (Set.projIcc 0 1 zero_le_one x) := hibp
      _ = -∫ x in (0 : ℝ)..1, deriv (deriv u_cl) x * v_cl x := by rw [hR]
  have hI2 : ∫ x in (0 : ℝ)..1,
      b x * TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.value (v : H1Unit) x =
      ∫ x in (0 : ℝ)..1, b x * deriv u_cl x * v_cl x := by
    refine intervalIntegral_congr_ae_Ioo ?_ (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    filter_upwards [hu_grad, hv_val, ae_restrict_mem measurableSet_Ioo] with t hgt hvt hmem
    rw [hgt, hvt]
    have hdu : du t = deriv u_cl t := derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)
    rw [hdu]
  have hI3 : ∫ x in (0 : ℝ)..1,
      c x * TauCeti.W1p.value (u : H1Unit) x * TauCeti.W1p.value (v : H1Unit) x =
      ∫ x in (0 : ℝ)..1, c x * u_cl x * v_cl x := by
    refine intervalIntegral_congr_ae_Ioo ?_ (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    filter_upwards [hu_val, hv_val] with t hut hvt
    rw [hut, hvt]
  have hI4 : ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value (v : H1Unit) x =
      ∫ x in (0 : ℝ)..1, f x * v_cl x := by
    refine intervalIntegral_congr_ae_Ioo ?_ (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    filter_upwards [hv_val] with t hvt
    rw [hvt]
  -- Combine integrals via the pointwise ODE on `(0, 1)`.
  have hint1 : IntervalIntegrable (fun x ↦ -ε₁ * deriv (deriv u_cl) x * v_cl x) volume 0 1 := by
    have hcont : IntervalIntegrable
        (fun x ↦ -ε₁ * derivWithin du (Icc (0 : ℝ) 1) x * v_cl x) volume 0 1 :=
      ((continuousOn_const.mul hu2_cont).mul hv_cont).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hcont ⊢
    refine hcont.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hev : du =ᶠ[nhds t] deriv u_cl :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hev.deriv_eq]
  have hint2 : IntervalIntegrable (fun x ↦ ε₂ * b x * deriv u_cl x * v_cl x) volume 0 1 := by
    have hcont : IntervalIntegrable (fun x ↦ ε₂ * b x * du x * v_cl x) volume 0 1 :=
      (((continuousOn_const.mul hb).mul hu1.continuousOn).mul hv_cont).intervalIntegrable_of_Icc
        zero_le_one
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hcont ⊢
    refine hcont.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [show du t = deriv u_cl t from derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hint3 : IntervalIntegrable (fun x ↦ c x * u_cl x * v_cl x) volume 0 1 :=
    ((hc.mul hu_cl.1.continuousOn).mul hv_cont).intervalIntegrable_of_Icc zero_le_one
  rw [bilinearFormRaw_def, hI1, hI2, hI3, hI4]
  have hmul1 : ε₁ * -∫ x in (0 : ℝ)..1, deriv (deriv u_cl) x * v_cl x =
      ∫ x in (0 : ℝ)..1, -ε₁ * deriv (deriv u_cl) x * v_cl x := by
    rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hmul2 : ε₂ * ∫ x in (0 : ℝ)..1, b x * deriv u_cl x * v_cl x =
      ∫ x in (0 : ℝ)..1, ε₂ * b x * deriv u_cl x * v_cl x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hmul1, hmul2, ← intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral.integral_add (hint1.add hint2) hint3]
  refine intervalIntegral_congr_ae_Ioo ?_ (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hode := hu_cl.2.2.2 x hx
  calc -ε₁ * deriv (deriv u_cl) x * v_cl x + ε₂ * b x * deriv u_cl x * v_cl x +
        c x * u_cl x * v_cl x
      = (-ε₁ * deriv (deriv u_cl) x + ε₂ * b x * deriv u_cl x + c x * u_cl x) * v_cl x := by ring
    _ = f x * v_cl x := by rw [hode]

/-- Every classical solution of `-ε₁ u'' + ε₂ b u' + c u = f` uniquely lifts to a weak solution
`u ∈ H¹₀(0, 1)` whose continuous representative agrees with `u_cl` on `[0, 1]`. -/
theorem classicalSolution_exists_weakSolution {ε₁ ε₂ : ℝ} {b c f u_cl : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hu_cl : IsClassicalSolution ε₁ ε₂ b c f u_cl) :
    ∃ u : H10Unit, (∀ t : Icc (0 : ℝ) 1, contRep (u : H1Unit) t = u_cl t.1) ∧
      IsWeakSolution ε₁ ε₂ b c f u := by
  have hu_cl' := (isClassicalSolution_iff ..).mp hu_cl
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu1 : ContDiffOn ℝ 1 (derivWithin u_cl (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hu_cl'.1).2.2
  have hu_ac : AbsolutelyContinuousOnInterval u_cl 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu_cl'.1.continuousOn) countable_empty ?_
      (hu1.continuousOn.intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := by
      simpa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
        max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using ht.1
    have hdiff : DifferentiableWithinAt ℝ u_cl (Icc (0 : ℝ) 1) t :=
      (hu_cl'.1.differentiableOn (by simp)) t (Ioo_subset_Icc_self htIoo)
    exact (hdiff.hasDerivWithinAt).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
  have hu_memLp : MemLp (deriv u_cl) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmem : MemLp (derivWithin u_cl (Icc (0 : ℝ) 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hu1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    refine hmem.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨u₀, hu₀_rep, -⟩ :=
    TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) zero_lt_one hu_ac hu_memLp
  have hmem0 : u₀ ∈ TauCeti.w1p0Submodule volume unitOpen 2 := by
    change u₀ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply]
    exact Prod.ext ((hu₀_rep ⟨0, left_mem_Icc.2 zero_le_one⟩).trans hu_cl'.2.1)
      ((hu₀_rep ⟨1, right_mem_Icc.2 zero_le_one⟩).trans hu_cl'.2.2.1)
  have hrep : ∀ t : Icc (0 : ℝ) 1, contRep (⟨u₀, hmem0⟩ : H10Unit) t = u_cl t.1 := fun t ↦ by
    rw [contRep_def]; exact hu₀_rep t
  exact ⟨⟨u₀, hmem0⟩, hrep, classicalSolution_isWeakSolution hb hc hu_cl hrep⟩

/-! ### 2. Classical Maximum Principle on `[0, 1]` -/

/-- Classical minimum/maximum principle on `[0, 1]`: if `w ∈ C²([0, 1])` satisfies `w(0) ≥ 0`,
`w(1) ≥ 0`, and `-ε₁ w'' + a w' + r w ≥ 0` on `(0, 1)` with `ε₁ > 0` and `r > 0`, then
`w ≥ 0` throughout `[0, 1]`. -/
theorem classical_max_principle {ε₁ : ℝ} (hε₁ : 0 < ε₁) {w a r : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc (0 : ℝ) 1))
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < r x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1,
      0 ≤ -ε₁ * deriv (deriv w) x + a x * deriv w x + r x * w x) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hw.continuousOn
  intro x hx
  suffices h0 : 0 ≤ w x₀ from h0.trans (hx₀_min hx)
  by_contra hneg
  push Not at hneg
  have hx₀_ne0 : x₀ ≠ 0 := fun h ↦ by subst h; linarith
  have hx₀_ne1 : x₀ ≠ 1 := fun h ↦ by subst h; linarith
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne0.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne1⟩
  have hnhds : Ioo (0 : ℝ) 1 ∈ nhds x₀ := Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2
  have hloc : IsLocalMin w x₀ :=
    Filter.eventually_of_mem hnhds fun y hy ↦ hx₀_min (Ioo_subset_Icc_self hy)
  have hd1 : deriv w x₀ = 0 := hloc.deriv_eq_zero
  -- Second derivative at an interior minimum is nonnegative.
  have hd2 : 0 ≤ deriv (deriv w) x₀ := by
    by_contra h2neg
    push Not at h2neg
    have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hw1_cd : ContDiffOn ℝ 1 (derivWithin w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      ((contDiffOn_succ_iff_derivWithin hud).mp hw).2.2
    have hdiff_dw : HasDerivAt (derivWithin w (Icc (0 : ℝ) 1))
        (deriv (derivWithin w (Icc (0 : ℝ) 1)) x₀) x₀ :=
      ((hw1_cd.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)).hasDerivAt
    have hev_dw : derivWithin w (Icc (0 : ℝ) 1) =ᶠ[nhds x₀] deriv w :=
      Filter.eventuallyEq_of_mem hnhds fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hderiv2 : HasDerivAt (deriv w) (deriv (deriv w) x₀) x₀ := by
      rw [← hev_dw.deriv_eq]
      exact hdiff_dw.congr_of_eventuallyEq hev_dw.symm
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv2
    have hev_lt : ∀ᶠ y in nhdsWithin x₀ (Ioi x₀), slope (deriv w) x₀ y < 0 := by
      have h1 : ∀ᶠ y in nhdsWithin x₀ {x₀}ᶜ, slope (deriv w) x₀ y < 0 :=
        hslope.eventually (gt_mem_nhds h2neg)
      exact h1.filter_mono (nhdsWithin_mono x₀ fun y hy ↦ ne_of_gt hy)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
    set y := x₀ + min (δ / 2) ((1 - x₀) / 2)
    have hxy : x₀ < y := by
      have : 0 < min (δ / 2) ((1 - x₀) / 2) :=
        lt_min (half_pos hδ_pos) (half_pos (sub_pos.2 hx₀_Ioo.2))
      linarith
    have hy1 : y < 1 := by
      have : min (δ / 2) ((1 - x₀) / 2) ≤ (1 - x₀) / 2 := min_le_right _ _
      linarith [hx₀_Ioo.2]
    have hsub : Icc x₀ y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx₀_mem.1 hy1.le
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope w hxy (hw.continuousOn.mono hsub)
      (fun t ht ↦ ((hw.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds (hx₀_Ioo.1.trans ht.1) (ht.2.trans hy1))).differentiableWithinAt)
    have hcdist : c ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hc.1)]
      have hle : min (δ / 2) ((1 - x₀) / 2) ≤ δ / 2 := min_le_left _ _
      linarith [hc.2]
    have hsl : slope (deriv w) x₀ c < 0 := hδ ⟨hcdist, hc.1⟩
    rw [slope_def_field, hd1, sub_zero] at hsl
    have hdc_neg : deriv w c < 0 := by
      have hpos : 0 < c - x₀ := sub_pos.2 hc.1
      nlinarith [div_mul_cancel₀ (deriv w c) hpos.ne']
    have hwy_lt : w y < w x₀ := by
      have hpos : 0 < y - x₀ := sub_pos.2 hxy
      rw [hmv] at hdc_neg
      nlinarith [div_mul_cancel₀ (w y - w x₀) hpos.ne']
    have hmin_y : w x₀ ≤ w y := hx₀_min ⟨hx₀_mem.1.trans hxy.le, hy1.le⟩
    linarith
  have hL0 := hL x₀ hx₀_Ioo
  have hr0 := hr x₀ hx₀_Ioo
  rw [hd1, mul_zero, add_zero] at hL0
  nlinarith

/-- Two-sided barrier comparison principle on `[0, 1]`: if `w ∈ C²([0, 1])` solves
`-ε₁ w'' + a w' + r w = g` on `(0, 1)` with `ε₁ > 0`, `r > 0`, and `Φ ∈ C²(ℝ)` satisfies
`|w(0)| ≤ M Φ(0)`, `|w(1)| ≤ M Φ(1)`, and `|g| ≤ M (-ε₁ Φ'' + a Φ' + r Φ)` on `(0, 1)` with
`M ≥ 0`, then `|w(x)| ≤ M Φ(x)` for all `x ∈ [0, 1]`. -/
theorem barrier_comparison_abs {ε₁ : ℝ} (hε₁ : 0 < ε₁) {w Φ a r g : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc (0 : ℝ) 1)) (hΦ : ContDiff ℝ 2 Φ)
    (hr : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < r x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -ε₁ * deriv (deriv w) x + a x * deriv w x + r x * w x = g x)
    {M : ℝ} (h0 : |w 0| ≤ M * Φ 0) (h1 : |w 1| ≤ M * Φ 1)
    (hLΦ : ∀ x ∈ Ioo (0 : ℝ) 1,
      |g x| ≤ M * (-ε₁ * deriv (deriv Φ) x + a x * deriv Φ x + r x * Φ x)) :
    ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ M * Φ x := by
  have hside : ∀ s ∈ ({1, -1} : Set ℝ), ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ M * Φ x - s * w x := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine classical_max_principle hε₁ (a := a) (r := r)
      ((contDiffOn_const.mul hΦ.contDiffOn).sub (contDiffOn_const.mul hw))
      (by have := abs_le.mp h0; rcases hs with rfl | rfl <;> linarith)
      (by have := abs_le.mp h1; rcases hs with rfl | rfl <;> linarith) hr (fun x hx ↦ ?_)
    have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hw1 : ContDiffOn ℝ 1 (derivWithin w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      ((contDiffOn_succ_iff_derivWithin hud).mp hw).2.2
    have hev_w : derivWithin w (Icc (0 : ℝ) 1) =ᶠ[nhds x] deriv w :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hd_w2 : DifferentiableAt ℝ (deriv w) x :=
      ((hw1.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq hev_w.symm
    have hd_Φ2 : DifferentiableAt ℝ (deriv Φ) x :=
      ((contDiff_succ_iff_deriv.mp hΦ).2.2.differentiable one_ne_zero) x
    have hd1 : ∀ y ∈ Ioo (0 : ℝ) 1,
        deriv (fun t ↦ M * Φ t - s * w t) y = M * deriv Φ y - s * deriv w y := fun y hy ↦
      ((((hΦ.differentiable (by simp) y).hasDerivAt.const_mul M).sub
        (((hw.differentiableOn (by simp)).differentiableAt
          (Icc_mem_nhds hy.1 hy.2)).hasDerivAt.const_mul s))).deriv
    have hd2 : deriv (deriv (fun t ↦ M * Φ t - s * w t)) x =
        M * deriv (deriv Φ) x - s * deriv (deriv w) x := by
      rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hd1).deriv_eq]
      exact ((hd_Φ2.hasDerivAt.const_mul M).sub (hd_w2.hasDerivAt.const_mul s)).deriv
    rw [hd2, hd1 x hx]
    have hcalc : -ε₁ * (M * deriv (deriv Φ) x - s * deriv (deriv w) x) +
        a x * (M * deriv Φ x - s * deriv w x) + r x * (M * Φ x - s * w x) =
        M * (-ε₁ * deriv (deriv Φ) x + a x * deriv Φ x + r x * Φ x) - s * g x := by
      rw [← hode x hx]; ring
    rw [hcalc]
    have hsg : s * g x ≤ |g x| := by
      calc s * g x ≤ |s * g x| := le_abs_self _
        _ = |g x| := by rw [abs_mul, hs_abs, one_mul]
    linarith [hLΦ x hx]
  intro x hx
  rw [abs_le]
  constructor <;> linarith [hside 1 (Or.inl rfl) x hx, hside (-1) (Or.inr rfl) x hx]

/-- Uniform `L^∞([0, 1])` a priori bound `|u(x)| ≤ M_f / β` for any classical solution,
independent of `ε₁, ε₂ > 0`. -/
theorem classicalSolution_abs_le {ε₁ ε₂ β M_f : ℝ} (hε₁ : 0 < ε₁) (hβ : 0 < β)
    (hMf_nn : 0 ≤ M_f) {b c f u : ℝ → ℝ}
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x)
    (hf_le : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M_f)
    (hu : IsClassicalSolution ε₁ ε₂ b c f u) :
    ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M_f / β := by
  have hu' := (isClassicalSolution_iff ..).mp hu
  have hM_nn : 0 ≤ M_f / β := div_nonneg hMf_nn hβ.le
  have h := barrier_comparison_abs hε₁ hu'.1 (Φ := fun _ ↦ (1 : ℝ)) contDiff_const
    (fun x hx ↦ lt_of_lt_of_le hβ (hc_ge x (Ioo_subset_Icc_self hx))) hu'.2.2.2 (M := M_f / β)
    (by simp [hu'.2.1, hM_nn]) (by simp [hu'.2.2.1, hM_nn]) (fun x hx ↦ by
      simp only [deriv_const', mul_zero, zero_add, mul_one]
      have : M_f = M_f / β * β := (div_mul_cancel₀ M_f hβ.ne').symm
      nlinarith [hf_le x (Ioo_subset_Icc_self hx), hc_ge x (Ioo_subset_Icc_self hx)])
  intro x hx
  simpa using h x hx

/-- On the open interval `(0, 1)`, iterated derivatives within `[0, 1]` agree with unconstrained
iterated derivatives. -/
theorem iteratedDerivWithin_Icc_eq_iteratedDeriv (k : ℕ) (g : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin k g (Icc (0 : ℝ) 1) x = iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ ih hy).deriv_eq

/-! ### 3. Closed-Interval Iterated Derivatives and Exponential Calculus -/

/-- Any non-negative power `μ^j` with `j ≤ k` is bounded by `1 + μ^k`. -/
theorem pow_le_one_add_pow {μ : ℝ} (hμ : 0 ≤ μ) {j k : ℕ} (hjk : j ≤ k) :
    μ ^ j ≤ 1 + μ ^ k := by
  rcases le_or_gt μ 1 with hle | hgt
  · linarith [pow_le_one₀ (n := j) hμ hle, pow_nonneg hμ k]
  · linarith [pow_le_pow_right₀ hgt.le hjk]

/-- Derivative of an affine exponential `t ↦ exp(a t + b)`. -/
theorem hasDerivAt_exp_affine (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (a * t + b)) (a * Real.exp (a * x + b)) x := by
  have h := (((hasDerivAt_id' x).const_mul a).add_const b).exp
  convert h using 1; ring

/-- First derivative formula `deriv (fun t ↦ exp(a t + b)) x = a * exp(a x + b)`. -/
theorem deriv_exp_affine (a b x : ℝ) :
    deriv (fun t ↦ Real.exp (a * t + b)) x = a * Real.exp (a * x + b) :=
  (hasDerivAt_exp_affine a b x).deriv

/-- Second derivative formula `deriv (deriv (fun t ↦ exp(a t + b))) x = a^2 * exp(a x + b)`. -/
theorem deriv_deriv_exp_affine (a b x : ℝ) :
    deriv (deriv (fun t ↦ Real.exp (a * t + b))) x = a ^ 2 * Real.exp (a * x + b) := by
  rw [show deriv (fun t ↦ Real.exp (a * t + b)) = fun t ↦ a * Real.exp (a * t + b) from
    funext (deriv_exp_affine a b), ((hasDerivAt_exp_affine a b x).const_mul a).deriv]
  ring

/-- Fundamental theorem of calculus for `t ↦ exp(a t + b)` when `a ≠ 0`. -/
theorem integral_exp_affine {a : ℝ} (ha : a ≠ 0) (b x y : ℝ) :
    ∫ t in x..y, Real.exp (a * t + b) = (Real.exp (a * y + b) - Real.exp (a * x + b)) / a := by
  have hpr : ∀ t ∈ uIcc x y,
      HasDerivAt (fun s ↦ Real.exp (a * s + b) / a) (Real.exp (a * t + b)) t := fun t _ ↦ by
    convert (hasDerivAt_exp_affine a b t).div_const a using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hpr
    ((by fun_prop : Continuous fun t ↦ Real.exp (a * t + b)).intervalIntegrable _ _), sub_div]

/-- The `k`-th iterated derivative within `[0, 1]` of a `C^n([0, 1])` function is
`C^{n - k}([0, 1])`. -/
theorem iteratedDerivWithin_Icc_contDiffOn {g : ℝ → ℝ} {n k : ℕ}
    (hg : ContDiffOn ℝ n g (Icc (0 : ℝ) 1)) (hk : k ≤ n) :
    ContDiffOn ℝ (n - k : ℕ) (iteratedDerivWithin k g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hcast : ((n - k : ℕ) : WithTop ℕ∞) = ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      rw [show n - k = n - (k + 1) + 1 by omega]; push_cast; ring
    rw [iteratedDerivWithin_succ]
    exact ((contDiffOn_succ_iff_derivWithin hud).mp (hcast ▸ hprev)).2.2

private theorem iteratedDerivWithin_add_order (m n : ℕ) (g : ℝ → ℝ) (s : Set ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin n g s) s = iteratedDerivWithin (m + n) g s := by
  induction m with
  | zero => ext x; simp
  | succ m ih => ext x; rw [iteratedDerivWithin_succ, ih, Nat.succ_add, iteratedDerivWithin_succ]

/-- On `(0, 1)`, `deriv` of the `k`-th `iteratedDerivWithin` on `[0, 1]` is the `(k + 1)`-th. -/
theorem deriv_iteratedDerivWithin_Icc {g : ℝ → ℝ} (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (iteratedDerivWithin k g (Icc (0 : ℝ) 1)) x =
      iteratedDerivWithin (k + 1) g (Icc (0 : ℝ) 1) x := by
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- On `(0, 1)`, the second derivative of the `k`-th `iteratedDerivWithin` on `[0, 1]` is the
`(k + 2)`-th. -/
theorem deriv_deriv_iteratedDerivWithin_Icc {g : ℝ → ℝ} (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (iteratedDerivWithin k g (Icc (0 : ℝ) 1))) x =
      iteratedDerivWithin (k + 2) g (Icc (0 : ℝ) 1) x := by
  have hev : deriv (iteratedDerivWithin k g (Icc (0 : ℝ) 1)) =ᶠ[nhds x]
      iteratedDerivWithin (k + 1) g (Icc (0 : ℝ) 1) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      deriv_iteratedDerivWithin_Icc k hy
  rw [hev.deriv_eq, deriv_iteratedDerivWithin_Icc (k + 1) hx]

/-- For `b ∈ C¹([0, 1])`, `supNormOn (deriv b) ≥ 0` and bounds `|derivWithin b [0,1] x|` on
`[0, 1]`. -/
theorem supNormOn_deriv_nonneg {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1)) :
    0 ≤ supNormOn (deriv b) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) x| ≤ supNormOn (deriv b) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hb1 : ContinuousOn (derivWithin b (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin hud).mp hb).2.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb1
  have hbdd : BddAbove ((fun x ↦ |deriv b x|) '' Ioo (0 : ℝ) 1) := ⟨M, by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hM x (Ioo_subset_Icc_self hx)⟩
  have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) x| ≤ supNormOn (deriv b) := by
    intro x hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), supNormOn_def]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hIcc : ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin b (Icc (0 : ℝ) 1) x| ≤ supNormOn (deriv b) := by
    intro x hx
    have : (nhdsWithin x (Ioo (0 : ℝ) 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hx)
    exact le_of_tendsto ((hb1.abs x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
      (Filter.eventually_of_mem self_mem_nhdsWithin hIoo)
  exact ⟨(abs_nonneg _).trans (hIcc 0 (left_mem_Icc.2 zero_le_one)), hIcc⟩

/-- A `C^q([0, 1])` function has a uniform bound `M ≥ 0` on all derivatives of order `j ≤ q`. -/
theorem exists_all_deriv_bound {g : ℝ → ℝ} {q : ℕ} (hg : ContDiffOn ℝ q g (Icc (0 : ℝ) 1)) :
    ∃ M ≥ 0, ∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin j g (Icc (0 : ℝ) 1) x| ≤ M := by
  have h1 : ∀ j ≤ q, ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin j g (Icc (0 : ℝ) 1) x| ≤ M := fun j hj ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (iteratedDerivWithin_Icc_contDiffOn hg hj).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose M hM_nn hM using h1
  refine ⟨(Finset.range (q + 1)).sum fun j ↦ if hj : j ≤ q then M j hj else 0,
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs with hj
      · exact hM_nn j hj
      · exact le_rfl,
    fun j hj x hx ↦ ?_⟩
  calc |iteratedDerivWithin j g (Icc (0 : ℝ) 1) x| ≤ M j hj := hM j hj x hx
    _ = (if h : j ≤ q then M j h else 0) := by simp [hj]
    _ ≤ _ := Finset.single_le_sum (f := fun i ↦ if h : i ≤ q then M i h else 0)
        (fun i _ ↦ by
          split_ifs with hi
          · exact hM_nn i hi
          · exact le_rfl)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Under `q ‖b'‖_∞ ε₂ ≤ κ (1 - p)`, all products `|ε₂ b^{(m)}(x)|` (`1 ≤ m ≤ q`) are bounded by
a constant `Cb ≥ 0` independent of `ε₂`. -/
theorem eps2_mul_iteratedDerivWithin_b_bound {b : ℝ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) {p κ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ Cb ≥ 0, ∀ {ε₂ : ℝ}, 0 < ε₂ → (q : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) →
      ∀ m, 1 ≤ m → m ≤ q → ∀ x ∈ Icc (0 : ℝ) 1,
        |ε₂ * iteratedDerivWithin m b (Icc (0 : ℝ) 1) x| ≤ Cb := by
  obtain ⟨hMb'_nn, hMb'⟩ := supNormOn_deriv_nonneg (hb.of_le (by exact_mod_cast hq))
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_all_deriv_bound hb
  by_cases hzero : supNormOn (deriv b) = 0
  · refine ⟨0, le_rfl, fun {ε₂} _ _ m hm1 _ x hx ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hd0 : EqOn (derivWithin b (Icc (0 : ℝ) 1)) (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) := fun y hy ↦ by
      have := hMb' y hy; rw [hzero] at this; exact abs_nonpos_iff.mp this
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd0 hx,
      iteratedDerivWithin_const_zero, mul_zero, abs_zero]
  · have hpos : 0 < supNormOn (deriv b) := lt_of_le_of_ne hMb'_nn (Ne.symm hzero)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    let ε₂_max := κ * (1 - p) / ((q : ℝ) * supNormOn (deriv b))
    have hε₂_nn : 0 ≤ ε₂_max := div_nonneg (mul_nonneg hκ.1.le (sub_nonneg.mpr hp.2.le))
      (by positivity)
    refine ⟨ε₂_max * Mb, mul_nonneg hε₂_nn hMb_nn, fun {ε₂} hε₂ hle m _ hmq x hx ↦ ?_⟩
    rw [abs_mul, abs_of_pos hε₂]
    exact mul_le_mul ((le_div_iff₀ (by positivity)).mpr (by linarith)) (hMb m hmq x hx)
      (abs_nonneg _) hε₂_nn

/-- Triangle-inequality bound for weighted sums `∑ w_i a_i u_i`. -/
theorem abs_finset_sum_mul_le {n : ℕ} {w a u : ℕ → ℝ} {A U : ℝ}
    (hw : ∀ i < n, 0 ≤ w i) (hA : 0 ≤ A)
    (ha : ∀ i < n, |a i| ≤ A) (hu : ∀ i < n, |u i| ≤ U) :
    |∑ i ∈ Finset.range n, w i * a i * u i| ≤ (∑ i ∈ Finset.range n, w i * A) * U := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i < n := Finset.mem_range.mp hi
  rw [abs_mul, abs_mul, abs_of_nonneg (hw i hi')]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (hw i hi')) (hu i hi')
    (abs_nonneg _) (mul_nonneg (hw i hi') hA)

/-! ### 4. Differentiated ODE, Integrating Factor, and Uniformly Elliptic Bounds -/

/-- Differentiating `-ε₁ u'' + ε₂ b u' + c u = f` `m` times on `[0, 1]` via Leibniz's rule. -/
theorem classicalSolution_diff_ode {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c f u : ℝ → ℝ}
    {q m : ℕ} (hm : m ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1))
    (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1))
    (hu : IsClassicalSolution ε₁ ε₂ b c f u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -ε₁ * iteratedDerivWithin (m + 2) u (Icc (0 : ℝ) 1) x +
      ε₂ * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDerivWithin i b (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (m + 1 - i) u (Icc (0 : ℝ) 1) x) +
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDerivWithin i c (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x =
      iteratedDerivWithin m f (Icc (0 : ℝ) 1) x := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu_cd := classicalSolution_contDiffOn_add_two hε₁ hb hc hf hu
  have hode0 : EqOn (fun y ↦ -ε₁ * iteratedDerivWithin 2 u (Icc (0 : ℝ) 1) y +
      ε₂ * (b * iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)) y + (c * u) y) f (Icc (0 : ℝ) 1) := by
    intro y hy
    have h2 := classicalSolution_derivWithin_two hε₁ hb.continuousOn hc.continuousOn
      hf.continuousOn hu hy
    dsimp only [Pi.mul_apply] at h2 ⊢
    rw [show iteratedDerivWithin 2 u (Icc (0 : ℝ) 1) y =
      derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one],
      iteratedDerivWithin_one, h2]
    have hne : ε₁ ≠ 0 := hε₁.ne'
    field_simp; ring
  have hcongr := iteratedDerivWithin_congr (n := m) hode0 hx
  have hm_le : (m : WithTop ℕ∞) ≤ q := by exact_mod_cast hm
  have hu0_cd : ContDiffOn ℝ m u (Icc (0 : ℝ) 1) := hu_cd.of_le (by exact_mod_cast (by omega))
  have hu1_cd : ContDiffOn ℝ m (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega : 1 ≤ q + 2)).of_le
      (by exact_mod_cast (by omega))
  have hu2_cd : ContDiffOn ℝ m (iteratedDerivWithin 2 u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega : 2 ≤ q + 2)).of_le
      (by exact_mod_cast (by omega))
  have h1 : ContDiffWithinAt ℝ m (fun y ↦ -ε₁ * iteratedDerivWithin 2 u (Icc (0 : ℝ) 1) y)
      (Icc (0 : ℝ) 1) x := (contDiffOn_const.mul hu2_cd) x hx
  have h2 : ContDiffWithinAt ℝ m (fun y ↦ ε₂ * (b * iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)) y)
      (Icc (0 : ℝ) 1) x := (contDiffOn_const.mul ((hb.of_le hm_le).mul hu1_cd)) x hx
  have h3 : ContDiffWithinAt ℝ m (c * u) (Icc (0 : ℝ) 1) x := ((hc.of_le hm_le).mul hu0_cd) x hx
  rw [iteratedDerivWithin_fun_add hx hud (h1.add h2) h3,
    iteratedDerivWithin_fun_add hx hud h1 h2,
    iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field,
    show iteratedDerivWithin m (iteratedDerivWithin 2 u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
      iteratedDerivWithin (m + 2) u (Icc (0 : ℝ) 1) x from
      congrFun (iteratedDerivWithin_add_order m 2 u (Icc (0 : ℝ) 1)) x,
    iteratedDerivWithin_mul hx hud ((hb.of_le hm_le) x hx) (hu1_cd x hx),
    iteratedDerivWithin_mul hx hud ((hc.of_le hm_le) x hx) (hu0_cd x hx)] at hcongr
  have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDerivWithin i b (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (m - i) (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDerivWithin i b (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (m + 1 - i) u (Icc (0 : ℝ) 1) x :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [congrFun (iteratedDerivWithin_add_order (m - i) 1 u (Icc (0 : ℝ) 1)) x,
        show m - i + 1 = m + 1 - i by omega]
  rwa [hsum] at hcongr

/-- Integrating-factor FTC identity for `E(t) = exp(-(ε₂/ε₁) ∫_a^t b)` on `[0, 1]`. -/
theorem integrating_factor_ftc {ε₁ ε₂ a x y : ℝ} {b w : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1))
    (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    let E := fun t ↦ Real.exp (-(ε₂ / ε₁) * ∫ s in a..t, b s)
    E y * w y - E x * w x =
      ∫ t in x..y, E t * (derivWithin w (Icc (0 : ℝ) 1) t - (ε₂ / ε₁) * b t * w t) := by
  intro E
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hw' : ContinuousOn (derivWithin w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin hud).mp hw).2.2
  have hE_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt E (-(ε₂ / ε₁) * b t * E t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    have hI : HasDerivWithinAt (fun z ↦ ∫ s in a..z, b s) (b t) (Icc (0 : ℝ) 1) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hb.intervalIntegrable_of_Icc zero_le_one).mono_set
          (uIcc_subset_uIcc (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha)
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)))
        (hb.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hb t ht)
    convert (hI.const_mul (-(ε₂ / ε₁))).exp using 1; ring
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) 1) := fun t ht ↦ (hE_deriv t ht).continuousWithinAt
  have hsub : uIcc x y ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx hy
  have hint : IntervalIntegrable
      (fun t ↦ E t * (derivWithin w (Icc (0 : ℝ) 1) t - (ε₂ / ε₁) * b t * w t)) volume x y :=
    ((hE_cont.mul (hw'.sub ((continuousOn_const.mul hb).mul hw.continuousOn))).mono
      hsub).intervalIntegrable
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((hE_cont.mul hw.continuousOn).mono hsub) (fun t ht ↦ ?_) hint).symm
  have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(le_min hx.1 hy.1).trans_lt ht.1, ht.2.trans_le (max_le hx.2 hy.2)⟩
  have hprod : HasDerivWithinAt (fun z ↦ E z * w z)
      (E t * (derivWithin w (Icc (0 : ℝ) 1) t - (ε₂ / ε₁) * b t * w t)) (Icc (0 : ℝ) 1) t := by
    convert (hE_deriv t (Ioo_subset_Icc_self htIoo)).mul
      (((hw.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self htIoo)).hasDerivWithinAt) using 1
    ring
  exact (hprod.hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)).hasDerivWithinAt

/-- Left-endpoint boundary slope bound from an exponential barrier `|u(x)| ≤ M (1 - e^{-Λ x})`. -/
theorem abs_derivWithin_zero_le_of_exp {u : ℝ → ℝ} {M Λ : ℝ}
    (hu_d : DifferentiableWithinAt ℝ u (Icc (0 : ℝ) 1) 0) (hu0 : u 0 = 0)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M * (1 - Real.exp (-Λ * x))) :
    |derivWithin u (Icc (0 : ℝ) 1) 0| ≤ M * Λ := by
  have ht1 : Tendsto (fun x ↦ |slope u 0 x|) (nhdsWithin 0 (Ioo (0 : ℝ) 1))
      (nhds |derivWithin u (Icc (0 : ℝ) 1) 0|) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hu_d.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 fun y hy ↦ ⟨Ioo_subset_Icc_self hy, ne_of_gt hy.1⟩)).abs
  have hw0 : HasDerivAt (fun x ↦ M * (1 - Real.exp (-Λ * x))) (M * Λ) 0 := by
    simpa using (((hasDerivAt_exp_affine (-Λ) 0 0).const_sub 1).const_mul M)
  have ht2 : Tendsto (slope (fun x ↦ M * (1 - Real.exp (-Λ * x))) 0)
      (nhdsWithin 0 (Ioo (0 : ℝ) 1)) (nhds (M * Λ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hw0).mono_left
      (nhdsWithin_mono 0 (s := Ioo (0 : ℝ) 1) (t := {(0 : ℝ)}ᶜ) fun _ hy ↦ ne_of_gt hy.1)
  have : (nhdsWithin (0 : ℝ) (Ioo (0 : ℝ) 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, slope_def_field, hu0, sub_zero, sub_zero, mul_zero, Real.exp_zero,
    sub_self, mul_zero, sub_zero, abs_div, abs_of_pos hx.1]
  exact div_le_div_of_nonneg_right (hle x (Ioo_subset_Icc_self hx)) hx.1.le

/-- Right-endpoint boundary slope bound from an exponential barrier
`|u(x)| ≤ M (1 - e^{-Λ(1-x)})`. -/
theorem abs_derivWithin_one_le_of_exp {u : ℝ → ℝ} {M Λ : ℝ}
    (hu_d : DifferentiableWithinAt ℝ u (Icc (0 : ℝ) 1) 1) (hu1 : u 1 = 0)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ M * (1 - Real.exp (-Λ * (1 - x)))) :
    |derivWithin u (Icc (0 : ℝ) 1) 1| ≤ M * Λ := by
  have ht1 : Tendsto (fun x ↦ |slope u 1 x|) (nhdsWithin 1 (Ioo (0 : ℝ) 1))
      (nhds |derivWithin u (Icc (0 : ℝ) 1) 1|) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hu_d.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 1 fun y hy ↦ ⟨Ioo_subset_Icc_self hy, ne_of_lt hy.2⟩)).abs
  have hw1 : HasDerivAt (fun x ↦ -(M * (1 - Real.exp (-Λ * (1 - x))))) (M * Λ) 1 := by
    have heq : (fun x ↦ -(M * (1 - Real.exp (-Λ * (1 - x))))) =
        fun x ↦ -(M * (1 - Real.exp (Λ * x + (-Λ)))) := funext fun x ↦ by ring_nf
    rw [heq]
    convert ((((hasDerivAt_exp_affine Λ (-Λ) 1).const_sub 1).const_mul M).fun_neg) using 1; simp
  have ht2 : Tendsto (slope (fun x ↦ -(M * (1 - Real.exp (-Λ * (1 - x))))) 1)
      (nhdsWithin 1 (Ioo (0 : ℝ) 1)) (nhds (M * Λ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hw1).mono_left
      (nhdsWithin_mono 1 (s := Ioo (0 : ℝ) 1) (t := {(1 : ℝ)}ᶜ) fun _ hy ↦ ne_of_lt hy.2)
  have : (nhdsWithin (1 : ℝ) (Ioo (0 : ℝ) 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, slope_def_field, hu1, sub_zero, sub_self, mul_zero, Real.exp_zero,
    sub_self, mul_zero, neg_zero, sub_zero, abs_div, abs_of_neg (sub_neg.mpr hx.2),
    show -(x - 1) = 1 - x by ring]
  have hdiv : -(M * (1 - Real.exp (-Λ * (1 - x)))) / (x - 1) =
      M * (1 - Real.exp (-Λ * (1 - x))) / (1 - x) := by
    rw [show x - 1 = -(1 - x) by ring, neg_div_neg_eq]
  rw [hdiv]
  exact div_le_div_of_nonneg_right (hle x (Ioo_subset_Icc_self hx)) (sub_nonneg.mpr hx.2.le)

/-- Mean-value-theorem step producing an interior point `ξ ∈ (a, b)` where
`|v'(ξ)| ≤ 12 Kv (1 + μ^{m+1})` from endpoint bounds on `[a, b]` of length `min(1/2, μ⁻¹)`. -/
theorem mvt_endpoint_step {v : ℝ → ℝ} {a b μ Kv : ℝ} {m : ℕ}
    (hv : ContDiffOn ℝ 1 v (Icc (0 : ℝ) 1)) (hμ : 0 < μ) (hKv : 0 ≤ Kv) (hm : 1 ≤ m)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) (hlen : b - a = min (1 / 2 : ℝ) μ⁻¹)
    (ha : |v a| ≤ Kv * (1 + μ ^ m)) (hb : |v b| ≤ Kv * (1 + μ ^ m)) :
    ∃ ξ ∈ Ioo a b, |derivWithin v (Icc (0 : ℝ) 1) ξ| ≤ 12 * Kv * (1 + μ ^ (m + 1)) := by
  set δ := min (1 / 2 : ℝ) μ⁻¹
  have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr hμ)
  have hab : a < b := by linarith
  have hδ_inv : δ⁻¹ ≤ 2 + μ := by
    rcases le_total (1 / 2 : ℝ) μ⁻¹ with h | h
    · rw [show δ = 1 / 2 from min_eq_left h]; norm_num; linarith
    · rw [show δ = μ⁻¹ from min_eq_right h, inv_inv]; linarith
  obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope v hab (hv.continuousOn.mono hsub) fun t ht ↦ by
    have ht1 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hsub (left_mem_Icc.2 hab.le)).1.trans_lt ht.1,
        ht.2.trans_le (hsub (right_mem_Icc.2 hab.le)).2⟩
    exact ((hv.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht1.1 ht1.2)).differentiableWithinAt
  have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hsub (left_mem_Icc.2 hab.le)).1.trans_lt hξ.1,
      hξ.2.trans_le (hsub (right_mem_Icc.2 hab.le)).2⟩
  refine ⟨ξ, hξ, ?_⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2), hmv, hlen, abs_div,
    abs_of_pos hδ_pos, div_eq_mul_inv]
  have hdiff : |v b - v a| ≤ 2 * Kv * (1 + μ ^ m) := by linarith [abs_sub (v b) (v a)]
  have hprod : (1 + μ ^ m) * (2 + μ) ≤ 6 * (1 + μ ^ (m + 1)) := by
    have hp1 := pow_le_one_add_pow hμ.le (j := 1) (k := m + 1) (by omega)
    have hpm := pow_le_one_add_pow hμ.le (j := m) (k := m + 1) (by omega)
    rw [pow_one] at hp1
    have hpk : μ ^ m * μ = μ ^ (m + 1) := (pow_succ μ m).symm
    nlinarith
  calc |v b - v a| * δ⁻¹ ≤ (2 * Kv * (1 + μ ^ m)) * (2 + μ) :=
        mul_le_mul hdiff hδ_inv (inv_nonneg.mpr hδ_pos.le) (by positivity)
    _ = 2 * Kv * ((1 + μ ^ m) * (2 + μ)) := by ring
    _ ≤ 2 * Kv * (6 * (1 + μ ^ (m + 1))) := by gcongr
    _ = 12 * Kv * (1 + μ ^ (m + 1)) := by ring

/-- Rewrite the `m`-times differentiated BVP as a first-order integrating-factor ODE for `u^{(m+1)}`
with a continuous right-hand side `gtil` bounded in terms of `u^{(0)}, ..., u^{(m)}`. -/
theorem gtil_ode_setup {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {b c f u : ℝ → ℝ}
    {q m : ℕ} (hmq : m ≤ q)
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1)) (hu : IsClassicalSolution ε₁ ε₂ b c f u)
    {Cb Mc Mf Kv : ℝ} (hCb_nn : 0 ≤ Cb) (hMc_nn : 0 ≤ Mc) (hMf_nn : 0 ≤ Mf)
    (hCb : ∀ j, 1 ≤ j → j ≤ q → ∀ x ∈ Icc (0 : ℝ) 1,
      |ε₂ * iteratedDerivWithin j b (Icc (0 : ℝ) 1) x| ≤ Cb)
    (hMc : ∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j c (Icc (0 : ℝ) 1) x| ≤ Mc)
    (hMf : ∀ j ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j f (Icc (0 : ℝ) 1) x| ≤ Mf) :
    let Wsum := ((Finset.range m).sum fun i ↦ (m.choose (i + 1) : ℝ) * Cb) +
      ((Finset.range (m + 1)).sum fun i ↦ (m.choose i : ℝ) * Mc)
    ∃ gtil : ℝ → ℝ, ContinuousOn gtil (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
          (ε₂ / ε₁) * b x * iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x = -(ε₁⁻¹ * gtil x)) ∧
      (∀ {M x : ℝ}, 0 ≤ M → x ∈ Icc (0 : ℝ) 1 →
        (∀ j ≤ m, |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤ Kv * (1 + M)) →
        |gtil x| ≤ (Mf + Wsum * Kv) * (1 + M)) := by
  intro Wsum
  have hu_cd := classicalSolution_contDiffOn_add_two hε₁ hb hc hf hu
  refine ⟨fun x ↦ iteratedDerivWithin m f (Icc (0 : ℝ) 1) x -
    (∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
      (ε₂ * iteratedDerivWithin (i + 1) b (Icc (0 : ℝ) 1) x) *
      iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x) -
    (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
      iteratedDerivWithin i c (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x), ?_, fun x hx ↦ ?_,
    fun {M x} hM hx hux ↦ ?_⟩
  · have hsum_cont : ∀ {n : ℕ} {F : ℕ → ℝ → ℝ},
        (∀ i < n, ContinuousOn (F i) (Icc (0 : ℝ) 1)) →
        ContinuousOn (fun x ↦ ∑ i ∈ Finset.range n, F i x) (Icc (0 : ℝ) 1) := by
      intro n F hF
      induction n with
      | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1))
      | succ n ih =>
        convert (ih fun i hi ↦ hF i (Nat.lt_succ_of_lt hi)).add (hF n (Nat.lt_succ_self n)) using 1
        ext x; simp [Finset.sum_range_succ]
    refine ((iteratedDerivWithin_Icc_contDiffOn hf hmq).continuousOn.sub
      (hsum_cont fun i hi ↦ (continuousOn_const.mul (continuousOn_const.mul
        (iteratedDerivWithin_Icc_contDiffOn hb (by omega)).continuousOn)).mul
        (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega)).continuousOn)).sub
      (hsum_cont fun i hi ↦ (continuousOn_const.mul
        (iteratedDerivWithin_Icc_contDiffOn hc (by omega)).continuousOn).mul
        (iteratedDerivWithin_Icc_contDiffOn hu_cd (by omega)).continuousOn)
  · have hode := classicalSolution_diff_ode hε₁ hmq hb hc hf hu hx
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
      iteratedDerivWithin_zero, Nat.sub_zero, mul_add, Finset.mul_sum] at hode
    have hsum_eq : ∑ i ∈ Finset.range m, ε₂ * ((m.choose (i + 1) : ℝ) *
        iteratedDerivWithin (i + 1) b (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (m + 1 - (i + 1)) u (Icc (0 : ℝ) 1) x) =
      ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
        (ε₂ * iteratedDerivWithin (i + 1) b (Icc (0 : ℝ) 1) x) *
        iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show m + 1 - (i + 1) = m - i by omega]; ring
    rw [hsum_eq] at hode
    rw [← iteratedDerivWithin_succ, show m + 1 + 1 = m + 2 from rfl]
    apply mul_left_cancel₀ hε₁.ne'
    have hmul : ε₁ * (iteratedDerivWithin (m + 2) u (Icc (0 : ℝ) 1) x -
        ε₂ / ε₁ * b x * iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x) =
        ε₁ * iteratedDerivWithin (m + 2) u (Icc (0 : ℝ) 1) x -
          ε₂ * b x * iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x := by
      have hne : ε₁ ≠ 0 := hε₁.ne'; field_simp
    have hmul2 : ∀ a : ℝ, ε₁ * -(ε₁⁻¹ * a) = -a := fun a ↦ by
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hε₁.ne', one_mul]
    rw [hmul, hmul2]; linarith
  · have h1 : |iteratedDerivWithin m f (Icc (0 : ℝ) 1) x| ≤ Mf * (1 + M) :=
      (hMf m hmq x hx).trans (le_mul_of_one_le_right hMf_nn (by linarith))
    have h2 := abs_finset_sum_mul_le (n := m)
      (w := fun i ↦ (m.choose (i + 1) : ℝ))
      (a := fun i ↦ ε₂ * iteratedDerivWithin (i + 1) b (Icc (0 : ℝ) 1) x)
      (u := fun i ↦ iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x)
      (fun _ _ ↦ Nat.cast_nonneg _) hCb_nn
      (fun i hi ↦ hCb (i + 1) (by omega) (by omega) x hx) (fun i hi ↦ hux (m - i) (by omega))
    have h3 := abs_finset_sum_mul_le (n := m + 1)
      (w := fun i ↦ (m.choose i : ℝ))
      (a := fun i ↦ iteratedDerivWithin i c (Icc (0 : ℝ) 1) x)
      (u := fun i ↦ iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x)
      (fun _ _ ↦ Nat.cast_nonneg _) hMc_nn
      (fun i hi ↦ hMc i (by omega) x hx) (fun i hi ↦ hux (m - i) (by omega))
    have htr1 := abs_sub (iteratedDerivWithin m f (Icc (0 : ℝ) 1) x -
      ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
        (ε₂ * iteratedDerivWithin (i + 1) b (Icc (0 : ℝ) 1) x) *
        iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x)
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDerivWithin i c (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x)
    have htr2 := abs_sub (iteratedDerivWithin m f (Icc (0 : ℝ) 1) x)
      (∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
        (ε₂ * iteratedDerivWithin (i + 1) b (Icc (0 : ℝ) 1) x) *
        iteratedDerivWithin (m - i) u (Icc (0 : ℝ) 1) x)
    have hEq : Mf * (1 + M) + Wsum * (Kv * (1 + M)) = (Mf + Wsum * Kv) * (1 + M) := by ring
    linarith

/-- Exponential weight transformation `w(t) = e^{-α t} uk(t)` for a second-order elliptic ODE. -/
theorem exp_shift_ode {ε₁ α : ℝ} {uk a r g : ℝ → ℝ}
    (huk_cd : ContDiffOn ℝ 2 uk (Icc (0 : ℝ) 1))
    (hode : ∀ y ∈ Ioo (0 : ℝ) 1, -ε₁ * deriv (deriv uk) y + a y * deriv uk y + r y * uk y = g y)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    -ε₁ * deriv (deriv (fun t ↦ Real.exp (-α * t) * uk t)) y +
      (a y - 2 * ε₁ * α) * deriv (fun t ↦ Real.exp (-α * t) * uk t) y +
      (r y + α * a y - ε₁ * α ^ 2) * (Real.exp (-α * y) * uk y) =
      Real.exp (-α * y) * g y := by
  set w : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * uk t
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have huk1 : ContDiffOn ℝ 1 (derivWithin uk (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp huk_cd).2.2
  have hev_u : derivWithin uk (Icc (0 : ℝ) 1) =ᶠ[nhds y] deriv uk :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ hz ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
  have hd_u2 : DifferentiableAt ℝ (deriv uk) y :=
    ((huk1.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)).congr_of_eventuallyEq hev_u.symm
  have hd1 : ∀ z ∈ Ioo (0 : ℝ) 1, deriv w z = Real.exp (-α * z) * (deriv uk z - α * uk z) :=
    fun z hz ↦ by
      have he : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * z)) z := by
        simpa using hasDerivAt_exp_affine (-α) 0 z
      have hu_d := ((huk_cd.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
      rw [(he.fun_mul hu_d).deriv]; ring
  have hd2 : deriv (deriv w) y =
      Real.exp (-α * y) * (deriv (deriv uk) y - 2 * α * deriv uk y + α ^ 2 * uk y) := by
    rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) hd1).deriv_eq]
    have he : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * y)) y := by
      simpa using hasDerivAt_exp_affine (-α) 0 y
    have hu_d := ((huk_cd.differentiableOn (by simp)).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
    rw [(he.fun_mul (hd_u2.hasDerivAt.fun_sub (hu_d.const_mul α))).deriv]; ring
  rw [hd2, hd1 y hy]
  have hcalc : -ε₁ * (Real.exp (-α * y) * (deriv (deriv uk) y - 2 * α * deriv uk y +
        α ^ 2 * uk y)) +
      (a y - 2 * ε₁ * α) * (Real.exp (-α * y) * (deriv uk y - α * uk y)) +
      (r y + α * a y - ε₁ * α ^ 2) * (Real.exp (-α * y) * uk y) =
      Real.exp (-α * y) * (-ε₁ * deriv (deriv uk) y + a y * deriv uk y + r y * uk y) := by ring
  rw [hcalc, hode y hy]

/-- Uniformly elliptic `C^q([0, 1])` a priori derivative bound for any classical solution when
`ε₁ > ε₁_0 > 0` and `0 < ε₂ ≤ ε₂_max`. -/
theorem classicalSolution_deriv_bounds_uniformly_elliptic {b c f : ℝ → ℝ} {q : ℕ}
    (hb : ContDiffOn ℝ q b (Icc (0 : ℝ) 1)) (hc : ContDiffOn ℝ q c (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ q f (Icc (0 : ℝ) 1))
    {β ε₁_0 ε₂_max : ℝ} (hβ : 0 < β) (hε₁0 : 0 < ε₁_0) (hε₂m : 0 ≤ ε₂_max)
    (hc_ge : ∀ x ∈ Icc (0 : ℝ) 1, β ≤ c x) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ}, ε₁_0 < ε₁ → 0 < ε₂ → ε₂ ≤ ε₂_max →
      IsClassicalSolution ε₁ ε₂ b c f u →
      ∀ k ≤ q, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤ C := by
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_all_deriv_bound hb
  obtain ⟨Mc, hMc_nn, hMc⟩ := exists_all_deriv_bound hc
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_all_deriv_bound hf
  suffices h : ∀ m ≤ q, ∃ Cm > 0, ∀ {ε₁ ε₂ : ℝ} {u : ℝ → ℝ},
      ε₁_0 < ε₁ → 0 < ε₂ → ε₂ ≤ ε₂_max → IsClassicalSolution ε₁ ε₂ b c f u →
      ∀ k ≤ m, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin k u (Icc (0 : ℝ) 1) x| ≤ Cm from h q le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨max 1 (Mf / β), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun {ε₁ ε₂ u} hε₁ _ _ hu k hk x hx ↦ ?_⟩
    rw [Nat.le_zero.mp hk, iteratedDerivWithin_zero]
    exact (classicalSolution_abs_le (hε₁0.trans hε₁) hβ hMf_nn hc_ge
      (fun y hy ↦ by simpa using hMf 0 (Nat.zero_le q) y hy) hu x hx).trans (le_max_right _ _)
  | succ m ih =>
    obtain ⟨Cm, hCm_pos, hCm⟩ := ih (Nat.le_of_succ_le hm)
    cases m with
    | zero =>
      let C1 := Real.exp (2 * ε₂_max * Mb / ε₁_0) * ε₁_0⁻¹ * (Mc * (Mf / β) + Mf)
      refine ⟨max Cm C1, lt_of_lt_of_le hCm_pos (le_max_left _ _),
        fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu k hk x hx ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hCm hε₁ hε₂ hε₂_le hu k (Nat.lt_succ_iff.mp hlt) x hx).trans (le_max_left _ _)
      · have hu' := (isClassicalSolution_iff ..).mp hu
        have hε₁_pos : 0 < ε₁ := hε₁0.trans hε₁
        obtain ⟨ξ, hξ, hξ_d⟩ := exists_deriv_eq_zero zero_lt_one hu'.1.continuousOn
          (by rw [hu'.2.1, hu'.2.2.1])
        have hξ_d' : iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) ξ = 0 := by
          rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hξ.1 hξ.2), hξ_d]
        have hu1_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
          iteratedDerivWithin_Icc_contDiffOn hu'.1 (by omega : 1 ≤ 2)
        have hftc := integrating_factor_ftc (ε₁ := ε₁) (ε₂ := ε₂) hb.continuousOn hu1_cd
          (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hξ) hx
        dsimp only at hftc
        set E₀ : ℝ → ℝ := fun t ↦ Real.exp (-(ε₂ / ε₁) * ∫ s in (0 : ℝ)..t, b s)
        have hE₀_bd : ∀ t ∈ Icc (0 : ℝ) 1,
            Real.exp (-(ε₂_max * Mb / ε₁_0)) ≤ E₀ t ∧ E₀ t ≤ Real.exp (ε₂_max * Mb / ε₁_0) := by
          intro t ht
          have hint_abs : |∫ s in (0 : ℝ)..t, b s| ≤ Mb := by
            calc |∫ s in (0 : ℝ)..t, b s| ≤ ∫ s in (0 : ℝ)..t, |b s| :=
                  intervalIntegral.abs_integral_le_integral_abs ht.1
              _ ≤ ∫ _s in (0 : ℝ)..t, Mb := intervalIntegral.integral_mono_on ht.1
                  ((hb.continuousOn.abs.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
                    ht.1) intervalIntegrable_const fun s hs ↦ by
                    simpa using hMb 0 (Nat.zero_le q) s ⟨hs.1, hs.2.trans ht.2⟩
              _ = Mb * t := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
              _ ≤ Mb * 1 := by gcongr; exact ht.2
              _ = Mb := mul_one _
          have hmul : (ε₂ / ε₁) * |∫ s in (0 : ℝ)..t, b s| ≤ ε₂_max * Mb / ε₁_0 := by
            calc (ε₂ / ε₁) * |∫ s in (0 : ℝ)..t, b s| ≤ (ε₂_max / ε₁_0) * Mb :=
                  mul_le_mul (div_le_div₀ hε₂m hε₂_le hε₁0 hε₁.le) hint_abs (abs_nonneg _)
                    (by positivity)
              _ = ε₂_max * Mb / ε₁_0 := by ring
          have habs := abs_le.mp (show |-(ε₂ / ε₁) * ∫ s in (0 : ℝ)..t, b s| ≤ ε₂_max * Mb / ε₁_0 by
            rw [abs_mul, abs_neg, abs_of_pos (div_pos hε₂ hε₁_pos)]; exact hmul)
          exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
        have hval : E₀ x * iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x =
            ε₁⁻¹ * ∫ t in ξ..x, E₀ t * (c t * u t - f t) := by
          rw [hξ_d', mul_zero, sub_zero] at hftc
          rw [hftc, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have h2 := classicalSolution_derivWithin_two hε₁_pos hb.continuousOn hc.continuousOn
            hf.continuousOn hu (uIcc_subset_Icc (Ioo_subset_Icc_self hξ) hx ht)
          dsimp only at h2
          have hinner : derivWithin (iteratedDerivWithin 1 u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t -
              ε₂ / ε₁ * b t * iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) t =
              ε₁⁻¹ * (c t * u t - f t) := by
            rw [iteratedDerivWithin_one, h2, div_eq_mul_inv]; ring
          rw [hinner]; ring
        have hE_int : |∫ t in ξ..x, E₀ t * (c t * u t - f t)| ≤
            Real.exp (ε₂_max * Mb / ε₁_0) * (Mc * (Mf / β) + Mf) := by
          have hpt : ∀ t ∈ uIoc ξ x, ‖E₀ t * (c t * u t - f t)‖ ≤
              Real.exp (ε₂_max * Mb / ε₁_0) * (Mc * (Mf / β) + Mf) := fun t ht ↦ by
            have ht1 := uIcc_subset_Icc (Ioo_subset_Icc_self hξ) hx (uIoc_subset_uIcc ht)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hct : |c t| ≤ Mc := by simpa using hMc 0 (Nat.zero_le q) t ht1
            have hft : |f t| ≤ Mf := by simpa using hMf 0 (Nat.zero_le q) t ht1
            have hut : |u t| ≤ Mf / β := classicalSolution_abs_le hε₁_pos hβ hMf_nn hc_ge
              (fun y hy ↦ by simpa using hMf 0 (Nat.zero_le q) y hy) hu t ht1
            have hcu : |c t * u t - f t| ≤ Mc * (Mf / β) + Mf := by
              have h1 : |c t * u t| ≤ Mc * (Mf / β) := by
                rw [abs_mul]; exact mul_le_mul hct hut (abs_nonneg _) hMc_nn
              linarith [abs_sub (c t * u t) (f t)]
            exact mul_le_mul (hE₀_bd t ht1).2 hcu (abs_nonneg _) (Real.exp_pos _).le
          have h1 : |∫ t in ξ..x, E₀ t * (c t * u t - f t)| ≤
              Real.exp (ε₂_max * Mb / ε₁_0) * (Mc * (Mf / β) + Mf) * |x - ξ| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_of_norm_le_const hpt
          exact h1.trans (mul_le_of_le_one_right (by positivity)
            (abs_le.mpr ⟨by linarith [hx.1, hξ.2], by linarith [hx.2, hξ.1]⟩))
        have h1 : Real.exp (-(ε₂_max * Mb / ε₁_0)) * |iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x| ≤
            ε₁_0⁻¹ * (Real.exp (ε₂_max * Mb / ε₁_0) * (Mc * (Mf / β) + Mf)) := by
          refine (mul_le_mul_of_nonneg_right (hE₀_bd x hx).1 (abs_nonneg _)).trans ?_
          have hEx : |E₀ x| = E₀ x := abs_of_pos (Real.exp_pos _)
          rw [← hEx, ← abs_mul, hval, abs_mul, abs_of_pos (inv_pos.mpr hε₁_pos)]
          exact mul_le_mul (inv_anti₀ hε₁0 hε₁.le) hE_int (abs_nonneg _) (inv_nonneg.mpr hε₁0.le)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ε₂_max * Mb / ε₁_0)).le
        have hL : Real.exp (ε₂_max * Mb / ε₁_0) *
            (Real.exp (-(ε₂_max * Mb / ε₁_0)) * |iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x|) =
            |iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x| := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have hR : Real.exp (ε₂_max * Mb / ε₁_0) *
            (ε₁_0⁻¹ * (Real.exp (ε₂_max * Mb / ε₁_0) * (Mc * (Mf / β) + Mf))) = C1 := by
          have hexp : Real.exp (ε₂_max * Mb / ε₁_0) * Real.exp (ε₂_max * Mb / ε₁_0) =
              Real.exp (2 * ε₂_max * Mb / ε₁_0) := by rw [← Real.exp_add]; congr 1; ring
          simp only [C1]; rw [← hexp]; ring
        exact (show |iteratedDerivWithin 1 u (Icc (0 : ℝ) 1) x| ≤ C1 by linarith).trans
          (le_max_right _ _)
    | succ m' =>
      let Sb := (Finset.range (m' + 1)).sum fun i ↦ (m'.choose i : ℝ) * Mb
      let Sc := (Finset.range (m' + 1)).sum fun i ↦ (m'.choose i : ℝ) * Mc
      let Ck := ε₁_0⁻¹ * (ε₂_max * (Sb * Cm) + Sc * Cm + Mf)
      refine ⟨max Cm Ck, lt_of_lt_of_le hCm_pos (le_max_left _ _),
        fun {ε₁ ε₂ u} hε₁ hε₂ hε₂_le hu k hk x hx ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hCm hε₁ hε₂ hε₂_le hu k (Nat.lt_succ_iff.mp hlt) x hx).trans (le_max_left _ _)
      · have hε₁_pos : 0 < ε₁ := hε₁0.trans hε₁
        have hode := classicalSolution_diff_ode hε₁_pos (by omega : m' ≤ q) hb hc hf hu hx
        set termB := ε₂ * ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) *
          iteratedDerivWithin i b (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin (m' + 1 - i) u (Icc (0 : ℝ) 1) x
        set termC := ∑ i ∈ Finset.range (m' + 1), (m'.choose i : ℝ) *
          iteratedDerivWithin i c (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin (m' - i) u (Icc (0 : ℝ) 1) x
        set termF := iteratedDerivWithin m' f (Icc (0 : ℝ) 1) x
        have hrew : iteratedDerivWithin (m' + 2) u (Icc (0 : ℝ) 1) x =
            ε₁⁻¹ * (termB + termC - termF) := by
          have hne : ε₁ ≠ 0 := hε₁_pos.ne'
          field_simp; linarith
        have hb_s : |termB| ≤ ε₂_max * (Sb * Cm) := by
          rw [abs_mul, abs_of_pos hε₂]
          exact mul_le_mul hε₂_le
            (abs_finset_sum_mul_le (fun _ _ ↦ Nat.cast_nonneg _) hMb_nn
              (fun i hi ↦ hMb i (by omega) x hx)
              (fun i hi ↦ hCm hε₁ hε₂ hε₂_le hu (m' + 1 - i) (by omega) x hx))
            (abs_nonneg _) hε₂m
        have hc_s : |termC| ≤ Sc * Cm :=
          abs_finset_sum_mul_le (fun _ _ ↦ Nat.cast_nonneg _) hMc_nn
            (fun i hi ↦ hMc i (by omega) x hx)
            (fun i hi ↦ hCm hε₁ hε₂ hε₂_le hu (m' - i) (by omega) x hx)
        have htri : |termB + termC - termF| ≤ ε₂_max * (Sb * Cm) + Sc * Cm + Mf := by
          linarith [abs_sub (termB + termC) termF, abs_add_le termB termC,
            hMf m' (by omega) x hx]
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hε₁_pos)]
        exact (mul_le_mul (inv_anti₀ hε₁0 hε₁.le) htri (abs_nonneg _)
          (inv_nonneg.mpr hε₁0.le)).trans (le_max_right _ _)

end Papers.arxiv_2011_05631
