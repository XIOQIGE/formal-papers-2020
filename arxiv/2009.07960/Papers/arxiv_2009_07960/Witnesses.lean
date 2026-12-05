module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_07960.Defs
public import Papers.arxiv_2009_07960.VoltageMapping
public import Papers.arxiv_2009_07960.TravellingWaves
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Travelling-Wave Witnesses and Statement-Discrepancy Counterexamples

This module computes exact closed-form double integrals for the exponential connectivity kernels
and exponential post-synaptic potential `p(t) = exp(-t)` at unit wave speed `c = 1`, constructs
concrete intended-domain `TW_1`, `TW_2`, and Mexican-hat `TW_1` travelling-wave witnesses
satisfying `CouplingHyp`, `IsTravellingWave`, and `IsCoarseTWSolution`, and provides compiling
counterexamples for two source discrepancies on genuine travelling waves.

## Main declarations

- `expSynapticBase`, `expSynapticInner_of_nonpos`, `expSynapticInner_one_of_pos`,
  `expSynapticInner_of_one_lt_of_pos`, `expSynapticBase_of_nonpos`,
  `expSynapticBase_one_of_pos`, `expSynapticBase_of_one_lt_of_pos`, `nuProfile_expKernel_one`:
  closed-form evaluation of the exponential synaptic integrals and travelling-wave profile.
- `tw1Kernel`, `tw1Potential`, `tw1Input`, `tw1Times`, `couplingHyp_tw1`,
  `nuProfile_tw1_eq_one_at_zero`, `nuProfile_tw1_lt_one_of_ne_zero`, `tw1_isCoarseTWSolution`,
  `tw1_isTravellingWave`: purely excitatory single-spike travelling-wave witness (`TW_1`).
- `tw2Kernel`, `tw2Potential`, `tw2Input`, `tw2Times`, `couplingHyp_tw2`,
  `nuProfile_tw2_eq_one_at_zero`, `nuProfile_tw2_eq_one_at_four`, `nuProfile_tw2_lt_one_of_ne`,
  `tw2_isCoarseTWSolution`, `tw2_isTravellingWave`: purely excitatory two-spike travelling-wave
  witness (`TW_2`).
- `mexicanHatKernel`, `mexicanHatPotential`, `mexicanHatInput`, `mexicanHatTimes`,
  `couplingHyp_mexicanHat`, `nuProfile_mexicanHat_eq_one_at_zero`,
  `nuProfile_mexicanHat_lt_one_of_ne_zero`, `mexicanHat_tw1_isCoarseTWSolution`,
  `mexicanHat_tw1_isTravellingWave`: Mexican-hat single-spike travelling-wave witness.
- `erratum_sigXi_counterexample`, `erratum_m1_compat_sign_counterexample`: counterexamples to
  the printed synaptic profile identity (eq. (3.11)) and the printed single-spike compatibility
  sign in `arXiv:2009.07960v2`, evaluated on the genuine travelling wave `tw1_isTravellingWave`.
-/

public section

namespace Papers.arxiv_2009_07960

open Filter MeasureTheory Set Topology

/-! ### Exact closed-form exponential integrals for `p(t) = exp(-t)` and `c = 1` -/

/-- Base synaptic double integral `∫_{-∞}^ξ exp(z - ξ) ∫_0^∞ exp(-b |y - z|) exp(-y) dy dz`
for an exponential connectivity term with decay rate `b` at unit wave speed `c = 1`. -/
noncomputable def expSynapticBase (b ξ : ℝ) : ℝ :=
  ∫ z in Set.Iic ξ, Real.exp (z - ξ) *
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y)

/-- Definitional unfolding lemma for `expSynapticBase`. -/
lemma expSynapticBase_def (b ξ : ℝ) :
    expSynapticBase b ξ =
      ∫ z in Set.Iic ξ, Real.exp (z - ξ) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) := by
  unfold expSynapticBase; rfl

private lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Ioi a) volume := by
  simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a

private lemma integrableOn_exp_inner {b : ℝ} (hb : 0 < b) (z : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-b * |y - z|) * Real.exp (-y))
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_neg_Ioi 0).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  have hle : Real.exp (-b * |y - z|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (y - z)])
  nlinarith [Real.exp_pos (-y)]

private lemma integral_exp_inner_Ioi_of_le {b z a : ℝ} (hb : 0 < b) (hza : z ≤ a) :
    ∫ y in Set.Ioi a, Real.exp (-b * |y - z|) * Real.exp (-y) =
      Real.exp (b * z - (b + 1) * a) / (b + 1) := by
  have hcongr : ∫ y in Set.Ioi a, Real.exp (-b * |y - z|) * Real.exp (-y) =
      ∫ y in Set.Ioi a, Real.exp (b * z) * Real.exp (-(b + 1) * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hy]), ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (by linarith : -(b + 1) < 0) a,
    neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]
  congr 2; ring

/-- Exact inner synaptic integral for decay rate `b > 0` and nonpositive shift `z ≤ 0`. -/
theorem expSynapticInner_of_nonpos {b z : ℝ} (hb : 0 < b) (hz : z ≤ 0) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) =
      Real.exp (b * z) / (b + 1) := by
  rw [integral_exp_inner_Ioi_of_le hb hz]; simp

private lemma expSynapticInner_eq_add_tail {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) =
      (∫ y in Set.Ioc (0 : ℝ) z, Real.exp (-b * |y - z|) * Real.exp (-y)) +
        Real.exp (-z) / (b + 1) := by
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) z) (Set.Ioi z) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hint := integrableOn_exp_inner hb z
  rw [← Set.Ioc_union_Ioi_eq_Ioi hz.le,
    setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hz.le)),
    integral_exp_inner_Ioi_of_le hb le_rfl]
  congr 3; ring

/-- Exact inner synaptic integral for unit decay rate `b = 1` and positive shift `z > 0`. -/
theorem expSynapticInner_one_of_pos {z : ℝ} (hz : 0 < z) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-1 * |y - z|) * Real.exp (-y) =
      (z + 1 / 2) * Real.exp (-z) := by
  rw [expSynapticInner_eq_add_tail zero_lt_one hz]
  have hleft : ∫ y in Set.Ioc (0 : ℝ) z, Real.exp (-1 * |y - z|) * Real.exp (-y) =
      ∫ _ in Set.Ioc (0 : ℝ) z, Real.exp (-z) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), ← Real.exp_add]; congr 1; ring
  rw [hleft, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Exact inner synaptic integral for decay rate `b > 1` and positive shift `z > 0`. -/
theorem expSynapticInner_of_one_lt_of_pos {b z : ℝ} (hb : 1 < b) (hz : 0 < z) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) =
      (2 * b / (b ^ 2 - 1)) * Real.exp (-z) - Real.exp (-b * z) / (b - 1) := by
  have hb0 : 0 < b := by linarith
  have hb1 : b - 1 ≠ 0 := by linarith
  have hb2 : b + 1 ≠ 0 := by linarith
  have hsq : b ^ 2 - 1 ≠ 0 := by nlinarith
  rw [expSynapticInner_eq_add_tail hb0 hz]
  have hleft : ∫ y in Set.Ioc (0 : ℝ) z, Real.exp (-b * |y - z|) * Real.exp (-y) =
      (Real.exp (-z) - Real.exp (-b * z)) / (b - 1) := by
    have hcongr : ∫ y in Set.Ioc (0 : ℝ) z, Real.exp (-b * |y - z|) * Real.exp (-y) =
        ∫ y in Set.Ioc (0 : ℝ) z, Real.exp (-b * z) * Real.exp ((b - 1) * y) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hcongr, ← intervalIntegral.integral_of_le hz.le]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-b * z) * (Real.exp ((b - 1) * t) / (b - 1)))
          (Real.exp (-b * z) * Real.exp ((b - 1) * y)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (b - 1) * t) (b - 1) y := by
        simpa using (hasDerivAt_id y).const_mul (b - 1)
      convert (h1.exp.div_const (b - 1)).const_mul (Real.exp (-b * z)) using 1
      field_simp [hb1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 z)]
    have hexp : Real.exp (-b * z) * Real.exp ((b - 1) * z) = Real.exp (-z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_zero, Real.exp_zero, mul_div_assoc', hexp]; ring
  rw [hleft]; field_simp [hb1, hb2, hsq]; ring

private lemma integrableOn_expSynapticBase_outer {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (z - ξ) *
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y))
      (Set.Iic ξ) volume := by
  have hmeas_prod : Measurable (Function.uncurry
      fun z y : ℝ ↦ Real.exp (-b * |y - z|) * Real.exp (-y)) :=
    (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ Real.exp (-b * |q.2 - q.1|) * Real.exp (-q.2)))
      |>.measurable
  have hsm : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (z - ξ) *
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y))
      (volume.restrict (Set.Iic ξ)) :=
    (continuous_id.sub continuous_const).rexp.aestronglyMeasurable.mul
      (hmeas_prod.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Ioi (0 : ℝ)))).aestronglyMeasurable
  have hexp_int : IntegrableOn (fun z : ℝ ↦ Real.exp (z - ξ)) (Set.Iic ξ) volume := by
    refine ((integrableOn_exp_mul_Iic zero_lt_one ξ).const_mul (Real.exp (-ξ))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  refine hexp_int.mono' hsm (Filter.Eventually.of_forall fun z ↦ ?_)
  have hbound : |∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y)| ≤ 1 := by
    have hle : ‖∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y)‖ ≤
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) := by
      refine norm_integral_le_of_norm_le (integrableOn_exp_neg_Ioi 0)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      have h1 : Real.exp (-b * |y - z|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (y - z)])
      nlinarith [Real.exp_pos (-y)]
    have hval : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) = 1 := by
      simpa [neg_one_mul] using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    rwa [Real.norm_eq_abs, hval] at hle
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [Real.exp_pos (z - ξ)]

/-- Exact closed-form evaluation of `expSynapticBase b ξ` for `b > 0` and `ξ ≤ 0`. -/
theorem expSynapticBase_of_nonpos {b ξ : ℝ} (hb : 0 < b) (hξ : ξ ≤ 0) :
    expSynapticBase b ξ = Real.exp (b * ξ) / (b + 1) ^ 2 := by
  rw [expSynapticBase_def]
  have hcongr : ∫ z in Set.Iic ξ, Real.exp (z - ξ) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) =
      ∫ z in Set.Iic ξ, (Real.exp (-ξ) / (b + 1)) * Real.exp ((b + 1) * z) := by
    refine setIntegral_congr_fun measurableSet_Iic fun z hz ↦ ?_
    rw [expSynapticInner_of_nonpos hb (le_trans hz hξ), mul_div_assoc', div_mul_eq_mul_div,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hcongr, integral_const_mul, integral_exp_mul_Iic (by linarith : 0 < b + 1) ξ,
    div_mul_div_comm, ← sq, ← Real.exp_add]
  congr 2; ring

private lemma expSynapticBase_eq_add_Ioc {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    expSynapticBase b ξ = Real.exp (-ξ) / (b + 1) ^ 2 +
      ∫ z in Set.Ioc (0 : ℝ) ξ, Real.exp (z - ξ) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) := by
  rw [expSynapticBase_def]
  have hint := integrableOn_expSynapticBase_outer hb ξ
  rw [← Set.Iic_union_Ioc_eq_Iic hξ.le,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint.mono_set (Set.Iic_subset_Iic.mpr hξ.le))
      (hint.mono_set Set.Ioc_subset_Iic_self)]
  congr 1
  have hcongr : ∫ z in Set.Iic (0 : ℝ), Real.exp (z - ξ) *
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) =
      ∫ z in Set.Iic (0 : ℝ), Real.exp (-ξ) * (Real.exp (z - 0) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y)) := by
    refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hcongr, integral_const_mul, ← expSynapticBase_def, expSynapticBase_of_nonpos hb le_rfl]
  simp [div_eq_mul_inv]

/-- Exact closed-form evaluation of `expSynapticBase 1 ξ` for `ξ > 0`. -/
theorem expSynapticBase_one_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    expSynapticBase 1 ξ = Real.exp (-ξ) * (1 + 2 * ξ + 2 * ξ ^ 2) / 4 := by
  rw [expSynapticBase_eq_add_Ioc zero_lt_one hξ]
  have hcongr : ∫ z in Set.Ioc (0 : ℝ) ξ, Real.exp (z - ξ) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-1 * |y - z|) * Real.exp (-y) =
      ∫ z in Set.Ioc (0 : ℝ) ξ, Real.exp (-ξ) * (z + 1 / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [expSynapticInner_one_of_pos hz.1]
    have hexp : Real.exp (z - ξ) * Real.exp (-z) = Real.exp (-ξ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [hcongr, ← intervalIntegral.integral_of_le hξ.le]
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) ξ,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-ξ) * (t ^ 2 / 2 + t / 2))
        (Real.exp (-ξ) * (z + 1 / 2)) z := fun z _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z z := by
      convert (hasDerivAt_pow 2 z).div_const 2 using 1; ring
    exact (hsq.add (by simpa using (hasDerivAt_id z).div_const 2)).const_mul (Real.exp (-ξ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 ξ)]
  ring

/-- Exact closed-form evaluation of `expSynapticBase b ξ` for `b > 1` and `ξ > 0`. -/
theorem expSynapticBase_of_one_lt_of_pos {b ξ : ℝ} (hb : 1 < b) (hξ : 0 < ξ) :
    expSynapticBase b ξ = Real.exp (-ξ) *
      (1 / (b + 1) ^ 2 + (2 * b / (b ^ 2 - 1)) * ξ -
        (1 - Real.exp (-(b - 1) * ξ)) / (b - 1) ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hb1 : b - 1 ≠ 0 := by linarith
  rw [expSynapticBase_eq_add_Ioc hb0 hξ]
  have hcongr : ∫ z in Set.Ioc (0 : ℝ) ξ, Real.exp (z - ξ) *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b * |y - z|) * Real.exp (-y) =
      ∫ z in Set.Ioc (0 : ℝ) ξ, Real.exp (-ξ) *
        (2 * b / (b ^ 2 - 1) - Real.exp (-(b - 1) * z) / (b - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [expSynapticInner_of_one_lt_of_pos hb hz.1]
    have hexp1 : Real.exp (z - ξ) * Real.exp (-z) = Real.exp (-ξ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (z - ξ) * Real.exp (-b * z) =
        Real.exp (-ξ) * Real.exp (-(b - 1) * z) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (z - ξ)), mul_assoc, hexp1, mul_div_assoc',
      hexp2]
    ring
  rw [hcongr, ← intervalIntegral.integral_of_le hξ.le]
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) ξ,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-ξ) *
          ((2 * b / (b ^ 2 - 1)) * t + Real.exp (-(b - 1) * t) / (b - 1) ^ 2))
        (Real.exp (-ξ) * (2 * b / (b ^ 2 - 1) - Real.exp (-(b - 1) * z) / (b - 1))) z := by
    intro z _
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * b / (b ^ 2 - 1)) * t) (2 * b / (b ^ 2 - 1)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * b / (b ^ 2 - 1))
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b - 1) * t) / (b - 1) ^ 2)
        (-(Real.exp (-(b - 1) * z) / (b - 1))) z := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(b - 1) * t) (-(b - 1)) z := by
        simpa using (hasDerivAt_id z).const_mul (-(b - 1))
      convert h1.exp.div_const ((b - 1) ^ 2) using 1
      field_simp [hb1]
    convert (hlin.add hexp).const_mul (Real.exp (-ξ)) using 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 ξ)]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integral_Iic_sub_right (ξ a : ℝ) (f : ℝ → ℝ) :
    ∫ z in Set.Iic ξ, f (z - a) = ∫ z in Set.Iic (ξ - a), f z := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← MeasureTheory.integral_add_right_eq_self ((Set.Iic (ξ - a)).indicator f) (-a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hmem : z ∈ Set.Iic ξ ↔ z + -a ∈ Set.Iic (ξ - a) := by
    simp only [Set.mem_Iic]; constructor <;> intro h <;> linarith
  by_cases hz : z ∈ Set.Iic ξ
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz), sub_eq_add_neg]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mpr hz)]

/-- Decomposition of the travelling-wave profile `nuProfile` for a bi-exponential connectivity
kernel `expKernel a₁ b₁ a₂ b₂` and unit-rate exponential potential `expPostSynaptic 1` at speed
`c = 1` in terms of `expSynapticBase`. -/
theorem nuProfile_expKernel_one {m : ℕ} {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (I : ℝ) (T : Fin m → ℝ) (ξ : ℝ) :
    nuProfile (expKernel a₁ b₁ a₂ b₂) (expPostSynaptic 1) I 1 T ξ =
      I - ∑ j : Fin m, Real.exp (-(ξ - T j)) * heaviside (ξ - T j) +
        ∑ j : Fin m, (a₁ * expSynapticBase b₁ (ξ - T j) - a₂ * expSynapticBase b₂ (ξ - T j)) := by
  rw [nuProfile_def]
  simp only [one_mul, div_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hshift :
      ∫ z in Set.Iic ξ, Real.exp (z - ξ) *
        ∫ y in Set.Ioi (0 : ℝ), expKernel a₁ b₁ a₂ b₂ (y - z + T j) * expPostSynaptic 1 y =
      ∫ z in Set.Iic (ξ - T j), Real.exp (z - (ξ - T j)) *
        ∫ y in Set.Ioi (0 : ℝ), expKernel a₁ b₁ a₂ b₂ (y - z) * expPostSynaptic 1 y := by
    rw [setIntegral_congr_fun measurableSet_Iic fun z _ ↦ show Real.exp (z - ξ) *
          ∫ y in Set.Ioi (0 : ℝ), expKernel a₁ b₁ a₂ b₂ (y - z + T j) * expPostSynaptic 1 y =
          Real.exp ((z - T j) - (ξ - T j)) *
            ∫ y in Set.Ioi (0 : ℝ),
              expKernel a₁ b₁ a₂ b₂ (y - (z - T j)) * expPostSynaptic 1 y by
        rw [show (z - T j) - (ξ - T j) = z - ξ by ring]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          rw [show y - (z - T j) = y - z + T j by ring]]
    exact integral_Iic_sub_right ξ (T j) fun z ↦ Real.exp (z - (ξ - T j)) *
      ∫ y in Set.Ioi (0 : ℝ), expKernel a₁ b₁ a₂ b₂ (y - z) * expPostSynaptic 1 y
  have hinner : ∀ z : ℝ,
      ∫ y in Set.Ioi (0 : ℝ), expKernel a₁ b₁ a₂ b₂ (y - z) * expPostSynaptic 1 y =
        a₁ * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-b₁ * |y - z|) * Real.exp (-y)) -
        a₂ * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-b₂ * |y - z|) * Real.exp (-y)) := fun z ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ show
          expKernel a₁ b₁ a₂ b₂ (y - z) * expPostSynaptic 1 y =
          a₁ * (Real.exp (-b₁ * |y - z|) * Real.exp (-y)) -
            a₂ * (Real.exp (-b₂ * |y - z|) * Real.exp (-y)) by
        rw [expKernel_def, expPostSynaptic_def, neg_one_mul]; ring,
      integral_sub ((integrableOn_exp_inner hb₁ z).const_mul a₁)
        ((integrableOn_exp_inner hb₂ z).const_mul a₂),
      integral_const_mul, integral_const_mul]
  rw [hshift, setIntegral_congr_fun measurableSet_Iic fun z _ ↦ show
        Real.exp (z - (ξ - T j)) *
          ∫ y in Set.Ioi (0 : ℝ), expKernel a₁ b₁ a₂ b₂ (y - z) * expPostSynaptic 1 y =
        a₁ * (Real.exp (z - (ξ - T j)) *
            ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b₁ * |y - z|) * Real.exp (-y)) -
          a₂ * (Real.exp (z - (ξ - T j)) *
            ∫ y in Set.Ioi (0 : ℝ), Real.exp (-b₂ * |y - z|) * Real.exp (-y)) by
      rw [hinner z]; ring,
    integral_sub ((integrableOn_expSynapticBase_outer hb₁ (ξ - T j)).const_mul a₁)
      ((integrableOn_expSynapticBase_outer hb₂ (ξ - T j)).const_mul a₂),
    integral_const_mul, integral_const_mul, ← expSynapticBase_def, ← expSynapticBase_def]

private lemma isCoarseTWSolution_single_zero {w p : ℝ → ℝ} {η I : ℝ}
    (h : CouplingHyp w p η) {T : Fin 1 → ℝ} (hT0 : T ⟨0, by omega⟩ = 0)
    (h0 : nuProfile w p I 1 T 0 = 1) (hlt : ∀ {ξ : ℝ}, ξ ≠ 0 → nuProfile w p I 1 T ξ < 1) :
    IsCoarseTWSolution w p I (by omega) 1 T := by
  rw [isCoarseTWSolution_iff]
  refine ⟨zero_lt_one, fun i j hij ↦ (lt_irrefl i (Subsingleton.elim i j ▸ hij)).elim, hT0, ?_, ?_⟩
  · intro i
    fin_cases i
    rw [hT0, mul_zero]
    exact (nuProfile_tendsto_left_one_iff h I zero_lt_one T 0).mpr h0
  · intro ξ hne
    have hξ := hne ⟨0, by omega⟩
    rw [hT0, mul_zero] at hξ
    exact hlt hξ

/-! ### Concrete intended-domain single-spike (`TW_1`) witness -/

/-- Purely excitatory connectivity kernel `w(x) = (1 / 5) exp(-|x|)` for `TW_1`. -/
noncomputable def tw1Kernel : ℝ → ℝ := expKernel (1 / 5) 1 0 1

/-- Definitional unfolding lemma for `tw1Kernel`. -/
lemma tw1Kernel_def : tw1Kernel = expKernel (1 / 5) 1 0 1 := by unfold tw1Kernel; rfl

/-- Exponential post-synaptic potential `p(t) = exp(-t)` for `TW_1`. -/
noncomputable def tw1Potential : ℝ → ℝ := expPostSynaptic 1

/-- Definitional unfolding lemma for `tw1Potential`. -/
lemma tw1Potential_def : tw1Potential = expPostSynaptic 1 := by unfold tw1Potential; rfl

/-- Constant external drive `I = 19 / 20` for `TW_1`. -/
noncomputable def tw1Input : ℝ := 19 / 20

/-- Definitional unfolding lemma for `tw1Input`. -/
lemma tw1Input_def : tw1Input = 19 / 20 := by unfold tw1Input; rfl

/-- Single-spike threshold offset vector `T = ![0]`. -/
noncomputable def tw1Times : Fin 1 → ℝ := ![0]

/-- Definitional unfolding lemma for `tw1Times`. -/
lemma tw1Times_def : tw1Times = ![0] := by unfold tw1Times; rfl

/-- The single-spike witness kernel and potential satisfy `CouplingHyp` with `η = 1 / 2`. -/
theorem couplingHyp_tw1 : CouplingHyp tw1Kernel tw1Potential (1 / 2) := by
  rw [tw1Kernel_def, tw1Potential_def]
  exact couplingHyp_expKernel_expPostSynaptic
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma nuProfile_tw1_eq (ξ : ℝ) :
    nuProfile tw1Kernel tw1Potential tw1Input 1 tw1Times ξ =
      19 / 20 - Real.exp (-ξ) * heaviside ξ + (1 / 5) * expSynapticBase 1 ξ := by
  rw [tw1Kernel_def, tw1Potential_def, tw1Input_def,
    nuProfile_expKernel_one zero_lt_one zero_lt_one, Fin.sum_univ_one, Fin.sum_univ_one,
    tw1Times_def]
  simp

/-- The single-spike witness wave profile attains threshold `1` at `ξ = 0`. -/
theorem nuProfile_tw1_eq_one_at_zero :
    nuProfile tw1Kernel tw1Potential tw1Input 1 tw1Times 0 = 1 := by
  rw [nuProfile_tw1_eq, heaviside_zero, expSynapticBase_of_nonpos zero_lt_one le_rfl]
  norm_num

/-- The single-spike witness wave profile stays strictly below threshold `1` for all `ξ ≠ 0`. -/
theorem nuProfile_tw1_lt_one_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    nuProfile tw1Kernel tw1Potential tw1Input 1 tw1Times ξ < 1 := by
  rw [nuProfile_tw1_eq]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [heaviside_of_nonpos hneg.le, expSynapticBase_of_nonpos zero_lt_one hneg.le]
    have hexp : Real.exp ξ < 1 := Real.exp_lt_one_iff.mpr hneg
    simp only [mul_zero, sub_zero, one_mul]; linarith
  · rw [heaviside_of_pos hpos, expSynapticBase_one_of_pos hpos]
    have hpoly : 1 + ξ + ξ ^ 2 / 2 + ξ ^ 3 / 6 + ξ ^ 4 / 24 ≤ Real.exp ξ := by
      have hsum := Real.sum_le_exp_of_nonneg hpos.le 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    have hlt : 2 * ξ ^ 2 + 2 * ξ - 19 < Real.exp ξ := by
      nlinarith [sq_nonneg (ξ ^ 2 + 2 * ξ - 20)]
    have hmul : Real.exp (-ξ) * (2 * ξ ^ 2 + 2 * ξ - 19) < 1 := by
      have hprod := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-ξ))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
    linarith

/-- The single-spike witness solves the phase-fixed coarse travelling-wave problem. -/
theorem tw1_isCoarseTWSolution :
    IsCoarseTWSolution tw1Kernel tw1Potential tw1Input (by omega) 1 tw1Times :=
  isCoarseTWSolution_single_zero couplingHyp_tw1 (by simp [tw1Times_def])
    nuProfile_tw1_eq_one_at_zero nuProfile_tw1_lt_one_of_ne_zero

/-- The single-spike witness defines a genuine `TW_1` travelling wave. -/
theorem tw1_isTravellingWave :
    IsTravellingWave tw1Kernel tw1Potential tw1Input 1 tw1Times
      (voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)) :=
  ((isCoarseTWSolution_iff_isTravellingWave_phaseZero couplingHyp_tw1 tw1Input (by omega) 1
    tw1Times).mp tw1_isCoarseTWSolution).2

/-! ### Concrete intended-domain two-spike (`TW_2`) witness -/

/-- Purely excitatory connectivity kernel `w(x) = (1 / 10) exp(-|x|)` for `TW_2`. -/
noncomputable def tw2Kernel : ℝ → ℝ := expKernel (1 / 10) 1 0 1

/-- Definitional unfolding lemma for `tw2Kernel`. -/
lemma tw2Kernel_def : tw2Kernel = expKernel (1 / 10) 1 0 1 := by unfold tw2Kernel; rfl

/-- Exponential post-synaptic potential `p(t) = exp(-t)` for `TW_2`. -/
noncomputable def tw2Potential : ℝ → ℝ := expPostSynaptic 1

/-- Definitional unfolding lemma for `tw2Potential`. -/
lemma tw2Potential_def : tw2Potential = expPostSynaptic 1 := by unfold tw2Potential; rfl

/-- Constant external drive `I = 1 - (1 + exp(-4)) / 40` for `TW_2`. -/
noncomputable def tw2Input : ℝ := 1 - (1 + Real.exp (-4)) / 40

/-- Definitional unfolding lemma for `tw2Input`. -/
lemma tw2Input_def : tw2Input = 1 - (1 + Real.exp (-4)) / 40 := by unfold tw2Input; rfl

/-- Two-spike threshold offset vector `T = ![0, 4]`. -/
noncomputable def tw2Times : Fin 2 → ℝ := ![0, 4]

/-- Definitional unfolding lemma for `tw2Times`. -/
lemma tw2Times_def : tw2Times = ![0, 4] := by unfold tw2Times; rfl

/-- The two-spike witness kernel and potential satisfy `CouplingHyp` with `η = 1 / 2`. -/
theorem couplingHyp_tw2 : CouplingHyp tw2Kernel tw2Potential (1 / 2) := by
  rw [tw2Kernel_def, tw2Potential_def]
  exact couplingHyp_expKernel_expPostSynaptic
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma nuProfile_tw2_eq (ξ : ℝ) :
    nuProfile tw2Kernel tw2Potential tw2Input 1 tw2Times ξ =
      1 - (1 + Real.exp (-4)) / 40 -
        (Real.exp (-ξ) * heaviside ξ + Real.exp (-(ξ - 4)) * heaviside (ξ - 4)) +
        ((1 / 10) * expSynapticBase 1 ξ + (1 / 10) * expSynapticBase 1 (ξ - 4)) := by
  rw [tw2Kernel_def, tw2Potential_def, tw2Input_def,
    nuProfile_expKernel_one zero_lt_one zero_lt_one, Fin.sum_univ_two, Fin.sum_univ_two,
    tw2Times_def]
  simp

/-- The two-spike witness wave profile attains threshold `1` at `ξ = 0`. -/
theorem nuProfile_tw2_eq_one_at_zero :
    nuProfile tw2Kernel tw2Potential tw2Input 1 tw2Times 0 = 1 := by
  rw [nuProfile_tw2_eq, heaviside_zero, heaviside_of_nonpos (by norm_num),
    expSynapticBase_of_nonpos zero_lt_one le_rfl,
    expSynapticBase_of_nonpos zero_lt_one (by norm_num)]
  norm_num; ring

/-- The two-spike witness wave profile attains threshold `1` at `ξ = 4`. -/
theorem nuProfile_tw2_eq_one_at_four :
    nuProfile tw2Kernel tw2Potential tw2Input 1 tw2Times 4 = 1 := by
  rw [nuProfile_tw2_eq, heaviside_of_pos (by norm_num), sub_self, heaviside_zero,
    expSynapticBase_one_of_pos (by norm_num), expSynapticBase_of_nonpos zero_lt_one le_rfl]
  norm_num; ring

private lemma exp_neg_four_lt : Real.exp (-4 : ℝ) < 1 / 50 := by
  have h50 : (50 : ℝ) < Real.exp 4 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)

/-- The two-spike witness wave profile stays strictly below threshold `1` off `{0, 4}`. -/
theorem nuProfile_tw2_lt_one_of_ne {ξ : ℝ} (h0 : ξ ≠ 0) (h4 : ξ ≠ 4) :
    nuProfile tw2Kernel tw2Potential tw2Input 1 tw2Times ξ < 1 := by
  rw [nuProfile_tw2_eq]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · rw [heaviside_of_nonpos hneg.le, heaviside_of_nonpos (by linarith),
      expSynapticBase_of_nonpos zero_lt_one hneg.le,
      expSynapticBase_of_nonpos zero_lt_one (by linarith)]
    have hexp_split : Real.exp (1 * (ξ - 4)) = Real.exp ξ * Real.exp (-4) := by
      rw [one_mul, sub_eq_add_neg, Real.exp_add]
    rw [one_mul, hexp_split]
    have hlt1 : Real.exp ξ < 1 := Real.exp_lt_one_iff.mpr hneg
    have hpos_c : 0 < 1 + Real.exp (-4) := by linarith [Real.exp_pos (-4 : ℝ)]
    nlinarith
  · rcases lt_or_gt_of_ne h4 with hmid | hgt
    · rw [heaviside_of_pos hpos, heaviside_of_nonpos (by linarith),
        expSynapticBase_one_of_pos hpos, expSynapticBase_of_nonpos zero_lt_one (by linarith)]
      let g : ℝ → ℝ := fun x ↦ 1 - (1 + Real.exp (-4)) / 40 +
        Real.exp (-x) * (2 * x ^ 2 + 2 * x - 39) / 40 + Real.exp (x - 4) / 40
      have hderiv : ∀ x : ℝ, HasDerivAt g
          (Real.exp (-x) * (-2 * x ^ 2 + 2 * x + 41) / 40 + Real.exp (x - 4) / 40) x := by
        intro x
        have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        have hp : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + 2 * t - 39) (4 * x + 2) x := by
          have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
            convert (hasDerivAt_pow 2 x).const_mul 2 using 1; ring
          have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
            simpa using (hasDerivAt_id x).const_mul 2
          exact (h1.add h2).sub_const 39
        have he2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 4)) (Real.exp (x - 4)) x := by
          simpa using ((hasDerivAt_id x).sub_const 4).exp
        convert (((he1.mul hp).div_const 40).const_add (1 - (1 + Real.exp (-4)) / 40)).add
          (he2.div_const 40) using 1; ring
      have hmono : StrictMonoOn g (Set.Icc (0 : ℝ) 4) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 4) (by fun_prop : Continuous g).continuousOn
          fun x hx ↦ ?_
        rw [interior_Icc] at hx; rw [(hderiv x).deriv]
        have hpoly : 0 < -2 * x ^ 2 + 2 * x + 41 := by nlinarith [hx.1, hx.2]
        have h1 : 0 < Real.exp (-x) * (-2 * x ^ 2 + 2 * x + 41) / 40 := by positivity
        have h2 : 0 < Real.exp (x - 4) / 40 := by positivity
        linarith
      have hlt_g : g ξ < g 4 := hmono ⟨hpos.le, hmid.le⟩ ⟨by norm_num, le_rfl⟩ hmid
      have hg4 : g 4 = 1 := by dsimp only [g]; norm_num; ring
      have hgξ : 1 - (1 + Real.exp (-4)) / 40 - (Real.exp (-ξ) * 1 + Real.exp (-(ξ - 4)) * 0) +
          (1 / 10 * (Real.exp (-ξ) * (1 + 2 * ξ + 2 * ξ ^ 2) / 4) +
            1 / 10 * (Real.exp (1 * (ξ - 4)) / (1 + 1) ^ 2)) = g ξ := by
        dsimp only [g]; rw [one_mul]; ring
      rw [hgξ, ← hg4]; exact hlt_g
    · set u : ℝ := ξ - 4
      have hu : 0 < u := by linarith
      have hξ_eq : ξ = u + 4 := by linarith
      rw [heaviside_of_pos hpos, heaviside_of_pos hu,
        expSynapticBase_one_of_pos hpos, expSynapticBase_one_of_pos hu]
      have hexp_u4 : Real.exp (-ξ) = Real.exp (-4) * Real.exp (-u) := by
        rw [hξ_eq, ← Real.exp_add]; congr 1; ring
      have hpoly_u : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu.le 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
      have hbound_lhs : Real.exp (-4) * (2 * u ^ 2 + 18 * u + 1) + (2 * u ^ 2 + 2 * u - 39) <
          Real.exp u := by
        have h1 := mul_lt_mul_of_pos_right exp_neg_four_lt
          (by nlinarith : 0 < 2 * u ^ 2 + 18 * u + 1)
        nlinarith [sq_nonneg (u ^ 2 + 2 * u - 22)]
      have hmul : Real.exp (-u) *
          (Real.exp (-4) * (2 * u ^ 2 + 18 * u + 1) + (2 * u ^ 2 + 2 * u - 39)) <
          1 + Real.exp (-4) := by
        have h1 := mul_lt_mul_of_pos_left hbound_lhs (Real.exp_pos (-u))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
        linarith [Real.exp_pos (-4 : ℝ)]
      rw [hexp_u4, hξ_eq]; linarith

/-- The two-spike witness solves the phase-fixed coarse travelling-wave problem. -/
theorem tw2_isCoarseTWSolution :
    IsCoarseTWSolution tw2Kernel tw2Potential tw2Input (by omega) 1 tw2Times := by
  have hT0 : tw2Times ⟨0, by omega⟩ = 0 := by simp [tw2Times_def]
  have hT1 : tw2Times ⟨1, by omega⟩ = 4 := by simp [tw2Times_def]
  rw [isCoarseTWSolution_iff]
  refine ⟨zero_lt_one, ?_, hT0, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [tw2Times_def]
  · intro i
    fin_cases i
    · rw [hT0, mul_zero]
      exact (nuProfile_tendsto_left_one_iff couplingHyp_tw2 tw2Input zero_lt_one tw2Times 0).mpr
        nuProfile_tw2_eq_one_at_zero
    · rw [hT1, one_mul]
      exact (nuProfile_tendsto_left_one_iff couplingHyp_tw2 tw2Input zero_lt_one tw2Times 4).mpr
        nuProfile_tw2_eq_one_at_four
  · intro ξ hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    rw [hT0, mul_zero] at h0; rw [hT1, one_mul] at h1
    exact nuProfile_tw2_lt_one_of_ne h0 h1

/-- The two-spike witness defines a genuine `TW_2` travelling wave. -/
theorem tw2_isTravellingWave :
    IsTravellingWave tw2Kernel tw2Potential tw2Input 1 tw2Times
      (voltageMapping tw2Kernel tw2Potential tw2Input (twFiringFun 1 tw2Times)) :=
  ((isCoarseTWSolution_iff_isTravellingWave_phaseZero couplingHyp_tw2 tw2Input (by omega) 1
    tw2Times).mp tw2_isCoarseTWSolution).2

/-! ### Concrete intended-domain Mexican-hat `TW_1` witness -/

/-- Mexican-hat connectivity kernel `w(x) = (3 / 20) exp(-4 |x|) - (2 / 25) exp(-3 |x|)`. -/
noncomputable def mexicanHatKernel : ℝ → ℝ := expKernel (3 / 20) 4 (2 / 25) 3

/-- Definitional unfolding lemma for `mexicanHatKernel`. -/
lemma mexicanHatKernel_def : mexicanHatKernel = expKernel (3 / 20) 4 (2 / 25) 3 := by
  unfold mexicanHatKernel; rfl

/-- Exponential post-synaptic potential `p(t) = exp(-t)` for the Mexican-hat witness. -/
noncomputable def mexicanHatPotential : ℝ → ℝ := expPostSynaptic 1

/-- Definitional unfolding lemma for `mexicanHatPotential`. -/
lemma mexicanHatPotential_def : mexicanHatPotential = expPostSynaptic 1 := by
  unfold mexicanHatPotential; rfl

/-- Constant external drive `I = 999 / 1000` for the Mexican-hat witness. -/
noncomputable def mexicanHatInput : ℝ := 999 / 1000

/-- Definitional unfolding lemma for `mexicanHatInput`. -/
lemma mexicanHatInput_def : mexicanHatInput = 999 / 1000 := by unfold mexicanHatInput; rfl

/-- Single-spike threshold offset vector `T = ![0]` for the Mexican-hat witness. -/
noncomputable def mexicanHatTimes : Fin 1 → ℝ := ![0]

/-- Definitional unfolding lemma for `mexicanHatTimes`. -/
lemma mexicanHatTimes_def : mexicanHatTimes = ![0] := by unfold mexicanHatTimes; rfl

/-- The Mexican-hat kernel and potential satisfy `CouplingHyp` with `η = 29 / 10`. -/
theorem couplingHyp_mexicanHat : CouplingHyp mexicanHatKernel mexicanHatPotential (29 / 10) := by
  rw [mexicanHatKernel_def, mexicanHatPotential_def]
  exact couplingHyp_expKernel_expPostSynaptic
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma nuProfile_mexicanHat_eq (ξ : ℝ) :
    nuProfile mexicanHatKernel mexicanHatPotential mexicanHatInput 1 mexicanHatTimes ξ =
      999 / 1000 - Real.exp (-ξ) * heaviside ξ +
        ((3 / 20) * expSynapticBase 4 ξ - (2 / 25) * expSynapticBase 3 ξ) := by
  rw [mexicanHatKernel_def, mexicanHatPotential_def, mexicanHatInput_def,
    nuProfile_expKernel_one (by norm_num) (by norm_num), Fin.sum_univ_one, Fin.sum_univ_one,
    mexicanHatTimes_def]
  simp

/-- The Mexican-hat single-spike wave profile attains threshold `1` at `ξ = 0`. -/
theorem nuProfile_mexicanHat_eq_one_at_zero :
    nuProfile mexicanHatKernel mexicanHatPotential mexicanHatInput 1 mexicanHatTimes 0 = 1 := by
  rw [nuProfile_mexicanHat_eq, heaviside_zero,
    expSynapticBase_of_nonpos (by norm_num) le_rfl,
    expSynapticBase_of_nonpos (by norm_num) le_rfl]
  norm_num

/-- The Mexican-hat single-spike wave profile stays strictly below threshold `1` for `ξ ≠ 0`. -/
theorem nuProfile_mexicanHat_lt_one_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    nuProfile mexicanHatKernel mexicanHatPotential mexicanHatInput 1 mexicanHatTimes ξ < 1 := by
  rw [nuProfile_mexicanHat_eq]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [heaviside_of_nonpos hneg.le,
      expSynapticBase_of_nonpos (by norm_num) hneg.le,
      expSynapticBase_of_nonpos (by norm_num) hneg.le]
    set t : ℝ := Real.exp ξ with ht_def
    have ht0 : 0 < t := Real.exp_pos ξ
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr hneg
    have ht4 : Real.exp (4 * ξ) = t ^ 4 := by rw [ht_def, ← Real.exp_nat_mul]; norm_num
    have ht3 : Real.exp (3 * ξ) = t ^ 3 := by rw [ht_def, ← Real.exp_nat_mul]; norm_num
    rw [ht4, ht3]
    have hpos_poly : 0 < 6 * t ^ 3 + t ^ 2 + t + 1 := by positivity
    nlinarith
  · rw [heaviside_of_pos hpos,
      expSynapticBase_of_one_lt_of_pos (by norm_num) hpos,
      expSynapticBase_of_one_lt_of_pos (by norm_num) hpos]
    norm_num
    have he3_lt : Real.exp (-(3 * ξ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he2_pos : 0 < Real.exp (-(2 * ξ)) := Real.exp_pos _
    have hexp_pos : 0 < Real.exp (-ξ) := Real.exp_pos _
    have hbracket :
        3 / 20 * (1 / 25 + 8 / 15 * ξ - (1 - Real.exp (-(3 * ξ))) / 9) -
          2 / 25 * (1 / 16 + 3 / 4 * ξ - (1 - Real.exp (-(2 * ξ))) / 4) - 1 <
        ξ / 50 - 97 / 100 := by linarith
    have hmul := mul_lt_mul_of_pos_left hbracket hexp_pos
    rcases le_or_gt ξ 48 with hle | hgt
    · nlinarith
    · have hquad : 1 + ξ + ξ ^ 2 / 2 ≤ Real.exp ξ := by
        have hsum := Real.sum_le_exp_of_nonneg hpos.le 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
      have hmul2 : Real.exp (-ξ) * (20 * ξ) < 1 := by
        have hprod := mul_lt_mul_of_pos_left (by nlinarith : 20 * ξ < Real.exp ξ) hexp_pos
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
      linarith

/-- The Mexican-hat single-spike witness solves the phase-fixed coarse travelling-wave problem. -/
theorem mexicanHat_tw1_isCoarseTWSolution :
    IsCoarseTWSolution mexicanHatKernel mexicanHatPotential mexicanHatInput (by omega) 1
      mexicanHatTimes :=
  isCoarseTWSolution_single_zero couplingHyp_mexicanHat (by simp [mexicanHatTimes_def])
    nuProfile_mexicanHat_eq_one_at_zero nuProfile_mexicanHat_lt_one_of_ne_zero

/-- The Mexican-hat single-spike witness defines a genuine `TW_1` travelling wave. -/
theorem mexicanHat_tw1_isTravellingWave :
    IsTravellingWave mexicanHatKernel mexicanHatPotential mexicanHatInput 1 mexicanHatTimes
      (voltageMapping mexicanHatKernel mexicanHatPotential mexicanHatInput
        (twFiringFun 1 mexicanHatTimes)) :=
  ((isCoarseTWSolution_iff_isTravellingWave_phaseZero couplingHyp_mexicanHat mexicanHatInput
    (by omega) 1 mexicanHatTimes).mp mexicanHat_tw1_isCoarseTWSolution).2

/-! ### Compiling counterexamples on the genuine `TW_1` witness -/

/-- Counterexample showing that the summed synaptic operator `∑ j, (S τ_j)(0, 0) = 1 / 20` on the
genuine travelling wave `tw1_isTravellingWave` differs from `printedSigmaProfile` (`= 1 / 10`). -/
theorem erratum_sigXi_counterexample :
    IsTravellingWave tw1Kernel tw1Potential tw1Input 1 tw1Times
        (voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)) ∧
    (∑ j : Fin 1, synapticOp tw1Kernel tw1Potential
        (fun y ↦ twFiringFun 1 tw1Times y j) (0, 0) = 1 / 20) ∧
    printedSigmaProfile tw1Kernel tw1Potential 1 tw1Times 0 = 1 / 10 ∧
    ∑ j : Fin 1, synapticOp tw1Kernel tw1Potential
        (fun y ↦ twFiringFun 1 tw1Times y j) (0, 0) ≠
      printedSigmaProfile tw1Kernel tw1Potential 1 tw1Times 0 := by
  have hsyn : ∑ j : Fin 1, synapticOp tw1Kernel tw1Potential
      (fun y ↦ twFiringFun 1 tw1Times y j) (0, 0) = 1 / 20 := by
    have hvm := voltageMapping_twFiringFun tw1Kernel tw1Potential tw1Input zero_lt_one tw1Times 0 0
    simp only [mul_zero, sub_zero, nuProfile_tw1_eq_one_at_zero] at hvm
    rw [voltageMapping_def, Fin.sum_univ_one, tw1Input_def] at hvm
    have hres : resetOp (fun y ↦ twFiringFun 1 tw1Times y 0) (0, 0) = 0 := by
      rw [resetOp_def]; simp [twFiringFun_def, tw1Times_def]
    rw [Fin.sum_univ_one]; linarith
  have hsig : printedSigmaProfile tw1Kernel tw1Potential 1 tw1Times 0 = 1 / 10 := by
    rw [printedSigmaProfile_def, unfilteredSynapticProfile_def, Fin.sum_univ_one,
      tw1Kernel_def, tw1Potential_def, tw1Times_def]
    simp only [div_one, one_mul, Matrix.cons_val_zero, mul_zero, sub_zero, add_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ show expKernel (1 / 5) 1 0 1 y *
          expPostSynaptic 1 y = (1 / 5 : ℝ) * (Real.exp (-1 * |y - 0|) * Real.exp (-y)) by
        simp only [expKernel_def, expPostSynaptic_def, sub_zero, neg_one_mul]; ring,
      integral_const_mul, expSynapticInner_of_nonpos zero_lt_one le_rfl]
    norm_num
  refine ⟨tw1_isTravellingWave, hsyn, hsig, ?_⟩
  rw [hsyn, hsig]; norm_num

/-- Counterexample showing that on the genuine single-spike travelling wave `tw1_isTravellingWave`,
the compatibility integral equals `1 - I = 1 / 20` rather than `I - 1 = -1 / 20`. -/
theorem erratum_m1_compat_sign_counterexample :
    IsTravellingWave tw1Kernel tw1Potential tw1Input 1 tw1Times
        (voltageMapping tw1Kernel tw1Potential tw1Input (twFiringFun 1 tw1Times)) ∧
    (1 * ∫ s in Set.Iic (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        Real.exp s * tw1Kernel (1 * (y - s)) * tw1Potential y = 1 - tw1Input) ∧
    1 * ∫ s in Set.Iic (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        Real.exp s * tw1Kernel (1 * (y - s)) * tw1Potential y ≠ tw1Input - 1 := by
  have hval := nuProfile_one_zero tw1Kernel tw1Potential tw1Input zero_lt_one (T := tw1Times)
    (by simp [tw1Times_def])
  rw [nuProfile_tw1_eq_one_at_zero] at hval
  have heq : 1 * ∫ s in Set.Iic (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
      Real.exp s * tw1Kernel (1 * (y - s)) * tw1Potential y = 1 - tw1Input := by linarith
  refine ⟨tw1_isTravellingWave, heq, ?_⟩
  rw [heq, tw1Input_def]; norm_num

end Papers.arxiv_2009_07960
