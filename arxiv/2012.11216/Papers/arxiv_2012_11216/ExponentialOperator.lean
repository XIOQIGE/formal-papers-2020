module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Exponential Growth Forward Operator, Fréchet Derivative, and Tangential Cone Condition

This module formalizes the nonlinear exponential growth forward operator
$F \colon L^2(0, 1) \to L^2(0, 1)$, $[F(x)](t) = \exp\!\left(\int_0^t x(\tau)\,d\tau\right)$,
together with its compact Volterra integration factor $J$, global injectivity, strong and weak
sequential continuity, explicit compact Fréchet derivative $F'(x) = M_x \circ J$, and tangential
cone nonlinearity inequalities from Section 4.1 of `arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.unitIntervalMeasure` and `Papers.arxiv_2012_11216.UnitL2`:
  restricted Lebesgue measure on $(0, 1)$ and the Hilbert space $L^2(0, 1)$.
* `Papers.arxiv_2012_11216.volterraPrimitive` and `Papers.arxiv_2012_11216.volterraJ`:
  continuous Volterra primitive and compact injective Volterra operator $J \colon L^2(0, 1) \to
  L^2(0, 1)$ with adjoint $[J^* g](t) = \int_t^1 g(\tau)\,d\tau$.
* `Papers.arxiv_2012_11216.expGrowthCurve`, `Papers.arxiv_2012_11216.expGrowthF`,
  `Papers.arxiv_2012_11216.mulExpGrowthCLM`, and `Papers.arxiv_2012_11216.expGrowthDeriv`:
  ODE solution curve, forward operator $F$, multiplier $M_x$, and Fréchet derivative $F'(x)$.
* `Papers.arxiv_2012_11216.expGrowthF_tangential_cone`,
  `Papers.arxiv_2012_11216.expGrowthF_left_tcc`, `Papers.arxiv_2012_11216.expGrowthF_right_tcc`,
  `Papers.arxiv_2012_11216.hasFDerivAt_expGrowthF`, and
  `Papers.arxiv_2012_11216.isCompactOperator_expGrowthDeriv`: tangential cone condition, local
  linearization bounds, Fréchet differentiability, and compactness of $F'(x)$.

## Source correspondence

* `hhmp.tex`, Section 4.1 (, ,
  , , , lines 1613–1652):
  `volterraPrimitive`, `volterraJ`, `isCompactOperator_volterraJ`, `coeFn_adjoint_volterraJ`,
  `volterraJ_injective`, `expGrowthCurve`, `ae_hasDerivAt_expGrowthCurve`,
  `expGrowthCurve_eq_one_add_integral`, `expGrowthF`, `expGrowthF_injective`,
  `tendsto_expGrowthF_of_tendsto_toWeakSpace`,
  `tendsto_toWeakSpace_expGrowthF_of_tendsto_toWeakSpace`, `mulExpGrowthCLM`, `expGrowthDeriv`,
  `hasFDerivAt_expGrowthF`, `differentiable_expGrowthF`, `fderiv_expGrowthF`,
  `isCompactOperator_expGrowthDeriv`.
* `hhmp.tex`, Lemma 3 (, ,
  , , lines 1662–1701):
  `abs_exp_sub_one_sub_le`, `expGrowthF_tangential_cone`, `expGrowthF_left_tcc`,
  `expGrowthF_right_tcc`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2012_11216

/-! ### Ambient $L^2(0, 1)$ Hilbert space -/

/-- Lebesgue measure restricted to the open unit interval $(0, 1) \subset \mathbb{R}$. -/
abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Ioo (0 : ℝ) 1) := rfl

/-- The real Hilbert space $L^2(0, 1)$ of square-integrable functions on $(0, 1)$. -/
abbrev UnitL2 : Type := Lp ℝ 2 unitIntervalMeasure

/-- The restricted Lebesgue measure on $(0, 1)$ is a finite measure. -/
theorem isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure :=
  inferInstance

/-- The total real measure of $(0, 1)$ under `unitIntervalMeasure` equals $1$. -/
theorem unitIntervalMeasure_real_univ : unitIntervalMeasure.real univ = 1 := by
  simp [Measure.real, unitIntervalMeasure, Real.volume_Ioo]

/-- For every real constant $c$, the constant function in `UnitL2` has $L^2(0, 1)$ norm $|c|$. -/
theorem norm_const_unitL2 (c : ℝ) : ‖Lp.const 2 unitIntervalMeasure c‖ = |c| := by
  rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, unitIntervalMeasure_real_univ,
    Real.one_rpow, mul_one, Real.norm_eq_abs]

/-- Pointwise almost-everywhere bound $|f(t)| \le C$ on $(0, 1)$ implies
$\|f\|_{L^2(0, 1)} \le C$. -/
theorem norm_unitL2_le_of_ae_bound {f : UnitL2} {C : ℝ}
    (h : ∀ᵐ t ∂unitIntervalMeasure, ‖(f : ℝ → ℝ) t‖ ≤ C) : ‖f‖ ≤ C := by
  have hb : ∀ᵐ t ∂unitIntervalMeasure,
      ‖(f : ℝ → ℝ) t‖ ≤ C * ‖(Lp.const 2 unitIntervalMeasure (1 : ℝ) : ℝ → ℝ) t‖ := by
    filter_upwards [h, Lp.coeFn_const 2 unitIntervalMeasure (1 : ℝ)] with t ht hc
    rw [hc, Function.const_apply, norm_one, mul_one]
    exact ht
  simpa only [norm_const_unitL2, abs_one, mul_one] using Lp.norm_le_mul_norm_of_ae_le_mul hb

/-- Non-vacuity witness: $L^2(0, 1)$ contains distinct elements. -/
theorem nontrivial_unitL2 : Nontrivial UnitL2 :=
  ⟨⟨Lp.const 2 unitIntervalMeasure 1, 0, fun h ↦ by
    have hn : ‖Lp.const 2 unitIntervalMeasure (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
    rw [norm_const_unitL2] at hn
    norm_num at hn⟩⟩

/-- The Hilbert space $L^2(0, 1)$ is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_unitL2 : ¬ FiniteDimensional ℝ UnitL2 :=
  L2.not_finiteDimensional_restrict_of_isOpen volume isOpen_Ioo ⟨1 / 2, by norm_num⟩

/-! ### Volterra integration operator $J$ -/

private lemma integrable_unitIntervalMeasure (h : UnitL2) :
    Integrable (h : ℝ → ℝ) unitIntervalMeasure :=
  memLp_one_iff_integrable.mp ((Lp.memLp h).mono_exponent one_le_two)

private lemma integrableOn_Icc_unitL2 (h : UnitL2) :
    IntegrableOn (h : ℝ → ℝ) (Icc (0 : ℝ) 1) volume := by
  have hi : IntegrableOn (h : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume := integrable_unitIntervalMeasure h
  exact (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp hi

private lemma intervalIntegrable_unitL2 (h : UnitL2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (h : ℝ → ℝ) volume a b :=
  ((integrableOn_Icc_unitL2 h).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Continuous Volterra primitive $[J h](t) = \int_0^t h(\tau)\,d\tau$ of $h \in L^2(0, 1)$. -/
def volterraPrimitive (h : UnitL2) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, h τ

theorem volterraPrimitive_def (h : UnitL2) (t : ℝ) :
    volterraPrimitive h t = ∫ τ in (0 : ℝ)..t, h τ := rfl

@[simp, grind =]
theorem volterraPrimitive_zero (h : UnitL2) : volterraPrimitive h 0 = 0 :=
  intervalIntegral.integral_same

/-- For $t \in [0, 1]$, `volterraPrimitive h t` equals the set integral of $h$ over $(0, t)$. -/
theorem volterraPrimitive_eq_setIntegral_Ioo (h : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraPrimitive h t = ∫ τ in Ioo (0 : ℝ) t, h τ := by
  rw [volterraPrimitive, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

private def indicatorIooUnitL2 (t : ℝ) : UnitL2 :=
  indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) t))
    (measure_ne_top unitIntervalMeasure _) (1 : ℝ)

private lemma volterraPrimitive_eq_inner (h : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraPrimitive h t = ⟪indicatorIooUnitL2 t, h⟫_ℝ := by
  rw [indicatorIooUnitL2, L2.inner_indicatorConstLp_one, volterraPrimitive_eq_setIntegral_Ioo h ht]
  dsimp only [unitIntervalMeasure]
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2)]

private lemma norm_indicatorIooUnitL2_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖indicatorIooUnitL2 t‖ ≤ 1 := by
  have hsq : ‖indicatorIooUnitL2 t‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, indicatorIooUnitL2,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self, Measure.real]
    dsimp only [unitIntervalMeasure]
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2),
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  nlinarith [norm_nonneg (indicatorIooUnitL2 t)]

/-- The Volterra primitive `volterraPrimitive h` is continuous on $[0, 1]$. -/
theorem continuousOn_volterraPrimitive (h : UnitL2) :
    ContinuousOn (volterraPrimitive h) (Icc (0 : ℝ) 1) := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hcont := intervalIntegral.continuousOn_primitive_interval
    (huIcc.symm ▸ integrableOn_Icc_unitL2 h)
  rwa [huIcc] at hcont

/-- Cauchy–Schwarz pointwise estimate $|[J h](t)| \le \|h\|_{L^2(0, 1)}$ for all $t \in [0, 1]$. -/
theorem abs_volterraPrimitive_le_norm (h : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |volterraPrimitive h t| ≤ ‖h‖ := by
  rw [volterraPrimitive_eq_inner h ht]
  calc |⟪indicatorIooUnitL2 t, h⟫_ℝ|
      ≤ ‖indicatorIooUnitL2 t‖ * ‖h‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (norm_indicatorIooUnitL2_le_one ht) (norm_nonneg h)
    _ = ‖h‖ := one_mul ‖h‖

/-- Pointwise additivity of `volterraPrimitive` on $[0, 1]$. -/
theorem volterraPrimitive_add (h₁ h₂ : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraPrimitive (h₁ + h₂) t = volterraPrimitive h₁ t + volterraPrimitive h₂ t := by
  rw [volterraPrimitive_eq_inner _ ht, volterraPrimitive_eq_inner _ ht,
    volterraPrimitive_eq_inner _ ht, inner_add_right]

/-- Pointwise scalar homogeneity of `volterraPrimitive` on $[0, 1]$. -/
theorem volterraPrimitive_smul (c : ℝ) (h : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraPrimitive (c • h) t = c * volterraPrimitive h t := by
  rw [volterraPrimitive_eq_inner _ ht, volterraPrimitive_eq_inner _ ht, inner_smul_right]

/-- Pointwise subtraction law for `volterraPrimitive` on $[0, 1]$. -/
theorem volterraPrimitive_sub (h₁ h₂ : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    volterraPrimitive (h₁ - h₂) t = volterraPrimitive h₁ t - volterraPrimitive h₂ t := by
  rw [volterraPrimitive_eq_inner _ ht, volterraPrimitive_eq_inner _ ht,
    volterraPrimitive_eq_inner _ ht, inner_sub_right]

/-- For every $h \in L^2(0, 1)$, `volterraPrimitive h` belongs to $L^2(0, 1)$. -/
theorem memLp_volterraPrimitive (h : UnitL2) :
    MemLp (volterraPrimitive h) 2 unitIntervalMeasure := by
  refine MemLp.of_bound
    (((continuousOn_volterraPrimitive h).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) ‖h‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [Real.norm_eq_abs] using abs_volterraPrimitive_le_norm h (Ioo_subset_Icc_self ht)

/-- The bounded linear Volterra integration operator $J \colon L^2(0, 1) \to L^2(0, 1)$ sending $h$
to the $L^2(0, 1)$ equivalence class of $t \mapsto \int_0^t h(\tau)\,d\tau$. -/
def volterraJ : UnitL2 →L[ℝ] UnitL2 :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_volterraPrimitive h).toLp (volterraPrimitive h)
      map_add' := fun h₁ h₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact volterraPrimitive_add h₁ h₂ (Ioo_subset_Icc_self ht)
      map_smul' := fun c h ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact volterraPrimitive_smul c h (Ioo_subset_Icc_self ht) }
    1 fun h ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      refine norm_unitL2_le_of_ae_bound ?_
      filter_upwards [(memLp_volterraPrimitive h).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [ht, Real.norm_eq_abs]
      exact abs_volterraPrimitive_le_norm h (Ioo_subset_Icc_self ht_mem)

/-- Almost-everywhere representation of `volterraJ h` by `volterraPrimitive h`. -/
theorem coeFn_volterraJ (h : UnitL2) :
    (volterraJ h : ℝ → ℝ) =ᵐ[unitIntervalMeasure] volterraPrimitive h := by
  rw [volterraJ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_volterraPrimitive h).coeFn_toLp

/-- Operator norm bound $\|J\| \le 1$ on $L^2(0, 1)$. -/
theorem norm_volterraJ_le : ‖volterraJ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise $L^2$ norm contraction bound $\|J h\|_{L^2(0, 1)} \le \|h\|_{L^2(0, 1)}$. -/
theorem norm_volterraJ_apply_le (h : UnitL2) : ‖volterraJ h‖ ≤ ‖h‖ := by
  simpa only [one_mul] using
    (volterraJ.le_opNorm h).trans (mul_le_mul_of_nonneg_right norm_volterraJ_le (norm_nonneg h))

private def volterraKernel (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ p.1 then 1 else 0

private lemma aestronglyMeasurable_volterraKernel :
    AEStronglyMeasurable volterraKernel (unitIntervalMeasure.prod unitIntervalMeasure) := by
  have heq : volterraKernel = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 := by
    ext p
    simp [volterraKernel, indicator]
  rw [heq]
  exact (measurable_const.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
    ).aestronglyMeasurable

private lemma memLp_volterraKernel :
    MemLp volterraKernel 2 (unitIntervalMeasure.prod unitIntervalMeasure) :=
  MemLp.of_bound aestronglyMeasurable_volterraKernel 1 <| .of_forall fun p ↦ by
    simp only [volterraKernel]
    split_ifs <;> norm_num

private lemma coeFn_volterraJ_eq_kernel_integral (u : UnitL2) :
    (volterraJ u : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ ∫ τ, volterraKernel (t, τ) * u τ ∂unitIntervalMeasure := by
  filter_upwards [coeFn_volterraJ u, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [ht, volterraPrimitive_eq_setIntegral_Ioo u (Ioo_subset_Icc_self ht_mem)]
  have hind : (fun τ ↦ volterraKernel (t, τ) * u τ) =ᵐ[unitIntervalMeasure]
      (Iio t).indicator (u : ℝ → ℝ) := by
    filter_upwards [ae_restrict_of_ae (Iio_ae_eq_Iic (a := t))] with τ hτ
    have hiff : τ < t ↔ τ ≤ t := by simpa only [mem_Iio, mem_Iic, eq_iff_iff] using hτ
    by_cases hle : τ ≤ t
    · simp [volterraKernel, hle, hiff.mpr hle]
    · simp [volterraKernel, hle, mt hiff.mp hle]
  rw [integral_congr_ae hind, integral_indicator measurableSet_Iio]
  dsimp only [unitIntervalMeasure]
  rw [Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
    ext τ
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht_mem.2⟩⟩
  rw [hset]

/-- The Volterra integration operator $J \colon L^2(0, 1) \to L^2(0, 1)$ is compact. -/
theorem isCompactOperator_volterraJ : IsCompactOperator volterraJ :=
  MeasureTheory.isCompactOperator_of_ae_eq_integral_of_memLp
    memLp_volterraKernel coeFn_volterraJ_eq_kernel_integral

/-- The Hilbert-space adjoint $J^*$ of `volterraJ` satisfies
$[J^* g](t) = \int_t^1 g(\tau)\,d\tau$ for a.e. $t \in (0, 1)$. -/
theorem coeFn_adjoint_volterraJ (g : UnitL2) :
    (volterraJ.adjoint g : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun t ↦ ∫ τ in t..(1 : ℝ), g τ := by
  have hJ : volterraJ = MeasureTheory.hilbertSchmidtIntegralCLM
      (memLp_volterraKernel.toLp volterraKernel) :=
    MeasureTheory.eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral
      memLp_volterraKernel coeFn_volterraJ_eq_kernel_integral
  have hadj : volterraJ.adjoint = MeasureTheory.hilbertSchmidtIntegralCLM
      (MeasureTheory.adjointKernelL2 (memLp_volterraKernel.toLp volterraKernel)) := by
    rw [hJ, MeasureTheory.adjoint_hilbertSchmidtIntegralCLM]
  have hker : (MeasureTheory.adjointKernelL2 (memLp_volterraKernel.toLp volterraKernel) :
      ℝ × ℝ → ℝ) =ᵐ[unitIntervalMeasure.prod unitIntervalMeasure]
      fun q ↦ volterraKernel q.swap := by
    filter_upwards [MeasureTheory.coeFn_adjointKernelL2
        (memLp_volterraKernel.toLp volterraKernel),
      (Measure.measurePreserving_swap (μ := unitIntervalMeasure)
        (ν := unitIntervalMeasure)).quasiMeasurePreserving.ae_eq_comp
        memLp_volterraKernel.coeFn_toLp] with q hq1 hq2
    rw [hq1, conj_trivial]
    exact hq2
  rw [hadj]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM _ g,
    Measure.ae_ae_of_ae_prod hker, ae_restrict_mem measurableSet_Ioo] with t ht hkt ht_mem
  rw [ht]
  have hslice : (fun τ ↦ MeasureTheory.adjointKernelL2
      (memLp_volterraKernel.toLp volterraKernel) (t, τ) * g τ) =ᵐ[unitIntervalMeasure]
      (Ici t).indicator (g : ℝ → ℝ) := by
    filter_upwards [hkt] with τ hτ
    rw [hτ]
    by_cases hle : t ≤ τ <;> simp [volterraKernel, Prod.swap, hle, indicator]
  rw [integral_congr_ae hslice, integral_indicator measurableSet_Ici]
  dsimp only [unitIntervalMeasure]
  rw [Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici t ∩ Ioo (0 : ℝ) 1 = Ico t 1 := by
    ext τ
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht_mem.1.trans_le h1, h2⟩⟩
  rw [hset, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht_mem.2.le]

/-- The Volterra integration operator $J \colon L^2(0, 1) \to L^2(0, 1)$ is injective. -/
theorem volterraJ_injective : Injective volterraJ := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hae_oo : volterraPrimitive h =ᵐ[unitIntervalMeasure] fun _ ↦ (0 : ℝ) :=
    (coeFn_volterraJ h).symm.trans (hh ▸ Lp.coeFn_zero ℝ 2 unitIntervalMeasure)
  have hae_cc : volterraPrimitive h =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have heq : EqOn (volterraPrimitive h) (fun _ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_cc (continuousOn_volterraPrimitive h)
      continuousOn_const
  have hldt := (intervalIntegrable_unitL2 h ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩).ae_hasDerivAt_integral
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [ae_restrict_of_ae hldt, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_mem
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hd1 : HasDerivAt (volterraPrimitive h) (h t) t :=
    ht_deriv (huIcc ▸ Ioo_subset_Icc_self ht_mem) 0 (huIcc ▸ ⟨le_rfl, zero_le_one⟩)
  have hd0 : HasDerivAt (volterraPrimitive h) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦ heq (Ioo_subset_Icc_self hs)
  exact hd1.unique hd0

/-- The kernel of `volterraJ` is trivial. -/
@[simp]
theorem ker_volterraJ : LinearMap.ker (volterraJ : UnitL2 →ₗ[ℝ] UnitL2) = ⊥ :=
  LinearMap.ker_eq_bot.mpr volterraJ_injective

/-! ### Exponential growth forward operator $F$ -/

/-- Continuous solution curve $y(t) = \exp\!\left(\int_0^t x(\tau)\,d\tau\right)$ of the
exponential growth initial value problem $y'(t) = x(t)\,y(t)$, $y(0) = 1$. -/
noncomputable def expGrowthCurve (x : UnitL2) (t : ℝ) : ℝ :=
  Real.exp (volterraPrimitive x t)

theorem expGrowthCurve_def (x : UnitL2) (t : ℝ) :
    expGrowthCurve x t = Real.exp (volterraPrimitive x t) := rfl

/-- Initial condition $y(0) = 1$ of `expGrowthCurve`. -/
@[simp, grind =]
theorem expGrowthCurve_zero (x : UnitL2) : expGrowthCurve x 0 = 1 := by
  simp [expGrowthCurve]

/-- The exponential growth solution curve is continuous on $[0, 1]$. -/
theorem continuousOn_expGrowthCurve (x : UnitL2) :
    ContinuousOn (expGrowthCurve x) (Icc (0 : ℝ) 1) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_volterraPrimitive x)

/-- Lower multiplier bound $\exp(-\|x\|_{L^2(0, 1)}) \le [F(x)](t)$ on $[0, 1]$. -/
theorem exp_neg_norm_le_expGrowthCurve (x : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp (-‖x‖) ≤ expGrowthCurve x t :=
  Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_volterraPrimitive_le_norm x ht))

/-- Upper multiplier bound $[F(x)](t) \le \exp(\|x\|_{L^2(0, 1)})$ on $[0, 1]$. -/
theorem expGrowthCurve_le_exp_norm (x : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    expGrowthCurve x t ≤ Real.exp ‖x‖ :=
  Real.exp_le_exp.mpr (le_of_abs_le (abs_volterraPrimitive_le_norm x ht))

/-- Nonnegativity of `expGrowthCurve x t` for all $t \in \mathbb{R}$. -/
theorem expGrowthCurve_nonneg (x : UnitL2) (t : ℝ) : 0 ≤ expGrowthCurve x t :=
  (Real.exp_pos _).le

/-- Almost-everywhere differential equation $y'(t) = x(t)\,y(t)$ on $(0, 1)$ for
`expGrowthCurve x`. -/
theorem ae_hasDerivAt_expGrowthCurve (x : UnitL2) :
    ∀ᵐ t ∂unitIntervalMeasure, HasDerivAt (expGrowthCurve x) (x t * expGrowthCurve x t) t := by
  have hldt := (intervalIntegrable_unitL2 x ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩).ae_hasDerivAt_integral
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  filter_upwards [ae_restrict_of_ae hldt, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_mem
  have hd : HasDerivAt (volterraPrimitive x) (x t) t :=
    ht_deriv (huIcc ▸ Ioo_subset_Icc_self ht_mem) 0 (huIcc ▸ ⟨le_rfl, zero_le_one⟩)
  have hcomp : HasDerivAt (expGrowthCurve x) (Real.exp (volterraPrimitive x t) * x t) t :=
    (Real.hasDerivAt_exp (volterraPrimitive x t)).comp t hd
  rwa [← expGrowthCurve_def, mul_comm] at hcomp

/-- Integral initial-value ODE identity
$y(t) = 1 + \int_0^t x(\tau)\,y(\tau)\,d\tau$ for all $t \in [0, 1]$. -/
theorem expGrowthCurve_eq_one_add_integral (x : UnitL2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    expGrowthCurve x t = 1 + ∫ τ in (0 : ℝ)..t, x τ * expGrowthCurve x τ := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hac_prim : AbsolutelyContinuousOnInterval (volterraPrimitive x) 0 1 :=
    (intervalIntegrable_unitL2 x ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩).absolutelyContinuousOnInterval_intervalIntegral
      (huIcc ▸ ⟨le_rfl, zero_le_one⟩)
  obtain ⟨K, hK⟩ := ((Real.contDiff_exp (n := 1)).contDiffOn
    (s := Icc (-‖x‖) ‖x‖)).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (volterraPrimitive x) (uIcc 0 1) (Icc (-‖x‖) ‖x‖) := by
    rw [huIcc]
    exact fun s hs ↦ abs_le.mp (abs_volterraPrimitive_le_norm x hs)
  have hac_exp : AbsolutelyContinuousOnInterval (expGrowthCurve x) 0 t :=
    (hK.comp_absolutelyContinuousOnInterval hmaps hac_prim).mono
      (huIcc ▸ uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)
  have hftc := hac_exp.integral_deriv_eq_sub
  rw [expGrowthCurve_zero] at hftc
  have hcongr : ∫ τ in (0 : ℝ)..t, deriv (expGrowthCurve x) τ =
      ∫ τ in (0 : ℝ)..t, x τ * expGrowthCurve x τ := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hae : ∀ᵐ τ ∂volume, τ ∈ Ioo (0 : ℝ) 1 →
          HasDerivAt (expGrowthCurve x) (x τ * expGrowthCurve x τ) τ :=
        (ae_restrict_iff' measurableSet_Ioo).mp (ae_hasDerivAt_expGrowthCurve x)
      filter_upwards [hae] with τ hτ hτ_mem
      exact (hτ ⟨hτ_mem.1, hτ_mem.2.trans_le ht.2⟩).deriv
  linarith

/-- For every $x \in L^2(0, 1)$, `expGrowthCurve x` belongs to $L^2(0, 1)$. -/
theorem memLp_expGrowthCurve (x : UnitL2) :
    MemLp (expGrowthCurve x) 2 unitIntervalMeasure := by
  refine MemLp.of_bound
    (((continuousOn_expGrowthCurve x).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) (Real.exp ‖x‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (expGrowthCurve_nonneg x t)]
  exact expGrowthCurve_le_exp_norm x (Ioo_subset_Icc_self ht)

/-- Nonlinear exponential growth forward operator $F \colon L^2(0, 1) \to L^2(0, 1)$ mapping $x$
to the $L^2(0, 1)$ class of $t \mapsto \exp\!\left(\int_0^t x(\tau)\,d\tau\right)$. -/
def expGrowthF (x : UnitL2) : UnitL2 :=
  (memLp_expGrowthCurve x).toLp (expGrowthCurve x)

/-- Almost-everywhere representation of `expGrowthF x` by `expGrowthCurve x`. -/
theorem coeFn_expGrowthF (x : UnitL2) :
    (expGrowthF x : ℝ → ℝ) =ᵐ[unitIntervalMeasure] expGrowthCurve x :=
  (memLp_expGrowthCurve x).coeFn_toLp

/-- Almost-everywhere two-sided positive multiplier bounds
$\exp(-\|x\|_{L^2}) \le [F(x)](t) \le \exp(\|x\|_{L^2})$ on $(0, 1)$. -/
theorem ae_expGrowthF_bounds (x : UnitL2) :
    ∀ᵐ t ∂unitIntervalMeasure,
      Real.exp (-‖x‖) ≤ expGrowthF x t ∧ expGrowthF x t ≤ Real.exp ‖x‖ := by
  filter_upwards [coeFn_expGrowthF x, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [ht]
  exact ⟨exp_neg_norm_le_expGrowthCurve x (Ioo_subset_Icc_self ht_mem),
    expGrowthCurve_le_exp_norm x (Ioo_subset_Icc_self ht_mem)⟩

/-- The forward operator $F \colon L^2(0, 1) \to L^2(0, 1)$ is globally injective. -/
theorem expGrowthF_injective : Injective expGrowthF := by
  intro x₁ x₂ hF
  have hae_oo : expGrowthCurve x₁ =ᵐ[unitIntervalMeasure] expGrowthCurve x₂ :=
    (coeFn_expGrowthF x₁).symm.trans (hF ▸ coeFn_expGrowthF x₂)
  have hae_cc : expGrowthCurve x₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] expGrowthCurve x₂ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have heq : EqOn (expGrowthCurve x₁) (expGrowthCurve x₂) (Icc (0 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_cc
      (continuousOn_expGrowthCurve x₁) (continuousOn_expGrowthCurve x₂)
  have hJ : volterraJ x₁ = volterraJ x₂ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_volterraJ x₁, coeFn_volterraJ x₂,
      ae_restrict_mem measurableSet_Ioo] with t ht₁ ht₂ ht_mem
    rw [ht₁, ht₂]
    exact Real.exp_injective (heq (Ioo_subset_Icc_self ht_mem))
  exact volterraJ_injective hJ

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : ((a - b) + 1) * Real.exp b ≤ Real.exp a := by
    calc ((a - b) + 1) * Real.exp b
        ≤ Real.exp (a - b) * Real.exp b :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
      _ = Real.exp a := by rw [← Real.exp_add, sub_add_cancel]
  have hdiff : Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by linarith
  have hmono : (b - a) * Real.exp b ≤ Real.exp M * (b - a) := by
    rw [mul_comm (Real.exp M)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
    abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hdiff.trans hmono

private lemma norm_expGrowthF_sub_le_mul_norm_volterraJ {x y : UnitL2} {M : ℝ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖expGrowthF x - expGrowthF y‖ ≤ Real.exp M * ‖volterraJ (x - y)‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (expGrowthF x) (expGrowthF y), coeFn_expGrowthF x,
    coeFn_expGrowthF y, coeFn_volterraJ (x - y), ae_restrict_mem measurableSet_Ioo]
    with t hsub hxF hyF hJ ht_mem
  have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
  rw [hsub, Pi.sub_apply, hxF, hyF, hJ, volterraPrimitive_sub x y ht, Real.norm_eq_abs,
    Real.norm_eq_abs, expGrowthCurve_def, expGrowthCurve_def]
  exact abs_exp_sub_exp_le
    ((le_of_abs_le (abs_volterraPrimitive_le_norm x ht)).trans hx)
    ((le_of_abs_le (abs_volterraPrimitive_le_norm y ht)).trans hy)

/-- Strong sequential continuity of $F$: any sequence $x_n \rightharpoonup x_0$ weakly in
$L^2(0, 1)$ satisfies $\|F(x_n) - F(x_0)\|_{L^2(0, 1)} \to 0$. -/
theorem tendsto_expGrowthF_of_tendsto_toWeakSpace {x : ℕ → UnitL2} {x₀ : UnitL2}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ UnitL2 (x n)) atTop (𝓝 (toWeakSpace ℝ UnitL2 x₀))) :
    Tendsto (fun n ↦ expGrowthF (x n)) atTop (𝓝 (expGrowthF x₀)) := by
  have hbdd : IsBounded (range x) := hlim.isBounded_range_of_toWeakSpace
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hJ_weak : Tendsto (fun n ↦ toWeakSpace ℝ UnitL2 (volterraJ (x n))) atTop
      (𝓝 (toWeakSpace ℝ UnitL2 (volterraJ x₀))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (f.comp volterraJ)
  have hJ_norm : Tendsto (fun n ↦ volterraJ (x n)) atTop (𝓝 (volterraJ x₀)) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact
      (isCompactOperator_volterraJ.isCompact_closure_image_of_bounded hbdd)
      (Eventually.of_forall fun n ↦ subset_closure ⟨x n, mem_range_self n, rfl⟩) hJ_weak
  set M := max C ‖x₀‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ Real.exp M * ‖volterraJ (x n) - volterraJ x₀‖) (fun n ↦ ?_) ?_
  · rw [← map_sub]
    exact norm_expGrowthF_sub_le_mul_norm_volterraJ
      ((hC (x n) (mem_range_self n)).trans (le_max_left C ‖x₀‖)) (le_max_right C ‖x₀‖)
  · simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hJ_norm).const_mul (Real.exp M)

/-- Weak sequential continuity of $F$: $x_n \rightharpoonup x_0$ in $L^2(0, 1)$ implies
$F(x_n) \rightharpoonup F(x_0)$ in $L^2(0, 1)$. -/
theorem tendsto_toWeakSpace_expGrowthF_of_tendsto_toWeakSpace {x : ℕ → UnitL2} {x₀ : UnitL2}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ UnitL2 (x n)) atTop (𝓝 (toWeakSpace ℝ UnitL2 x₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ UnitL2 (expGrowthF (x n))) atTop
      (𝓝 (toWeakSpace ℝ UnitL2 (expGrowthF x₀))) :=
  ((toWeakSpaceCLM ℝ UnitL2).continuous.tendsto (expGrowthF x₀)).comp
    (tendsto_expGrowthF_of_tendsto_toWeakSpace hlim)

/-- Square-integrability of $t \mapsto [F(x)](t)\,g(t)$ on $(0, 1)$ for $x, g \in L^2(0, 1)$. -/
theorem memLp_mul_expGrowthCurve (x g : UnitL2) :
    MemLp (fun t ↦ expGrowthCurve x t * g t) 2 unitIntervalMeasure := by
  refine MemLp.of_le_mul (Lp.memLp g)
    ((((continuousOn_expGrowthCurve x).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).mul (Lp.aestronglyMeasurable g)) (c := Real.exp ‖x‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, Real.norm_of_nonneg (expGrowthCurve_nonneg x t)]
  exact mul_le_mul_of_nonneg_right (expGrowthCurve_le_exp_norm x (Ioo_subset_Icc_self ht))
    (norm_nonneg (g t))

/-- Bounded linear multiplication operator $M_x \colon L^2(0, 1) \to L^2(0, 1)$ given almost
everywhere by $[M_x g](t) = [F(x)](t)\,g(t)$. -/
def mulExpGrowthCLM (x : UnitL2) : UnitL2 →L[ℝ] UnitL2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mul_expGrowthCurve x g).toLp (fun t ↦ expGrowthCurve x t * g t)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
        change expGrowthCurve x t * ((g₁ + g₂ : UnitL2) : ℝ → ℝ) t =
          expGrowthCurve x t * g₁ t + expGrowthCurve x t * g₂ t
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c g] with t ht
        simp only [ht, Pi.smul_apply, smul_eq_mul]
        ring }
    (Real.exp ‖x‖) fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul_expGrowthCurve x g).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [ht, norm_mul, Real.norm_of_nonneg (expGrowthCurve_nonneg x t)]
      exact mul_le_mul_of_nonneg_right (expGrowthCurve_le_exp_norm x (Ioo_subset_Icc_self ht_mem))
        (norm_nonneg (g t))

/-- Almost-everywhere evaluation formula for `mulExpGrowthCLM x g`. -/
theorem coeFn_mulExpGrowthCLM (x g : UnitL2) :
    (mulExpGrowthCLM x g : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun t ↦ expGrowthCurve x t * g t := by
  rw [mulExpGrowthCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_mul_expGrowthCurve x g).coeFn_toLp

/-- Operator norm bound $\|M_x\| \le \exp(\|x\|_{L^2(0, 1)})$. -/
theorem norm_mulExpGrowthCLM_le (x : UnitL2) : ‖mulExpGrowthCLM x‖ ≤ Real.exp ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

/-- Explicit Fréchet derivative operator $F'(x) = M_x \circ J \colon L^2(0, 1) \to L^2(0, 1)$,
acting by $[F'(x) h](t) = [F(x)](t) \int_0^t h(\tau)\,d\tau$. -/
def expGrowthDeriv (x : UnitL2) : UnitL2 →L[ℝ] UnitL2 :=
  mulExpGrowthCLM x ∘L volterraJ

theorem expGrowthDeriv_def (x : UnitL2) :
    expGrowthDeriv x = mulExpGrowthCLM x ∘L volterraJ := rfl

@[simp, grind =]
theorem expGrowthDeriv_apply (x h : UnitL2) :
    expGrowthDeriv x h = mulExpGrowthCLM x (volterraJ h) := rfl

/-- Almost-everywhere evaluation formula
$[F'(x) h](t) = [F(x)](t) \int_0^t h(\tau)\,d\tau$ on $(0, 1)$. -/
theorem coeFn_expGrowthDeriv (x h : UnitL2) :
    (expGrowthDeriv x h : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ expGrowthCurve x t * volterraPrimitive h t := by
  filter_upwards [coeFn_mulExpGrowthCLM x (volterraJ h), coeFn_volterraJ h] with t ht hJ
  rw [expGrowthDeriv_apply, ht, hJ]

/-! ### Tangential cone inequality, Fréchet differentiability, and two-sided $J$-bounds -/

/-- Scalar exponential remainder inequality
$|\exp(\theta) - 1 - \theta| \le |\theta|\,|\exp(\theta) - 1|$ valid for all
$\theta \in \mathbb{R}$. -/
theorem abs_exp_sub_one_sub_le (θ : ℝ) :
    |Real.exp θ - 1 - θ| ≤ |θ| * |Real.exp θ - 1| := by
  have hnonneg : 0 ≤ Real.exp θ - 1 - θ := by linarith [Real.add_one_le_exp θ]
  have hprod : (-θ + 1) * Real.exp θ ≤ 1 := by
    simpa [← Real.exp_add] using
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-θ)) (Real.exp_pos θ).le
  have hbound : Real.exp θ - 1 - θ ≤ θ * (Real.exp θ - 1) := by linarith
  rw [abs_of_nonneg hnonneg, ← abs_mul]
  exact hbound.trans (le_abs_self _)

/-- Global tangential cone inequality for the exponential growth forward operator:
$\|F(x) - F(x^\dagger) - F'(x^\dagger)(x - x^\dagger)\|_{L^2(0, 1)}
  \le \|x - x^\dagger\|_{L^2(0, 1)}\,\|F(x) - F(x^\dagger)\|_{L^2(0, 1)}$
for all $x, x^\dagger \in L^2(0, 1)$. -/
theorem expGrowthF_tangential_cone (x xdag : UnitL2) :
    ‖expGrowthF x - expGrowthF xdag - expGrowthDeriv xdag (x - xdag)‖ ≤
      ‖x - xdag‖ * ‖expGrowthF x - expGrowthF xdag‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (expGrowthF x - expGrowthF xdag) (expGrowthDeriv xdag (x - xdag)),
    Lp.coeFn_sub (expGrowthF x) (expGrowthF xdag), coeFn_expGrowthF x, coeFn_expGrowthF xdag,
    coeFn_expGrowthDeriv xdag (x - xdag), ae_restrict_mem measurableSet_Ioo]
    with t hsub₂ hsub₁ hxF hxdagF hderiv ht_mem
  have ht : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht_mem
  set θ := volterraPrimitive (x - xdag) t
  have hprim : volterraPrimitive x t = volterraPrimitive xdag t + θ := by
    have h := volterraPrimitive_sub x xdag ht
    linarith
  have hdiff : expGrowthCurve x t - expGrowthCurve xdag t =
      expGrowthCurve xdag t * (Real.exp θ - 1) := by
    rw [expGrowthCurve_def, expGrowthCurve_def, hprim, Real.exp_add]
    ring
  have hrem : expGrowthCurve x t - expGrowthCurve xdag t - expGrowthCurve xdag t * θ =
      expGrowthCurve xdag t * (Real.exp θ - 1 - θ) := by
    rw [hdiff]
    ring
  have hpos : 0 ≤ expGrowthCurve xdag t := expGrowthCurve_nonneg xdag t
  rw [hsub₂, Pi.sub_apply, hsub₁, Pi.sub_apply, hxF, hxdagF, hderiv, Real.norm_eq_abs,
    Real.norm_eq_abs, hrem, hdiff, abs_mul, abs_mul, abs_of_nonneg hpos]
  calc expGrowthCurve xdag t * |Real.exp θ - 1 - θ|
      ≤ expGrowthCurve xdag t * (|θ| * |Real.exp θ - 1|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le θ) hpos
    _ = |θ| * (expGrowthCurve xdag t * |Real.exp θ - 1|) := by ring
    _ ≤ ‖x - xdag‖ * (expGrowthCurve xdag t * |Real.exp θ - 1|) :=
        mul_le_mul_of_nonneg_right (abs_volterraPrimitive_le_norm (x - xdag) ht) (by positivity)

/-- Lower tangential cone bound: for $r > 0$ and $x \in \overline{B}_r(x^\dagger)$,
$\frac{1}{1 + r}\,\|F'(x^\dagger)(x - x^\dagger)\|_{L^2} \le \|F(x) - F(x^\dagger)\|_{L^2}$. -/
theorem expGrowthF_left_tcc {r : ℝ} (hr : 0 < r) (xdag : UnitL2) {x : UnitL2}
    (hx : x ∈ closedBall xdag r) :
    (1 / (1 + r)) * ‖expGrowthDeriv xdag (x - xdag)‖ ≤ ‖expGrowthF x - expGrowthF xdag‖ := by
  have h1r : 0 < 1 + r := add_pos zero_lt_one hr
  have hx_norm : ‖x - xdag‖ ≤ r := mem_closedBall_iff_norm.mp hx
  have htri : ‖expGrowthDeriv xdag (x - xdag)‖ ≤ (1 + r) * ‖expGrowthF x - expGrowthF xdag‖ := by
    calc ‖expGrowthDeriv xdag (x - xdag)‖
        = ‖(expGrowthF x - expGrowthF xdag) -
            (expGrowthF x - expGrowthF xdag - expGrowthDeriv xdag (x - xdag))‖ := by abel_nf
      _ ≤ ‖expGrowthF x - expGrowthF xdag‖ +
            ‖expGrowthF x - expGrowthF xdag - expGrowthDeriv xdag (x - xdag)‖ := norm_sub_le _ _
      _ ≤ ‖expGrowthF x - expGrowthF xdag‖ +
            ‖x - xdag‖ * ‖expGrowthF x - expGrowthF xdag‖ :=
          add_le_add_right (expGrowthF_tangential_cone x xdag) _
      _ ≤ ‖expGrowthF x - expGrowthF xdag‖ + r * ‖expGrowthF x - expGrowthF xdag‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hx_norm (norm_nonneg _)) _
      _ = (1 + r) * ‖expGrowthF x - expGrowthF xdag‖ := by ring
  rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ h1r, mul_comm]

/-- Upper tangential cone bound: for $r < 1$ and $x \in \overline{B}_r(x^\dagger)$,
$\|F(x) - F(x^\dagger)\|_{L^2} \le \frac{1}{1 - r}\,\|F'(x^\dagger)(x - x^\dagger)\|_{L^2}$. -/
theorem expGrowthF_right_tcc {r : ℝ} (hr : r < 1) (xdag : UnitL2) {x : UnitL2}
    (hx : x ∈ closedBall xdag r) :
    ‖expGrowthF x - expGrowthF xdag‖ ≤ (1 / (1 - r)) * ‖expGrowthDeriv xdag (x - xdag)‖ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hx_norm : ‖x - xdag‖ ≤ r := mem_closedBall_iff_norm.mp hx
  have htri : (1 - r) * ‖expGrowthF x - expGrowthF xdag‖ ≤ ‖expGrowthDeriv xdag (x - xdag)‖ := by
    have hsum : ‖expGrowthF x - expGrowthF xdag‖ ≤
        ‖expGrowthDeriv xdag (x - xdag)‖ + r * ‖expGrowthF x - expGrowthF xdag‖ := by
      calc ‖expGrowthF x - expGrowthF xdag‖
          = ‖expGrowthDeriv xdag (x - xdag) +
              (expGrowthF x - expGrowthF xdag - expGrowthDeriv xdag (x - xdag))‖ := by abel_nf
        _ ≤ ‖expGrowthDeriv xdag (x - xdag)‖ +
              ‖expGrowthF x - expGrowthF xdag - expGrowthDeriv xdag (x - xdag)‖ := norm_add_le _ _
        _ ≤ ‖expGrowthDeriv xdag (x - xdag)‖ +
              ‖x - xdag‖ * ‖expGrowthF x - expGrowthF xdag‖ :=
            add_le_add_right (expGrowthF_tangential_cone x xdag) _
        _ ≤ ‖expGrowthDeriv xdag (x - xdag)‖ + r * ‖expGrowthF x - expGrowthF xdag‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hx_norm (norm_nonneg _)) _
    linarith
  rwa [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1r, mul_comm]

/-- Everywhere Fréchet differentiability of `expGrowthF` with derivative `expGrowthDeriv x`. -/
theorem hasFDerivAt_expGrowthF (x : UnitL2) : HasFDerivAt expGrowthF (expGrowthDeriv x) x := by
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (g := fun x' : UnitL2 ↦ 2 * ‖expGrowthDeriv x‖ * ‖x' - x‖) ?_
  · filter_upwards [closedBall_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with x' hx'
    by_cases h0 : ‖x' - x‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖x' - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc ‖x' - x‖⁻¹ * ‖expGrowthF x' - expGrowthF x - expGrowthDeriv x (x' - x)‖
          ≤ ‖x' - x‖⁻¹ * (‖x' - x‖ * ‖expGrowthF x' - expGrowthF x‖) :=
            mul_le_mul_of_nonneg_left (expGrowthF_tangential_cone x' x) (inv_nonneg.mpr hpos.le)
        _ = ‖expGrowthF x' - expGrowthF x‖ := inv_mul_cancel_left₀ h0 _
        _ ≤ (1 / (1 - 1 / 2)) * ‖expGrowthDeriv x (x' - x)‖ :=
            expGrowthF_right_tcc (by norm_num) x hx'
        _ ≤ 2 * (‖expGrowthDeriv x‖ * ‖x' - x‖) := by
            have hnorm := (expGrowthDeriv x).le_opNorm (x' - x)
            linarith
        _ = 2 * ‖expGrowthDeriv x‖ * ‖x' - x‖ := by ring
  · have hlim : Tendsto (fun x' : UnitL2 ↦ ‖x' - x‖) (𝓝 x) (𝓝 0) := by
      have hc := (continuous_sub_right x).norm.tendsto x
      rwa [sub_self, norm_zero] at hc
    simpa only [mul_zero] using hlim.const_mul (2 * ‖expGrowthDeriv x‖)

/-- The forward operator `expGrowthF` is Fréchet differentiable everywhere on $L^2(0, 1)$. -/
theorem differentiable_expGrowthF : Differentiable ℝ expGrowthF :=
  fun x ↦ (hasFDerivAt_expGrowthF x).differentiableAt

@[simp, grind =]
theorem fderiv_expGrowthF (x : UnitL2) : fderiv ℝ expGrowthF x = expGrowthDeriv x :=
  (hasFDerivAt_expGrowthF x).fderiv

/-- For every $x \in L^2(0, 1)$, the Fréchet derivative operator `expGrowthDeriv x` is compact. -/
theorem isCompactOperator_expGrowthDeriv (x : UnitL2) :
    IsCompactOperator (expGrowthDeriv x) :=
  isCompactOperator_volterraJ.clm_comp (mulExpGrowthCLM x)

/-- Compactness of `fderiv ℝ expGrowthF x` on $L^2(0, 1)$. -/
theorem isCompactOperator_fderiv_expGrowthF (x : UnitL2) :
    IsCompactOperator (fderiv ℝ expGrowthF x) := by
  rw [fderiv_expGrowthF]
  exact isCompactOperator_expGrowthDeriv x

end Papers.arxiv_2012_11216

end
