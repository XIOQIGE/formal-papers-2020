module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01070.BorelBTB
public import Papers.arxiv_2012_01070.Defs
public import Papers.arxiv_2012_01070.FriedrichsEquations
public import Papers.arxiv_2012_01070.GammaTransformer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Infinite-Dimensional Intended-Domain Witness `tentMeasure` (`arXiv:2012.01070`)

Constructs the compactly supported probability measure `tentMeasure` on `ℝ` with `1`-Lipschitz
density `tentFun t = max (1 - |t|) 0`, verifies non-degeneracy (`L²(ℝ, tentMeasure)` is
infinite-dimensional and `rankOneUnitPerturb tentMeasure ≠ 0`), establishes `HasBTBProperty`
together with `btbDensity`, and proves that `P_+ ρ̃` is nonzero and non-constant on `(-1, 1)`.

## Main declarations

- `Papers.«arxiv-2012.01070».tentFun`
- `Papers.«arxiv-2012.01070».tentMeasure`
- `Papers.«arxiv-2012.01070».isCompact_support_tentMeasure`
- `Papers.«arxiv-2012.01070».not_finiteDimensional_Lp_tentMeasure`
- `Papers.«arxiv-2012.01070».rankOneUnitPerturb_tentMeasure_ne_zero`
- `Papers.«arxiv-2012.01070».hasBTBProperty_tentMeasure`
- `Papers.«arxiv-2012.01070».ae_im_two_pi_I_mul_hardyProj_tentMeasure`
- `Papers.«arxiv-2012.01070».not_ae_const_tentMeasure_hardyProjBtbLinf`
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

/-! ### Part 1: Tent Density, Probability Measure, and Infinite-Dimensional Hilbert Space -/

section TentMeasureWitness

/-- Compactly supported piecewise-linear tent density `t ↦ max (1 - |t|) 0` on `ℝ`. -/
def tentFun (t : ℝ) : ℝ := max (1 - |t|) 0

theorem tentFun_def (t : ℝ) : tentFun t = max (1 - |t|) 0 := by rw [tentFun]

lemma tentFun_nonneg (t : ℝ) : 0 ≤ tentFun t := by
  rw [tentFun_def]; exact le_max_right _ _

lemma tentFun_le_one (t : ℝ) : tentFun t ≤ 1 := by
  rw [tentFun_def]; exact max_le (sub_le_self 1 (abs_nonneg t)) zero_le_one

lemma tentFun_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : tentFun t = 0 := by
  rw [tentFun_def]; exact max_eq_right (sub_nonpos.mpr ht)

lemma tentFun_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < tentFun t := by
  rw [tentFun_def]; exact lt_max_of_lt_left (sub_pos.mpr ht)

lemma continuous_tentFun : Continuous tentFun := by
  rw [show tentFun = fun t : ℝ ↦ max (1 - |t|) 0 from funext tentFun_def]
  exact (continuous_const.sub continuous_abs).max continuous_const

lemma measurable_tentFun : Measurable tentFun := continuous_tentFun.measurable

lemma abs_tentFun_sub_le (t x : ℝ) : |tentFun t - tentFun x| ≤ |t - x| := by
  rw [tentFun_def, tentFun_def]
  have hhalf : ∀ a b : ℝ, max (1 - |a|) 0 - max (1 - |b|) 0 ≤ |a - b| := fun a b ↦ by
    by_cases ha : 1 - |a| ≤ 0
    · rw [max_eq_right ha]; linarith [le_max_right (1 - |b|) 0, abs_nonneg (a - b)]
    · rw [not_le] at ha
      rw [max_eq_left ha.le]
      have h1 : 1 - |b| ≤ max (1 - |b|) 0 := le_max_left _ _
      have h2 : |b| - |a| ≤ |b - a| := abs_sub_abs_le_abs_sub b a
      rw [abs_sub_comm] at h2
      linarith
  exact abs_sub_le_iff.mpr ⟨hhalf t x, by rw [abs_sub_comm]; exact hhalf x t⟩

/-- The finite Borel tent measure `ρ(dt) = max(1 - |t|, 0) dt` on `ℝ`. -/
def tentMeasure : Measure ℝ :=
  volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (tentFun t))

theorem tentMeasure_def :
    tentMeasure = volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (tentFun t)) := by
  rw [tentMeasure]

private lemma integrable_tentFun : Integrable tentFun volume := by
  have hind : tentFun = (Set.Icc (-1 : ℝ) 1).indicator tentFun := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, tentFun_eq_zero_of_one_le_abs]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  rw [hind, integrable_indicator_iff measurableSet_Icc]
  exact continuous_tentFun.continuousOn.integrableOn_Icc

theorem integral_tentFun : ∫ t : ℝ, tentFun t = 1 := by
  have hcomp : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → tentFun t = 0 := fun t ht ↦ by
    apply tentFun_eq_zero_of_one_le_abs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_tentFun.intervalIntegrable (-1) 0)
      (continuous_tentFun.intervalIntegrable 0 1)]
  have hleft : ∫ t in (-1 : ℝ)..0, tentFun t = 1 / 2 := by
    have hcongr : ∫ t in (-1 : ℝ)..0, tentFun t = ∫ t in (-1 : ℝ)..0, (1 + t : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      rw [tentFun_def, abs_of_nonpos ht.2, sub_neg_eq_add, max_eq_left (by linarith [ht.1])]
    have hadd : ∫ t in (-1 : ℝ)..0, ((1 : ℝ) + t) =
        (∫ _ in (-1 : ℝ)..0, (1 : ℝ)) + ∫ t in (-1 : ℝ)..0, t :=
      intervalIntegral.integral_add intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [hcongr, hadd, intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  have hright : ∫ t in (0 : ℝ)..1, tentFun t = 1 / 2 := by
    have hcongr : ∫ t in (0 : ℝ)..1, tentFun t = ∫ t in (0 : ℝ)..1, (1 - t : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [tentFun_def, abs_of_nonneg ht.1, max_eq_left (by linarith [ht.2])]
    have hsub : ∫ t in (0 : ℝ)..1, ((1 : ℝ) - t) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [hcongr, hsub, intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  rw [hleft, hright]; norm_num

private lemma integral_tentMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t : ℝ, f t ∂tentMeasure = ∫ t : ℝ, tentFun t • f t := by
  rw [tentMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_tentFun.ennreal_ofReal) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (tentFun_nonneg t)]

/-- `tentMeasure` has total mass `1`. -/
theorem tentMeasure_univ : tentMeasure Set.univ = 1 := by
  rw [tentMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_tentFun (.of_forall tentFun_nonneg),
    integral_tentFun, ENNReal.ofReal_one]

/-- `tentMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTentMeasure : IsProbabilityMeasure tentMeasure :=
  ⟨tentMeasure_univ⟩

private lemma tentMeasure_pos_of_open_nonempty_inter_Ioo {U : Set ℝ} (hU : IsOpen U)
    (hne : (U ∩ Set.Ioo (-1 : ℝ) 1).Nonempty) : 0 < tentMeasure U := by
  set J := U ∩ Set.Ioo (-1 : ℝ) 1
  have hJ_open : IsOpen J := hU.inter isOpen_Ioo
  have hJ_pos : 0 < volume J := hJ_open.measure_pos volume hne
  refine lt_of_lt_of_le ?_
    (measure_mono (Set.inter_subset_left (s := U) (t := Set.Ioo (-1 : ℝ) 1)))
  rw [tentMeasure_def, withDensity_apply _ hJ_open.measurableSet, pos_iff_ne_zero]
  intro h0
  rw [setLIntegral_eq_zero_iff' hJ_open.measurableSet
    (measurable_tentFun.ennreal_ofReal).aemeasurable] at h0
  have hvol0 : volume J = 0 := by
    by_contra hne0
    have hae_J : ∀ᵐ t ∂(volume.restrict J), t ∈ J := ae_restrict_mem hJ_open.measurableSet
    have hae_false : ∀ᵐ t ∂(volume.restrict J), False := by
      filter_upwards [ae_restrict_of_ae h0, hae_J] with t ht htJ
      have hpos : 0 < ENNReal.ofReal (tentFun t) :=
        ENNReal.ofReal_pos.mpr (tentFun_pos_of_abs_lt_one (abs_lt.mpr htJ.2))
      exact hpos.ne' (ht htJ)
    have hfalse : (volume.restrict J) Set.univ = 0 := by
      rw [← ae_iff.mp hae_false]
      congr 1; ext t; simp
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hfalse
    exact hne0 hfalse
  exact hJ_pos.ne' hvol0

/-- The topological support of `tentMeasure` is `[-1, 1]`. -/
theorem support_tentMeasure : tentMeasure.support = Set.Icc (-1 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    change tentMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0
    rw [tentMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
    refine (setLIntegral_eq_zero_iff' measurableSet_Icc.compl
      (measurable_tentFun.ennreal_ofReal).aemeasurable).mpr ?_
    filter_upwards with t ht
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have hzero : tentFun t = 0 := by
      apply tentFun_eq_zero_of_one_le_abs
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hzero, ENNReal.ofReal_zero]
  · intro x hx
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    set δ : ℝ := min r (1 / 2)
    have hδ : 0 < δ := lt_min hr (by norm_num)
    refine tentMeasure_pos_of_open_nonempty_inter_Ioo hU ?_
    by_cases hx0 : x ≤ 0
    · refine ⟨x + δ / 2, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring,
          abs_of_pos (half_pos hδ)]
        exact (half_lt_self hδ).trans_le (min_le_left _ _)
      · exact ⟨by linarith [hx.1], by linarith [min_le_right r (1 / 2 : ℝ)]⟩
    · refine ⟨x - δ / 2, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring,
          abs_neg, abs_of_pos (half_pos hδ)]
        exact (half_lt_self hδ).trans_le (min_le_left _ _)
      · have hxpos : 0 < x := lt_of_not_ge hx0
        exact ⟨by linarith [min_le_right r (1 / 2 : ℝ)], by linarith [hx.2]⟩

theorem isCompact_support_tentMeasure : IsCompact tentMeasure.support := by
  rw [support_tentMeasure]; exact isCompact_Icc

theorem norm_unitConstLp_tentMeasure : ‖unitConstLp tentMeasure‖ = 1 := by
  rw [unitConstLp_def,
    Lp.norm_const' (p := 2) (μ := tentMeasure) (c := (1 : ℂ)) two_ne_zero ENNReal.ofNat_ne_top,
    norm_one, Measure.real, tentMeasure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]

/-- `L²(ℝ, tentMeasure)` is infinite-dimensional. -/
theorem not_finiteDimensional_Lp_tentMeasure : ¬ FiniteDimensional ℂ (Lp ℂ 2 tentMeasure) := by
  intro hfin
  set N : ℕ := Module.finrank ℂ (Lp ℂ 2 tentMeasure) + 1
  let s : Fin N → Set ℝ := fun k ↦
    Set.Ioo ((k : ℝ) / ((N : ℝ) + 1)) (((k : ℝ) + 1) / ((N : ℝ) + 1))
  have hs_meas : ∀ k : Fin N, MeasurableSet (s k) := fun _ ↦ measurableSet_Ioo
  have hs_pos : ∀ k : Fin N, 0 < tentMeasure (s k) := fun k ↦ by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsub : s k ⊆ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
      have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      have h0 : 0 ≤ (k : ℝ) / ((N : ℝ) + 1) := div_nonneg hk0 hN1.le
      have h1 : ((k : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr (by linarith)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine tentMeasure_pos_of_open_nonempty_inter_Ioo isOpen_Ioo ?_
    have hmem : ((k : ℝ) + 1 / 2) / ((N : ℝ) + 1) ∈ s k :=
      ⟨div_lt_div_of_pos_right (by linarith) hN1, div_lt_div_of_pos_right (by linarith) hN1⟩
    exact ⟨_, hmem, hsub hmem⟩
  have hs_disj : ∀ j k : Fin N, j ≠ k → Disjoint (s j) (s k) := fun j k hjk ↦ by
    rw [Set.disjoint_left]
    intro t htj htk
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
    · have h1 : ((j : ℝ) + 1) / ((N : ℝ) + 1) ≤ (k : ℝ) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN1.le
      linarith [htj.2, htk.1]
    · have h1 : ((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ (j : ℝ) / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN1.le
      linarith [htj.1, htk.2]
  let f : Fin N → Lp ℂ 2 tentMeasure :=
    fun k ↦ indicatorConstLp 2 (hs_meas k) (measure_ne_top tentMeasure _) (1 : ℂ)
  have hf_ne : ∀ k : Fin N, f k ≠ 0 := fun k hk ↦ by
    have hpos : 0 < ‖f k‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos
        (ENNReal.toReal_pos (hs_pos k).ne' (measure_ne_top tentMeasure _)) _
    rw [hk, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hf_orth : ∀ j k : Fin N, j ≠ k → ⟪f j, f k⟫_ℂ = 0 := fun j k hjk ↦ by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := tentMeasure) (c := (1 : ℂ))
        (hs := hs_meas j) (hμs := measure_ne_top _ _),
      indicatorConstLp_coeFn (p := 2) (μ := tentMeasure) (c := (1 : ℂ))
        (hs := hs_meas k) (hμs := measure_ne_top _ _)] with t hfj hfk
    rw [RCLike.inner_apply, hfj, hfk]
    by_cases ht : t ∈ s j
    · simp [Set.indicator_of_notMem ((Set.disjoint_left.mp (hs_disj j k hjk)) ht)]
    · simp [Set.indicator_of_notMem ht]
  have hli : LinearIndependent ℂ f :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hf_ne hf_orth
  have hle : N ≤ Module.finrank ℂ (Lp ℂ 2 tentMeasure) := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

/-- The rank-one perturbation `rankOneUnitPerturb tentMeasure` is nonzero. -/
theorem rankOneUnitPerturb_tentMeasure_ne_zero : rankOneUnitPerturb tentMeasure ≠ 0 := by
  intro h0
  have happ := DFunLike.congr_fun h0 (unitConstLp tentMeasure)
  rw [rankOneUnitPerturb_apply, inner_self_eq_norm_sq_to_K,
    norm_unitConstLp_tentMeasure] at happ
  simp only [one_pow, map_one, one_smul, zero_apply] at happ
  have h1 : ‖unitConstLp tentMeasure‖ = 0 := by rw [happ, norm_zero]
  linarith [norm_unitConstLp_tentMeasure]

end TentMeasureWitness

/-! ### Part 2: BTB Property of `tentMeasure` and Boundary Limit of `P_+ ρ̃` -/

section TentMeasureBTBAndHardy

private lemma intervalIntegral_sokhotskiKernelSub_symm {y R : ℝ} (hy : 0 < y) (hR : 0 ≤ R) :
    ‖∫ u in (-R)..R, Complex.sokhotskiKernelSub y u‖ ≤ Real.pi := by
  have h1 : Continuous fun u : ℝ ↦ (Real.sokhotskiRealKernel y u : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sokhotskiRealKernel hy.ne')
  have h2 : Continuous fun u : ℝ ↦ Complex.I * (Real.sokhotskiDeltaKernel y u : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_sokhotskiDeltaKernel hy.ne'))
  rw [intervalIntegral.integral_congr fun u _ ↦ Complex.sokhotskiKernelSub_eq_add y u,
    intervalIntegral.integral_add (h1.intervalIntegrable (-R) R) (h2.intervalIntegrable (-R) R),
    intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_zero_of_odd (Real.odd_sokhotskiRealKernel y) R,
    Complex.ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, Real.integral_sokhotskiDeltaKernel hy (-R) R,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hle := Real.arctan_lt_pi_div_two (R / y)
  have hge := Real.neg_pi_div_two_lt_arctan (-R / y)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right
    (by linarith) hy.le)))]
  linarith

/-- Uniform upper half-plane bound `‖B tentMeasure z‖ ≤ 6 + π` for `0 < z.im`. -/
theorem norm_borelTransform_tentMeasure_le (z : ℂ) (hz : 0 < z.im) :
    ‖borelTransform tentMeasure z‖ ≤ 6 + Real.pi := by
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hy : 0 < y := hz
  have hz_eq : z = (x : ℂ) + Complex.I * (y : ℂ) := Complex.ext (by simp [x]) (by simp [y])
  have hkern : ∀ t : ℝ, ((t : ℂ) - z)⁻¹ = Complex.sokhotskiKernelSub y (t - x) := fun t ↦ by
    rw [hz_eq, Complex.sokhotskiKernelSub_def]; congr 1; push_cast; ring
  have hint_eq : borelTransform tentMeasure z =
      ∫ t : ℝ, (tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x) := by
    rw [borelTransform_def, integral_tentMeasure_eq]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.real_smul, hkern]
  rw [hint_eq]
  by_cases hx2 : 2 ≤ |x|
  · have hbound : ∀ t : ℝ,
        ‖(tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x)‖ ≤ tentFun t := fun t ↦ by
      by_cases ht1 : 1 ≤ |t|
      · conv_lhs =>
          rw [tentFun_eq_zero_of_one_le_abs ht1, Complex.ofReal_zero, zero_mul, norm_zero]
        exact tentFun_nonneg t
      · have ht_lt : |t| < 1 := lt_of_not_ge ht1
        have htx_ge : 1 ≤ |t - x| := by
          have := abs_sub_abs_le_abs_sub x t
          rw [abs_sub_comm] at this
          linarith
        have htx_ne : t - x ≠ 0 := abs_pos.mp (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentFun_nonneg t)]
        calc tentFun t * ‖Complex.sokhotskiKernelSub y (t - x)‖
            ≤ tentFun t * |t - x|⁻¹ :=
              mul_le_mul_of_nonneg_left (Complex.norm_sokhotskiKernelSub_le_inv_abs htx_ne)
                (tentFun_nonneg t)
          _ ≤ tentFun t * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ htx_ge) (tentFun_nonneg t)
          _ = tentFun t := mul_one _
    have hint_f : Integrable
        (fun t : ℝ ↦ (tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x)) volume := by
      have hcont : Continuous
          (fun t : ℝ ↦ (tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x)) :=
        (Complex.continuous_ofReal.comp continuous_tentFun).mul
          ((Complex.continuous_sokhotskiKernelSub hy.ne').comp (continuous_id.sub continuous_const))
      exact integrable_tentFun.mono' hcont.aestronglyMeasurable (.of_forall hbound)
    calc ‖∫ t : ℝ, (tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x)‖
        ≤ ∫ t : ℝ, ‖(tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, tentFun t := integral_mono hint_f.norm integrable_tentFun hbound
      _ = 1 := integral_tentFun
      _ ≤ 6 + Real.pi := by linarith [Real.pi_pos]
  · have hx_lt : |x| < 2 := lt_of_not_ge hx2
    have hcomp : ∀ t : ℝ, t ∉ Set.Icc (x - 3) (x + 3) →
        (tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x) = 0 := fun t ht ↦ by
      have ht1 : 1 ≤ |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        have hx_abs := abs_lt.mp hx_lt
        rcases ht with ht | ht
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [tentFun_eq_zero_of_one_le_abs ht1, Complex.ofReal_zero, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x - 3 ≤ x + 3)]
    have hdecomp :
        (∫ t in (x - 3)..(x + 3), (tentFun t : ℂ) * Complex.sokhotskiKernelSub y (t - x)) =
          (tentFun x : ℂ) * (∫ t in (x - 3)..(x + 3), Complex.sokhotskiKernelSub y (t - x)) +
            ∫ t in (x - 3)..(x + 3),
              ((tentFun t - tentFun x : ℝ) : ℂ) * Complex.sokhotskiKernelSub y (t - x) := by
      have hk_int : IntervalIntegrable
          (fun t : ℝ ↦ (tentFun x : ℂ) * Complex.sokhotskiKernelSub y (t - x)) volume
          (x - 3) (x + 3) :=
        (continuous_const.mul ((Complex.continuous_sokhotskiKernelSub hy.ne').comp
          (continuous_id.sub continuous_const))).intervalIntegrable _ _
      have hr_int : IntervalIntegrable
          (fun t : ℝ ↦ ((tentFun t - tentFun x : ℝ) : ℂ) * Complex.sokhotskiKernelSub y (t - x))
          volume (x - 3) (x + 3) :=
        ((Complex.continuous_ofReal.comp (continuous_tentFun.sub continuous_const)).mul
          ((Complex.continuous_sokhotskiKernelSub hy.ne').comp
            (continuous_id.sub continuous_const))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hk_int hr_int]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      push_cast; ring
    have hterm1 :
        ‖(tentFun x : ℂ) * ∫ t in (x - 3)..(x + 3), Complex.sokhotskiKernelSub y (t - x)‖ ≤
          Real.pi := by
      have hshift : ∫ t in (x - 3)..(x + 3), Complex.sokhotskiKernelSub y (t - x) =
          ∫ u in (-3 : ℝ)..3, Complex.sokhotskiKernelSub y u := by
        rw [intervalIntegral.integral_comp_sub_right (Complex.sokhotskiKernelSub y) x]
        congr 1 <;> ring
      rw [hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentFun_nonneg x)]
      calc tentFun x * ‖∫ u in (-3 : ℝ)..3, Complex.sokhotskiKernelSub y u‖
          ≤ 1 * Real.pi := mul_le_mul (tentFun_le_one x)
            (intervalIntegral_sokhotskiKernelSub_symm hy (by norm_num))
            (norm_nonneg _) zero_le_one
        _ = Real.pi := one_mul _
    have hterm2 :
        ‖∫ t in (x - 3)..(x + 3),
            ((tentFun t - tentFun x : ℝ) : ℂ) * Complex.sokhotskiKernelSub y (t - x)‖ ≤
          6 := by
      have hle1 : ∀ t ∈ Set.uIcc (x - 3) (x + 3),
          ‖((tentFun t - tentFun x : ℝ) : ℂ) * Complex.sokhotskiKernelSub y (t - x)‖ ≤ 1 := by
        intro t _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases htx : t - x = 0
        · have hteq : t = x := sub_eq_zero.mp htx
          rw [hteq, sub_self, abs_zero, zero_mul]; exact zero_le_one
        · calc |tentFun t - tentFun x| * ‖Complex.sokhotskiKernelSub y (t - x)‖
              ≤ |t - x| * |t - x|⁻¹ :=
                mul_le_mul (abs_tentFun_sub_le t x) (Complex.norm_sokhotskiKernelSub_le_inv_abs htx)
                  (norm_nonneg _) (abs_nonneg _)
            _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr htx)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        fun t ht ↦ hle1 t (Set.uIoc_subset_uIcc ht)
      rwa [show x + 3 - (x - 3) = 6 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        one_mul] at hnorm
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith)

/-- `tentMeasure` satisfies the Borel Transform Boundedness (BTB) property. -/
theorem hasBTBProperty_tentMeasure : HasBTBProperty tentMeasure :=
  (hasBTBProperty_iff tentMeasure).mpr ⟨6 + Real.pi, norm_borelTransform_tentMeasure_le⟩

theorem btbRealDensity_tentMeasure_ae :
    btbRealDensity tentMeasure =ᵐ[volume] tentFun := by
  have hrn : tentMeasure.rnDeriv volume =ᵐ[volume] fun t : ℝ ↦ ENNReal.ofReal (tentFun t) := by
    rw [tentMeasure_def]
    exact Measure.rnDeriv_withDensity volume measurable_tentFun.ennreal_ofReal
  filter_upwards [hrn] with t ht
  rw [btbRealDensity_def, ht, ENNReal.toReal_ofReal (tentFun_nonneg t)]

theorem btbDensity_tentMeasure_ae :
    btbDensity tentMeasure =ᵐ[volume] fun t : ℝ ↦ (tentFun t : ℂ) := by
  filter_upwards [btbRealDensity_tentMeasure_ae] with t ht
  rw [btbDensity_eq_ofReal_btbRealDensity, ht]

private lemma tendsto_im_borelTransform_tentMeasure (x : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (borelTransform tentMeasure ((x : ℂ) + Complex.I * (ε : ℂ))).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * tentFun x)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ : ℝ := η / (2 * Real.pi)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have harc : Tendsto
      (fun ε : ℝ ↦ Real.pi - (Real.arctan (δ / ε) - Real.arctan (-δ / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ δ / ε) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun ε : ℝ ↦ -δ / ε) (𝓝[>] (0 : ℝ)) atBot := by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hδ) tendsto_inv_nhdsGT_zero
    have hlim := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1).sub
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp h2)
    simpa only [Function.comp_apply, sub_neg_eq_add, add_halves, sub_self] using
      (tendsto_const_nhds (x := Real.pi)).sub hlim
  have hev_arc : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.pi - (Real.arctan (δ / ε) - Real.arctan (-δ / ε)) < η / 2 :=
    harc.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [self_mem_nhdsWithin, hev_arc] with ε (hε : 0 < ε) hε_arc
  have hK_int : Integrable (fun t : ℝ ↦ Real.sokhotskiDeltaKernel ε (t - x)) volume :=
    (Real.integrable_sokhotskiDeltaKernel hε.ne').comp_sub_right x
  have hK_univ : ∫ t : ℝ, Real.sokhotskiDeltaKernel ε (t - x) = Real.pi := by
    rw [integral_sub_right_eq_self (Real.sokhotskiDeltaKernel ε) x]
    have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      (Real.integrable_sokhotskiDeltaKernel hε.ne').integrableOn
      (Real.integrable_sokhotskiDeltaKernel hε.ne').integrableOn
    have hneg : (∫ ω in Iic (0 : ℝ), Real.sokhotskiDeltaKernel ε ω) = Real.pi / 2 := by
      have hc := integral_comp_neg_Ioi (0 : ℝ) (Real.sokhotskiDeltaKernel ε)
      rw [neg_zero] at hc
      rw [← hc, setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦
        Real.sokhotskiDeltaKernel_neg_right ε ω, Real.integral_Ioi_sokhotskiDeltaKernel hε]
    rw [hneg, Real.integral_Ioi_sokhotskiDeltaKernel hε, add_halves] at hsum
    exact hsum.symm
  have hKf_int : Integrable
      (fun t : ℝ ↦ Real.sokhotskiDeltaKernel ε (t - x) * (tentFun t - tentFun x)) volume := by
    refine hK_int.mono' (((Real.continuous_sokhotskiDeltaKernel hε.ne').comp
      (continuous_id.sub continuous_const)).mul
      (continuous_tentFun.sub continuous_const)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hε.le _)]
    have h1 : |tentFun t - tentFun x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [tentFun_nonneg t, tentFun_le_one t, tentFun_nonneg x,
        tentFun_le_one x]
    exact mul_le_of_le_one_right (Real.sokhotskiDeltaKernel_nonneg hε.le _) h1
  have him_eq :
      (borelTransform tentMeasure ((x : ℂ) + Complex.I * (ε : ℂ))).im - Real.pi * tentFun x =
        ∫ t : ℝ, Real.sokhotskiDeltaKernel ε (t - x) * (tentFun t - tentFun x) := by
    rw [im_borelTransform_add_I_mul tentMeasure x hε, integral_tentMeasure_eq]
    have h1 : (∫ t : ℝ, tentFun t • Real.sokhotskiDeltaKernel ε (t - x)) =
        ∫ t : ℝ, Real.sokhotskiDeltaKernel ε (t - x) * tentFun t :=
      integral_congr_ae (.of_forall fun t ↦ by simp only [smul_eq_mul, mul_comm])
    rw [h1, ← hK_univ, ← integral_mul_const]
    rw [← integral_sub (hKf_int.add (hK_int.mul_const (tentFun x)) |>.congr
      (.of_forall fun t ↦ by
        simp only [Pi.add_apply]
        rw [show t - x = -x + t by ring]
        ring)) (hK_int.mul_const (tentFun x))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    ring
  have hdom : ∀ t : ℝ,
      |Real.sokhotskiDeltaKernel ε (t - x) * (tentFun t - tentFun x)| ≤
        δ * Real.sokhotskiDeltaKernel ε (t - x) +
          (Metric.ball x δ)ᶜ.indicator (fun t : ℝ ↦ Real.sokhotskiDeltaKernel ε (t - x)) t := by
    intro t
    rw [abs_mul, abs_of_nonneg (Real.sokhotskiDeltaKernel_nonneg hε.le _)]
    by_cases ht : t ∈ Metric.ball x δ
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), add_zero, mul_comm]
      have hdist : |t - x| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht
      exact mul_le_mul_of_nonneg_right ((abs_tentFun_sub_le t x).trans hdist.le)
        (Real.sokhotskiDeltaKernel_nonneg hε.le _)
    · rw [Set.indicator_of_mem ht]
      have h1 : |tentFun t - tentFun x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [tentFun_nonneg t, tentFun_le_one t, tentFun_nonneg x,
          tentFun_le_one x]
      have hle := mul_le_of_le_one_right (Real.sokhotskiDeltaKernel_nonneg hε.le (t - x)) h1
      linarith [mul_nonneg hδ.le (Real.sokhotskiDeltaKernel_nonneg hε.le (t - x))]
  have hcompl_int :
      (∫ t : ℝ, (Metric.ball x δ)ᶜ.indicator (fun t : ℝ ↦ Real.sokhotskiDeltaKernel ε (t - x)) t) =
        Real.pi - (Real.arctan (δ / ε) - Real.arctan (-δ / ε)) := by
    have hball_eq : Metric.ball x δ = Set.Ioo (x - δ) (x + δ) := Real.ball_eq_Ioo x δ
    have hadd := MeasureTheory.integral_add_compl (s := Metric.ball x δ) measurableSet_ball hK_int
    rw [hK_univ] at hadd
    have hint_ball :
        (∫ t in Metric.ball x δ, Real.sokhotskiDeltaKernel ε (t - x)) =
          Real.arctan (δ / ε) - Real.arctan (-δ / ε) := by
      rw [hball_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ),
        intervalIntegral.integral_comp_sub_right (Real.sokhotskiDeltaKernel ε) x,
        show x - δ - x = -δ by ring, show x + δ - x = δ by ring,
        Real.integral_sokhotskiDeltaKernel hε (-δ) δ]
    rw [integral_indicator measurableSet_ball.compl, ← hadd, hint_ball]
    ring
  rw [Real.dist_eq, him_eq]
  calc |∫ t : ℝ, Real.sokhotskiDeltaKernel ε (t - x) * (tentFun t - tentFun x)|
      ≤ ∫ t : ℝ, |Real.sokhotskiDeltaKernel ε (t - x) * (tentFun t - tentFun x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, (δ * Real.sokhotskiDeltaKernel ε (t - x) +
          (Metric.ball x δ)ᶜ.indicator (fun t : ℝ ↦ Real.sokhotskiDeltaKernel ε (t - x)) t) :=
        integral_mono hKf_int.norm ((hK_int.const_mul δ).add
          (hK_int.indicator measurableSet_ball.compl)) hdom
    _ = δ * Real.pi + (Real.pi - (Real.arctan (δ / ε) - Real.arctan (-δ / ε))) := by
        rw [integral_add (hK_int.const_mul δ) (hK_int.indicator measurableSet_ball.compl),
          integral_const_mul, hK_univ, hcompl_int]
    _ < η / 2 + η / 2 := by
        have hdp : δ * Real.pi = η / 2 := by
          dsimp only [δ]
          field_simp [Real.pi_ne_zero]
        linarith
    _ = η := add_halves η

/-- Boundary imaginary-part identity for `tentMeasure`:
`(2πi (P_+ ρ̃)(x)).im = π tentFun(x)` for Lebesgue-almost every `x ∈ ℝ`. -/
theorem ae_im_two_pi_I_mul_hardyProj_tentMeasure :
    ∀ᵐ x : ℝ ∂volume,
      (2 * (Real.pi : ℂ) * Complex.I *
        (hardyRieszProj (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure)) x).im =
        Real.pi * tentFun x := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have htend_ε : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall hε_pos⟩
  have htend_L2 :
      Tendsto (fun n ↦ hardyRieszReg (ε n) (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure))
        atTop (𝓝 (hardyRieszProj (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure))) :=
    (tendsto_hardyRieszReg_apply _).comp htend_ε
  obtain ⟨ns, hns, hae_lim⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp htend_L2).exists_seq_tendsto_ae
  have hae_reg : ∀ᵐ x : ℝ ∂volume, ∀ k : ℕ,
      hardyRieszReg (ε (ns k)) (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure) x =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          borelTransform tentMeasure ((x : ℂ) + Complex.I * (ε (ns k) : ℂ)) :=
    ae_all_iff.mpr fun k ↦
      coeFn_hardyRieszReg_btbDensityL2 tentMeasure hasBTBProperty_tentMeasure (hε_pos (ns k))
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  filter_upwards [hae_lim, hae_reg] with x hx_lim hx_reg
  have hlim1 :
      Tendsto
        (fun k ↦
          (2 * (Real.pi : ℂ) * Complex.I *
            hardyRieszReg (ε (ns k))
              (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure) x).im)
        atTop
        (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
          (hardyRieszProj (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure)) x).im) :=
    (Complex.continuous_im.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      hx_lim
  have hlim2 :
      Tendsto
        (fun k ↦
          (2 * (Real.pi : ℂ) * Complex.I *
            hardyRieszReg (ε (ns k))
              (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure) x).im)
        atTop (𝓝 (Real.pi * tentFun x)) := by
    have ht_sub : Tendsto (fun k ↦ ε (ns k)) atTop (𝓝[>] (0 : ℝ)) :=
      htend_ε.comp hns.tendsto_atTop
    refine ((tendsto_im_borelTransform_tentMeasure x).comp ht_sub).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hx_reg k, ← mul_assoc, mul_inv_cancel₀ h2piI, one_mul]
  exact tendsto_nhds_unique hlim1 hlim2

/-- `P_+ (tentFun)` is nonzero in `L²(ℝ)`. -/
theorem hardyRieszProj_btbDensityL2_tentMeasure_ne_zero :
    hardyRieszProj (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure) ≠ 0 := by
  intro h0
  have hae : ∀ᵐ x : ℝ ∂volume, (0 : ℝ) = Real.pi * tentFun x := by
    filter_upwards [ae_im_two_pi_I_mul_hardyProj_tentMeasure,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hz
    rw [h0, hz, Pi.zero_apply, mul_zero, Complex.zero_im] at hx
    exact hx
  have hpos_vol : volume (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]; norm_num
  obtain ⟨x, hxIoo, hxeq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos_vol (ae_restrict_of_ae hae)
  have htpos : 0 < Real.pi * tentFun x :=
    mul_pos Real.pi_pos (tentFun_pos_of_abs_lt_one (abs_lt.mpr
      ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩))
  linarith

/-- `P_+ (tentFun)` is not `tentMeasure`-almost everywhere constant. -/
theorem not_ae_const_tentMeasure_hardyProjBtbLinf (c : ℂ) :
    ¬ (∀ᵐ x ∂tentMeasure, hardyProjBtbLinf tentMeasure hasBTBProperty_tentMeasure x = c) := by
  intro hconst
  have hae_vol_Ioo : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-1 : ℝ) 1 →
      hardyProjBtbLinf tentMeasure hasBTBProperty_tentMeasure x = c := by
    have hnull : tentMeasure {x : ℝ |
        hardyProjBtbLinf tentMeasure hasBTBProperty_tentMeasure x ≠ c} = 0 :=
      ae_iff.mp hconst
    have hnull' : (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (tentFun t))) {x : ℝ |
        hardyProjBtbLinf tentMeasure hasBTBProperty_tentMeasure x ≠ c} = 0 := by
      rwa [← tentMeasure_def]
    rw [withDensity_apply_eq_zero measurable_tentFun.ennreal_ofReal] at hnull'
    have hnull_ae : ∀ᵐ x ∂volume,
        x ∉ ({x : ℝ | ENNReal.ofReal (tentFun x) ≠ 0} ∩
          {x : ℝ | hardyProjBtbLinf tentMeasure hasBTBProperty_tentMeasure x ≠ c}) :=
      ae_iff.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hnull')
    filter_upwards [hnull_ae] with x hx hxIoo
    by_contra hne
    have hpos : 0 < ENNReal.ofReal (tentFun x) :=
      ENNReal.ofReal_pos.mpr (tentFun_pos_of_abs_lt_one (abs_lt.mpr hxIoo))
    exact hx ⟨hpos.ne', hne⟩
  have hae_im : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-1 : ℝ) 1 →
      (2 * (Real.pi : ℂ) * Complex.I * c).im = Real.pi * tentFun x := by
    filter_upwards [hae_vol_Ioo, ae_im_two_pi_I_mul_hardyProj_tentMeasure,
      coeFn_hardyProjBtbLinf tentMeasure hasBTBProperty_tentMeasure] with x h1 h2 h3 hx
    rw [← h1 hx, h3, h2]
  have hvol1 : volume (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  have hvol2 : volume (Set.Ioo (3 / 4 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  obtain ⟨x₁, hx₁, heq₁⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hvol1 (ae_restrict_of_ae hae_im)
  obtain ⟨x₂, hx₂, heq₂⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hvol2 (ae_restrict_of_ae hae_im)
  have hx₁_Ioo : x₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂_Ioo : x₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have ht₁ : 3 / 4 < tentFun x₁ := by
    rw [tentFun_def]
    have hx₁_abs : |x₁| < 1 / 4 := abs_lt.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
    exact lt_max_of_lt_left (by linarith)
  have ht₂ : tentFun x₂ < 1 / 4 := by
    rw [tentFun_def, abs_of_pos (by linarith [hx₂.1])]
    exact max_lt (by linarith [hx₂.1]) (by norm_num)
  have hcmp₁ : (3 / 4 : ℝ) * Real.pi < (2 * (Real.pi : ℂ) * Complex.I * c).im := by
    rw [heq₁ hx₁_Ioo]; nlinarith [Real.pi_pos]
  have hcmp₂ : (2 * (Real.pi : ℂ) * Complex.I * c).im < (1 / 4 : ℝ) * Real.pi := by
    rw [heq₂ hx₂_Ioo]; nlinarith [Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- `ρ`-almost everywhere inverse identity `psiDenom ρ hBTB w * psiGamma ρ hBTB w = 1`
on `ball 0 (btbSmallRadius ρ hBTB)`. -/
theorem ae_psiDenom_mul_psiGamma_rho (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :
    ∀ᵐ x ∂ρ, psiDenom ρ hBTB w x * psiGamma ρ hBTB w x = 1 :=
  (absolutelyContinuous_of_hasBTBProperty ρ hBTB).ae_eq <| by
    filter_upwards [Lp.coeFn_mul (psiDenom ρ hBTB w) (psiGamma ρ hBTB w),
      Lp.coeFn_one (E := ℂ) (μ := volume),
      Lp.ext_iff.mp (psiDenom_mul_psiGamma hw)] with x h1 h2 h3
    simp only [Pi.mul_apply, Pi.one_apply] at h1 h2
    rw [← h1, h3, h2]

/-- `ρ`-almost everywhere pointwise expansion of `psiDenom ρ hBTB w`. -/
theorem ae_psiDenom_eq_rho (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (w : ℂ) :
    ∀ᵐ x ∂ρ, psiDenom ρ hBTB w x =
      1 + 2 * (Real.pi : ℂ) * Complex.I * w * hardyProjBtbLinf ρ hBTB x :=
  (absolutelyContinuous_of_hasBTBProperty ρ hBTB).ae_eq <| by
    filter_upwards [Lp.coeFn_add (1 : Lp ℂ ∞ volume)
        ((2 * (Real.pi : ℂ) * Complex.I * w) • hardyProjBtbLinf ρ hBTB),
      Lp.coeFn_one (E := ℂ) (μ := volume),
      Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I * w) (hardyProjBtbLinf ρ hBTB)] with
        x h1 h2 h3
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [psiDenom_def, h1, h2, h3]

end TentMeasureBTBAndHardy

end Papers.arxiv_2012_01070
