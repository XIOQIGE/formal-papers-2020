module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen,
   Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo, "Compressive Sensing Based Joint Activity
   and Data Detection for Grant-Free Massive IoT Access", arXiv:2011.07928 (v1),
   https://arxiv.org/abs/2011.07928v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Phase-Transition Sparsity and SNR Noise-Variance Initializations

Formalization under standard Lean axioms of the Gaussian soft-thresholding second-moment identity
on `ProbabilityTheory.gaussianPDFReal 0 1` and
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`, repaired $\ell_1$ phase-transition
sparsity initialization, literal-formula pole counterexamples, and signal-to-noise-ratio (SNR)
noise-variance initialization from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo
(`arXiv:2011.07928v1`).

## Main declarations

- **Phase-transition sparsity initialization & pole counterexamples**:
  `phaseTransitionDenom`, `phaseTransitionDenom_eq_sub_two_mul_integral`,
  `c_sq_lt_phaseTransitionDenom`, `phaseTransitionDenom_pos`, `phaseTransitionObj`,
  `phaseTransitionObj_le_div`, `phaseTransitionInit`, `phaseTransitionInit_mem_Ioc`,
  `phaseTransitionObjRaw`, `phaseTransitionObjRaw_gt_one_witness`,
  `phaseTransitionObjRaw_neg_witness`, and `not_bddAbove_phaseTransitionObjRaw`.
- **SNR-based noise-variance initialization**:
  `snrNoiseInit`, `snrNoiseInit_nonneg`, and `integral_snrNoiseInit_eq_of_snr`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`):
  - Section III-C-1: phase-transition sparsity initialization
    (, Eq. (23)) and SNR-based noise-variance initialization
    (, Eq. (24)).

## Formalization Notes

- **Section III-C-1, Eq. (23)**: Prints
  `[(1+c)^2\Phi(-c) - c\phi(c)]` instead of the Gaussian soft-thresholding risk
  `[(1+c^2)\Phi(-c) - c\phi(c)]` (`phaseTransitionDenom_eq_sub_two_mul_integral`), creating a
  sign-change pole in the denominator on `(1/5, 1/4)` so the printed expression exceeds `1` at
  `c = 1/5`, becomes negative at `c = 1/4`, and is unbounded above on `(0, \infty)` for the
  paper's benchmark dimensions `M = 70, K = 500` (`phaseTransitionObjRaw_gt_one_witness`,
  `phaseTransitionObjRaw_neg_witness`, `not_bddAbove_phaseTransitionObjRaw`).
-/

@[expose] public section

namespace Papers.arxiv_2011_07928

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate Matrix NNReal Topology

/-! ### Private Standard Normal Calculus Helpers -/

private lemma gaussianPDFReal_zero_one_eq (z : ℝ) :
    gaussianPDFReal 0 1 z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma gaussianPDFReal_zero_one_pos (z : ℝ) : 0 < gaussianPDFReal 0 1 z := by
  rw [gaussianPDFReal_zero_one_eq]; positivity

private lemma gaussianPDFReal_zero_one_nonneg (z : ℝ) : 0 ≤ gaussianPDFReal 0 1 z :=
  (gaussianPDFReal_zero_one_pos z).le

private lemma gaussianPDFReal_zero_one_neg (z : ℝ) :
    gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
  simp [gaussianPDFReal_zero_one_eq]

private lemma hasDerivAt_gaussianPDFReal_zero_one (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hfn : gaussianPDFReal 0 1 = fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_eq
  rw [hfn]
  have hquad : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z := by
    convert ((hasDerivAt_pow 2 z).neg).div_const 2 using 1; ring
  exact (hquad.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma integral_Ioi_gaussianPDFReal_zero_one (c : ℝ) :
    ∫ t in Set.Ioi c, gaussianPDFReal 0 1 t = cdf (gaussianReal 0 1) (-c) := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero c]
  simp

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) := by
  rw [show cdf (gaussianReal 0 1) = fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2 from
    funext TauCeti.Probability.cdf_gaussianReal_zero_one]
  exact (continuous_const.add
    (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _))).div_const _

private lemma integrableOn_pow_mul_gaussianPDFReal (n : ℕ) (s : Set ℝ) :
    IntegrableOn (fun z : ℝ ↦ z ^ n * gaussianPDFReal 0 1 z) s := by
  have hg := integrable_rpow_mul_exp_neg_mul_sq (b := (2 : ℝ)⁻¹) (by norm_num)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : (-1 : ℝ) < (n : ℝ))
  rw [show (fun z : ℝ ↦ z ^ n * gaussianPDFReal 0 1 z) =
    fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (z ^ (n : ℝ) * Real.exp (-(2 : ℝ)⁻¹ * z ^ 2)) from
    funext fun z ↦ by rw [gaussianPDFReal_zero_one_eq, Real.rpow_natCast]; ring_nf]
  exact (hg.const_mul _).integrableOn

private lemma integrableOn_sub_sq_mul_gaussianPDFReal (c : ℝ) :
    IntegrableOn (fun z : ℝ ↦ (z - c) ^ 2 * gaussianPDFReal 0 1 z) (Set.Ioi c) := by
  rw [show (fun z : ℝ ↦ (z - c) ^ 2 * gaussianPDFReal 0 1 z) =
    fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z - (2 * c) * (z ^ 1 * gaussianPDFReal 0 1 z) +
      c ^ 2 * (z ^ 0 * gaussianPDFReal 0 1 z) from
    funext fun z ↦ by simp only [pow_zero, pow_one]; ring]
  exact ((integrableOn_pow_mul_gaussianPDFReal 2 _).sub
    ((integrableOn_pow_mul_gaussianPDFReal 1 _).const_mul _)).add
    ((integrableOn_pow_mul_gaussianPDFReal 0 _).const_mul _)

private lemma tendsto_pow_mul_gaussianPDFReal_atTop (n : ℕ) :
    Tendsto (fun z : ℝ ↦ z ^ n * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (2 : ℝ)⁻¹)
    (by norm_num) (n : ℝ)).mono_left atTop_le_cocompact
  have hfn : (fun z : ℝ ↦ z ^ n * gaussianPDFReal 0 1 z) =ᶠ[atTop]
      fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (|z| ^ (n : ℝ) * Real.exp (-(2 : ℝ)⁻¹ * z ^ 2)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    rw [gaussianPDFReal_zero_one_eq, abs_of_nonneg hz, Real.rpow_natCast]
    ring_nf
  refine Tendsto.congr' hfn.symm ?_
  simpa using ht.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma integral_Ioi_sub_sq_mul_gaussianPDFReal (c : ℝ) :
    ∫ z in Set.Ioi c, (z - c) ^ 2 * gaussianPDFReal 0 1 z =
      (1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c := by
  let F : ℝ → ℝ := fun z ↦ -(z - 2 * c) * gaussianPDFReal 0 1 z
  let g : ℝ → ℝ := fun z ↦ ((z - c) ^ 2 - (1 + c ^ 2)) * gaussianPDFReal 0 1 z
  have hderiv : ∀ z ∈ Set.Ici c, HasDerivAt F (g z) z := fun z _ ↦
    (((hasDerivAt_id z).sub_const (2 * c)).neg.mul
      (hasDerivAt_gaussianPDFReal_zero_one z)).congr_deriv (by
        simp only [g, Pi.neg_apply, id_eq]; ring)
  have hg_int : IntegrableOn g (Set.Ioi c) := by
    rw [show g = fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z -
      (2 * c) * (z ^ 1 * gaussianPDFReal 0 1 z) -
      1 * (z ^ 0 * gaussianPDFReal 0 1 z) from
      funext fun z ↦ by simp only [g, pow_zero, pow_one]; ring]
    exact ((integrableOn_pow_mul_gaussianPDFReal 2 _).sub
      ((integrableOn_pow_mul_gaussianPDFReal 1 _).const_mul _)).sub
      ((integrableOn_pow_mul_gaussianPDFReal 0 _).const_mul _)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    rw [show F = fun z ↦ -(z ^ 1 * gaussianPDFReal 0 1 z) +
      (2 * c) * (z ^ 0 * gaussianPDFReal 0 1 z) from
      funext fun z ↦ by simp only [F, pow_zero, pow_one]; ring]
    simpa using (tendsto_pow_mul_gaussianPDFReal_atTop 1).neg.add
      ((tendsto_pow_mul_gaussianPDFReal_atTop 0).const_mul (2 * c))
  have hftc : ∫ z in Set.Ioi c, g z = 0 - F c :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int hF_top
  have hFc : 0 - F c = -c * gaussianPDFReal 0 1 c := by dsimp only [F]; ring
  have hsplit : (fun z : ℝ ↦ (z - c) ^ 2 * gaussianPDFReal 0 1 z) =
      fun z ↦ g z + (1 + c ^ 2) * gaussianPDFReal 0 1 z :=
    funext fun z ↦ by dsimp only [g]; ring
  rw [hsplit, integral_add hg_int ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _),
    hftc, hFc, integral_const_mul, integral_Ioi_gaussianPDFReal_zero_one]
  ring

private lemma softThresholdRisk_pos (c : ℝ) :
    0 < (1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c := by
  rw [← integral_Ioi_sub_sq_mul_gaussianPDFReal]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_zero_one_nonneg z))
    (integrableOn_sub_sq_mul_gaussianPDFReal c)).mpr ?_
  have hsub : Set.Ioi c ⊆ Function.support (fun z : ℝ ↦ (z - c) ^ 2 * gaussianPDFReal 0 1 z) :=
    fun z (hz : c < z) ↦ mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hz.ne'))
      (gaussianPDFReal_zero_one_pos z).ne'
  exact (isOpen_Ioi.measure_pos volume (Set.nonempty_Ioi (a := c))).trans_le
    (measure_mono (Set.subset_inter hsub Set.Subset.rfl))

private lemma two_mul_softThresholdRisk_lt_one {c : ℝ} (hc : 0 < c) :
    2 * ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) < 1 := by
  rw [← integral_Ioi_sub_sq_mul_gaussianPDFReal]
  have hint_sub := integrableOn_sub_sq_mul_gaussianPDFReal c
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) := by
    rw [← integrableOn_univ]; exact integrableOn_pow_mul_gaussianPDFReal 2 Set.univ
  have huniv : ∫ z : ℝ, z ^ 2 * gaussianPDFReal 0 1 z = 1 := by
    have hpos : ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * gaussianPDFReal 0 1 z = 1 / 2 := by
      have h0 := integral_Ioi_sub_sq_mul_gaussianPDFReal 0
      simp only [sub_zero, sq, zero_mul, add_zero, one_mul, neg_zero] at h0 ⊢
      rw [h0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    have hneg : ∫ z in Set.Iic (0 : ℝ), z ^ 2 * gaussianPDFReal 0 1 z = 1 / 2 := by
      have hmap := _root_.MeasurableEmbedding.setIntegral_map (μ := volume)
        (Homeomorph.neg ℝ).measurableEmbedding (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z)
        (Set.Iic 0)
      simp only [Homeomorph.coe_neg, Measure.map_neg_eq_self, neg_preimage, neg_Iic, neg_zero,
        neg_sq, gaussianPDFReal_zero_one_neg] at hmap
      exact hmap.trans (MeasureTheory.integral_Ici_eq_integral_Ioi.trans hpos)
    have hadd := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_sq
    rw [Set.compl_Iic, hneg, hpos] at hadd
    linarith
  have hlt : ∫ z in Set.Ioi c, (z - c) ^ 2 * gaussianPDFReal 0 1 z <
      ∫ z in Set.Ioi c, z ^ 2 * gaussianPDFReal 0 1 z := by
    rw [← sub_pos, ← integral_sub hint_sq.integrableOn hint_sub]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_sq.integrableOn.sub hint_sub)).mpr ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z (hz : c < z) ↦ ?_)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by nlinarith)
        (gaussianPDFReal_zero_one_nonneg z))
    · have hsub : Set.Ioi c ⊆ Function.support
          ((fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) -
            fun z : ℝ ↦ (z - c) ^ 2 * gaussianPDFReal 0 1 z) := by
        intro z (hz : c < z)
        simp only [Function.mem_support, Pi.sub_apply]
        exact sub_ne_zero.mpr
          (mul_lt_mul_of_pos_right (by nlinarith) (gaussianPDFReal_zero_one_pos z)).ne'
      exact (isOpen_Ioi.measure_pos volume (Set.nonempty_Ioi (a := c))).trans_le
        (measure_mono (Set.subset_inter hsub Set.Subset.rfl))
  have hIio : ∫ z in Set.Iio (-c), z ^ 2 * gaussianPDFReal 0 1 z =
      ∫ z in Set.Ioi c, z ^ 2 * gaussianPDFReal 0 1 z := by
    have hmap := _root_.MeasurableEmbedding.setIntegral_map (μ := volume)
      (Homeomorph.neg ℝ).measurableEmbedding (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z)
      (Set.Ioi c)
    simp only [Homeomorph.coe_neg, Measure.map_neg_eq_self, neg_preimage, neg_Ioi,
      neg_sq, gaussianPDFReal_zero_one_neg] at hmap
    exact hmap.symm
  have hunion : (∫ z in Set.Iio (-c), z ^ 2 * gaussianPDFReal 0 1 z) +
      ∫ z in Set.Ioi c, z ^ 2 * gaussianPDFReal 0 1 z ≤
      ∫ z : ℝ, z ^ 2 * gaussianPDFReal 0 1 z := by
    rw [← setIntegral_union (Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ ↦ by
        simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith)
      measurableSet_Ioi hint_sq.integrableOn hint_sq.integrableOn]
    exact (setIntegral_mono_set hint_sq.integrableOn
      (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_zero_one_nonneg z))
      (ae_of_all _ fun z _ ↦ Set.mem_univ z)).trans_eq setIntegral_univ
  rw [huniv, hIio] at hunion
  linarith

/-! ### Phase-Transition Sparsity Initialization and Pole Counterexamples -/

/-- Denominator of the repaired phase-transition sparsity initialization objective, expressed on
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` and
`ProbabilityTheory.gaussianPDFReal 0 1`. -/
noncomputable def phaseTransitionDenom (c : ℝ) : ℝ :=
  1 + c ^ 2 -
    2 * ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c)

/-- Definitional equation for `phaseTransitionDenom`. -/
theorem phaseTransitionDenom_def :
    phaseTransitionDenom = fun c ↦
      1 + c ^ 2 -
        2 * ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) := rfl

/-- Applied evaluation lemma for `phaseTransitionDenom`. -/
@[simp, grind =] theorem phaseTransitionDenom_apply (c : ℝ) :
    phaseTransitionDenom c =
      1 + c ^ 2 -
        2 * ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) := rfl

/-- Representation of `phaseTransitionDenom c` via the Gaussian soft-thresholding tail second
moment `\int_c^\infty (z - c)^2 \phi(z) dz = (1 + c^2) \Phi(-c) - c \phi(c)`. -/
theorem phaseTransitionDenom_eq_sub_two_mul_integral (c : ℝ) :
    phaseTransitionDenom c =
      1 + c ^ 2 - 2 * ∫ z in Set.Ioi c, (z - c) ^ 2 * gaussianPDFReal 0 1 z := by
  rw [phaseTransitionDenom_apply, integral_Ioi_sub_sq_mul_gaussianPDFReal]

/-- Strict bound `c ^ 2 < phaseTransitionDenom c` for every `c > 0`. -/
theorem c_sq_lt_phaseTransitionDenom {c : ℝ} (hc : 0 < c) : c ^ 2 < phaseTransitionDenom c := by
  rw [phaseTransitionDenom_apply]; linarith [two_mul_softThresholdRisk_lt_one hc]

/-- Strict positivity of `phaseTransitionDenom c` for every `c > 0` (exceeding `c ^ 2 > 0`). -/
theorem phaseTransitionDenom_pos {c : ℝ} (hc : 0 < c) : 0 < phaseTransitionDenom c :=
  lt_of_le_of_lt (sq_nonneg c) (c_sq_lt_phaseTransitionDenom hc)

/-- Repaired phase-transition sparsity initialization objective as a function of threshold `c`. -/
noncomputable def phaseTransitionObj (M K : ℕ) (c : ℝ) : ℝ :=
  ((M : ℝ) / (K : ℝ)) *
    (1 - 2 * (K : ℝ) *
      ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ)) /
    phaseTransitionDenom c

/-- Definitional equation for `phaseTransitionObj`. -/
theorem phaseTransitionObj_def (M K : ℕ) :
    phaseTransitionObj M K = fun c ↦
      ((M : ℝ) / (K : ℝ)) *
        (1 - 2 * (K : ℝ) *
          ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ)) /
        phaseTransitionDenom c := rfl

/-- Applied evaluation lemma for `phaseTransitionObj`. -/
@[simp, grind =] theorem phaseTransitionObj_apply (M K : ℕ) (c : ℝ) :
    phaseTransitionObj M K c =
      ((M : ℝ) / (K : ℝ)) *
        (1 - 2 * (K : ℝ) *
          ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ)) /
        phaseTransitionDenom c := rfl

/-- Upper bound `phaseTransitionObj M K c ≤ M / K` for `c > 0` when `0 < M ≤ K`. -/
theorem phaseTransitionObj_le_div {M K : ℕ} (hM : 0 < M) (hMK : M ≤ K) {c : ℝ} (hc : 0 < c) :
    phaseTransitionObj M K c ≤ (M : ℝ) / (K : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMK)
  have hden : 0 < phaseTransitionDenom c := phaseTransitionDenom_pos hc
  have hrisk : 0 < (1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c :=
    softThresholdRisk_pos c
  have hKM : 1 ≤ (K : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (Nat.cast_le.mpr hMK)
  have hnum_le : 1 - 2 * (K : ℝ) *
      ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) /
      (M : ℝ) ≤ phaseTransitionDenom c := by
    rw [phaseTransitionDenom_apply, show 2 * (K : ℝ) *
      ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ) =
      ((K : ℝ) / (M : ℝ)) *
        (2 * ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c)) by ring]
    linarith [le_mul_of_one_le_left (by positivity :
      0 ≤ 2 * ((1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c)) hKM,
      sq_nonneg c]
  rw [phaseTransitionObj_apply, mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hden).mpr hnum_le)

/-- Repaired phase-transition sparsity initialization `λ⁰` as the supremum over `c > 0`. -/
noncomputable def phaseTransitionInit (M K : ℕ) : ℝ :=
  sSup (phaseTransitionObj M K '' Set.Ioi 0)

/-- Definitional equation for `phaseTransitionInit`. -/
theorem phaseTransitionInit_def :
    phaseTransitionInit = fun M K ↦ sSup (phaseTransitionObj M K '' Set.Ioi 0) := rfl

/-- Applied evaluation lemma for `phaseTransitionInit`. -/
@[simp, grind =] theorem phaseTransitionInit_apply (M K : ℕ) :
    phaseTransitionInit M K = sSup (phaseTransitionObj M K '' Set.Ioi 0) := rfl

private lemma softThresholdRisk_le_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    (1 + c ^ 2) * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c ≤ 16 / c ^ 3 := by
  have hc_pos : 0 < c := by linarith
  rw [← integral_Ioi_sub_sq_mul_gaussianPDFReal]
  have hint_dom : IntegrableOn (fun z : ℝ ↦ 2 * (z ^ 2 - 1) * gaussianPDFReal 0 1 z)
      (Set.Ioi c) := by
    rw [show (fun z : ℝ ↦ 2 * (z ^ 2 - 1) * gaussianPDFReal 0 1 z) =
      fun z ↦ 2 * (z ^ 2 * gaussianPDFReal 0 1 z) - 2 * (z ^ 0 * gaussianPDFReal 0 1 z) from
      funext fun z ↦ by simp only [pow_zero]; ring]
    exact ((integrableOn_pow_mul_gaussianPDFReal 2 _).const_mul 2).sub
      ((integrableOn_pow_mul_gaussianPDFReal 0 _).const_mul 2)
  have hmono : ∫ z in Set.Ioi c, (z - c) ^ 2 * gaussianPDFReal 0 1 z ≤
      ∫ z in Set.Ioi c, 2 * (z ^ 2 - 1) * gaussianPDFReal 0 1 z := by
    refine setIntegral_mono_on (integrableOn_sub_sq_mul_gaussianPDFReal c) hint_dom
      measurableSet_Ioi fun z (hz : c < z) ↦
        mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_zero_one_nonneg z)
    have hzc : 0 < z - c := sub_pos.mpr hz
    have h1 : 2 ≤ c * z := by nlinarith
    nlinarith [sq_nonneg (z - c)]
  have hderiv : ∀ z ∈ Set.Ici c,
      HasDerivAt (fun t : ℝ ↦ -2 * t * gaussianPDFReal 0 1 t)
        (2 * (z ^ 2 - 1) * gaussianPDFReal 0 1 z) z :=
    fun z _ ↦ ((hasDerivAt_id z).const_mul (-2 : ℝ) |>.mul
      (hasDerivAt_gaussianPDFReal_zero_one z)).congr_deriv (by simp only [id_eq]; ring)
  have hlim : Tendsto (fun z : ℝ ↦ -2 * z * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
    rw [show (fun z : ℝ ↦ -2 * z * gaussianPDFReal 0 1 z) =
      fun z ↦ (-2 : ℝ) * (z ^ 1 * gaussianPDFReal 0 1 z) from
      funext fun z ↦ by simp only [pow_one]; ring]
    simpa using (tendsto_pow_mul_gaussianPDFReal_atTop 1).const_mul (-2 : ℝ)
  have hftc : ∫ z in Set.Ioi c, 2 * (z ^ 2 - 1) * gaussianPDFReal 0 1 z =
      2 * c * gaussianPDFReal 0 1 c := by
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_dom hlim]
  have hexp_le : Real.exp (-c ^ 2 / 2) ≤ 8 / c ^ 4 := by
    have hquad : 1 + c ^ 2 / 2 + (c ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (c ^ 2 / 2) := by
      have ht := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c ^ 2 / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht
      linarith
    have hc8 : c ^ 4 / 8 ≤ Real.exp (c ^ 2 / 2) := by linarith [sq_nonneg c]
    rw [show -c ^ 2 / 2 = -(c ^ 2 / 2) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    exact (show (8 / c ^ 4)⁻¹ = c ^ 4 / 8 by field_simp).trans_le hc8
  have hpdf_bound : gaussianPDFReal 0 1 c ≤ 8 / c ^ 4 := by
    rw [gaussianPDFReal_zero_one_eq]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hsqrt_ge)).trans hexp_le
  calc ∫ z in Set.Ioi c, (z - c) ^ 2 * gaussianPDFReal 0 1 z
      ≤ 2 * c * gaussianPDFReal 0 1 c := hmono.trans_eq hftc
    _ ≤ 2 * c * (8 / c ^ 4) := by gcongr
    _ = 16 / c ^ 3 := by field_simp; ring

/-- Membership of `phaseTransitionInit M K` in `(0, 1]` whenever `0 < M ≤ K`. -/
theorem phaseTransitionInit_mem_Ioc {M K : ℕ} (hM : 0 < M) (hMK : M ≤ K) :
    phaseTransitionInit M K ∈ Set.Ioc (0 : ℝ) 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMK)
  have hMK_real : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hMK
  have hdiv_le_one : (M : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hMK_real
  have h_bdd : BddAbove (phaseTransitionObj M K '' Set.Ioi 0) :=
    ⟨(M : ℝ) / (K : ℝ), by rintro _ ⟨c, hc, rfl⟩; exact phaseTransitionObj_le_div hM hMK hc⟩
  have h_le_one : phaseTransitionInit M K ≤ 1 := by
    rw [phaseTransitionInit_apply]
    have hne : (phaseTransitionObj M K '' Set.Ioi 0).Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
    exact (csSup_le hne
      (by rintro _ ⟨c, hc, rfl⟩; exact phaseTransitionObj_le_div hM hMK hc)).trans hdiv_le_one
  let c₀ : ℝ := 4 * (K : ℝ) / (M : ℝ)
  have hc₀_ge : 4 ≤ c₀ := by
    have h1 : 1 ≤ (K : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr hMK_real
    linarith [show c₀ = 4 * ((K : ℝ) / (M : ℝ)) by ring]
  have hc₀_pos : 0 < c₀ := by linarith
  have hrisk := softThresholdRisk_le_of_two_le (by linarith : 2 ≤ c₀)
  have hnum_pos : 0 < 1 - 2 * (K : ℝ) *
      ((1 + c₀ ^ 2) * cdf (gaussianReal 0 1) (-c₀) - c₀ * gaussianPDFReal 0 1 c₀) / (M : ℝ) := by
    have h1 : 2 * (K : ℝ) *
        ((1 + c₀ ^ 2) * cdf (gaussianReal 0 1) (-c₀) - c₀ * gaussianPDFReal 0 1 c₀) / (M : ℝ) ≤
        2 * (K : ℝ) * (16 / c₀ ^ 3) / (M : ℝ) := by gcongr
    have h2 : 2 * (K : ℝ) * (16 / c₀ ^ 3) / (M : ℝ) = (M : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) := by
      simp only [c₀]; field_simp [hM_pos.ne', hK_pos.ne']; ring
    have h3 : (M : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hobj_pos : 0 < phaseTransitionObj M K c₀ := by
    rw [phaseTransitionObj_apply]
    exact div_pos (mul_pos (div_pos hM_pos hK_pos) hnum_pos) (phaseTransitionDenom_pos hc₀_pos)
  refine ⟨?_, h_le_one⟩
  rw [phaseTransitionInit_apply]
  exact lt_of_lt_of_le hobj_pos (le_csSup h_bdd ⟨c₀, hc₀_pos, rfl⟩)

/-- Unadjusted phase-transition expression using `(1 + c) ^ 2` in place of `1 + c ^ 2` on
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` and
`ProbabilityTheory.gaussianPDFReal 0 1`. -/
noncomputable def phaseTransitionObjRaw (M K : ℕ) (c : ℝ) : ℝ :=
  ((M : ℝ) / (K : ℝ)) *
    (1 - 2 * (K : ℝ) *
      ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ)) /
    (1 + c ^ 2 - 2 * ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c))

/-- Definitional equation for `phaseTransitionObjRaw`. -/
theorem phaseTransitionObjRaw_def (M K : ℕ) :
    phaseTransitionObjRaw M K = fun c ↦
      ((M : ℝ) / (K : ℝ)) *
        (1 - 2 * (K : ℝ) *
          ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ)) /
        (1 + c ^ 2 -
          2 * ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c)) := rfl

/-- Applied evaluation lemma for `phaseTransitionObjRaw`. -/
@[simp, grind =] theorem phaseTransitionObjRaw_apply (M K : ℕ) (c : ℝ) :
    phaseTransitionObjRaw M K c =
      ((M : ℝ) / (K : ℝ)) *
        (1 - 2 * (K : ℝ) *
          ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (M : ℝ)) /
        (1 + c ^ 2 -
          2 * ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c)) := rfl

private lemma gaussianPDFReal_zero_one_le_inv_sqrt (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_zero_one_eq]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
      zero_le_two))

private lemma cdf_gaussianReal_zero_one_eq_half_add (c : ℝ) :
    cdf (gaussianReal 0 1) c = 1 / 2 + ∫ t in (0 : ℝ)..c, gaussianPDFReal 0 1 t := by
  rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 0 c,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp only [sub_zero, zero_div, TauCeti.Real.erf_zero, NNReal.coe_one]
  norm_num
  ring

private lemma cdf_gaussianReal_zero_one_neg_ge {c : ℝ} (hc : 0 ≤ c) :
    1 / 2 - c * (Real.sqrt (2 * Real.pi))⁻¹ ≤ cdf (gaussianReal 0 1) (-c) := by
  have hint_le : ∫ t in (0 : ℝ)..c, gaussianPDFReal 0 1 t ≤ c * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← show ∫ _t in (0 : ℝ)..c, (Real.sqrt (2 * Real.pi))⁻¹ = c * (Real.sqrt (2 * Real.pi))⁻¹
      by simp [smul_eq_mul]; ring]
    exact intervalIntegral.integral_mono_on hc (integrable_gaussianPDFReal 0 1).intervalIntegrable
      intervalIntegrable_const fun t _ ↦ gaussianPDFReal_zero_one_le_inv_sqrt t
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_eq_half_add]
  linarith

private lemma rawDenom_one_fifth_neg :
    1 + (1 / 5 : ℝ) ^ 2 -
      2 * ((1 + (1 / 5 : ℝ)) ^ 2 * cdf (gaussianReal 0 1) (-(1 / 5 : ℝ)) -
        (1 / 5 : ℝ) * gaussianPDFReal 0 1 (1 / 5 : ℝ)) < 0 := by
  let c : ℝ := 1 / 5
  have hcdf := cdf_gaussianReal_zero_one_neg_ge (by norm_num : (0 : ℝ) ≤ c)
  have hpdf := gaussianPDFReal_zero_one_le_inv_sqrt c
  set s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_gt : 2 + 2 * c + c ^ 2 < s :=
    Real.lt_sqrt_of_sq_lt (by have hpi : 3 < Real.pi := Real.pi_gt_three; norm_num [c]; linarith)
  have hb : (1 + c) ^ 2 * (1 / 2 - c * s⁻¹) - c * s⁻¹ ≤
      (1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c := by gcongr
  have halg : (1 + c) ^ 2 * (1 / 2 - c * s⁻¹) - c * s⁻¹ =
      (1 + c ^ 2) / 2 + c * (1 - (2 + 2 * c + c ^ 2) * s⁻¹) := by ring
  have hpos : 0 < c * (1 - (2 + 2 * c + c ^ 2) * s⁻¹) :=
    mul_pos (by norm_num [c]) (sub_pos.mpr ((mul_inv_lt_iff₀ hs_pos).mpr (by simpa using hs_gt)))
  linarith

/-- Witness showing `phaseTransitionObjRaw 70 500 (1 / 5) > 1` (violating `λ⁰ ≤ 1`). -/
theorem phaseTransitionObjRaw_gt_one_witness :
    1 < phaseTransitionObjRaw 70 500 (1 / 5) := by
  rw [phaseTransitionObjRaw_apply]
  set c : ℝ := 1 / 5
  set b : ℝ := (1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c
  set d : ℝ := 1 + c ^ 2 - 2 * b
  have hd_neg : d < 0 := rawDenom_one_fifth_neg
  have hdiff : ((70 : ℝ) / (500 : ℝ)) * (1 - 2 * (500 : ℝ) * b / (70 : ℝ)) / d - 1 =
      ((70 : ℝ) / (500 : ℝ) - 1 - c ^ 2) / d := by
    field_simp [hd_neg.ne]; simp only [d]; ring
  linarith [div_pos_of_neg_of_neg (by norm_num [c] : (70 : ℝ) / 500 - 1 - c ^ 2 < 0) hd_neg]

/-- Witness showing `phaseTransitionObjRaw 70 500 (1 / 4) < 0` past the sign-change pole
(violating `0 ≤ λ⁰`). -/
theorem phaseTransitionObjRaw_neg_witness :
    phaseTransitionObjRaw 70 500 (1 / 4) < 0 := by
  rw [phaseTransitionObjRaw_apply]
  set c : ℝ := 1 / 4
  have hcdf_low := cdf_gaussianReal_zero_one_neg_ge (by norm_num : (0 : ℝ) ≤ c)
  have hpdf_high := gaussianPDFReal_zero_one_le_inv_sqrt c
  set s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_gt : (2 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hnum_neg : 1 - 2 * (500 : ℝ) *
      ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (70 : ℝ) < 0 := by
    have hb1 : (1 + c) ^ 2 * (1 / 2 - c * s⁻¹) - c * s⁻¹ ≤
        (1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c := by gcongr
    have hs_inv : s⁻¹ < 1 / 2 := by
      rw [one_div]; exact inv_strictAnti₀ zero_lt_two hs_gt
    norm_num [c] at hb1 ⊢; linarith
  have hint_low : (95 / 384 : ℝ) * s⁻¹ ≤ ∫ t in (0 : ℝ)..c, gaussianPDFReal 0 1 t := by
    rw [← show ∫ t in (0 : ℝ)..c, (1 - t ^ 2 / 2) * s⁻¹ = (95 / 384 : ℝ) * s⁻¹ by
      rw [intervalIntegral.integral_mul_const]; norm_num [c]]
    refine intervalIntegral.integral_mono_on (by norm_num [c])
      (Continuous.intervalIntegrable (by fun_prop) 0 c)
      (integrable_gaussianPDFReal 0 1).intervalIntegrable fun t _ ↦ ?_
    rw [gaussianPDFReal_zero_one_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-t ^ 2 / 2)]) (by positivity)
  have hcdf_high : cdf (gaussianReal 0 1) (-c) ≤ 1 / 2 - (95 / 384 : ℝ) * s⁻¹ := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_eq_half_add]
    linarith
  have hpdf_low : (31 / 32 : ℝ) * s⁻¹ ≤ gaussianPDFReal 0 1 c := by
    rw [gaussianPDFReal_zero_one_eq, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := Real.add_one_le_exp (-c ^ 2 / 2)
    norm_num [c] at h ⊢; exact h
  have hs_lt : s < 3863 / 1536 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hden_pos : 0 < 1 + c ^ 2 -
      2 * ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) := by
    have hb2 : (1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c ≤
        (1 + c) ^ 2 * (1 / 2 - (95 / 384 : ℝ) * s⁻¹) - c * ((31 / 32 : ℝ) * s⁻¹) := by gcongr
    have hs_inv2 : (1536 / 3863 : ℝ) < s⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]; simpa using hs_lt
    norm_num [c] at hb2 ⊢; linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hnum_neg) hden_pos

/-- Unboundedness above of `phaseTransitionObjRaw 70 500` over `c > 0` due to a pole. -/
theorem not_bddAbove_phaseTransitionObjRaw :
    ¬ BddAbove (phaseTransitionObjRaw 70 500 '' Set.Ioi 0) := by
  let D : ℝ → ℝ := fun c ↦ 1 + c ^ 2 -
    2 * ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c)
  let N : ℝ → ℝ := fun c ↦ 1 - 2 * (500 : ℝ) *
    ((1 + c) ^ 2 * cdf (gaussianReal 0 1) (-c) - c * gaussianPDFReal 0 1 c) / (70 : ℝ)
  have h1c : Continuous (fun c : ℝ ↦ cdf (gaussianReal 0 1) (-c)) :=
    continuous_cdf_gaussianReal_zero_one.comp continuous_neg
  have h2c : Continuous (gaussianPDFReal 0 1) := by
    rw [show gaussianPDFReal 0 1 = fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
      from funext gaussianPDFReal_zero_one_eq]
    fun_prop
  have hD_cont : Continuous D :=
    (continuous_const.add (continuous_pow 2)).sub
      (continuous_const.mul ((((continuous_const.add continuous_id).pow 2).mul h1c).sub
        (continuous_id.mul h2c)))
  have hN_cont : Continuous N :=
    continuous_const.sub ((continuous_const.mul
      ((((continuous_const.add continuous_id).pow 2).mul h1c).sub
        (continuous_id.mul h2c))).div_const _)
  have hD_15 : D (1 / 5) < 0 := rawDenom_one_fifth_neg
  have hD_14 : 0 < D (1 / 4) := by
    have hneg := phaseTransitionObjRaw_neg_witness
    rw [phaseTransitionObjRaw_apply] at hneg
    change ((70 : ℝ) / 500) * N (1 / 4) / D (1 / 4) < 0 at hneg
    by_contra! hle
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0, div_zero] at hneg; exact lt_irrefl 0 hneg
    · have hb : (1 + (1 / 4 : ℝ) ^ 2) / 2 <
          (1 + (1 / 4 : ℝ)) ^ 2 * cdf (gaussianReal 0 1) (-(1 / 4 : ℝ)) -
            (1 / 4 : ℝ) * gaussianPDFReal 0 1 (1 / 4 : ℝ) := by
        change 1 + (1 / 4 : ℝ) ^ 2 -
          2 * ((1 + (1 / 4 : ℝ)) ^ 2 * cdf (gaussianReal 0 1) (-(1 / 4 : ℝ)) -
            (1 / 4 : ℝ) * gaussianPDFReal 0 1 (1 / 4 : ℝ)) < 0 at hlt
        linarith
      have hN_neg : N (1 / 4) < 0 := by simp only [N]; linarith
      have hpos : 0 < ((70 : ℝ) / 500) * N (1 / 4) / D (1 / 4) :=
        div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hN_neg) hlt
      linarith
  let E : Set ℝ := Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ) ∩ {c | 0 ≤ D c}
  have hE_bdd : BddBelow E := ⟨1 / 5, fun c hc ↦ hc.1.1⟩
  set c₀ : ℝ := sInf E
  have hc₀_mem : c₀ ∈ E :=
    (isClosed_Icc.inter (isClosed_le continuous_const hD_cont)).csInf_mem
      ⟨1 / 4, ⟨by norm_num, le_rfl⟩, hD_14.le⟩ hE_bdd
  have hc₀_gt : (1 / 5 : ℝ) < c₀ :=
    lt_of_le_of_ne hc₀_mem.1.1 fun h ↦ by have h0 : 0 ≤ D c₀ := hc₀_mem.2; rw [← h] at h0; linarith
  have hD_lt_left : ∀ c ∈ Set.Ico (1 / 5 : ℝ) c₀, D c < 0 := fun c hc ↦ by
    by_contra! hle
    exact not_le_of_gt hc.2 (csInf_le hE_bdd ⟨⟨hc.1, hc.2.le.trans hc₀_mem.1.2⟩, hle⟩)
  have hc₀_zero : D c₀ = 0 := by
    refine le_antisymm ?_ hc₀_mem.2
    have ht : Tendsto D (𝓝[<] c₀) (𝓝 (D c₀)) :=
      hD_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ico_mem_nhdsLT hc₀_gt] with c hc
    exact (hD_lt_left c hc).le
  have hN_c₀_neg : N c₀ < 0 := by
    have hb : (1 + c₀) ^ 2 * cdf (gaussianReal 0 1) (-c₀) - c₀ * gaussianPDFReal 0 1 c₀ =
        (1 + c₀ ^ 2) / 2 := by
      simp only [D] at hc₀_zero; linarith
    simp only [N]; rw [hb]; linarith [sq_nonneg c₀]
  intro ⟨B, hB⟩
  have hIco : ∀ᶠ c in 𝓝[<] c₀, c ∈ Set.Ico (1 / 5 : ℝ) c₀ := Ico_mem_nhdsLT hc₀_gt
  have hN_ev : ∀ᶠ c in 𝓝[<] c₀, N c ≤ N c₀ / 2 :=
    (hN_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (by linarith))
  have hD_ev : ∀ᶠ c in 𝓝[<] c₀,
      |D c| < ((70 : ℝ) / 500) * (-N c₀ / 2) / (max B 0 + 1) := by
    have ht : Tendsto (fun c ↦ |D c|) (𝓝[<] c₀) (𝓝 |D c₀|) :=
      hD_cont.continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds
    rw [hc₀_zero, abs_zero] at ht
    exact ht.eventually (gt_mem_nhds
      (div_pos (mul_pos (by norm_num) (by linarith [hN_c₀_neg])) (by positivity)))
  obtain ⟨c, hc_ico, hc_N, hc_D⟩ := (hIco.and (hN_ev.and hD_ev)).exists
  have hDc_neg : D c < 0 := hD_lt_left c hc_ico
  rw [abs_of_neg hDc_neg] at hc_D
  have hobj_gt : max B 0 + 1 < phaseTransitionObjRaw 70 500 c := by
    rw [phaseTransitionObjRaw_apply]
    change max B 0 + 1 < ((70 : ℝ) / 500) * N c / D c
    have hnum_neg : ((70 : ℝ) / 500) * (-N c₀ / 2) ≤ -(((70 : ℝ) / 500) * N c) := by
      have : -N c₀ / 2 ≤ -N c := by linarith [hc_N]
      exact (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 70 / 500)).trans_eq (by ring)
    rw [show ((70 : ℝ) / 500) * N c / D c = (-(((70 : ℝ) / 500) * N c)) / (-D c) from
        (neg_div_neg_eq _ _).symm,
      lt_div_iff₀ (neg_pos.mpr hDc_neg)]
    have h1 := mul_lt_mul_of_pos_left hc_D (by positivity : 0 < max B 0 + 1)
    have h2 : (max B 0 + 1) * (((70 : ℝ) / 500) * (-N c₀ / 2) / (max B 0 + 1)) =
        ((70 : ℝ) / 500) * (-N c₀ / 2) := mul_div_cancel₀ _ (by positivity)
    exact lt_of_lt_of_le (h1.trans_eq h2) hnum_neg
  linarith [hB ⟨c, lt_of_lt_of_le (by norm_num) hc_ico.1, rfl⟩, le_max_left B 0]

/-! ### SNR-Based Noise-Variance Initialization -/

/-- SNR-based initial noise variance estimator `(σ²)⁰` from received signal energy. -/
noncomputable def snrNoiseInit {M T : ℕ} (y : Fin T → Fin M → ℂ) (snr0 : ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (∑ m : Fin M, ‖y t m‖ ^ 2) / ((snr0 + 1) * (M : ℝ))

/-- Definitional equation for `snrNoiseInit`. -/
theorem snrNoiseInit_def {M T : ℕ} (y : Fin T → Fin M → ℂ) :
    snrNoiseInit y = fun snr0 ↦
      (1 / (T : ℝ)) * ∑ t : Fin T, (∑ m : Fin M, ‖y t m‖ ^ 2) / ((snr0 + 1) * (M : ℝ)) := rfl

/-- Applied evaluation lemma for `snrNoiseInit`. -/
@[simp, grind =] theorem snrNoiseInit_apply {M T : ℕ} (y : Fin T → Fin M → ℂ) (snr0 : ℝ) :
    snrNoiseInit y snr0 =
      (1 / (T : ℝ)) * ∑ t : Fin T, (∑ m : Fin M, ‖y t m‖ ^ 2) / ((snr0 + 1) * (M : ℝ)) := rfl

/-- Non-negativity of `snrNoiseInit` whenever `0 ≤ snr0`. -/
theorem snrNoiseInit_nonneg {M T : ℕ} (y : Fin T → Fin M → ℂ) {snr0 : ℝ} (hsnr : 0 ≤ snr0) :
    0 ≤ snrNoiseInit y snr0 := by
  rw [snrNoiseInit_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity))

private lemma integral_re_mul_conj_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {U V : Ω → ℂ} (hUV : IndepFun U V P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hV0 : ∫ ω, V ω ∂P = 0) :
    ∫ ω, (U ω * star (V ω)).re ∂P = 0 ∧ Integrable (fun ω ↦ (U ω * star (V ω)).re) P := by
  have hre_ind : IndepFun (fun ω ↦ (U ω).re) (fun ω ↦ (V ω).re) P :=
    hUV.comp Complex.continuous_re.measurable Complex.continuous_re.measurable
  have him_ind : IndepFun (fun ω ↦ (U ω).im) (fun ω ↦ (V ω).im) P :=
    hUV.comp Complex.continuous_im.measurable Complex.continuous_im.measurable
  have hUre : Integrable (fun ω ↦ (U ω).re) P :=
    ((Complex.reCLM : ℂ →L[ℝ] ℝ).comp_memLp' hU).integrable (by norm_num)
  have hUim : Integrable (fun ω ↦ (U ω).im) P :=
    ((Complex.imCLM : ℂ →L[ℝ] ℝ).comp_memLp' hU).integrable (by norm_num)
  have hVre : Integrable (fun ω ↦ (V ω).re) P :=
    ((Complex.reCLM : ℂ →L[ℝ] ℝ).comp_memLp' hV).integrable (by norm_num)
  have hVim : Integrable (fun ω ↦ (V ω).im) P :=
    ((Complex.imCLM : ℂ →L[ℝ] ℝ).comp_memLp' hV).integrable (by norm_num)
  have hVre0 : ∫ ω, (V ω).re ∂P = 0 := by
    change ∫ ω, Complex.reCLM (V ω) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm (hV.integrable (by norm_num)), hV0, map_zero]
  have hVim0 : ∫ ω, (V ω).im ∂P = 0 := by
    change ∫ ω, Complex.imCLM (V ω) ∂P = 0
    rw [Complex.imCLM.integral_comp_comm (hV.integrable (by norm_num)), hV0, map_zero]
  have hexp : (fun ω ↦ (U ω * star (V ω)).re) =
      fun ω ↦ (U ω).re * (V ω).re + (U ω).im * (V ω).im := by
    ext ω; simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hint1 : Integrable (fun ω ↦ (U ω).re * (V ω).re) P := hre_ind.integrable_mul hUre hVre
  have hint2 : Integrable (fun ω ↦ (U ω).im * (V ω).im) P := him_ind.integrable_mul hUim hVim
  have h1 := hre_ind.integral_mul_eq_mul_integral
    hUre.aestronglyMeasurable hVre.aestronglyMeasurable
  have h2 := him_ind.integral_mul_eq_mul_integral
    hUim.aestronglyMeasurable hVim.aestronglyMeasurable
  simp only [Pi.mul_apply, hVre0, hVim0, mul_zero] at h1 h2
  rw [hexp]
  exact ⟨(integral_add hint1 hint2).trans (by rw [h1, h2, add_zero]), hint1.add hint2⟩

/-- Unbiasedness of `snrNoiseInit`: when `0 < M`, `0 < T`, `snr + 1 ≠ 0`, and in each slot `t`
the transmitted symbol vector `x · t` and zero-mean additive noise `w · t` are independent in
`L^2(P)` with expected noise power `M * sigmaSq` and expected signal power `snr * (M * sigmaSq)`,
the expectation of `snrNoiseInit` equals `sigmaSq`. -/
theorem integral_snrNoiseInit_eq_of_snr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M K T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (STilde : Matrix (Fin M) (Fin K) ℂ) (x : Ω → Fin T → Fin K → ℂ)
    (w : Ω → Fin T → Fin M → ℂ) (snr sigmaSq : ℝ) (hsnr : snr + 1 ≠ 0)
    (hx : ∀ t k, MemLp (fun ω ↦ x ω t k) 2 P)
    (hw : ∀ t m, MemLp (fun ω ↦ w ω t m) 2 P)
    (hind : ∀ t, IndepFun (fun ω ↦ x ω t) (fun ω ↦ w ω t) P)
    (hw_mean : ∀ t m, ∫ ω, w ω t m ∂P = 0)
    (hw_pow : ∀ t, ∫ ω, (∑ m : Fin M, ‖w ω t m‖ ^ 2) ∂P = (M : ℝ) * sigmaSq)
    (hsnr_pow : ∀ t, ∫ ω, (∑ m : Fin M, ‖STilde.mulVec (x ω t) m‖ ^ 2) ∂P =
      snr * ((M : ℝ) * sigmaSq)) :
    ∫ ω, snrNoiseInit (fun t ↦ STilde *ᵥ x ω t + w ω t) snr ∂P = sigmaSq := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hS_mem (t : Fin T) (m : Fin M) : MemLp (fun ω ↦ (STilde *ᵥ x ω t) m) 2 P := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun k _ ↦ (hx t k).const_mul (STilde m k)
  have hS_ind (t : Fin T) (m : Fin M) :
      IndepFun (fun ω ↦ (STilde *ᵥ x ω t) m) (fun ω ↦ w ω t m) P := by
    have hm1 : Measurable (fun z : Fin K → ℂ ↦ (STilde *ᵥ z) m) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)
    exact (hind t).comp hm1 (measurable_pi_apply m)
  have hslot_int (t : Fin T) :
      Integrable (fun ω ↦ ∑ m : Fin M, ‖(STilde *ᵥ x ω t + w ω t) m‖ ^ 2) P ∧
        ∫ ω, (∑ m : Fin M, ‖(STilde *ᵥ x ω t + w ω t) m‖ ^ 2) ∂P =
          (snr + 1) * ((M : ℝ) * sigmaSq) := by
    have hpt : (fun ω ↦ ∑ m : Fin M, ‖(STilde *ᵥ x ω t + w ω t) m‖ ^ 2) =
        fun ω ↦ (∑ m : Fin M, ‖(STilde *ᵥ x ω t) m‖ ^ 2) +
          ((∑ m : Fin M, 2 * ((STilde *ᵥ x ω t) m * star (w ω t m)).re) +
            ∑ m : Fin M, ‖w ω t m‖ ^ 2) := by
      ext ω
      have hm (m : Fin M) : ‖(STilde *ᵥ x ω t + w ω t) m‖ ^ 2 =
          ‖(STilde *ᵥ x ω t) m‖ ^ 2 +
            (2 * ((STilde *ᵥ x ω t) m * star (w ω t m)).re + ‖w ω t m‖ ^ 2) := by
        rw [Pi.add_apply, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hm, Finset.sum_add_distrib]
    have hintS : Integrable (fun ω ↦ ∑ m : Fin M, ‖(STilde *ᵥ x ω t) m‖ ^ 2) P :=
      integrable_finsetSum Finset.univ fun m _ ↦ (hS_mem t m).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top |>.congr (ae_of_all P fun ω ↦ by simp)
    have hintW : Integrable (fun ω ↦ ∑ m : Fin M, ‖w ω t m‖ ^ 2) P :=
      integrable_finsetSum Finset.univ fun m _ ↦ (hw t m).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top |>.congr (ae_of_all P fun ω ↦ by simp)
    have hcross (m : Fin M) :=
      integral_re_mul_conj_zero_of_indepFun P (hS_ind t m) (hS_mem t m) (hw t m) (hw_mean t m)
    have hintC : Integrable (fun ω ↦ ∑ m : Fin M,
        2 * ((STilde *ᵥ x ω t) m * star (w ω t m)).re) P :=
      integrable_finsetSum Finset.univ fun m _ ↦ (hcross m).2.const_mul 2
    have hvalC : ∫ ω, (∑ m : Fin M, 2 * ((STilde *ᵥ x ω t) m * star (w ω t m)).re) ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun m _ ↦ (hcross m).2.const_mul 2]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [integral_const_mul, (hcross m).1, mul_zero]
    rw [hpt]
    refine ⟨hintS.add (hintC.add hintW), ?_⟩
    have h1 := integral_add hintS (hintC.add hintW)
    have h2 := integral_add hintC hintW
    dsimp only [Pi.add_apply] at h1 h2
    rw [h1, h2, hsnr_pow t, hvalC, hw_pow t]
    ring
  simp_rw [snrNoiseInit_apply]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦ (hslot_int t).1.div_const _]
  have hterm (t : Fin T) :
      (∫ ω, (∑ m : Fin M, ‖(STilde *ᵥ x ω t + w ω t) m‖ ^ 2) / ((snr + 1) * (M : ℝ)) ∂P) =
        sigmaSq := by
    rw [integral_div, (hslot_int t).2]
    field_simp [hsnr, hM_ne]
  simp_rw [hterm]
  simp [hT_ne]

end Papers.arxiv_2011_07928
