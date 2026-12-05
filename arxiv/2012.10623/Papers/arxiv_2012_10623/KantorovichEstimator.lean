module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623 (submitted 2020-12-19, updated 2021-03-09), https://arxiv.org/abs/2012.10623.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_10623.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Duality
import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Entropy-Regularized Kantorovich Estimator and Entropic Duality

This module proves the existence, explicit Gaussian-convolution representation, quantitative
Kullback--Leibler stability, global minimization, strict uniqueness, and Gaussian specialization
of the entropy-regularized Kantorovich estimator, together with the repaired Legendre--Fenchel
duality theory for Shannon-entropy-regularized optimal transport and a genuine-carrier
counterexample to the unshifted dual formula.

## Main declarations

- `kantorovichEstimatorPDF`, `kantorovichEstimatorPDF_eq_integral_rnDeriv`,
  `contDiff_kantorovichEstimatorPDF`, `kantorovichEstimator_eq_withDensity`,
  `kantorovichEstimator_properties`: smooth positive Lebesgue density, mutual absolute continuity
  with Lebesgue measure, and finite second moment of `kantorovichEstimator P lam`.
- `estimatorCoupling`, `isCoupling_estimatorCoupling`, `entropicOTPlanObj_estimatorCoupling`,
  `entropicOTPlanObj_estimatorCoupling_add_klDiv_le`, `entropicOTCost_kantorovichEstimator_eq`,
  `entropicOTCost_kantorovichEstimator_add_klDiv_le`, `entropicOTCost_eq_kantorovichEstimator_iff`,
  `entropicOTCost_kantorovichEstimator_le`, `kantorovichEstimator_multivariateGaussian`: optimal
  coupling, exact cost, quantitative KL gap, strict uniqueness, global minimization, and Gaussian
  specialization.
- `correctedEntropicDualObj_le_entropicOTCost`, `paperEntropicDualObj_le_entropicOTCost_sub_lam`,
  `isGreatest_correctedEntropicDualObj_kantorovichEstimator_of_pos`,
  `sSup_correctedEntropicDualObj_kantorovichEstimator`,
  `correctedEntropicDualObj_eq_entropicDualValue_add`,
  `paperEntropicDualObj_strict_gap_counterexample`: weak/strong entropic duality, bridge to
  `TauCeti.entropicDualValue`, and strict `-lam` gap counterexample on `Fin 1`.

## Source correspondence

- `paper_eng.tex`, Section 5, Theorem 5.1 (L756--818):
  `kantorovichEstimatorPDF`, `kantorovichEstimator_properties`, `estimatorCoupling`,
  `entropicOTCost_kantorovichEstimator_eq`, `entropicOTCost_kantorovichEstimator_add_klDiv_le`,
  `entropicOTCost_eq_kantorovichEstimator_iff`, `entropicOTCost_kantorovichEstimator_le`,
  `kantorovichEstimator_multivariateGaussian`.
- `paper_eng.tex`, Section 5, Lemma 5.2 (L768--778) and
  `README.md#formalization-notes`: `correctedEntropicDualObj_le_entropicOTCost`,
  `paperEntropicDualObj_le_entropicOTCost_sub_lam`,
  `isGreatest_correctedEntropicDualObj_kantorovichEstimator_of_pos`,
  `sSup_correctedEntropicDualObj_kantorovichEstimator`,
  `correctedEntropicDualObj_eq_entropicDualValue_add`,
  `paperEntropicDualObj_strict_gap_counterexample`.
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Isotropic Gaussian Kernel and Regularity of `kantorovichEstimator` -/

section EstimatorRegularity

private lemma posDef_half_smul_one {ι : Type*} [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) :
    ((lam / 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (half_pos hlam)

private lemma det_half_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) :
    ((lam / 2) • (1 : Matrix ι ι ℝ)).det = (lam / 2) ^ Fintype.card ι := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

private lemma inv_half_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ}
    (hlam : 0 < lam) : ((lam / 2) • (1 : Matrix ι ι ℝ))⁻¹ = (lam / 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ (half_pos hlam).ne', one_mul, one_smul]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) v = v := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]; rfl

private lemma multivariateGaussianPDFReal_half_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) (x y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal x ((lam / 2) • (1 : Matrix ι ι ℝ)) y =
      (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hhalf : 0 < lam / 2 := half_pos hlam
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [det_half_smul_one, inv_half_smul_one hlam]
  have hdet_rpow : ((lam / 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      (lam / 2) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hhalf.le]; congr 1; ring
  have hconst : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      ((lam / 2) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
      (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [hdet_rpow, ← Real.mul_rpow hpi.le hhalf.le]; congr 1; ring
  have hquad : -⟪y - x, ((lam / 2)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin (y - x)⟫ / 2 =
      -‖x - y‖ ^ 2 / lam := by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sub_rev]; field_simp [hlam.ne']
  rw [hconst, hquad]

/-- Smooth Gaussian-convolved Lebesgue density
`y ↦ ∫ x, (π * lam) ^ (-n / 2) * exp(-‖x - y‖² / lam) dP(x)` of `kantorovichEstimator P lam`. -/
@[expose] def kantorovichEstimatorPDF {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam) ∂P

/-- Definitional unfolding of `kantorovichEstimatorPDF`. -/
theorem kantorovichEstimatorPDF_def {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) (y : EuclideanSpace ℝ ι) :
    kantorovichEstimatorPDF P lam y =
      ∫ x, (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam) ∂P := rfl

private lemma integrable_isoGaussianKernel {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam)) P := by
  have hc : 0 ≤ (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_nonneg (mul_pos Real.pi_pos hlam).le _
  refine Integrable.mono' (integrable_const ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2)))
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hc (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hlam.le))

/-- When `P ≪ volume` has Radon--Nikodym density `p(x) = (P.rnDeriv volume x).toReal`,
`kantorovichEstimatorPDF P lam` equals the Lebesgue convolution integral `(p ⋆ φ_λ)(y)`. -/
theorem kantorovichEstimatorPDF_eq_integral_rnDeriv {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure P] (hPac : P ≪ volume)
    (lam : ℝ) (y : EuclideanSpace ℝ ι) : kantorovichEstimatorPDF P lam y =
      ∫ x, (P.rnDeriv volume x).toReal *
        ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam)) := by
  rw [kantorovichEstimatorPDF_def, ← MeasureTheory.integral_rnDeriv_smul hPac]
  simp_rw [smul_eq_mul]

/-- The Gaussian-convolved density `kantorovichEstimatorPDF P lam` is strictly positive everywhere
for any probability measure `P` and `0 < lam`. -/
theorem kantorovichEstimatorPDF_pos {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ ι) : 0 < kantorovichEstimatorPDF P lam y := by
  rw [kantorovichEstimatorPDF_def]
  have hc : 0 < (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos Real.pi_pos hlam) _
  have hpos : ∀ x : EuclideanSpace ℝ ι,
      0 < (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam) :=
    fun x ↦ mul_pos hc (Real.exp_pos _)
  have hsupp : Function.support (fun x : EuclideanSpace ℝ ι ↦
      (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / lam)) = univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (hpos x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le)
    (integrable_isoGaussianKernel P hlam y), hsupp, measure_univ]; exact zero_lt_one

/-- The Gaussian-convolved density `kantorovichEstimatorPDF P lam` is `C^∞`-smooth on
`EuclideanSpace ℝ ι` for every finite measure `P` and `0 < lam`. -/
theorem contDiff_kantorovichEstimatorPDF {ι : Type*} [Fintype ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (kantorovichEstimatorPDF P lam) := by
  let E := EuclideanSpace ℝ ι
  let c : ℝ := (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos Real.pi_pos hlam) _
  let g : E → ℝ := fun w ↦ c • Real.exp (-(lam⁻¹ * ‖w‖ ^ 2))
  let F : E → E → ℝ := fun y x ↦ g (y - x)
  have hpdf_eq : kantorovichEstimatorPDF P lam = fun y ↦ ∫ x, F y x ∂P := by
    ext y; rw [kantorovichEstimatorPDF_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F, g, c]; rw [smul_eq_mul, norm_sub_rev, neg_div, inv_mul_eq_div, neg_div]
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun w : E ↦ ‖w‖ ^ 2) := by
    rw [show (fun w : E ↦ ‖w‖ ^ 2) = fun w ↦ ⟪w, w⟫ from
      funext fun w ↦ (real_inner_self_eq_norm_sq w).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hexp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : E ↦ Real.exp (-(lam⁻¹ * ‖w‖ ^ 2))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul hsq).neg)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E ↦ c)).smul hexp_smooth
  have hbound : ∀ i : ℕ, ∃ B : ℝ, ∀ y x : E, ‖iteratedFDeriv ℝ i (fun z ↦ F z x) y‖ ≤ B := by
    intro i; obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_exp_neg_mul_norm_sq_le (E := E) i
    refine ⟨c * (max C 0 * Real.sqrt lam⁻¹ ^ i), fun y x ↦ ?_⟩
    rw [iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := g) i x y,
      show g = c • (fun w : E ↦ Real.exp (-(lam⁻¹ * ‖w‖ ^ 2))) from rfl,
      iteratedFDeriv_const_smul_apply (a := c)
        (hexp_smooth.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    have hexp_le : Real.exp (-(lam⁻¹ * ‖y - x‖ ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hlam.le)
        (sq_nonneg _))) zero_le_two)
    exact (hC lam⁻¹ (inv_nonneg.mpr hlam.le) (y - x)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (Real.sqrt_nonneg _) _))
      (Real.exp_nonneg _)).trans (mul_le_of_le_one_right (mul_nonneg (le_max_right C 0)
        (pow_nonneg (Real.sqrt_nonneg _) _)) hexp_le))
  choose B hB using hbound
  rw [hpdf_eq, ← contDiffOn_univ]
  refine (hasFTaylorSeriesUpToOn_integral_of_le_bound (n := (⊤ : ℕ∞)) (bound := fun i _ ↦ B i)
    (p := fun y x ↦ ftaylorSeries ℝ (fun z ↦ F z x) y) isOpen_univ ?_
    (ae_of_all _ fun x y _ i _ ↦ hB i y x) (fun i _ ↦ integrable_const (B i)) ?_).contDiffOn
  · intro y _ i _
    rw [show (fun x : E ↦ ftaylorSeries ℝ (fun z ↦ F z x) y i) =
        fun x : E ↦ iteratedFDeriv ℝ i g (y - x) from
      funext fun x ↦ iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := g) i x y]
    exact ((hg_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun x ↦ hasFTaylorSeriesUpToOn_univ_iff.mpr
      (hg_smooth.comp (contDiff_id.sub contDiff_const)).ftaylorSeries

/-- Explicit `withDensity` representation of `kantorovichEstimator P lam` with respect to Lebesgue
measure for `0 < lam`. -/
theorem kantorovichEstimator_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) :
    kantorovichEstimator P lam =
      volume.withDensity (fun y ↦ ENNReal.ofReal (kantorovichEstimatorPDF P lam y)) := by
  have hS : ((lam / 2) • (1 : Matrix ι ι ℝ)).PosDef := posDef_half_smul_one hlam
  have hcont : Continuous (kantorovichEstimatorPDF P lam) :=
    (contDiff_kantorovichEstimatorPDF P hlam).continuous
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [kantorovichEstimator_def, Measure.lintegral_conv hφ,
    lintegral_withDensity_eq_lintegral_mul₀ hcont.measurable.ennreal_ofReal.aemeasurable
      hφ.aemeasurable]
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      ∫⁻ w, φ (x + w) ∂multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ)) =
        ∫⁻ y, ENNReal.ofReal ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖x - y‖ ^ 2 / lam)) * φ y ∂volume := fun x ↦ by
    have hmap : (multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ))).map (fun w ↦ x + w) =
        multivariateGaussian x ((lam / 2) • (1 : Matrix ι ι ℝ)) := by
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (m₀ := (0 : EuclideanSpace ℝ ι)) hS.posSemidef x 1
    rw [← lintegral_map hφ (measurable_const_add x), hmap,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS x,
      lintegral_withDensity_eq_lintegral_mul₀
        (TauCeti.Probability.measurable_multivariateGaussianPDF x _).aemeasurable hφ.aemeasurable]
    refine lintegral_congr fun y ↦ ?_; dsimp only [Pi.mul_apply]
    rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
    rw [multivariateGaussianPDFReal_half_smul_one hlam x y]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap ((Measurable.ennreal_ofReal (by fun_prop)).mul
    (hφ.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun y ↦ ?_; dsimp only [Pi.mul_apply]
  rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_isoGaussianKernel P hlam y)
      (ae_of_all _ fun x ↦ by positivity), ← kantorovichEstimatorPDF_def]

/-- Regularity package for `kantorovichEstimator P lam`: probability-measure instance, mutual
absolute continuity with Lebesgue measure, explicit smooth positive density, and finite second
moment when `MemLp id 2 P`. -/
theorem kantorovichEstimator_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (kantorovichEstimator P lam) ∧ kantorovichEstimator P lam ≪ volume ∧
      (volume : Measure (EuclideanSpace ℝ ι)) ≪ kantorovichEstimator P lam ∧
      kantorovichEstimator P lam =
        volume.withDensity (fun y ↦ ENNReal.ofReal (kantorovichEstimatorPDF P lam y)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (kantorovichEstimatorPDF P lam) ∧
      (∀ y, 0 < kantorovichEstimatorPDF P lam y) ∧ MemLp id 2 (kantorovichEstimator P lam) := by
  have hprob : IsProbabilityMeasure (kantorovichEstimator P lam) := by
    rw [kantorovichEstimator_def]; infer_instance
  have hwd := kantorovichEstimator_eq_withDensity P hlam
  have hsmooth := contDiff_kantorovichEstimatorPDF P hlam
  have hpos := kantorovichEstimatorPDF_pos P hlam
  have hac1 : kantorovichEstimator P lam ≪ volume := hwd ▸ withDensity_absolutelyContinuous _ _
  have hac2 : (volume : Measure (EuclideanSpace ℝ ι)) ≪ kantorovichEstimator P lam := by
    rw [hwd]; refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff
      hsmooth.continuous.measurable.ennreal_ofReal] at h0
    exact compl_mem_ae_iff.mp (((ae_restrict_iff' hs).mp h0).mono fun y hy hys ↦
      (ENNReal.ofReal_pos.mpr (hpos y)).ne' (hy hys))
  have hmem2 : MemLp id 2 (kantorovichEstimator P lam) := by
    let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((lam / 2) • (1 : Matrix ι ι ℝ))
    have hG2 : MemLp id 2 G := ProbabilityTheory.IsGaussian.memLp_id G 2 (by norm_num)
    rw [kantorovichEstimator_def, Measure.conv]
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable).mpr
      ((hP2.comp_measurePreserving MeasureTheory.measurePreserving_fst).add
        (hG2.comp_measurePreserving MeasureTheory.measurePreserving_snd))
  exact ⟨hprob, hac1, hac2, hwd, hsmooth, hpos, hmem2⟩

end EstimatorRegularity

/-! ### 2. Optimal Transition Coupling, KL Stability, Minimization, and Uniqueness -/

section EstimatorOptimality

/-- Canonical Gaussian-channel transition coupling
`(P ⊗ N(0, (λ/2) I))_# (x, w) ↦ (x, x + w)` between `P` and `kantorovichEstimator P lam`. -/
@[expose] def estimatorCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (P.prod (multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ)))).map (fun z ↦ (z.1, z.1 + z.2))

/-- Definitional unfolding of `estimatorCoupling`. -/
theorem estimatorCoupling_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) :
    estimatorCoupling P lam = (P.prod (multivariateGaussian 0 ((lam / 2) •
      (1 : Matrix ι ι ℝ)))).map (fun z ↦ (z.1, z.1 + z.2)) := rfl

/-- `estimatorCoupling P lam` is a valid coupling of `P` and `kantorovichEstimator P lam`. -/
theorem isCoupling_estimatorCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) :
    TauCeti.IsCoupling (estimatorCoupling P lam) P (kantorovichEstimator P lam) := by
  have hshear : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (z.1, z.1 + z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  refine ⟨?_, ?_⟩
  · rw [estimatorCoupling_def, Measure.fst, Measure.map_map measurable_fst hshear]
    exact MeasureTheory.measurePreserving_fst.map_eq
  · rw [estimatorCoupling_def, kantorovichEstimator_def, Measure.conv,
      Measure.snd, Measure.map_map measurable_snd hshear]; rfl

private lemma isProbabilityMeasure_estimatorCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] (lam : ℝ) :
    IsProbabilityMeasure (estimatorCoupling P lam) :=
  (isCoupling_estimatorCoupling P lam).isProbabilityMeasure

private lemma boltzmannEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have := hf.sigmaFinite_map (μ := m); have := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac <|
      Measure.AbsolutelyContinuous.mk fun s hs hms ↦ by
        have h1 : (m.map f) (f '' s) = 0 := by
          rw [hf.map_apply]; simpa [Set.preimage_image_eq s hf.injective] using hms
        have h2 := h h1; rwa [hf.map_apply, Set.preimage_image_eq s hf.injective] at h2
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac']

private lemma relDiffEntropy_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] (e : X ≃ᵐ Y) :
    relDiffEntropy (m.map e) (μ.map e) = relDiffEntropy m μ := by
  rw [relDiffEntropy_def, relDiffEntropy_def,
    boltzmannEntropy_map_measurableEmbedding e.measurableEmbedding]

private lemma integrable_norm_sq_of_memLp_two {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : MemLp id 2 μ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ := by simpa using hμ.norm.integrable_sq

private lemma integral_norm_sq_isoGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ w : EuclideanSpace ℝ ι, ‖w‖ ^ 2 ∂multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) * (lam / 2) := by
  have hS : ((lam / 2) • (1 : Matrix ι ι ℝ)).PosDef := posDef_half_smul_one hlam
  have hG2 : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      ((lam / 2) • (1 : Matrix ι ι ℝ))) := ProbabilityTheory.IsGaussian.memLp_id _ 2 (by norm_num)
  have htr := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((lam / 2) • (1 : Matrix ι ι ℝ)))
    hG2 (B := (1 : Matrix ι ι ℝ)) Matrix.isHermitian_one (0 : EuclideanSpace ℝ ι)
  have hlhs : (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - 0, (1 : Matrix ι ι ℝ).toEuclideanLin (x - 0)⟫) = fun x ↦ ‖x‖ ^ 2 := by
    ext x; rw [sub_zero, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  rw [hlhs, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef,
    ProbabilityTheory.integral_id_multivariateGaussian, sub_zero, map_zero, inner_zero_right,
    add_zero, one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm] at htr
  exact htr

private lemma tilted_volume_eq_isoGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦ Real.exp (-‖w‖ ^ 2 / lam)) volume ∧
      (∫ w : EuclideanSpace ℝ ι, Real.exp (-‖w‖ ^ 2 / lam)) =
        (Real.pi * lam) ^ ((Fintype.card ι : ℝ) / 2) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).tilted (fun w ↦ -‖w‖ ^ 2 / lam) =
        multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ)) := by
  have hS : ((lam / 2) • (1 : Matrix ι ι ℝ)).PosDef := posDef_half_smul_one hlam
  have hZpos : 0 < (Real.pi * lam) ^ ((Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos Real.pi_pos hlam) _
  have hpdf_eq : ∀ w : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal 0 ((lam / 2) • (1 : Matrix ι ι ℝ)) w =
        ((Real.pi * lam) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ * Real.exp (-‖w‖ ^ 2 / lam) := fun w ↦ by
    rw [multivariateGaussianPDFReal_half_smul_one hlam 0 w, zero_sub, norm_neg, neg_div,
      Real.rpow_neg (mul_pos Real.pi_pos hlam).le]
  have hpdf_one_enn : ∫⁻ w, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
      ((lam / 2) • (1 : Matrix ι ι ℝ)) w) ∂volume = 1 := by
    have h1 : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0
        ((lam / 2) • (1 : Matrix ι ι ℝ)))) univ = 1 := by
      rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0, measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    simpa [TauCeti.Probability.multivariateGaussianPDF_def] using h1
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0
      ((lam / 2) • (1 : Matrix ι ι ℝ))) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _ w), hpdf_one_enn]
      exact ENNReal.one_lt_top⟩
  have hpdf_one : ∫ w : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal 0 ((lam / 2) • (1 : Matrix ι ι ℝ)) w = 1 := by
    have h3 := ofReal_integral_eq_lintegral_ofReal hpdf_int
      (ae_of_all _ fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _ w)
    rw [hpdf_one_enn] at h3
    have hnn : 0 ≤ ∫ w : EuclideanSpace ℝ ι, TauCeti.Probability.multivariateGaussianPDFReal 0
        ((lam / 2) • (1 : Matrix ι ι ℝ)) w :=
      integral_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _)
    simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h3
  have hexp_eq : (fun w : EuclideanSpace ℝ ι ↦ Real.exp (-‖w‖ ^ 2 / lam)) =
      fun w ↦ (Real.pi * lam) ^ ((Fintype.card ι : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 ((lam / 2) • (1 : Matrix ι ι ℝ)) w := by
    ext w; rw [hpdf_eq w, ← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul]
  have hZ : ∫ w : EuclideanSpace ℝ ι, Real.exp (-‖w‖ ^ 2 / lam) =
      (Real.pi * lam) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [hexp_eq, integral_const_mul, hpdf_one, mul_one]
  refine ⟨hexp_eq ▸ hpdf_int.const_mul _, hZ, ?_⟩
  rw [Measure.tilted, hZ, TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only; rw [hpdf_eq w, div_eq_inv_mul]

private lemma relDiffEntropy_isoGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) :
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι))
        (multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ))) =
      (((Fintype.card ι : ℝ) / 2 * (1 + Real.log (Real.pi * lam)) : ℝ) : EReal) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((lam / 2) • (1 : Matrix ι ι ℝ))
  obtain ⟨hexp_int, hZ, htilt⟩ := tilted_volume_eq_isoGaussian (ι := ι) hlam
  have hG2 : MemLp id 2 G := ProbabilityTheory.IsGaussian.memLp_id G 2 (by norm_num)
  have hfG : Integrable (fun w : EuclideanSpace ℝ ι ↦ -‖w‖ ^ 2 / lam) G :=
    (integrable_norm_sq_of_memLp_two hG2).neg.div_const lam
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (EuclideanSpace ℝ ι))) (μ := G) hexp_int hfG
  rw [htilt, klDiv_self, EReal.coe_ennreal_zero, hZ, probReal_univ, one_mul] at hbridge
  have hint_f : ∫ w : EuclideanSpace ℝ ι, -‖w‖ ^ 2 / lam ∂G = -((Fintype.card ι : ℝ) / 2) := by
    rw [show (fun w : EuclideanSpace ℝ ι ↦ -‖w‖ ^ 2 / lam) = fun w ↦ (-lam⁻¹) * ‖w‖ ^ 2 from
      funext fun w ↦ by ring, integral_const_mul, integral_norm_sq_isoGaussian hlam]
    field_simp [hlam.ne']
  rw [hint_f, Real.log_rpow (mul_pos Real.pi_pos hlam)] at hbridge
  have hne_top : TauCeti.boltzmannEntropy (volume : Measure (EuclideanSpace ℝ ι)) G ≠ ⊤ := by
    intro htop; rw [htop, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
      EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe] at hbridge
    exact EReal.coe_ne_top 0 hbridge
  have hne_bot := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hexp_int hfG
  set b := (TauCeti.boltzmannEntropy (volume : Measure (EuclideanSpace ℝ ι)) G).toReal
  have hb : TauCeti.boltzmannEntropy (volume : Measure (EuclideanSpace ℝ ι)) G = (b : EReal) :=
    (EReal.coe_toReal hne_top hne_bot).symm
  rw [hb, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl] at hbridge
  have hreal : 0 = b - -((Fintype.card ι : ℝ) / 2) +
      (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) + 1 - 1 := by exact_mod_cast hbridge
  rw [relDiffEntropy_def, hb, ← EReal.coe_neg]; congr 1; linarith

private lemma relDiffEntropy_ne_top_of_memLp_two {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) :
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊤ := by
  classical
  obtain ⟨hexp_int, _, _⟩ := tilted_volume_eq_isoGaussian (ι := ι) (lam := 1) zero_lt_one
  have hne := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hexp_int
    ((integrable_norm_sq_of_memLp_two hP2).neg.div_const 1)
  rw [relDiffEntropy_def]; exact fun htop ↦ hne (EReal.neg_eq_top_iff.mp htop)

private lemma integrable_rnDeriv_mul_log_of_ne_bot {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    P ≪ volume ∧ Integrable
      (fun x ↦ (P.rnDeriv volume x).toReal * Real.log (P.rnDeriv volume x).toReal) volume := by
  have hPac : P ≪ volume := by
    by_contra hnot; exact hH (relDiffEntropy_of_not_absolutelyContinuous hnot)
  have hne_top := relDiffEntropy_ne_top_of_memLp_two hP2
  rw [relDiffEntropy_def] at hH hne_top
  exact ⟨hPac, (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hPac).mpr
    ⟨fun h ↦ hH (by rw [h]; rfl), fun h ↦ hne_top (by rw [h]; rfl)⟩⟩

private lemma relDiffEntropy_estimatorCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    relDiffEntropy ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
        (estimatorCoupling P lam) =
      relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P +
        (((Fintype.card ι : ℝ) / 2 * (1 + Real.log (Real.pi * lam)) : ℝ) : EReal) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((lam / 2) • (1 : Matrix ι ι ℝ))
  let e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    MeasurableEquiv.shearAddRight (EuclideanSpace ℝ ι)
  have he_coe : (e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = fun z ↦ (z.1, z.1 + z.2) := rfl
  have hmp := MeasureTheory.measurePreserving_prod_add
    (volume : Measure (EuclideanSpace ℝ ι)) volume
  have h1 := relDiffEntropy_map_measurableEquiv
    (m := (volume : Measure (EuclideanSpace ℝ ι)).prod volume) (μ := P.prod G) e
  rw [he_coe, hmp.map_eq, ← estimatorCoupling_def] at h1; rw [h1]
  obtain ⟨hPac, hPint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hH
  have hG2 : MemLp id 2 G := ProbabilityTheory.IsGaussian.memLp_id G 2 (by norm_num)
  have hGH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) G ≠ ⊥ := by
    rw [relDiffEntropy_isoGaussian hlam]; exact EReal.coe_ne_bot _
  obtain ⟨hGac, hGint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hG2 hGH
  rw [relDiffEntropy_prod hPac hGac hPint hGint, relDiffEntropy_isoGaussian hlam]

/-- Exact value of the entropic optimal transport objective on the canonical transition coupling
`estimatorCoupling P lam` when `P` has finite differential entropy. -/
theorem entropicOTPlanObj_estimatorCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    entropicOTPlanObj (volume.prod volume) sqDistCost lam (estimatorCoupling P lam) =
      -((lam : EReal) * relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P) -
        ((lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) : ℝ) : EReal) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((lam / 2) • (1 : Matrix ι ι ℝ))
  have hshear : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (z.1, z.1 + z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hcost_eq : ∫⁻ z, sqDistCost z ∂estimatorCoupling P lam =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (lam / 2)) := by
    rw [estimatorCoupling_def, lintegral_map measurable_sqDistCost hshear,
      show (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ sqDistCost (z.1, z.1 + z.2)) =
        fun z ↦ ENNReal.ofReal (‖z.2‖ ^ 2) from
      funext fun z ↦ by rw [sqDistCost_apply, sub_add_cancel_left, norm_neg],
      lintegral_prod_symm _ (by fun_prop)]
    simp_rw [lintegral_const, measure_univ, mul_one]
    have hG2 : MemLp id 2 G := ProbabilityTheory.IsGaussian.memLp_id G 2 (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_of_memLp_two hG2)
      (ae_of_all _ fun w ↦ sq_nonneg _), integral_norm_sq_isoGaussian hlam]
  have hcost_ne_top : ∫⁻ z, sqDistCost z ∂estimatorCoupling P lam ≠ ⊤ :=
    hcost_eq ▸ ENNReal.ofReal_ne_top
  rw [entropicOTPlanObj_of_ne_top _ _ _ hcost_ne_top, hcost_eq,
    relDiffEntropy_estimatorCoupling hP2 hlam hH]
  set hval : ℝ := (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal
  have hhval : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P = (hval : EReal) :=
    (EReal.coe_toReal (relDiffEntropy_ne_top_of_memLp_two hP2) hH).symm
  rw [hhval, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]; norm_cast; ring

private lemma estimatorCoupling_eq_withDensity_prod_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hPac : P ≪ volume)
    {lam : ℝ} (hlam : 0 < lam) :
    estimatorCoupling P lam = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ P.rnDeriv volume z.1 * ENNReal.ofReal ((Real.pi * lam) ^
        (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖z.1 - z.2‖ ^ 2 / lam))) := by
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((lam / 2) • (1 : Matrix ι ι ℝ))
  have hS : ((lam / 2) • (1 : Matrix ι ι ℝ)).PosDef := posDef_half_smul_one hlam
  let k : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖z.1 - z.2‖ ^ 2 / lam))
  let k₀ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖z.2‖ ^ 2 / lam))
  have hdens_meas : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      P.rnDeriv volume z.1 * k z) := ((Measure.measurable_rnDeriv P volume).comp
    measurable_fst).mul (Measurable.ennreal_ofReal (by fun_prop))
  have hdens0 : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      P.rnDeriv volume z.1 * k₀ z) := ((Measure.measurable_rnDeriv P volume).comp
    measurable_fst).mul (Measurable.ennreal_ofReal (by fun_prop))
  let e := MeasurableEquiv.shearAddRight (EuclideanSpace ℝ ι)
  have he : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (z.1, z.1 + z.2)) = ⇑e := rfl
  have hmp : MeasurePreserving e ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      (volume.prod volume) := MeasureTheory.measurePreserving_prod_add _ volume
  have hG_wd : (volume.withDensity (fun w : EuclideanSpace ℝ ι ↦ ENNReal.ofReal
      ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / lam)))) = G := by
    rw [show G = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0
        ((lam / 2) • (1 : Matrix ι ι ℝ))) from
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
    refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_)
    rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
    rw [multivariateGaussianPDFReal_half_smul_one hlam 0 w, zero_sub, norm_neg]
  have hPG : P.prod G = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ P.rnDeriv volume z.1 * k₀ z) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P volume hPac, ← hG_wd]
    exact prod_withDensity (Measure.measurable_rnDeriv P volume)
      (Measurable.ennreal_ofReal (by fun_prop))
  rw [estimatorCoupling_def, hPG, he]; refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hφe : AEMeasurable (fun a ↦ φ (e a)) (volume.prod volume) :=
    (hφ.comp e.measurable).aemeasurable
  rw [lintegral_map hφ e.measurable,
    lintegral_withDensity_eq_lintegral_mul₀ hdens0.aemeasurable hφe,
    lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hφ.aemeasurable]
  have hmp_int : ∫⁻ z, ((fun w ↦ P.rnDeriv volume w.1 * k w) * φ) (e z) ∂(volume.prod volume) =
      ∫⁻ z, ((fun w ↦ P.rnDeriv volume w.1 * k w) * φ) z ∂(volume.prod volume) :=
    hmp.lintegral_comp (hdens_meas.mul hφ)
  rw [← hmp_int]; refine lintegral_congr fun z ↦ ?_
  dsimp only [Pi.mul_apply]; congr 1; simp [← he, k₀, k]

private lemma rnDeriv_estimatorCoupling_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hPac : P ≪ volume)
    {lam : ℝ} (hlam : 0 < lam) :
    (estimatorCoupling P lam).rnDeriv ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ ι)).prod volume] fun z ↦ P.rnDeriv volume z.1 *
        ENNReal.ofReal ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖z.1 - z.2‖ ^ 2 / lam)) := by
  rw [estimatorCoupling_eq_withDensity_prod_exp hPac hlam]
  exact Measure.rnDeriv_withDensity _ (((Measure.measurable_rnDeriv P volume).comp
    measurable_fst).mul (Measurable.ennreal_ofReal (by fun_prop)))

private lemma llr_estimatorCoupling_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hPac : P ≪ volume)
    {lam : ℝ} (hlam : 0 < lam)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} {Q : Measure (EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ P Q) (hγac : γ ≪ volume.prod volume) :
    llr (estimatorCoupling P lam) ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) =ᵐ[γ]
      fun z ↦ llr P volume z.1 -
        (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) - ‖z.1 - z.2‖ ^ 2 / lam := by
  have hp_pos_P : ∀ᵐ x ∂P, P.rnDeriv volume x ≠ 0 ∧ P.rnDeriv volume x ≠ ⊤ :=
    (Measure.rnDeriv_pos hPac).and (hPac (Measure.rnDeriv_lt_top P volume)) |>.mono
      fun _ hx ↦ ⟨hx.1.ne', hx.2.ne⟩
  have hp_pos_γ : ∀ᵐ z ∂γ, P.rnDeriv volume z.1 ≠ 0 ∧ P.rnDeriv volume z.1 ≠ ⊤ :=
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae hp_pos_P
  filter_upwards [hγac (rnDeriv_estimatorCoupling_ae hPac hlam), hp_pos_γ] with z hz ⟨hp0, hptop⟩
  have hc_pos : 0 < (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos Real.pi_pos hlam) _
  have hkern_pos : 0 < (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-‖z.1 - z.2‖ ^ 2 / lam) := mul_pos hc_pos (Real.exp_pos _)
  simp only [llr_def, hz, ENNReal.toReal_mul, ENNReal.toReal_ofReal hkern_pos.le]
  rw [Real.log_mul (ENNReal.toReal_pos hp0 hptop).ne' hkern_pos.ne',
    Real.log_mul hc_pos.ne' (Real.exp_pos _).ne',
    Real.log_rpow (mul_pos Real.pi_pos hlam), Real.log_exp]; ring

private lemma ac_estimatorCoupling_of_ac_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hPac : P ≪ volume)
    {lam : ℝ} (hlam : 0 < lam) {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ P Q) (hγac : γ ≪ volume.prod volume) :
    γ ≪ estimatorCoupling P lam := by
  rw [estimatorCoupling_eq_withDensity_prod_exp hPac hlam]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hdens_meas : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      P.rnDeriv volume z.1 * ENNReal.ofReal
        ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖z.1 - z.2‖ ^ 2 / lam))) :=
    ((Measure.measurable_rnDeriv P volume).comp measurable_fst).mul
      (Measurable.ennreal_ofReal (by fun_prop))
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hdens_meas] at h0
  have hae_vol : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ ι)).prod volume,
      z ∈ s → P.rnDeriv volume z.1 = 0 := by
    filter_upwards [(ae_restrict_iff' hs).mp h0] with z hz hzs
    have hkern_ne : ENNReal.ofReal ((Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖z.1 - z.2‖ ^ 2 / lam)) ≠ 0 := (ENNReal.ofReal_pos.mpr
      (mul_pos (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hlam) _) (Real.exp_pos _))).ne'
    exact (mul_eq_zero.mp (hz hzs)).resolve_right hkern_ne
  have hp_pos_P : ∀ᵐ x ∂P, P.rnDeriv volume x ≠ 0 :=
    (Measure.rnDeriv_pos hPac).mono fun _ hx ↦ hx.ne'
  have hp_pos_γ : ∀ᵐ z ∂γ, P.rnDeriv volume z.1 ≠ 0 :=
    hγ.measurePreserving_fst.quasiMeasurePreserving.ae hp_pos_P
  refine compl_mem_ae_iff.mp ?_
  filter_upwards [hγac hae_vol, hp_pos_γ] with z hz1 hz2 hzs; exact hz2 (hz1 hzs)

private lemma integrable_sqDistCost_of_ne_top {ι : Type*} [Fintype ι]
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hcost : ∫⁻ z, sqDistCost z ∂γ ≠ ⊤) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) γ :=
  ⟨by fun_prop, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ sq_nonneg _)]
    exact (show ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ ≠ ⊤ from by
      simpa [sqDistCost_def] using hcost).lt_top⟩

private lemma sqDistCost_lintegral_eq_coe_integral {ι : Type*} [Fintype ι]
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hcost_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
      γ) :
    ((∫⁻ z, sqDistCost z ∂γ : ℝ≥0∞) : EReal) = ((∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ : ℝ) : EReal) := by
  rw [sqDistCost_def, ← ofReal_integral_eq_lintegral_ofReal hcost_int
      (ae_of_all _ fun z ↦ sq_nonneg _), EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg fun z ↦ sq_nonneg _)]

/-- Quantitative Kullback--Leibler stability bound at the coupling level: for every coupling `γ`
of `(P, Q)` when `P` has finite second moment and finite differential entropy,
`obj(estimatorCoupling P lam) + lam * klDiv γ (estimatorCoupling P lam) ≤ obj(γ)`. -/
theorem entropicOTPlanObj_estimatorCoupling_add_klDiv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    entropicOTPlanObj (volume.prod volume) sqDistCost lam (estimatorCoupling P lam) +
        (lam : EReal) * (klDiv γ (estimatorCoupling P lam) : EReal) ≤
      entropicOTPlanObj (volume.prod volume) sqDistCost lam γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have _ : IsProbabilityMeasure (estimatorCoupling P lam) :=
    isProbabilityMeasure_estimatorCoupling P lam
  by_cases hcost : ∫⁻ z, sqDistCost z ∂γ = ⊤
  · simp [entropicOTPlanObj_def, hcost]
  by_cases hγac : γ ≪ volume.prod volume; swap
  · rw [entropicOTPlanObj_of_ne_top _ _ _ hcost, relDiffEntropy_of_not_absolutelyContinuous hγac,
      EReal.coe_mul_bot_of_pos hlam, sub_eq_add_neg, show -(⊥ : EReal) = ⊤ from rfl,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]; exact le_top
  obtain ⟨hPac, hPint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hH
  have hγ_pi : γ ≪ estimatorCoupling P lam := ac_estimatorCoupling_of_ac_prod hPac hlam hγ hγac
  have hcost_int := integrable_sqDistCost_of_ne_top hcost
  have hllrP_int : Integrable (llr P volume) P := by
    rw [← integrable_rnDeriv_smul_iff hPac]; simpa [llr_def, smul_eq_mul] using hPint
  have h1 := hγ.integrable_comp_fst hllrP_int
  have hllr_pi_int : Integrable (llr (estimatorCoupling P lam) (volume.prod volume)) γ :=
    ((h1.sub (integrable_const _)).sub (hcost_int.div_const lam)).congr
      (llr_estimatorCoupling_ae hPac hlam hγ hγac).symm
  have hchain : llr γ (volume.prod volume) =ᵐ[γ] fun z ↦
      llr γ (estimatorCoupling P lam) z + llr (estimatorCoupling P lam) (volume.prod volume) z :=
    (TauCeti.llr_add_llr hγ_pi hγac).symm
  have hboltz : TauCeti.boltzmannEntropy (volume.prod volume) γ =
      (klDiv γ (estimatorCoupling P lam) : EReal) +
        ((∫ z, llr (estimatorCoupling P lam) (volume.prod volume) z ∂γ : ℝ) : EReal) := by
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hγac,
      TauCeti.potentialEnergy_congr_ae hchain, TauCeti.potentialEnergy_add_of_integrable
        (measurable_llr γ (estimatorCoupling P lam)).aestronglyMeasurable hllr_pi_int,
      ← TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hγ_pi,
      ← TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)]
  have hint_llr_pi : ∫ z, llr (estimatorCoupling P lam) (volume.prod volume) z ∂γ =
      (∫ x, llr P volume x ∂P) - (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) -
        (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) / lam := by
    rw [integral_congr_ae (llr_estimatorCoupling_ae hPac hlam hγ hγac)]
    have hsub1 := integral_sub (μ := γ) (h1.sub (integrable_const
      ((Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)))) (hcost_int.div_const lam)
    have hsub2 := integral_sub (μ := γ) h1
      (integrable_const ((Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)))
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [hsub1, hsub2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_div, hγ.integral_comp_fst hllrP_int.aestronglyMeasurable]
  rw [entropicOTPlanObj_estimatorCoupling hP2 hlam hH,
    entropicOTPlanObj_eq_add_boltzmannEntropy _ _ _ hcost, hboltz, hint_llr_pi,
    relDiffEntropy_eq_neg_integral_llr hPac hPint, sqDistCost_lintegral_eq_coe_integral hcost_int]
  set k := klDiv γ (estimatorCoupling P lam); set c := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ
  set I := ∫ x, llr P volume x ∂P; set L := (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)
  cases k with
  | top =>
    rw [EReal.coe_ennreal_top, EReal.top_add_coe, EReal.coe_mul_top_of_pos hlam,
      EReal.coe_add_top]; exact le_top
  | coe k_nn =>
    refine le_of_eq ?_; rw [show (((k_nn : ℝ≥0∞) : EReal)) = ((k_nn : ℝ) : EReal) from rfl]
    norm_cast; dsimp only [L]; field_simp [hlam.ne']; ring

/-- Exact value of `entropicOTCost` at the Kantorovich estimator `kantorovichEstimator P lam`
when `P` has finite second moment and finite differential entropy. -/
theorem entropicOTCost_kantorovichEstimator_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    entropicOTCost (volume.prod volume) sqDistCost lam P (kantorovichEstimator P lam) =
      -((lam : EReal) * relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P) -
        ((lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) : ℝ) : EReal) := by
  have _ := (kantorovichEstimator_properties hP2 hlam).1
  rw [← entropicOTPlanObj_estimatorCoupling hP2 hlam hH]
  refine le_antisymm (entropicOTCost_le _ _ _ (isCoupling_estimatorCoupling P lam))
    (le_entropicOTCost _ _ _ fun γ hγ ↦ (le_add_of_nonneg_right
      (mul_nonneg (EReal.coe_nonneg.mpr hlam.le) (EReal.coe_ennreal_nonneg _))).trans
      (entropicOTPlanObj_estimatorCoupling_add_klDiv_le hP2 hlam hH hγ))

/-- Quantitative Kullback--Leibler stability inequality for the entropy-regularized Kantorovich
estimator: for every probability measure `Q`,
`C_λ(P, Q*) + λ * KL(Q ‖ Q*) ≤ C_λ(P, Q)`. -/
theorem entropicOTCost_kantorovichEstimator_add_klDiv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    entropicOTCost (volume.prod volume) sqDistCost lam P (kantorovichEstimator P lam) +
        (lam : EReal) * (klDiv Q (kantorovichEstimator P lam) : EReal) ≤
      entropicOTCost (volume.prod volume) sqDistCost lam P Q := by
  have _ := (kantorovichEstimator_properties hP2 hlam).1
  have _ := isProbabilityMeasure_estimatorCoupling P lam
  rw [entropicOTCost_kantorovichEstimator_eq hP2 hlam hH,
    ← entropicOTPlanObj_estimatorCoupling hP2 hlam hH]
  refine le_entropicOTCost _ _ _ fun γ hγ ↦ ?_; have _ := hγ.isProbabilityMeasure
  have hkl : klDiv Q (kantorovichEstimator P lam) ≤ klDiv γ (estimatorCoupling P lam) := by
    rw [← hγ.snd_eq, ← (isCoupling_estimatorCoupling P lam).snd_eq]
    exact klDiv_map_le γ (estimatorCoupling P lam) measurable_snd
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hkl)
    (EReal.coe_nonneg.mpr hlam.le)) _).trans
    (entropicOTPlanObj_estimatorCoupling_add_klDiv_le hP2 hlam hH hγ)

/-- Strict uniqueness of the entropy-regularized Kantorovich estimator when `P` has finite second
moment and finite differential entropy. -/
theorem entropicOTCost_eq_kantorovichEstimator_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : MemLp id 2 P) {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    entropicOTCost (volume.prod volume) sqDistCost lam P Q =
        entropicOTCost (volume.prod volume) sqDistCost lam P (kantorovichEstimator P lam) ↔
      Q = kantorovichEstimator P lam := by
  have _ := (kantorovichEstimator_properties hP2 hlam).1
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have hgap := entropicOTCost_kantorovichEstimator_add_klDiv_le (Q := Q) hP2 hlam hH
  rw [heq] at hgap
  set c : ℝ := -(lam * (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal) -
    lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)
  have hc : entropicOTCost (volume.prod volume) sqDistCost lam P (kantorovichEstimator P lam) =
      (c : EReal) := by
    rw [entropicOTCost_kantorovichEstimator_eq hP2 hlam hH,
      ← EReal.coe_toReal (relDiffEntropy_ne_top_of_memLp_two hP2) hH]; norm_cast
  rw [hc] at hgap; refine klDiv_eq_zero_iff.mp ?_
  cases h : klDiv Q (kantorovichEstimator P lam) with
  | top =>
    rw [h, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top] at hgap
    exact absurd (top_le_iff.mp hgap) (EReal.coe_ne_top c)
  | coe k =>
    rw [h, show (((k : ℝ≥0∞) : EReal)) = ((k : ℝ) : EReal) from rfl] at hgap
    have hreal : c + lam * (k : ℝ) ≤ c := by exact_mod_cast hgap
    have hk0 : (k : ℝ) = 0 := le_antisymm (by nlinarith) k.2
    have hkn : k = 0 := NNReal.eq hk0; rw [hkn]; rfl

private lemma relDiffEntropy_prod_eq_bot_of_fst_eq_bot {ι : Type*} [Fintype ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P = ⊥)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hγ : TauCeti.IsCoupling γ P Q) :
    relDiffEntropy ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) γ = ⊥ := by
  classical
  have _ := hγ.isProbabilityMeasure
  let G := multivariateGaussian (0 : EuclideanSpace ℝ ι) ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))
  obtain ⟨hexp_int, _, htilt⟩ := tilted_volume_eq_isoGaussian (ι := ι) (lam := 1) zero_lt_one
  have hexp_int' : Integrable (fun w : EuclideanSpace ℝ ι ↦ Real.exp (-‖w‖ ^ 2)) volume := by
    simpa [div_one] using hexp_int
  have htilt' : (volume : Measure (EuclideanSpace ℝ ι)).tilted (fun w ↦ -‖w‖ ^ 2) = G := by
    simpa [G, div_one] using htilt
  have hP_f : Integrable (fun w : EuclideanSpace ℝ ι ↦ -‖w‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp_two hP2).neg
  have hQ_f : Integrable (fun w : EuclideanSpace ℝ ι ↦ -‖w‖ ^ 2) Q :=
    (integrable_norm_sq_of_memLp_two hQ2).neg
  have hP_top : TauCeti.boltzmannEntropy (volume : Measure (EuclideanSpace ℝ ι)) P = ⊤ :=
    EReal.neg_eq_bot_iff.mp (relDiffEntropy_def (volume : Measure (EuclideanSpace ℝ ι)) P ▸ hH)
  have hkl_P : klDiv P G = ⊤ := by
    have hbr := TauCeti.klDiv_tilted_eq_boltzmannEntropy
      (m := (volume : Measure (EuclideanSpace ℝ ι))) (μ := P) hexp_int' hP_f
    rw [htilt', hP_top, probReal_univ, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl] at hbr
    exact EReal.coe_ennreal_eq_top_iff.mp (by
      rw [hbr, EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe])
  have hkl_γ : klDiv γ (G.prod G) = ⊤ := by
    have hmap := klDiv_map_le γ (G.prod G) measurable_fst
    have hfst1 : γ.map Prod.fst = P := hγ.fst_eq
    have hfst2 : (G.prod G).map Prod.fst = G := MeasureTheory.measurePreserving_fst.map_eq
    rw [hfst1, hfst2] at hmap; exact top_unique (hkl_P ▸ hmap)
  have hprod_exp : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.exp (-‖z.1‖ ^ 2 + -‖z.2‖ ^ 2)) ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
    by simpa [Real.exp_add] using hexp_int'.mul_prod hexp_int'
  have hprod_tilt : ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).tilted
      (fun z ↦ -‖z.1‖ ^ 2 + -‖z.2‖ ^ 2) = G.prod G := by
    rw [← htilt', Measure.tilted, Measure.tilted, prod_withDensity
      (Measurable.ennreal_ofReal (by fun_prop)) (Measurable.ennreal_ofReal (by fun_prop))]
    have hZprod : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.exp (-‖z.1‖ ^ 2 + -‖z.2‖ ^ 2) ∂(volume : Measure (EuclideanSpace ℝ ι)).prod volume =
        (∫ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2)) *
          (∫ y : EuclideanSpace ℝ ι, Real.exp (-‖y‖ ^ 2)) := by
      simpa [Real.exp_add] using integral_prod_mul (f := fun x : EuclideanSpace ℝ ι ↦
        Real.exp (-‖x‖ ^ 2)) (g := fun y : EuclideanSpace ℝ ι ↦ Real.exp (-‖y‖ ^ 2))
    rw [hZprod]; refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
      (integral_nonneg fun w ↦ (Real.exp_pos _).le))]; congr 1; rw [Real.exp_add]; ring
  have hγ_f := (hγ.integrable_comp_fst hP_f).add (hγ.integrable_comp_snd hQ_f)
  have hbr := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (EuclideanSpace ℝ ι)).prod volume) (μ := γ) hprod_exp hγ_f
  rw [hprod_tilt, hkl_γ, EReal.coe_ennreal_top] at hbr
  have hb_top : TauCeti.boltzmannEntropy ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) γ =
      ⊤ := by
    by_contra hne
    have hb := (EReal.coe_toReal hne
      (TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hprod_exp hγ_f)).symm
    rw [hb, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl] at hbr
    set b := (TauCeti.boltzmannEntropy
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) γ).toReal
    set I : ℝ := ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, -‖z.1‖ ^ 2 + -‖z.2‖ ^ 2 ∂γ
    set L : ℝ := γ.real univ * Real.log (∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.exp (-‖z.1‖ ^ 2 + -‖z.2‖ ^ 2) ∂(volume : Measure (EuclideanSpace ℝ ι)).prod volume)
    have hr : ((b : EReal) - (I : EReal) + (L : EReal) + ((1 : ℝ) : EReal) -
        (γ.real univ : EReal)) = ((b - I + L + 1 - γ.real univ : ℝ) : EReal) := by norm_cast
    rw [hr] at hbr; exact EReal.coe_ne_top _ hbr.symm
  rw [relDiffEntropy_def, hb_top]; rfl

/-- Global optimality of `kantorovichEstimator P lam`: for every square-integrable probability
measure `P` and `0 < lam`, `kantorovichEstimator P lam` minimizes `C_λ(P, Q)` over all
square-integrable probability measures `Q` (without assuming finite differential entropy of `P`). -/
theorem entropicOTCost_kantorovichEstimator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam) :
    entropicOTCost (volume.prod volume) sqDistCost lam P (kantorovichEstimator P lam) ≤
      entropicOTCost (volume.prod volume) sqDistCost lam P Q := by
  by_cases hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P = ⊥
  · have htop : entropicOTCost (volume.prod volume) sqDistCost lam P Q = ⊤ := by
      refine top_unique (le_entropicOTCost _ _ _ fun γ hγ ↦ ?_)
      by_cases hcost : ∫⁻ z, sqDistCost z ∂γ = ⊤
      · simp [entropicOTPlanObj_def, hcost]
      · rw [entropicOTPlanObj_of_ne_top _ _ _ hcost,
          relDiffEntropy_prod_eq_bot_of_fst_eq_bot hP2 hQ2 hH hγ, EReal.coe_mul_bot_of_pos hlam,
          sub_eq_add_neg, show -(⊥ : EReal) = ⊤ from rfl,
          EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    rw [htop]; exact le_top
  · exact (le_add_of_nonneg_right (mul_nonneg (EReal.coe_nonneg.mpr hlam.le)
      (EReal.coe_ennreal_nonneg _))).trans
      (entropicOTCost_kantorovichEstimator_add_klDiv_le (Q := Q) hP2 hlam hH)

/-- Closed-form Gaussian specialization of the Kantorovich estimator: for positive semidefinite
covariance `S` and `0 < lam`,
`kantorovichEstimator (multivariateGaussian μ S) lam = multivariateGaussian μ (S + (lam/2) • 1)`. -/
theorem kantorovichEstimator_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    kantorovichEstimator (multivariateGaussian μ S) lam =
      multivariateGaussian μ (S + (lam / 2) • (1 : Matrix ι ι ℝ)) := by
  have hI : ((lam / 2) • (1 : Matrix ι ι ℝ)).PosSemidef := (posDef_half_smul_one hlam).posSemidef
  rw [kantorovichEstimator_def]; refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [MeasureTheory.charFun_conv, ProbabilityTheory.charFun_multivariateGaussian hS t,
    ProbabilityTheory.charFun_multivariateGaussian hI t,
    ProbabilityTheory.charFun_multivariateGaussian (hS.add hI) t, ← Complex.exp_add]
  congr 1; simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.add_mulVec, dotProduct_add]; push_cast; ring

end EstimatorOptimality

/-! ### 3. Entropic Legendre--Fenchel Duality and Genuine-Carrier Counterexample -/

section EntropicDuality

private lemma mul_sub_exp_sub_one_le_mul_log {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    s * r - Real.exp (s - 1) ≤ r * Real.log r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Real.exp_nonneg]
  · have h := Real.add_one_le_exp (s - 1 - Real.log r)
    have hexp : Real.exp (s - 1 - Real.log r) = Real.exp (s - 1) / r := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hr_pos, div_eq_mul_inv]
    rw [hexp] at h
    have hmul := mul_le_mul_of_nonneg_right h hr_pos.le
    rw [add_mul, sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne'] at hmul; linarith

/-- Weak Legendre--Fenchel entropic duality relative to Lebesgue measure: for `0 < lam`,
integrable potentials `α ∈ L¹(P)`, `β ∈ L¹(Q)`, and Lebesgue-integrable Gibbs density
`exp((α(x) + β(y) - ‖x - y‖²) / lam - 1)`, `correctedEntropicDualObj lam P Q α β` lower-bounds
`entropicOTCost (volume.prod volume) sqDistCost lam P Q`. -/
theorem correctedEntropicDualObj_le_entropicOTCost {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) {P Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {α β : EuclideanSpace ℝ ι → ℝ}
    (hα : Integrable α P) (hβ : Integrable β Q)
    (hexp : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume)) :
    ((correctedEntropicDualObj lam P Q α β : ℝ) : EReal) ≤
      entropicOTCost (volume.prod volume) sqDistCost lam P Q := by
  refine le_entropicOTCost _ _ _ fun γ hγ ↦ ?_; have _ := hγ.isProbabilityMeasure
  by_cases hcost : ∫⁻ z, sqDistCost z ∂γ = ⊤
  · simp [entropicOTPlanObj_def, hcost]
  by_cases hγac : γ ≪ volume.prod volume; swap
  · rw [entropicOTPlanObj_of_ne_top _ _ _ hcost, relDiffEntropy_of_not_absolutelyContinuous hγac,
      EReal.coe_mul_bot_of_pos hlam, sub_eq_add_neg, show -(⊥ : EReal) = ⊤ from rfl,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]; exact le_top
  have hcost_int := integrable_sqDistCost_of_ne_top hcost
  let s : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam
  let r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ (γ.rnDeriv (volume.prod volume) z).toReal
  have hs_int_γ : Integrable s γ := (((hγ.integrable_comp_fst hα).add
    (hγ.integrable_comp_snd hβ)).sub hcost_int).div_const lam
  have hsr_int_vol : Integrable (fun z ↦ s z * r z) (volume.prod volume) := by
    simpa [smul_eq_mul, mul_comm] using (integrable_rnDeriv_smul_iff hγac).mpr hs_int_γ
  have hlow_int : Integrable (fun z ↦ s z * r z - Real.exp (s z - 1)) (volume.prod volume) :=
    hsr_int_vol.sub hexp
  have hpe_le : ((∫ z, (s z * r z - Real.exp (s z - 1)) ∂volume.prod volume : ℝ) : EReal) ≤
      TauCeti.boltzmannEntropy (volume.prod volume) γ := by
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hγac,
      ← TauCeti.potentialEnergy_of_integrable hlow_int]
    exact TauCeti.potentialEnergy_mono (ae_of_all _ fun z ↦
      mul_sub_exp_sub_one_le_mul_log ENNReal.toReal_nonneg (s z))
  have hint_s : ∫ z, s z * r z ∂volume.prod volume =
      ((∫ x, α x ∂P) + (∫ y, β y ∂Q) - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) / lam := by
    rw [show ∫ z, s z * r z ∂volume.prod volume = ∫ z, s z ∂γ by
      simpa [r, smul_eq_mul, mul_comm] using MeasureTheory.integral_rnDeriv_smul hγac (f := s)]
    have hsub := integral_sub (μ := γ)
      ((hγ.integrable_comp_fst hα).add (hγ.integrable_comp_snd hβ)) hcost_int
    have hadd := integral_add (μ := γ) (hγ.integrable_comp_fst hα) (hγ.integrable_comp_snd hβ)
    dsimp only [s]; dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [integral_div, hsub, hadd, hγ.integral_comp_fst hα.aestronglyMeasurable,
      hγ.integral_comp_snd hβ.aestronglyMeasurable]
  have hint_low : ∫ z, (s z * r z - Real.exp (s z - 1)) ∂volume.prod volume =
      (correctedEntropicDualObj lam P Q α β - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) / lam := by
    set Iexp : ℝ := ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂volume.prod volume
    have hdual : correctedEntropicDualObj lam P Q α β =
        (∫ x, α x ∂P) + (∫ y, β y ∂Q) - lam * Iexp := by
      rw [correctedEntropicDualObj_def, Measure.volume_eq_prod]
    rw [integral_sub hsr_int_vol hexp, hint_s, hdual]
    change ((∫ x, α x ∂P) + (∫ y, β y ∂Q) - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) / lam - Iexp =
      ((∫ x, α x ∂P) + (∫ y, β y ∂Q) - lam * Iexp - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) / lam
    field_simp [hlam.ne']; ring
  rw [entropicOTPlanObj_eq_add_boltzmannEntropy _ _ _ hcost,
    sqDistCost_lintegral_eq_coe_integral hcost_int]; rw [hint_low] at hpe_le
  have hmul := mul_le_mul_of_nonneg_left hpe_le (EReal.coe_nonneg.mpr hlam.le)
  rw [show ((correctedEntropicDualObj lam P Q α β : ℝ) : EReal) =
      ((∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ : ℝ) : EReal) + (lam : EReal) *
        (((correctedEntropicDualObj lam P Q α β - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) / lam : ℝ) : EReal)
      by norm_cast; field_simp [hlam.ne']; ring]
  exact add_le_add_right hmul _

/-- Unshifted weak bound: the unshifted dual functional `paperEntropicDualObj` is bounded above by
`entropicOTCost - lam`. -/
theorem paperEntropicDualObj_le_entropicOTCost_sub_lam {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) {P Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {α β : EuclideanSpace ℝ ι → ℝ}
    (hα : Integrable α P) (hβ : Integrable β Q)
    (hexp : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam)) (volume.prod volume)) :
    ((paperEntropicDualObj lam P Q α β : ℝ) : EReal) ≤
      entropicOTCost (volume.prod volume) sqDistCost lam P Q - (lam : EReal) := by
  have hshift : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (α z.1 + lam + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
        (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam := fun z ↦ by field_simp [hlam.ne']; ring
  have hweak := correctedEntropicDualObj_le_entropicOTCost hlam
    (hα.add (integrable_const lam)) hβ (by simpa [hshift] using hexp)
  rw [paperEntropicDualObj_eq_correctedEntropicDualObj_sub hlam.ne' hα, EReal.coe_sub]
  exact EReal.sub_le_sub hweak le_rfl

/-- Strong entropic duality attainment when a Gibbs density
`ρ(x, y) = exp((α(x) + β(y) - ‖x - y‖²) / lam - 1)` defines a valid coupling of `(P, Q)` with
finite second moments. -/
private lemma correctedEntropicDualObj_eq_entropicOTCost_of_gibbs_coupling {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) {P Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q)
    {α β : EuclideanSpace ℝ ι → ℝ} (hα_meas : Measurable α) (hβ_meas : Measurable β)
    (hα : Integrable α P) (hβ : Integrable β Q)
    {π₀ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hπ₀ : TauCeti.IsCoupling π₀ P Q)
    (hπ₀_eq : π₀ = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)))) :
    Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
      ((correctedEntropicDualObj lam P Q α β : ℝ) : EReal) =
        entropicOTCost (volume.prod volume) sqDistCost lam P Q ∧
      entropicOTCost (volume.prod volume) sqDistCost lam P Q =
        entropicOTPlanObj (volume.prod volume) sqDistCost lam π₀ := by
  have _ := hπ₀.isProbabilityMeasure
  let ρ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)
  have hρ_meas : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hρ_fin : ∫⁻ z, ENNReal.ofReal (ρ z) ∂volume.prod volume = 1 := by
    have h1 : π₀ univ = 1 := measure_univ
    rwa [hπ₀_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hexp : Integrable ρ (volume.prod volume) := ⟨hρ_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ (Real.exp_pos _).le), hρ_fin]
    exact ENNReal.one_lt_top⟩
  have hρ_int_one : ∫ z, ρ z ∂volume.prod volume = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun z ↦ (Real.exp_pos _).le)
    rw [hρ_fin] at h1
    have hnn : 0 ≤ ∫ z, ρ z ∂volume.prod volume := integral_nonneg fun z ↦ (Real.exp_pos _).le
    simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h1
  have hcost_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
      π₀ := by simpa using ((hP2.comp_measurePreserving hπ₀.measurePreserving_fst).sub
    (hQ2.comp_measurePreserving hπ₀.measurePreserving_snd)).norm.integrable_sq
  have hcost_ne_top : ∫⁻ z, sqDistCost z ∂π₀ ≠ ⊤ := by
    rw [sqDistCost_def, ← ofReal_integral_eq_lintegral_ofReal hcost_int
      (ae_of_all _ fun z ↦ sq_nonneg _)]; exact ENNReal.ofReal_ne_top
  let f_nn : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0 := fun z ↦ (ρ z).toNNReal
  have hwd_nn : π₀ = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ (f_nn z : ℝ≥0∞)) :=
    hπ₀_eq ▸ withDensity_congr_ae (ae_of_all _ fun z ↦ by dsimp only [f_nn, ENNReal.ofReal])
  have hlog_eq : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (f_nn z : ℝ) * Real.log (f_nn z)) =
      fun z ↦ ρ z * ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) := by
    ext z; have hpos := (Real.exp_pos ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)).le
    rw [show (f_nn z : ℝ) = ρ z from Real.coe_toNNReal _ hpos]; dsimp only [ρ]; rw [Real.log_exp]
  have hs_int_π₀ : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) π₀ :=
    ((((hπ₀.integrable_comp_fst hα).add (hπ₀.integrable_comp_snd hβ)).sub hcost_int).div_const
      lam).sub (integrable_const 1)
  have hboltz_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ρ z * ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) := by
    rw [hπ₀_eq] at hs_int_π₀
    refine ((integrable_withDensity_iff_integrable_smul' hρ_meas.ennreal_ofReal
      (ae_of_all _ fun z ↦ ENNReal.ofReal_lt_top)).mp hs_int_π₀).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hint_boltz : ∫ z, ρ z * ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂volume.prod volume =
      ((∫ x, α x ∂P) + (∫ y, β y ∂Q) - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π₀) / lam - 1 := by
    have h1 : ∫ z, ρ z * ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂volume.prod volume =
        ∫ z, ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂π₀ := by
      rw [hπ₀_eq, integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
        (ae_of_all _ fun z ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])
    have hsub1 := integral_sub (μ := π₀)
      ((((hπ₀.integrable_comp_fst hα).add (hπ₀.integrable_comp_snd hβ)).sub hcost_int).div_const
        lam) (integrable_const (1 : ℝ))
    have hsub2 := integral_sub (μ := π₀)
      ((hπ₀.integrable_comp_fst hα).add (hπ₀.integrable_comp_snd hβ)) hcost_int
    have hadd := integral_add (μ := π₀) (hπ₀.integrable_comp_fst hα) (hπ₀.integrable_comp_snd hβ)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1 hsub2 hadd
    rw [h1, hsub1, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, hsub2, hadd,
      hπ₀.integral_comp_fst hα.aestronglyMeasurable, hπ₀.integral_comp_snd hβ.aestronglyMeasurable]
  have hboltz_val : TauCeti.boltzmannEntropy (volume.prod volume) π₀ =
      ((((∫ x, α x ∂P) + (∫ y, β y ∂Q) - ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π₀) / lam - 1 : ℝ) : EReal) := by
    rw [← hint_boltz, ← TauCeti.potentialEnergy_of_integrable hboltz_int, ← hlog_eq,
      ← TauCeti.boltzmannEntropy_withDensity hρ_meas.real_toNNReal.aemeasurable, ← hwd_nn]
  have hplan_eq : entropicOTPlanObj (volume.prod volume) sqDistCost lam π₀ =
      ((correctedEntropicDualObj lam P Q α β : ℝ) : EReal) := by
    rw [entropicOTPlanObj_eq_add_boltzmannEntropy _ _ _ hcost_ne_top,
      sqDistCost_lintegral_eq_coe_integral hcost_int, hboltz_val, correctedEntropicDualObj_def,
      Measure.volume_eq_prod, show ∫ z, ρ z ∂volume.prod volume = 1 from hρ_int_one, mul_one]
    norm_cast; field_simp [hlam.ne']; ring
  have hcost_eq_dual : ((correctedEntropicDualObj lam P Q α β : ℝ) : EReal) =
      entropicOTCost (volume.prod volume) sqDistCost lam P Q :=
    le_antisymm (correctedEntropicDualObj_le_entropicOTCost hlam hα hβ hexp)
      (hplan_eq ▸ entropicOTCost_le (volume.prod volume) sqDistCost lam hπ₀)
  exact ⟨hexp, hcost_eq_dual, hcost_eq_dual.symm.trans hplan_eq.symm⟩

/-- Variational supremum attainment (`IsGreatest`) for `correctedEntropicDualObj` whenever a Gibbs
density forms a coupling of `(P, Q)`. -/
private lemma isGreatest_correctedEntropicDualObj_of_gibbs_coupling {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) {P Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q)
    {α₀ β₀ : EuclideanSpace ℝ ι → ℝ} (hα₀_meas : Measurable α₀) (hβ₀_meas : Measurable β₀)
    (hα₀ : Integrable α₀ P) (hβ₀ : Integrable β₀ Q)
    {π₀ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hπ₀ : TauCeti.IsCoupling π₀ P Q)
    (hπ₀_eq : π₀ = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp ((α₀ z.1 + β₀ z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)))) :
    IsGreatest {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ), Integrable α P ∧ Integrable β Q ∧
        Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
        correctedEntropicDualObj lam P Q α β = r}
      (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal := by
  obtain ⟨hexp₀, hval₀, _⟩ := correctedEntropicDualObj_eq_entropicOTCost_of_gibbs_coupling
    hlam hP2 hQ2 hα₀_meas hβ₀_meas hα₀ hβ₀ hπ₀ hπ₀_eq
  have htoReal : (entropicOTCost (volume.prod volume) sqDistCost lam P Q).toReal =
      correctedEntropicDualObj lam P Q α₀ β₀ := by rw [← hval₀, EReal.toReal_coe]
  refine ⟨⟨α₀, β₀, hα₀, hβ₀, hexp₀, htoReal.symm⟩, fun r ⟨α, β, hα, hβ, hexp, h⟩ ↦ ?_⟩
  rw [← h, htoReal]
  exact EReal.coe_le_coe_iff.mp (hval₀ ▸ correctedEntropicDualObj_le_entropicOTCost hlam hα hβ hexp)

/-- Exact strong entropic duality attainment (`IsGreatest`) on `(P, kantorovichEstimator P lam)`
when `P` has a positive Radon--Nikodym density a.e. with respect to Lebesgue measure. -/
theorem isGreatest_correctedEntropicDualObj_kantorovichEstimator_of_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥)
    (hpos : ∀ᵐ x ∂volume, P.rnDeriv volume x ≠ 0) :
    IsGreatest {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ),
        Integrable α P ∧ Integrable β (kantorovichEstimator P lam) ∧
          Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
          correctedEntropicDualObj lam P (kantorovichEstimator P lam) α β = r}
      (entropicOTCost (volume.prod volume) sqDistCost lam P
        (kantorovichEstimator P lam)).toReal := by
  obtain ⟨_, _, _, _, _, _, hQ2⟩ := kantorovichEstimator_properties hP2 hlam
  obtain ⟨hPac, hPint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hH
  let α₀ : EuclideanSpace ℝ ι → ℝ := fun x ↦
    lam * llr P volume x - lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) + lam
  have hα₀_meas : Measurable α₀ :=
    (((measurable_llr P volume).const_mul lam).sub measurable_const).add measurable_const
  have hllr_int : Integrable (llr P volume) P := by
    rw [← integrable_rnDeriv_smul_iff hPac]; simpa [llr_def, smul_eq_mul] using hPint
  have hα₀_int : Integrable α₀ P :=
    ((hllr_int.const_mul lam).sub (integrable_const _)).add (integrable_const lam)
  have hp_ae : ∀ᵐ x ∂volume, P.rnDeriv volume x ≠ 0 ∧ P.rnDeriv volume x ≠ ⊤ :=
    hpos.and (Measure.rnDeriv_lt_top P volume) |>.mono fun x hx ↦ ⟨hx.1, hx.2.ne⟩
  have hπ_eq : estimatorCoupling P lam =
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp ((α₀ z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1))) := by
    rw [estimatorCoupling_eq_withDensity_prod_exp hPac hlam]; refine withDensity_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hp_ae] with z ⟨hp0, hpt⟩
    have hp_real : 0 < (P.rnDeriv volume z.1).toReal := ENNReal.toReal_pos hp0 hpt
    rw [← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_mul hp_real.le]; congr 1
    have hexp_arg : (α₀ z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
        Real.log (P.rnDeriv volume z.1).toReal +
          Real.log (Real.pi * lam) * (-(Fintype.card ι : ℝ) / 2) + (-‖z.1 - z.2‖ ^ 2 / lam) := by
      dsimp only [α₀, llr_def]; field_simp [hlam.ne']; ring
    rw [hexp_arg, Real.exp_add, Real.exp_add, Real.exp_log hp_real,
      ← Real.rpow_def_of_pos (mul_pos Real.pi_pos hlam), mul_assoc]
  exact isGreatest_correctedEntropicDualObj_of_gibbs_coupling hlam hP2 hQ2 hα₀_meas
    measurable_const hα₀_int (integrable_zero _ _ _) (isCoupling_estimatorCoupling P lam) hπ_eq

/-- Variational supremum identity `sSup = C_λ(P, Q*)` for `correctedEntropicDualObj` on
`(P, kantorovichEstimator P lam)` for every square-integrable probability measure `P` with finite
differential entropy (including compactly supported laws where `P.rnDeriv volume` may vanish). -/
theorem sSup_correctedEntropicDualObj_kantorovichEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP2 : MemLp id 2 P)
    {lam : ℝ} (hlam : 0 < lam) (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥) :
    sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ ι → ℝ),
        Integrable α P ∧ Integrable β (kantorovichEstimator P lam) ∧
          Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
          correctedEntropicDualObj lam P (kantorovichEstimator P lam) α β = r} =
      (entropicOTCost (volume.prod volume) sqDistCost lam P
        (kantorovichEstimator P lam)).toReal := by
  obtain ⟨_, _, _, _, _, _, _⟩ := kantorovichEstimator_properties hP2 hlam
  obtain ⟨hPac, hPint⟩ := integrable_rnDeriv_mul_log_of_ne_bot hP2 hH
  obtain ⟨hexp_ker, hZ_ker, _⟩ := tilted_volume_eq_isoGaussian (ι := ι) hlam
  obtain ⟨hexp1, hZ1, _⟩ := tilted_volume_eq_isoGaussian (ι := ι) (lam := 1) zero_lt_one
  have hexp1' : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    simpa [div_one] using hexp1
  have hZ1' : ∫ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2) =
      (Real.pi * 1) ^ ((Fintype.card ι : ℝ) / 2) := by simpa [div_one] using hZ1
  let hP_real : ℝ := (relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P).toReal
  let c₀ : ℝ := -(lam * hP_real) - lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)
  have hc_eq : entropicOTCost (volume.prod volume) sqDistCost lam P (kantorovichEstimator P lam) =
      (c₀ : EReal) := by
    rw [entropicOTCost_kantorovichEstimator_eq hP2 hlam hH,
      ← EReal.coe_toReal (relDiffEntropy_ne_top_of_memLp_two hP2) hH]; norm_cast
  rw [show (entropicOTCost (volume.prod volume) sqDistCost lam P
      (kantorovichEstimator P lam)).toReal = c₀ by rw [hc_eq, EReal.toReal_coe]]
  let p : EuclideanSpace ℝ ι → ℝ := fun x ↦ (P.rnDeriv volume x).toReal
  have hp_meas : Measurable p := (Measure.measurable_rnDeriv P volume).ennreal_toReal
  have hp_int : Integrable p volume := Measure.integrable_toReal_rnDeriv
  have hp_one : ∫ x, p x = 1 := by
    simpa [Measure.restrict_univ, probReal_univ] using Measure.setIntegral_toReal_rnDeriv hPac univ
  have hllr_int : Integrable (llr P volume) P := by
    rw [← integrable_rnDeriv_smul_iff hPac]; simpa [llr_def, smul_eq_mul] using hPint
  have hint_llr : -hP_real = ∫ x, llr P volume x ∂P := by
    have h2 := congrArg EReal.toReal (relDiffEntropy_eq_neg_integral_llr hPac hPint)
    rw [EReal.toReal_coe] at h2; dsimp only [hP_real]; linarith
  let u : ℕ → EuclideanSpace ℝ ι → ℝ := fun n x ↦ Real.log (p x + Real.exp (-(n : ℝ) - ‖x‖ ^ 2))
  let αseq : ℕ → EuclideanSpace ℝ ι → ℝ := fun n x ↦
    lam * u n x - lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) + lam
  have hu_meas : ∀ n : ℕ, Measurable (u n) := fun n ↦ (hp_meas.add (by fun_prop)).log
  have hp_pos_P : ∀ᵐ x ∂P, 0 < p x :=
    ((Measure.rnDeriv_pos hPac).and (hPac (Measure.rnDeriv_lt_top P volume))).mono
      fun x ⟨h1, h2⟩ ↦ ENNReal.toReal_pos h1.ne' h2.ne
  have hu_bounds : ∀ n : ℕ, ∀ᵐ x ∂P, -(n : ℝ) - ‖x‖ ^ 2 ≤ u n x ∧
      u n x ≤ max (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2) + Real.log 2 := fun n ↦ by
    filter_upwards [hp_pos_P] with x hpx
    have hepos : 0 < Real.exp (-(n : ℝ) - ‖x‖ ^ 2) := Real.exp_pos _
    refine ⟨(Real.log_exp (-(n : ℝ) - ‖x‖ ^ 2)) ▸ Real.log_le_log hepos
      (le_add_of_nonneg_of_le ENNReal.toReal_nonneg le_rfl), ?_⟩
    have hle : p x + Real.exp (-(n : ℝ) - ‖x‖ ^ 2) ≤
        2 * Real.exp (max (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2)) := by
      have h1 : p x ≤ Real.exp (max (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2)) :=
        (Real.exp_log hpx) ▸ Real.exp_le_exp.mpr (le_max_left _ _)
      have h2 := Real.exp_le_exp.mpr (le_max_right (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2))
      linarith
    calc u n x ≤ Real.log (2 * Real.exp (max (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2))) :=
          Real.log_le_log (add_pos hpx hepos) hle
      _ = max (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2) + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm]
  have hdom_P : Integrable (fun x : EuclideanSpace ℝ ι ↦
      |llr P volume x| + ‖x‖ ^ 2 + Real.log 2) P :=
    (hllr_int.norm.add (integrable_norm_sq_of_memLp_two hP2)).add (integrable_const _)
  have hu_int : ∀ n : ℕ, Integrable (u n) P := fun n ↦ by
    refine Integrable.mono' (hdom_P.add (integrable_const (n : ℝ)))
      (hu_meas n).aestronglyMeasurable ?_
    filter_upwards [hu_bounds n] with x ⟨hlo, hhi⟩; rw [Real.norm_eq_abs, abs_le]
    have hm1 : -(n : ℝ) - ‖x‖ ^ 2 ≤ |llr P volume x| + ‖x‖ ^ 2 + (n : ℝ) := by
      have := norm_nonneg x; have := sq_nonneg ‖x‖; have := abs_nonneg (llr P volume x); linarith
    have hm2 : llr P volume x ≤ |llr P volume x| + ‖x‖ ^ 2 + (n : ℝ) := by
      have := le_abs_self (llr P volume x); have := sq_nonneg ‖x‖
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    have hmax := max_le hm2 hm1
    have := Real.log_nonneg one_le_two; have := abs_nonneg (llr P volume x); have := sq_nonneg ‖x‖
    exact ⟨by dsimp only [Pi.add_apply]; linarith, by dsimp only [Pi.add_apply]; linarith⟩
  have hα_int : ∀ n, Integrable (αseq n) P := fun n ↦
    (((hu_int n).const_mul lam).sub (integrable_const _)).add (integrable_const lam)
  let c_ker : ℝ := (Real.pi * lam) ^ (-(Fintype.card ι : ℝ) / 2)
  have hgibbs_eq : ∀ n (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      Real.exp ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1) =
        (p z.1 + Real.exp (-(n : ℝ)) * Real.exp (-‖z.1‖ ^ 2)) *
          (c_ker * Real.exp (-‖z.1 - z.2‖ ^ 2 / lam)) := fun n z ↦ by
    have hpos : 0 < p z.1 + Real.exp (-(n : ℝ) - ‖z.1‖ ^ 2) :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (Real.exp_pos _)
    have harg : (αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
        u n z.1 + Real.log (Real.pi * lam) * (-(Fintype.card ι : ℝ) / 2) +
          (-‖z.1 - z.2‖ ^ 2 / lam) := by dsimp only [αseq]; field_simp [hlam.ne']; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log hpos,
      ← Real.rpow_def_of_pos (mul_pos Real.pi_pos hlam),
      show -(n : ℝ) - ‖z.1‖ ^ 2 = -(n : ℝ) + -‖z.1‖ ^ 2 by ring, Real.exp_add]
    dsimp only [c_ker]; ring
  let e_shear := MeasurableEquiv.shearAddRight (EuclideanSpace ℝ ι)
  have hmp_shear := MeasureTheory.measurePreserving_prod_add
    (volume : Measure (EuclideanSpace ℝ ι)) volume
  have hgibbs_int_and_val : ∀ n : ℕ, Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) ∧
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, Real.exp
        ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂volume.prod volume =
          1 + Real.exp (-(n : ℝ)) * (Real.pi * 1) ^ ((Fintype.card ι : ℝ) / 2) := fun n ↦ by
    let gn : EuclideanSpace ℝ ι → ℝ := fun x ↦ p x + Real.exp (-(n : ℝ)) * Real.exp (-‖x‖ ^ 2)
    let kw : EuclideanSpace ℝ ι → ℝ := fun w ↦ c_ker * Real.exp (-‖w‖ ^ 2 / lam)
    have hcomp_eq : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) ∘
          (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (z.1, z.1 + z.2)) =
        fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ gn z.1 * kw z.2 := by
      ext z; dsimp only [Function.comp_apply]
      rw [hgibbs_eq n (z.1, z.1 + z.2), sub_add_cancel_left, norm_neg]
    have hint_gibbs : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Real.exp ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) (volume.prod volume) := by
      rw [← hmp_shear.integrable_comp_emb e_shear.measurableEmbedding, hcomp_eq]
      exact (hp_int.add (hexp1'.const_mul _)).mul_prod (hexp_ker.const_mul c_ker)
    have hval : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        Real.exp ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂volume.prod volume =
        (∫ x, gn x) * (∫ w, kw w) := by
      rw [← hmp_shear.integral_comp e_shear.measurableEmbedding]
      have hcongr : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ Real.exp ((αseq n
          (z.1, z.1 + z.2).1 + 0 - ‖(z.1, z.1 + z.2).1 - (z.1, z.1 + z.2).2‖ ^ 2) / lam - 1)) =
          fun z ↦ gn z.1 * kw z.2 := hcomp_eq
      rw [hcongr]; exact integral_prod_mul gn kw
    have hkw_one : ∫ w, kw w = 1 := by
      dsimp only [kw, c_ker]; rw [integral_const_mul, hZ_ker,
        ← Real.rpow_add (mul_pos Real.pi_pos hlam),
        show -(Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hgn_val : ∫ x, gn x = 1 + Real.exp (-(n : ℝ)) *
        (Real.pi * 1) ^ ((Fintype.card ι : ℝ) / 2) := by
      dsimp only [gn]; rw [integral_add hp_int (hexp1'.const_mul _), hp_one, integral_const_mul,
        hZ1']
    rw [hkw_one, mul_one, hgn_val] at hval; exact ⟨hint_gibbs, hval⟩
  have hu_tendsto : Tendsto (fun n ↦ ∫ x, u n x ∂P) atTop (𝓝 (-hP_real)) := by
    rw [hint_llr]; refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |llr P volume x| + ‖x‖ ^ 2 + Real.log 2)
      (fun n ↦ (hu_meas n).aestronglyMeasurable) hdom_P (fun n ↦ ?_) ?_
    · filter_upwards [hu_bounds n, hp_pos_P] with x ⟨_, hhi⟩ hpx
      rw [Real.norm_eq_abs, abs_le]
      have hlo' : llr P volume x ≤ u n x := by
        dsimp only [llr_def, u, p] at hpx ⊢
        exact Real.log_le_log hpx (by linarith [Real.exp_pos (-(n : ℝ) - ‖x‖ ^ 2)])
      have hmax : max (llr P volume x) (-(n : ℝ) - ‖x‖ ^ 2) ≤ |llr P volume x| + ‖x‖ ^ 2 :=
        max_le (by linarith [le_abs_self (llr P volume x), sq_nonneg ‖x‖])
          (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg (llr P volume x), sq_nonneg ‖x‖])
      exact ⟨by linarith [neg_abs_le (llr P volume x), sq_nonneg ‖x‖, Real.log_nonneg one_le_two],
        by linarith⟩
    · filter_upwards [hp_pos_P] with x hpx
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) - ‖x‖ ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      have hsum_lim : Tendsto (fun n : ℕ ↦ p x + Real.exp (-(n : ℝ) - ‖x‖ ^ 2)) atTop (𝓝 (p x)) :=
        by simpa using tendsto_const_nhds.add hexp_lim
      exact (Real.continuousAt_log hpx.ne').tendsto.comp hsum_lim
  have hobj_eq : ∀ n, correctedEntropicDualObj lam P (kantorovichEstimator P lam) (αseq n) 0 =
      lam * (∫ x, u n x ∂P) - lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) -
        lam * Real.exp (-(n : ℝ)) * (Real.pi * 1) ^ ((Fintype.card ι : ℝ) / 2) := fun n ↦ by
    have hα_val : ∫ x, αseq n x ∂P = lam * (∫ x, u n x ∂P) -
        lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) + lam := by
      have hs1 := integral_add (μ := P) (((hu_int n).const_mul lam).sub (integrable_const
        (lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)))) (integrable_const lam)
      have hs2 := integral_sub (μ := P) ((hu_int n).const_mul lam)
        (integrable_const (lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam)))
      dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2; dsimp only [αseq]
      rw [hs1, hs2, integral_const_mul, integral_const, integral_const, probReal_univ,
        smul_eq_mul, smul_eq_mul, one_mul, one_mul]
    rw [correctedEntropicDualObj_def, Measure.volume_eq_prod, hα_val,
      show (∫ y : EuclideanSpace ℝ ι, (0 : EuclideanSpace ℝ ι → ℝ) y ∂kantorovichEstimator P lam) =
        0 from by simp, add_zero]
    have hzero_rhs : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ Real.exp
        ((αseq n z.1 + (0 : EuclideanSpace ℝ ι → ℝ) z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)) =
        fun z ↦ Real.exp ((αseq n z.1 + 0 - ‖z.1 - z.2‖ ^ 2) / lam - 1) := rfl
    rw [hzero_rhs, (hgibbs_int_and_val n).2]; ring
  have hobj_tendsto : Tendsto (fun n ↦
      correctedEntropicDualObj lam P (kantorovichEstimator P lam) (αseq n) 0) atTop (𝓝 c₀) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlim := ((hu_tendsto.const_mul lam).sub_const
      (lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam))).sub
      ((hexp_zero.const_mul lam).mul_const ((Real.pi * 1) ^ ((Fintype.card ι : ℝ) / 2)))
    have hc₀_eq : lam * (-hP_real) - lam * (Fintype.card ι : ℝ) / 2 * Real.log (Real.pi * lam) -
        lam * 0 * (Real.pi * 1) ^ ((Fintype.card ι : ℝ) / 2) = c₀ := by dsimp only [c₀]; ring
    rw [hc₀_eq] at hlim; exact hlim.congr fun n ↦ (hobj_eq n).symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, αseq 0, 0, hα_int 0, integrable_zero _ _ _, (hgibbs_int_and_val 0).1, rfl⟩
    (fun _ ⟨_, _, hα, hβ, hexp, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mp
      (hc_eq ▸ correctedEntropicDualObj_le_entropicOTCost hlam hα hβ hexp))
    fun w hw ↦ let ⟨n, hn⟩ := (hobj_tendsto.eventually (lt_mem_nhds hw)).exists
      ⟨_, ⟨αseq n, 0, hα_int n, integrable_zero _ _ _, (hgibbs_int_and_val n).1, rfl⟩, hn⟩

/-- Exact potential shift bridging `correctedEntropicDualObj` (relative to Lebesgue measure) and
`TauCeti.entropicDualValue` (relative to `P ⊗ Q`) when `P, Q ≪ volume` have a.e.-positive densities
and integrable log-densities: setting `α(x) = φ(x) + lam * llr P volume x + lam / 2` and
`β(y) = ψ(y) + lam * llr Q volume y + lam / 2` yields
`correctedEntropicDualObj lam P Q α β = entropicDualValue sqDistCost lam.toNNReal P Q φ ψ +
lam * (∫ llr P dP + ∫ llr Q dQ)`. -/
theorem correctedEntropicDualObj_eq_entropicDualValue_add {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : 0 < lam) {P Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPac : P ≪ volume) (hQac : Q ≪ volume)
    (hPpos : ∀ᵐ x ∂volume, P.rnDeriv volume x ≠ 0) (hQpos : ∀ᵐ y ∂volume, Q.rnDeriv volume y ≠ 0)
    (hPllr : Integrable (llr P volume) P) (hQllr : Integrable (llr Q volume) Q)
    {φ ψ : EuclideanSpace ℝ ι → ℝ} (hφ : Integrable φ P) (hψ : Integrable ψ Q)
    (hexp : Integrable (TauCeti.entropicGibbsFactor sqDistCost lam.toNNReal φ ψ) (P.prod Q)) :
    correctedEntropicDualObj lam P Q
        (fun x ↦ φ x + lam * llr P volume x + lam / 2)
        (fun y ↦ ψ y + lam * llr Q volume y + lam / 2) =
      TauCeti.entropicDualValue sqDistCost lam.toNNReal P Q φ ψ +
        lam * ((∫ x, llr P volume x ∂P) + ∫ y, llr Q volume y ∂Q) := by
  let α : EuclideanSpace ℝ ι → ℝ := fun x ↦ φ x + lam * llr P volume x + lam / 2
  let β : EuclideanSpace ℝ ι → ℝ := fun y ↦ ψ y + lam * llr Q volume y + lam / 2
  have hα_int : ∫ x, α x ∂P = (∫ x, φ x ∂P) + lam * (∫ x, llr P volume x ∂P) + lam / 2 := by
    have h1 := integral_add (μ := P) (hφ.add (hPllr.const_mul lam)) (integrable_const (lam / 2))
    have h2 := integral_add (μ := P) hφ (hPllr.const_mul lam)
    dsimp only [Pi.add_apply] at h1 h2; dsimp only [α]
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hβ_int : ∫ y, β y ∂Q = (∫ y, ψ y ∂Q) + lam * (∫ y, llr Q volume y ∂Q) + lam / 2 := by
    have h1 := integral_add (μ := Q) (hψ.add (hQllr.const_mul lam)) (integrable_const (lam / 2))
    have h2 := integral_add (μ := Q) hψ (hQllr.const_mul lam)
    dsimp only [Pi.add_apply] at h1 h2; dsimp only [β]
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hPQ_wd : P.prod Q = ((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
      (fun z ↦ P.rnDeriv volume z.1 * Q.rnDeriv volume z.2) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P volume hPac,
      ← Measure.withDensity_rnDeriv_eq Q volume hQac]
    exact prod_withDensity (Measure.measurable_rnDeriv P volume)
      (Measure.measurable_rnDeriv Q volume)
  have hdens_meas : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      P.rnDeriv volume z.1 * Q.rnDeriv volume z.2) :=
    ((Measure.measurable_rnDeriv P volume).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv Q volume).comp measurable_snd)
  have hP_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ ι)),
      P.rnDeriv volume x ≠ 0 ∧ P.rnDeriv volume x ≠ ⊤ :=
    (hPpos.and (Measure.rnDeriv_lt_top P volume)).mono fun x hx ↦ ⟨hx.1, hx.2.ne⟩
  have hQ_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ ι)),
      Q.rnDeriv volume y ≠ 0 ∧ Q.rnDeriv volume y ≠ ⊤ :=
    (hQpos.and (Measure.rnDeriv_lt_top Q volume)).mono fun y hy ↦ ⟨hy.1, hy.2.ne⟩
  have hprod_ae := (MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hP_ae).and
    (MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hQ_ae)
  have hdens_lt_top : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ ι)).prod volume,
      P.rnDeriv volume z.1 * Q.rnDeriv volume z.2 < ⊤ :=
    hprod_ae.mono fun z ⟨⟨_, hpt⟩, ⟨_, hqt⟩⟩ ↦ ENNReal.mul_lt_top hpt.lt_top hqt.lt_top
  have hgibbs_int_eq : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) ∂volume.prod volume =
      ∫ z, TauCeti.entropicGibbsFactor sqDistCost lam.toNNReal φ ψ z ∂P.prod Q := by
    rw [hPQ_wd, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
    refine integral_congr_ae (hprod_ae.mono fun z ⟨⟨hp0, hpt⟩, ⟨hq0, hqt⟩⟩ ↦ ?_); dsimp only
    rw [TauCeti.entropicGibbsFactor_of_ne_top (sqDistCost_ne_top z), toReal_sqDistCost,
      Real.coe_toNNReal lam hlam.le, ENNReal.toReal_mul, smul_eq_mul]
    have harg : (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
        Real.log (P.rnDeriv volume z.1).toReal + Real.log (Q.rnDeriv volume z.2).toReal +
          (φ z.1 + ψ z.2 - ‖z.1 - z.2‖ ^ 2) / lam := by
      dsimp only [α, β, llr_def]; field_simp [hlam.ne']; ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log (ENNReal.toReal_pos hp0 hpt),
      Real.exp_log (ENNReal.toReal_pos hq0 hqt)]
  rw [correctedEntropicDualObj_def, Measure.volume_eq_prod, hα_int, hβ_int, hgibbs_int_eq,
    TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def,
    Real.coe_toNNReal lam hlam.le, integral_sub hexp (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

/-- Genuine-carrier counterexample to the unshifted entropic dual formula (`paperEntropicDualObj`):
on `EuclideanSpace ℝ (Fin 1)` with `lam = 1`, `P = multivariateGaussian 0 1`, and
`Q = kantorovichEstimator P 1 = multivariateGaussian 0 ((3/2) • 1)`, both `P` and `Q` are
absolutely continuous square-integrable probability measures, and the supremum of
`paperEntropicDualObj 1 P Q α β` over integrable potentials with Lebesgue-integrable exponential
equals `C_1(P, Q) - 1`, strictly less than `C_1(P, Q)`. -/
theorem paperEntropicDualObj_strict_gap_counterexample :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let Q : Measure (EuclideanSpace ℝ (Fin 1)) := kantorovichEstimator P 1
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ volume ∧ Q ≪ volume ∧ MemLp id 2 P ∧ MemLp id 2 Q ∧
      entropicOTCost (volume.prod volume) sqDistCost 1 P Q ≠ ⊥ ∧
      entropicOTCost (volume.prod volume) sqDistCost 1 P Q ≠ ⊤ ∧
      sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ (Fin 1) → ℝ),
          Integrable α P ∧ Integrable β Q ∧
            Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
              Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / 1)) (volume.prod volume) ∧
            paperEntropicDualObj 1 P Q α β = r} =
        (entropicOTCost (volume.prod volume) sqDistCost 1 P Q).toReal - 1 ∧
      sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ (Fin 1) → ℝ),
          Integrable α P ∧ Integrable β Q ∧
            Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
              Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / 1)) (volume.prod volume) ∧
            paperEntropicDualObj 1 P Q α β = r} <
        (entropicOTCost (volume.prod volume) sqDistCost 1 P Q).toReal := by
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := kantorovichEstimator P 1
  have hS1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hPac : P ≪ volume := InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hS1
  have hvolP : (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≪ P :=
    InformationTheory.volume_absolutelyContinuous_multivariateGaussian 0 hS1
  have hP2 : MemLp id 2 P := ProbabilityTheory.IsGaussian.memLp_id P 2 (by norm_num)
  obtain ⟨hQprob, hQac, _, _, _, _, hQ2⟩ := kantorovichEstimator_properties hP2 zero_lt_one
  have hHP : relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin 1))) P ≠ ⊥ := by
    have hP_iso : P = multivariateGaussian 0 ((2 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      norm_num [P]
    rw [hP_iso, relDiffEntropy_isoGaussian zero_lt_two]; exact EReal.coe_ne_bot _
  have hc_coe : entropicOTCost (volume.prod volume) sqDistCost 1 P Q =
      ((-(1 * (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin 1))) P).toReal) -
        1 * (Fintype.card (Fin 1) : ℝ) / 2 * Real.log (Real.pi * 1) : ℝ) : EReal) := by
    rw [entropicOTCost_kantorovichEstimator_eq hP2 zero_lt_one hHP,
      ← EReal.coe_toReal (relDiffEntropy_ne_top_of_memLp_two hP2) hHP]; norm_cast
  have hc_ne_bot : entropicOTCost (volume.prod volume) sqDistCost 1 P Q ≠ ⊥ :=
    hc_coe ▸ EReal.coe_ne_bot _
  have hc_ne_top : entropicOTCost (volume.prod volume) sqDistCost 1 P Q ≠ ⊤ :=
    hc_coe ▸ EReal.coe_ne_top _
  have hp_pos : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), P.rnDeriv volume x ≠ 0 := by
    have hpos : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), 0 < P.rnDeriv volume x :=
      hvolP (Measure.rnDeriv_pos hPac)
    exact hpos.mono fun _ hx ↦ hx.ne'
  obtain ⟨⟨α₀, β₀, hα₀, hβ₀, hexp₀, hval₀⟩, _⟩ :=
    isGreatest_correctedEntropicDualObj_kantorovichEstimator_of_pos hP2 zero_lt_one hHP hp_pos
  have hsup : sSup {r : ℝ | ∃ (α β : EuclideanSpace ℝ (Fin 1) → ℝ),
      Integrable α P ∧ Integrable β Q ∧
        Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / 1)) (volume.prod volume) ∧
        paperEntropicDualObj 1 P Q α β = r} =
      (entropicOTCost (volume.prod volume) sqDistCost 1 P Q).toReal - 1 := by
    let α₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ α₀ x - 1
    have hα₁ : Integrable α₁ P := hα₀.sub (integrable_const 1)
    have hshift : ∀ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (α₁ z.1 + β₀ z.2 - ‖z.1 - z.2‖ ^ 2) / 1 =
          (α₀ z.1 + β₀ z.2 - ‖z.1 - z.2‖ ^ 2) / 1 - 1 := fun z ↦ by dsimp only [α₁]; ring
    have hpaper₁ : paperEntropicDualObj 1 P Q α₁ β₀ =
        (entropicOTCost (volume.prod volume) sqDistCost 1 P Q).toReal - 1 := by
      rw [paperEntropicDualObj_eq_correctedEntropicDualObj_sub one_ne_zero hα₁,
        show (fun x ↦ α₁ x + 1) = α₀ from funext fun x ↦ sub_add_cancel (α₀ x) 1, hval₀]
    refine IsGreatest.csSup_eq ⟨⟨α₁, β₀, hα₁, hβ₀, by simpa [hshift] using hexp₀, hpaper₁⟩, ?_⟩
    rintro r ⟨α, β, hα, hβ, hexp, rfl⟩
    have hle := paperEntropicDualObj_le_entropicOTCost_sub_lam zero_lt_one hα hβ hexp
    rw [← EReal.coe_toReal hc_ne_top hc_ne_bot, ← EReal.coe_sub] at hle
    exact EReal.coe_le_coe_iff.mp hle
  exact ⟨inferInstance, hQprob, hPac, hQac, hP2, hQ2, hc_ne_bot, hc_ne_top, hsup,
    by rw [hsup]; linarith⟩

end EntropicDuality

end Papers.arxiv_2012_10623
