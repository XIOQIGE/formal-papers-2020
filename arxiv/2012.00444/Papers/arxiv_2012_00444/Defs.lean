module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# Multivariate Gaussian Densities, Location Mixtures, Sample Laws, and Model Classes

Core probability models and mixing-measure classes for multivariate Gaussian location mixture
density estimation on `EuclideanSpace ℝ (Fin d)`, following Kim and Guntuboyina (*Minimax bounds
for estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- **Multivariate Gaussian densities**:
  `Papers.«arxiv-2012.00444».mvNormalDensity`,
  `Papers.«arxiv-2012.00444».mvGaussianDensityVar`, and their positivity, upper bounds,
  regularity, integrability, unit Lebesgue integral, `L²` membership, and parity properties.
- **Gaussian location mixtures and sample laws**:
  `Papers.«arxiv-2012.00444».gaussianLocationMixturePDF`,
  `Papers.«arxiv-2012.00444».gaussianLocationMixtureMeasure`,
  `Papers.«arxiv-2012.00444».densitySampleMeasure`, with continuity, boundedness, unit Lebesgue
  integral via Tonelli and `PiLp.volume_preserving_toLp`, `L²` membership, Dirac evaluation, and
  probability-measure instances.
- **Density and mixing-measure classes**:
  `Papers.«arxiv-2012.00444».gaussianLocationMixtures` ($\mathcal{F}_d$),
  `Papers.«arxiv-2012.00444».gaussianLocationMixturesOf` ($\mathcal{F}_{\mathcal{G}}$),
  `Papers.«arxiv-2012.00444».subGaussianMixingMeasures` ($\mathcal{G}_1(\Gamma)$), and
  `Papers.«arxiv-2012.00444».momentMixingMeasures` ($\mathcal{G}_2(p, K)$), together with
  unfolding, membership, inclusion, and monotonicity lemmas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 1 (`\eqref{class}`, lines 245–255):
  `mvNormalDensity`, `gaussianLocationMixturePDF`, `gaussianLocationMixtureMeasure`,
  `densitySampleMeasure`, `gaussianLocationMixtures`.
- Section 1 (lines 301–319):
  `gaussianLocationMixturesOf`, `subGaussianMixingMeasures`, `momentMixingMeasures`.
- Section 3.2 (lines 721–733): `mvGaussianDensityVar`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Multivariate Gaussian Densities -/

section MvGaussianDensity

/-- Standard `d`-dimensional normal density
`φ_d(x) = ∏ i : Fin d, gaussianPDFReal 0 1 (x i)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mvNormalDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 1 (x i)

/-- Definitional unfolding of `mvNormalDensity`. -/
lemma mvNormalDensity_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvNormalDensity d x = ∏ i : Fin d, gaussianPDFReal 0 1 (x i) := by rfl

/-- Isotropic mean-zero `d`-dimensional Gaussian density with coordinate variance `v : ℝ≥0`,
given by `∏ i : Fin d, gaussianPDFReal 0 v (x i)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mvGaussianDensityVar (d : ℕ) (v : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 v (x i)

/-- Definitional unfolding of `mvGaussianDensityVar`. -/
lemma mvGaussianDensityVar_def (d : ℕ) (v : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianDensityVar d v x = ∏ i : Fin d, gaussianPDFReal 0 v (x i) := by rfl

/-- At unit coordinate variance `v = 1`, `mvGaussianDensityVar d 1` agrees with
`mvNormalDensity d`. -/
@[simp, grind =]
lemma mvGaussianDensityVar_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianDensityVar d 1 x = mvNormalDensity d x := by rfl

/-- In dimension `d = 0`, `mvNormalDensity 0 x = 1`. -/
@[simp, grind =]
lemma mvNormalDensity_zero (x : EuclideanSpace ℝ (Fin 0)) : mvNormalDensity 0 x = 1 := by
  simp [mvNormalDensity_def]

/-- `mvGaussianDensityVar d v x` is everywhere nonnegative. -/
lemma mvGaussianDensityVar_nonneg (d : ℕ) (v : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mvGaussianDensityVar d v x :=
  Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 v (x i)

/-- `mvNormalDensity d x` is everywhere nonnegative. -/
lemma mvNormalDensity_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mvNormalDensity d x :=
  mvGaussianDensityVar_nonneg d 1 x

/-- When `v ≠ 0`, `mvGaussianDensityVar d v x` is strictly positive everywhere. -/
lemma mvGaussianDensityVar_pos (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < mvGaussianDensityVar d v x :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos 0 v (x i) hv

/-- `mvNormalDensity d x` is strictly positive everywhere. -/
lemma mvNormalDensity_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < mvNormalDensity d x :=
  mvGaussianDensityVar_pos d one_ne_zero x

/-- Coordinate reflection invariance of `mvGaussianDensityVar`. -/
@[simp, grind =]
lemma mvGaussianDensityVar_neg (d : ℕ) (v : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianDensityVar d v (-x) = mvGaussianDensityVar d v x := by
  simp only [mvGaussianDensityVar_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [gaussianPDFReal_def]

/-- Coordinate reflection invariance of `mvNormalDensity`. -/
@[simp, grind =]
lemma mvNormalDensity_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvNormalDensity d (-x) = mvNormalDensity d x :=
  mvGaussianDensityVar_neg d 1 x

/-- Closed-form exponential formula for `mvGaussianDensityVar d v x` in terms of `‖x‖ ^ 2`. -/
theorem mvGaussianDensityVar_eq_exp (d : ℕ) (v : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianDensityVar d v x =
      (√(2 * Real.pi * (v : ℝ)))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ))) := by
  rw [mvGaussianDensityVar_def]
  simp only [gaussianPDFReal_def, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, ← Real.exp_sum, ← Finset.sum_div]
  congr 2
  rw [Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

/-- Closed-form exponential formula for `mvNormalDensity d x` in terms of `‖x‖ ^ 2`. -/
theorem mvNormalDensity_eq_exp (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvNormalDensity d x = (√(2 * Real.pi))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2) := by
  simpa using mvGaussianDensityVar_eq_exp d 1 x

/-- Uniform upper bound `mvNormalDensity d x ≤ (√(2 * π))⁻¹ ^ d`. -/
lemma mvNormalDensity_le_const (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvNormalDensity d x ≤ (√(2 * Real.pi))⁻¹ ^ d := by
  rw [mvNormalDensity_def]
  calc ∏ i : Fin d, gaussianPDFReal 0 1 (x i)
      ≤ ∏ _ : Fin d, (√(2 * Real.pi))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)) fun i _ ↦ ?_
        rw [gaussianPDFReal_def, NNReal.coe_one, mul_one]
        dsimp only
        rw [sub_zero]
        refine mul_le_of_le_one_right (by positivity) ?_
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    _ = (√(2 * Real.pi))⁻¹ ^ d := by simp

/-- Since `1 ≤ √(2 * π)`, `mvNormalDensity d x ≤ 1` everywhere. -/
lemma mvNormalDensity_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvNormalDensity d x ≤ 1 := by
  refine (mvNormalDensity_le_const d x).trans (pow_le_one₀ (by positivity) ?_)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hpi)

/-- Continuity of `mvGaussianDensityVar d v` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma continuous_mvGaussianDensityVar (d : ℕ) (v : ℝ≥0) :
    Continuous (mvGaussianDensityVar d v) := by
  rw [funext (mvGaussianDensityVar_def d v)]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have hgauss : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  exact hgauss.comp hcoord

/-- Continuity of `mvNormalDensity d` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma continuous_mvNormalDensity (d : ℕ) : Continuous (mvNormalDensity d) :=
  continuous_mvGaussianDensityVar d 1

/-- Borel measurability of `mvGaussianDensityVar d v` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma measurable_mvGaussianDensityVar (d : ℕ) (v : ℝ≥0) :
    Measurable (mvGaussianDensityVar d v) :=
  (continuous_mvGaussianDensityVar d v).measurable

/-- Borel measurability of `mvNormalDensity d` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma measurable_mvNormalDensity (d : ℕ) : Measurable (mvNormalDensity d) :=
  (continuous_mvNormalDensity d).measurable

/-- `mvGaussianDensityVar d v` is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem integrable_mvGaussianDensityVar (d : ℕ) (v : ℝ≥0) :
    Integrable (mvGaussianDensityVar d v) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (mvGaussianDensityVar d v ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDFReal 0 v (y i) := by
    ext y
    simp [mvGaussianDensityVar_def]
  rw [hcomp, volume_pi]
  exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 v

/-- `mvNormalDensity d` is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem integrable_mvNormalDensity (d : ℕ) : Integrable (mvNormalDensity d) volume :=
  integrable_mvGaussianDensityVar d 1

/-- When `v ≠ 0`, `mvGaussianDensityVar d v` integrates to `1` on `EuclideanSpace ℝ (Fin d)`
for every `d : ℕ`. -/
@[simp]
theorem integral_mvGaussianDensityVar_eq_one (d : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), mvGaussianDensityVar d v x = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ mvGaussianDensityVar d v (WithLp.toLp 2 y)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDFReal 0 v (y i) := by
    ext y
    simp [mvGaussianDensityVar_def]
  rw [hcomp, integral_fintype_prod_volume_eq_prod fun _ t ↦ gaussianPDFReal 0 v t]
  exact Finset.prod_eq_one fun _ _ ↦ integral_gaussianPDFReal_eq_one 0 hv

/-- `mvNormalDensity d` integrates to `1` on `EuclideanSpace ℝ (Fin d)` for every `d : ℕ`. -/
@[simp]
theorem integral_mvNormalDensity_eq_one (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), mvNormalDensity d x = 1 :=
  integral_mvGaussianDensityVar_eq_one d one_ne_zero

/-- `mvNormalDensity d` belongs to `L²(volume)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem memLp_two_mvNormalDensity (d : ℕ) : MemLp (mvNormalDensity d) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_mvNormalDensity d).aestronglyMeasurable).2 ?_
  refine (integrable_mvNormalDensity d).mono'
    ((continuous_mvNormalDensity d).pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ mvNormalDensity d x := mvNormalDensity_nonneg d x
  have hle : mvNormalDensity d x ≤ 1 := mvNormalDensity_le_one d x
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left hnn hle

end MvGaussianDensity

/-! ### 2. Gaussian Location Mixture Densities and Measures -/

section MixtureDensities

/-- Gaussian location mixture density `f_G(x) = ∫ u, φ_d(x - u) dG(u)` (`\eqref{class}`),
for a measure `G` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianLocationMixturePDF (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin d), mvNormalDensity d (x - u) ∂G

/-- Definitional unfolding of `gaussianLocationMixturePDF`. -/
lemma gaussianLocationMixturePDF_def (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianLocationMixturePDF d G x =
      ∫ u : EuclideanSpace ℝ (Fin d), mvNormalDensity d (x - u) ∂G := by rfl

/-- `gaussianLocationMixturePDF d G x` is everywhere nonnegative for any measure `G`. -/
lemma gaussianLocationMixturePDF_nonneg (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianLocationMixturePDF d G x :=
  integral_nonneg fun u ↦ mvNormalDensity_nonneg d (x - u)

/-- Evaluating `gaussianLocationMixturePDF` at a Dirac measure `Measure.dirac u` yields the
shifted standard normal density `mvNormalDensity d (x - u)`. -/
@[simp, grind =]
theorem gaussianLocationMixturePDF_dirac (d : ℕ) (u x : EuclideanSpace ℝ (Fin d)) :
    gaussianLocationMixturePDF d (Measure.dirac u) x = mvNormalDensity d (x - u) := by
  rw [gaussianLocationMixturePDF_def, integral_dirac]

private lemma integrable_mvNormalDensity_sub_of_finite (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure G]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ mvNormalDensity d (x - u)) G := by
  refine (integrable_const (μ := G) 1).mono' ?_ (.of_forall fun u ↦ ?_)
  · exact ((continuous_mvNormalDensity d).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mvNormalDensity_nonneg d (x - u))]
    exact mvNormalDensity_le_one d (x - u)

private lemma sigmaFinite_of_integrable_mvNormalDensity {d : ℕ}
    {G : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun u ↦ mvNormalDensity d (x - u)) G) : SigmaFinite G := by
  refine ⟨⟨{
    set := fun n ↦ {u : EuclideanSpace ℝ (Fin d) |
      (1 : ℝ) / (n + 1 : ℝ) ≤ mvNormalDensity d (x - u)}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_
    spanning := ?_
  }⟩⟩
  · have hc_pos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℝ) := by positivity
    have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (mvNormalDensity d (x - u)) :=
      ((measurable_mvNormalDensity d).comp (measurable_const.sub measurable_id)).ennreal_ofReal
    have hmul : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) *
          G {u | (1 : ℝ) / (n + 1 : ℝ) ≤ mvNormalDensity d (x - u)} ≤
        ∫⁻ u, ENNReal.ofReal (mvNormalDensity d (x - u)) ∂G := by
      have hsub : {u : EuclideanSpace ℝ (Fin d) |
            (1 : ℝ) / (n + 1 : ℝ) ≤ mvNormalDensity d (x - u)} =
          {u | ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) ≤
            ENNReal.ofReal (mvNormalDensity d (x - u))} := by
        ext u
        simp only [Set.mem_ofPred_eq]
        exact (ENNReal.ofReal_le_ofReal_iff (mvNormalDensity_nonneg d (x - u))).symm
      rw [hsub]
      exact mul_meas_ge_le_lintegral₀ hmeas.aemeasurable _
    have hlt : ∫⁻ u, ENNReal.ofReal (mvNormalDensity d (x - u)) ∂G < ⊤ := by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (mvNormalDensity_nonneg d _)] using
        hint.hasFiniteIntegral
    by_contra htop
    have htop' : G {u | (1 : ℝ) / (n + 1 : ℝ) ≤ mvNormalDensity d (x - u)} = ⊤ :=
      top_le_iff.mp (not_lt.mp htop)
    rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul
    exact not_top_lt (hmul.trans_lt hlt)
  · ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mvNormalDensity_pos d (x - u))
    exact ⟨n, hn.le⟩

/-- For every measure `G` on `EuclideanSpace ℝ (Fin d)`, `gaussianLocationMixturePDF d G` is
Borel measurable. -/
@[fun_prop]
theorem measurable_gaussianLocationMixturePDF (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) :
    Measurable (gaussianLocationMixturePDF d G) := by
  by_cases h : ∃ x₀ : EuclideanSpace ℝ (Fin d),
      Integrable (fun u ↦ mvNormalDensity d (x₀ - u)) G
  · obtain ⟨x₀, hx₀⟩ := h
    have hsf : SigmaFinite G := sigmaFinite_of_integrable_mvNormalDensity hx₀
    have hsm : StronglyMeasurable
        (Function.uncurry fun x u : EuclideanSpace ℝ (Fin d) ↦ mvNormalDensity d (x - u)) :=
      ((continuous_mvNormalDensity d).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  · push Not at h
    have heq : gaussianLocationMixturePDF d G = 0 := by
      ext x
      exact integral_undef (h x)
    rw [heq]
    exact measurable_zero

/-- For any finite measure `G`, `gaussianLocationMixturePDF d G` is continuous on
`EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_gaussianLocationMixturePDF (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure G] :
    Continuous (gaussianLocationMixturePDF d G) := by
  refine continuous_of_dominated (μ := G) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro x
    exact ((continuous_mvNormalDensity d).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x
    refine .of_forall fun u ↦ ?_
    rw [Real.norm_of_nonneg (mvNormalDensity_nonneg d (x - u))]
    exact mvNormalDensity_le_one d (x - u)
  · refine .of_forall fun u ↦ ?_
    exact (continuous_mvNormalDensity d).comp (continuous_id.sub continuous_const)

/-- When `G` is a probability measure, `gaussianLocationMixturePDF d G x` is strictly positive
everywhere. -/
theorem gaussianLocationMixturePDF_pos (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G]
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gaussianLocationMixturePDF d G x := by
  rw [gaussianLocationMixturePDF_def,
    integral_pos_iff_support_of_nonneg (fun u ↦ mvNormalDensity_nonneg d (x - u))
      (integrable_mvNormalDensity_sub_of_finite d G x)]
  have hsupp : Function.support (fun u ↦ mvNormalDensity d (x - u)) = Set.univ := by
    ext u
    simp [(mvNormalDensity_pos d (x - u)).ne']
  simp [hsupp]

/-- When `G` is a probability measure, `gaussianLocationMixturePDF d G x ≤ (√(2 * π))⁻¹ ^ d`. -/
lemma gaussianLocationMixturePDF_le_const (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G]
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianLocationMixturePDF d G x ≤ (√(2 * Real.pi))⁻¹ ^ d := by
  rw [gaussianLocationMixturePDF_def]
  calc ∫ u, mvNormalDensity d (x - u) ∂G
      ≤ ∫ _u, (√(2 * Real.pi))⁻¹ ^ d ∂G :=
        integral_mono (integrable_mvNormalDensity_sub_of_finite d G x) (integrable_const _)
          (fun u ↦ mvNormalDensity_le_const d (x - u))
    _ = (√(2 * Real.pi))⁻¹ ^ d := by simp

/-- When `G` is a probability measure, `gaussianLocationMixturePDF d G x ≤ 1`. -/
lemma gaussianLocationMixturePDF_le_one (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G]
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianLocationMixturePDF d G x ≤ 1 := by
  rw [gaussianLocationMixturePDF_def]
  calc ∫ u, mvNormalDensity d (x - u) ∂G
      ≤ ∫ _u, (1 : ℝ) ∂G :=
        integral_mono (integrable_mvNormalDensity_sub_of_finite d G x) (integrable_const 1)
          (fun u ↦ mvNormalDensity_le_one d (x - u))
    _ = 1 := by simp

private lemma lintegral_mvNormalDensity_eq_one (d : ℕ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (mvNormalDensity d x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mvNormalDensity d)
    (.of_forall (mvNormalDensity_nonneg d)), integral_mvNormalDensity_eq_one d, ENNReal.ofReal_one]

/-- Tonelli normalization for `gaussianLocationMixturePDF`: for any finite measure `G`,
`∫⁻ x, ENNReal.ofReal (gaussianLocationMixturePDF d G x) = G Set.univ`. -/
theorem lintegral_gaussianLocationMixturePDF_eq_measure_univ (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure G] :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (gaussianLocationMixturePDF d G x) =
      G Set.univ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussianLocationMixturePDF d G x)) =
      fun x ↦ ∫⁻ u, ENNReal.ofReal (mvNormalDensity d (x - u)) ∂G := by
    ext x
    rw [gaussianLocationMixturePDF_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_mvNormalDensity_sub_of_finite d G x)
      (.of_forall fun u ↦ mvNormalDensity_nonneg d (x - u))]
  have hmeas : Measurable (Function.uncurry fun x u : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (mvNormalDensity d (x - u))) :=
    ((measurable_mvNormalDensity d).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [heq, lintegral_lintegral_swap hmeas.aemeasurable]
  have hshift : ∀ u : EuclideanSpace ℝ (Fin d),
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (mvNormalDensity d (x - u)) = 1 := fun u ↦ by
    rw [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (mvNormalDensity d x)) u,
      lintegral_mvNormalDensity_eq_one d]
  simp_rw [hshift, lintegral_one]

/-- When `G` is a probability measure,
`∫⁻ x, ENNReal.ofReal (gaussianLocationMixturePDF d G x) = 1`. -/
@[simp]
theorem lintegral_gaussianLocationMixturePDF_eq_one (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G] :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (gaussianLocationMixturePDF d G x) = 1 := by
  rw [lintegral_gaussianLocationMixturePDF_eq_measure_univ d G, measure_univ]

/-- For any finite measure `G`, `gaussianLocationMixturePDF d G` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem integrable_gaussianLocationMixturePDF (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure G] :
    Integrable (gaussianLocationMixturePDF d G) volume := by
  refine ⟨(continuous_gaussianLocationMixturePDF d G).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal (gaussianLocationMixturePDF_nonneg d G _)]
  rw [lintegral_gaussianLocationMixturePDF_eq_measure_univ d G]
  exact measure_lt_top G Set.univ

/-- For any probability measure `G`, `gaussianLocationMixturePDF d G` integrates to `1` over
`EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem integral_gaussianLocationMixturePDF_eq_one (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G] :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianLocationMixturePDF d G x = 1 := by
  have h := lintegral_gaussianLocationMixturePDF_eq_one d G
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianLocationMixturePDF d G)
    (.of_forall (gaussianLocationMixturePDF_nonneg d G)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (gaussianLocationMixturePDF_nonneg d G)) zero_le_one).mp h

/-- For any probability measure `G`, `gaussianLocationMixturePDF d G` belongs to `L²(volume)`. -/
theorem memLp_two_gaussianLocationMixturePDF (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G] :
    MemLp (gaussianLocationMixturePDF d G) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_gaussianLocationMixturePDF d G).aestronglyMeasurable).2 ?_
  refine (integrable_gaussianLocationMixturePDF d G).mono'
    ((continuous_gaussianLocationMixturePDF d G).pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ gaussianLocationMixturePDF d G x := gaussianLocationMixturePDF_nonneg d G x
  have hle : gaussianLocationMixturePDF d G x ≤ 1 := gaussianLocationMixturePDF_le_one d G x
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left hnn hle

/-- The Borel measure on `EuclideanSpace ℝ (Fin d)` induced by `gaussianLocationMixturePDF d G`. -/
noncomputable def gaussianLocationMixtureMeasure (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gaussianLocationMixturePDF d G x)

/-- Definitional unfolding of `gaussianLocationMixtureMeasure`. -/
lemma gaussianLocationMixtureMeasure_def (d : ℕ) (G : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianLocationMixtureMeasure d G =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianLocationMixturePDF d G x) := by rfl

/-- When `G` is a probability measure, `gaussianLocationMixtureMeasure d G` is a probability
measure on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureGaussianLocationMixtureMeasure (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (gaussianLocationMixtureMeasure d G) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [gaussianLocationMixtureMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_gaussianLocationMixturePDF_eq_one d G]

/-- Evaluation of `gaussianLocationMixtureMeasure d G` on a measurable set `s`. -/
lemma gaussianLocationMixtureMeasure_apply (d : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    gaussianLocationMixtureMeasure d G s =
      ∫⁻ x in s, ENNReal.ofReal (gaussianLocationMixturePDF d G x) :=
  withDensity_apply _ hs

end MixtureDensities

/-! ### 3. i.i.d. Sample Measure -/

section SampleMeasure

/-- The `n`-fold i.i.d. product law on `Fin n → EuclideanSpace ℝ (Fin d)` induced by a density
`f : EuclideanSpace ℝ (Fin d) → ℝ` via `volume.withDensity (ENNReal.ofReal ∘ f)`. -/
noncomputable def densitySampleMeasure (d n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)

/-- Definitional unfolding of `densitySampleMeasure`. -/
lemma densitySampleMeasure_def (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densitySampleMeasure d n f =
      Measure.pi fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by rfl

/-- Identification of `densitySampleMeasure d n (gaussianLocationMixturePDF d G)` with the product
of `gaussianLocationMixtureMeasure d G`. -/
lemma densitySampleMeasure_gaussianLocationMixturePDF_eq (d n : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) :
    densitySampleMeasure d n (gaussianLocationMixturePDF d G) =
      Measure.pi fun _ : Fin n ↦ gaussianLocationMixtureMeasure d G := by rfl

/-- When `f` is a nonnegative integrable probability density (`∫ x, f x = 1`),
`volume.withDensity (ENNReal.ofReal ∘ f)` is a probability measure. -/
theorem withDensity_isProbabilityMeasure_of_density {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn), hf_one, ENNReal.ofReal_one]

/-- When `f` is a nonnegative integrable probability density (`∫ x, f x = 1`),
`densitySampleMeasure d n f` is a probability measure. -/
theorem densitySampleMeasure_isProbabilityMeasure_of_density {d : ℕ} (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    IsProbabilityMeasure (densitySampleMeasure d n f) := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    withDensity_isProbabilityMeasure_of_density hf_nn hf_int hf_one
  rw [densitySampleMeasure_def]
  infer_instance

/-- When `f = gaussianLocationMixturePDF d G` for a probability measure `G`,
`densitySampleMeasure d n f` is a probability measure. -/
instance instIsProbabilityMeasureDensitySampleMeasure (d n : ℕ)
    (G : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (densitySampleMeasure d n (gaussianLocationMixturePDF d G)) := by
  rw [densitySampleMeasure_gaussianLocationMixturePDF_eq]
  infer_instance

end SampleMeasure

/-! ### 4. Density and Mixing-Measure Model Classes -/

section ModelClasses

/-- The class $\mathcal{F}_d$ of all `d`-dimensional Gaussian location mixture densities
`gaussianLocationMixturePDF d G` as `G` varies over Borel probability measures on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianLocationMixtures (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ G : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure G ∧ f = gaussianLocationMixturePDF d G}

/-- Definitional unfolding of `gaussianLocationMixtures`. -/
lemma gaussianLocationMixtures_def (d : ℕ) :
    gaussianLocationMixtures d = {f | ∃ G : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure G ∧ f = gaussianLocationMixturePDF d G} := by rfl

/-- Membership characterization for `gaussianLocationMixtures`. -/
@[simp, grind =]
lemma mem_gaussianLocationMixtures_iff (d : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ gaussianLocationMixtures d ↔
      ∃ G : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure G ∧ f = gaussianLocationMixturePDF d G := by rfl

/-- The class $\mathcal{F}_{\mathcal{G}}$ of Gaussian location mixture densities whose mixing
probability measure `G` belongs to `GClass`. -/
def gaussianLocationMixturesOf (d : ℕ)
    (GClass : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ G ∈ GClass, IsProbabilityMeasure G ∧ f = gaussianLocationMixturePDF d G}

/-- Definitional unfolding of `gaussianLocationMixturesOf`. -/
lemma gaussianLocationMixturesOf_def (d : ℕ)
    (GClass : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    gaussianLocationMixturesOf d GClass =
      {f | ∃ G ∈ GClass, IsProbabilityMeasure G ∧ f = gaussianLocationMixturePDF d G} := by rfl

/-- Membership characterization for `gaussianLocationMixturesOf`. -/
@[simp, grind =]
lemma mem_gaussianLocationMixturesOf_iff (d : ℕ)
    (GClass : Set (Measure (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ gaussianLocationMixturesOf d GClass ↔
      ∃ G ∈ GClass, IsProbabilityMeasure G ∧ f = gaussianLocationMixturePDF d G := by rfl

/-- Every constrained mixture class $\mathcal{F}_{\mathcal{G}}$ is contained in $\mathcal{F}_d$. -/
lemma gaussianLocationMixturesOf_subset_gaussianLocationMixtures (d : ℕ)
    (GClass : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    gaussianLocationMixturesOf d GClass ⊆ gaussianLocationMixtures d := by
  intro f ⟨G, _, hG, hEq⟩
  exact ⟨G, hG, hEq⟩

/-- Monotonicity of `gaussianLocationMixturesOf` in the mixing-measure class. -/
@[gcongr]
lemma gaussianLocationMixturesOf_mono (d : ℕ)
    {G₁ G₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (hG : G₁ ⊆ G₂) :
    gaussianLocationMixturesOf d G₁ ⊆ gaussianLocationMixturesOf d G₂ := by
  intro f ⟨G, hmem, hprob, hEq⟩
  exact ⟨G, hG hmem, hprob, hEq⟩

/-- Taking `GClass = Set.univ` in `gaussianLocationMixturesOf` recovers
`gaussianLocationMixtures`. -/
lemma gaussianLocationMixtures_eq_gaussianLocationMixturesOf_univ (d : ℕ) :
    gaussianLocationMixtures d = gaussianLocationMixturesOf d Set.univ := by
  ext f
  simp

/-- Every `f ∈ gaussianLocationMixtures d` is pointwise positive, continuous, integrable with
unit integral, square-integrable, and induces an i.i.d. probability sample measure. -/
lemma mem_gaussianLocationMixtures_props {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ gaussianLocationMixtures d) :
    (∀ x, 0 < f x) ∧ Continuous f ∧ Integrable f volume ∧ (∫ x, f x = 1) ∧
      MemLp f 2 volume ∧ ∀ n : ℕ, IsProbabilityMeasure (densitySampleMeasure d n f) := by
  obtain ⟨G, hG, rfl⟩ := hf
  exact ⟨gaussianLocationMixturePDF_pos d G, continuous_gaussianLocationMixturePDF d G,
    integrable_gaussianLocationMixturePDF d G, integral_gaussianLocationMixturePDF_eq_one d G,
    memLp_two_gaussianLocationMixturePDF d G,
    fun n ↦ instIsProbabilityMeasureDensitySampleMeasure d n G⟩

/-- The sub-Gaussian mixing-measure class $\mathcal{G}_1(\Gamma)$ consisting of probability
measures `G` on `EuclideanSpace ℝ (Fin d)` satisfying
`G.real {u | t < ‖u‖} ≤ Γ * exp(-(t^2 / Γ))` for all `t > 0`. -/
def subGaussianMixingMeasures (d : ℕ) (Γ : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {G | IsProbabilityMeasure G ∧
    ∀ t : ℝ, 0 < t → G.real {u | t < ‖u‖} ≤ Γ * Real.exp (-(t ^ 2 / Γ))}

/-- Definitional unfolding of `subGaussianMixingMeasures`. -/
lemma subGaussianMixingMeasures_def (d : ℕ) (Γ : ℝ) :
    subGaussianMixingMeasures d Γ = {G | IsProbabilityMeasure G ∧
      ∀ t : ℝ, 0 < t → G.real {u | t < ‖u‖} ≤ Γ * Real.exp (-(t ^ 2 / Γ))} := by rfl

/-- Membership characterization for `subGaussianMixingMeasures`. -/
@[simp, grind =]
lemma mem_subGaussianMixingMeasures_iff (d : ℕ) (Γ : ℝ)
    {G : Measure (EuclideanSpace ℝ (Fin d))} :
    G ∈ subGaussianMixingMeasures d Γ ↔ IsProbabilityMeasure G ∧
      ∀ t : ℝ, 0 < t → G.real {u | t < ‖u‖} ≤ Γ * Real.exp (-(t ^ 2 / Γ)) := by rfl

/-- Monotonicity of `subGaussianMixingMeasures d Γ` in `Γ`. -/
lemma subGaussianMixingMeasures_mono (d : ℕ) {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ ≤ Γ₂) :
    subGaussianMixingMeasures d Γ₁ ⊆ subGaussianMixingMeasures d Γ₂ := by
  intro G ⟨hprob, htail⟩
  refine ⟨hprob, fun t ht ↦ ?_⟩
  rcases lt_trichotomy Γ₁ 0 with hneg | rfl | hpos
  · have hfalse := (htail t ht).trans_lt (mul_neg_of_neg_of_pos hneg (Real.exp_pos _))
    exact absurd hfalse (not_lt_of_ge measureReal_nonneg)
  · have hzero : G.real {u | t < ‖u‖} = 0 :=
      le_antisymm (by simpa using htail t ht) measureReal_nonneg
    rw [hzero]
    exact mul_nonneg hΓ (Real.exp_nonneg _)
  · have hΓ₂ : 0 < Γ₂ := hpos.trans_le hΓ
    have hexp : Real.exp (-(t ^ 2 / Γ₁)) ≤ Real.exp (-(t ^ 2 / Γ₂)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact div_le_div_of_nonneg_left (sq_nonneg t) hpos hΓ
    exact (htail t ht).trans (mul_le_mul hΓ hexp (Real.exp_nonneg _) hΓ₂.le)

/-- The $p$-th moment mixing-measure class $\mathcal{G}_2(p, K)$ consisting of probability
measures `G` on `EuclideanSpace ℝ (Fin d)` for which `u ↦ ‖u‖ ^ p` is `G`-integrable and
`(∫ u, ‖u‖ ^ p ∂G) ^ (1 / p) ≤ K`. -/
def momentMixingMeasures (d : ℕ) (p K : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {G | IsProbabilityMeasure G ∧ Integrable (fun u ↦ ‖u‖ ^ p) G ∧
    (∫ u, ‖u‖ ^ p ∂G) ^ (1 / p) ≤ K}

/-- Definitional unfolding of `momentMixingMeasures`. -/
lemma momentMixingMeasures_def (d : ℕ) (p K : ℝ) :
    momentMixingMeasures d p K = {G | IsProbabilityMeasure G ∧
      Integrable (fun u ↦ ‖u‖ ^ p) G ∧ (∫ u, ‖u‖ ^ p ∂G) ^ (1 / p) ≤ K} := by rfl

/-- Membership characterization for `momentMixingMeasures`. -/
@[simp, grind =]
lemma mem_momentMixingMeasures_iff (d : ℕ) (p K : ℝ)
    {G : Measure (EuclideanSpace ℝ (Fin d))} :
    G ∈ momentMixingMeasures d p K ↔ IsProbabilityMeasure G ∧
      Integrable (fun u ↦ ‖u‖ ^ p) G ∧ (∫ u, ‖u‖ ^ p ∂G) ^ (1 / p) ≤ K := by rfl

/-- Monotonicity of `momentMixingMeasures d p K` in the moment bound `K`. -/
lemma momentMixingMeasures_mono_right (d : ℕ) (p : ℝ) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    momentMixingMeasures d p K₁ ⊆ momentMixingMeasures d p K₂ :=
  fun _ ⟨hprob, hint, hbd⟩ ↦ ⟨hprob, hint, hbd.trans hK⟩

end ModelClasses

end Papers.arxiv_2012_00444
