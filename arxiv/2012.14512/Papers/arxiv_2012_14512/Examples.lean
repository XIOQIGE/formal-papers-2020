module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14512.CenterComplexity
public import Papers.arxiv_2012_14512.LowerBounds
public import Papers.arxiv_2012_14512.MixtureBounds
public import Papers.arxiv_2012_14512.VCBalls
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Concrete Mixture Specializations and Non-Vacuity Witnesses

This module instantiates Theorem `thm:asp_ratio_bound` (`mixture_oc_bound`) on the concrete
mixture families highlighted in Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`,
`main.tex:181-183, 712`), and provides explicit non-degenerate joint-hypothesis non-vacuity
witnesses for every headline theorem in this formalization:

- `gaussian_mixture_oc_bound`: $k$-mixtures of multivariate product Gaussians
  (`ProbabilityTheory.gaussianReal`) satisfy `OC_k(X) = O(k^2 log n)` with probability `≥ 1 - 2/n`.
- `uniform_box_mixture_oc_bound`: $k$-mixtures of uniform distributions on axis-aligned boxes
  satisfy `OC_k(X) = O(k^2 log n)` with probability `≥ 1 - 2/n`.
- `exponential_mixture_oc_bound`: $k$-mixtures of multivariate product exponential distributions
  (`ProbabilityTheory.expMeasure` / `TauCeti.Probability`) satisfy `OC_k(X) = O(k^2 log n)` with
  probability `≥ 1 - 2/n`.
- Non-vacuity witnesses (`nonvacuous_offlineApproxAlg`, `nonvacuous_main_theorem`,
  `nonvacuous_thm_lower_bound`, `nonvacuous_vc_ball_relative_deviation`,
  `nonvacuous_mixture_oc_bound`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_14512

/-! ### Generic Product-Measure Helpers on `EuclideanSpace ℝ (Fin d)` -/

/-- Lift a family of 1D measures `ν : Fin d → Measure ℝ` to `EuclideanSpace ℝ (Fin d)` along
`WithLp.toLp 2`. -/
noncomputable def liftProductMeasure {d : ℕ} (ν : Fin d → Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi ν).map (WithLp.toLp 2)

/-- `liftProductMeasure ν` is a probability measure when each coordinate measure `ν j` is. -/
instance isProbabilityMeasure_liftProductMeasure {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] :
    IsProbabilityMeasure (liftProductMeasure ν) := by
  unfold liftProductMeasure
  have hmeas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance

/-- Helper: if each 1D probability measure `ν j` has density `f j ≤ B j` with respect to Lebesgue
measure on `ℝ`, then `liftProductMeasure ν ≤ ENNReal.ofReal (∏ j, B j) • volume`. -/
private theorem liftProductMeasure_le_volume {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)]
    (f : Fin d → ℝ → ℝ≥0∞) (B : Fin d → ℝ)
    (hf_meas : ∀ j, Measurable (f j))
    (hν_eq : ∀ j, ν j = volume.withDensity (f j))
    (hB_nonneg : ∀ j, 0 ≤ B j)
    (hf_le : ∀ j x, f j x ≤ ENNReal.ofReal (B j)) :
    liftProductMeasure ν ≤ ENNReal.ofReal (∏ j : Fin d, B j) • volume := by
  have hmeas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hsf : ∀ j, SigmaFinite ((volume : Measure ℝ).withDensity (f j)) := fun j ↦ by
    rw [← hν_eq j]; infer_instance
  have hpi_eq : Measure.pi ν =
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).withDensity
        (fun x : Fin d → ℝ ↦ ∏ j : Fin d, f j (x j)) := by
    have h1 : ν = fun j ↦ (volume : Measure ℝ).withDensity (f j) := funext hν_eq
    rw [h1]
    exact TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ)) hf_meas
  have hpi_le : Measure.pi ν ≤ ENNReal.ofReal (∏ j : Fin d, B j) • volume := by
    rw [hpi_eq]
    intro s
    have hprod_le : ∀ x : Fin d → ℝ,
        ∏ j : Fin d, f j (x j) ≤ ENNReal.ofReal (∏ j : Fin d, B j) := by
      intro x
      calc ∏ j : Fin d, f j (x j)
          ≤ ∏ j : Fin d, ENNReal.ofReal (B j) := Finset.prod_le_prod fun j _ ↦ hf_le j (x j)
        _ = ENNReal.ofReal (∏ j : Fin d, B j) :=
            (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hB_nonneg j).symm
    have hle1 : ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ∏ j : Fin d, f j (x j))) s ≤
        ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).withDensity
          (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, B j))) s :=
      withDensity_mono (ae_of_all _ hprod_le) s
    refine hle1.trans_eq ?_
    rw [withDensity_const, smul_apply, smul_eq_mul]
    rfl
  intro s
  unfold liftProductMeasure
  calc ((Measure.pi ν).map (WithLp.toLp 2)) s
      ≤ ((ENNReal.ofReal (∏ j : Fin d, B j) • (volume : Measure (Fin d → ℝ))).map
          (WithLp.toLp 2)) s :=
        (Measure.map_mono hpi_le hmeas) s
    _ = ENNReal.ofReal (∏ j : Fin d, B j) *
          ((volume : Measure (Fin d → ℝ)).map (WithLp.toLp 2)) s := by
        rw [Measure.map_smul, smul_apply, smul_eq_mul]
        exact hmeas.aemeasurable
    _ = (ENNReal.ofReal (∏ j : Fin d, B j) • volume) s := by
        rw [(PiLp.volume_preserving_toLp (ι := Fin d)).map_eq, smul_apply, smul_eq_mul]

/-- Helper: integrability and exact formula for `∫ x, dist x c ^ 2 ∂(liftProductMeasure ν)`. -/
private theorem liftProductMeasure_dist_sq {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (c : EuclideanSpace ℝ (Fin d))
    (hint : ∀ j : Fin d, Integrable (fun t : ℝ ↦ (t - c j) ^ 2) (ν j)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ dist x c ^ 2) (liftProductMeasure ν) ∧
      ∫ x, dist x c ^ 2 ∂(liftProductMeasure ν) = ∑ j : Fin d, ∫ t, (t - c j) ^ 2 ∂(ν j) := by
  have hmeas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hdist_eq : ∀ x : Fin d → ℝ,
      dist (WithLp.toLp 2 x) c ^ 2 = ∑ j : Fin d, (x j - c j) ^ 2 := by
    intro x
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  have hcoord_int : ∀ j : Fin d,
      Integrable (fun x : Fin d → ℝ ↦ (x j - c j) ^ 2) (Measure.pi ν) := fun j ↦
    (measurePreserving_eval ν j).integrable_comp_of_integrable (hint j)
  have hcoord_val : ∀ j : Fin d,
      ∫ x : Fin d → ℝ, (x j - c j) ^ 2 ∂(Measure.pi ν) = ∫ t : ℝ, (t - c j) ^ 2 ∂(ν j) := by
    intro j
    have hmp := measurePreserving_eval ν j
    have hm : Measurable fun t : ℝ ↦ (t - c j) ^ 2 :=
      (measurable_id.sub measurable_const).pow_const 2
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  have hsum_int : ∀ s : Finset (Fin d),
      Integrable (fun x : Fin d → ℝ ↦ ∑ j ∈ s, (x j - c j) ^ 2) (Measure.pi ν) ∧
        ∫ x : Fin d → ℝ, (∑ j ∈ s, (x j - c j) ^ 2) ∂(Measure.pi ν) =
          ∑ j ∈ s, ∫ t : ℝ, (t - c j) ^ 2 ∂(ν j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun x : Fin d → ℝ ↦ ∑ j ∈ insert a s, (x j - c j) ^ 2) =
          fun x ↦ (x a - c a) ^ 2 + ∑ j ∈ s, (x j - c j) ^ 2 := by
        ext x; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      exact ⟨(hcoord_int a).add ih.1,
        by rw [integral_add (hcoord_int a) ih.1, hcoord_val a, ih.2]⟩
  have hcomp_int :
      Integrable (fun x : Fin d → ℝ ↦ dist (WithLp.toLp 2 x) c ^ 2) (Measure.pi ν) := by
    have hfn : (fun x : Fin d → ℝ ↦ dist (WithLp.toLp 2 x) c ^ 2) =
        fun x ↦ ∑ j : Fin d, (x j - c j) ^ 2 := funext hdist_eq
    rw [hfn]
    exact (hsum_int Finset.univ).1
  have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ dist x c ^ 2 :=
    (Continuous.dist continuous_id continuous_const).measurable.pow_const 2
  refine ⟨?_, ?_⟩
  · unfold liftProductMeasure
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hmeas.aemeasurable).2 hcomp_int
  · unfold liftProductMeasure
    rw [integral_map hmeas.aemeasurable hf_meas.aestronglyMeasurable]
    simp_rw [hdist_eq]
    exact (hsum_int Finset.univ).2

/-- Helper: evaluating a finite sum of measures on a set `A`. -/
private theorem measure_finset_sum_apply_ex {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Helper: if every component `D_comp i` satisfies `D_comp i ≤ ENNReal.ofReal ρ • volume`,
then the finite mixture `TauCeti.Probability.finiteMixtureMeasure w D_comp` also satisfies
`finiteMixtureMeasure w D_comp ≤ ENNReal.ofReal ρ • volume`. -/
private theorem finiteMixtureMeasure_le_volume {k d : ℕ} {ρ : ℝ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (hcomp : ∀ i : Fin k, D_comp i ≤ ENNReal.ofReal ρ • volume) :
    TauCeti.Probability.finiteMixtureMeasure w D_comp ≤ ENNReal.ofReal ρ • volume := by
  rw [TauCeti.Probability.finiteMixtureMeasure_def]
  intro s
  rw [measure_finset_sum_apply_ex]
  simp only [smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin k, (w.weights i : ℝ≥0∞) = 1 := by
    exact_mod_cast w.total_of_fintype
  calc ∑ i : Fin k, (w.weights i : ℝ≥0∞) * D_comp i s
      ≤ ∑ i : Fin k, (w.weights i : ℝ≥0∞) * (ENNReal.ofReal ρ * volume s) := by
        gcongr with i
        have hi := hcomp i s
        simpa only [smul_apply, smul_eq_mul] using hi
    _ = (∑ i : Fin k, (w.weights i : ℝ≥0∞)) * (ENNReal.ofReal ρ * volume s) :=
        (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal ρ * volume s := by rw [hsum, one_mul]

/-! ### Specialization 1: Mixtures of Multivariate Product Gaussians (`main.tex:181, 712`) -/

/-- Multivariate product Gaussian distribution on `EuclideanSpace ℝ (Fin d)` with mean `μ` and
coordinate variances `v : Fin d → ℝ≥0`. -/
noncomputable def productGaussianMeasure {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ≥0) : Measure (EuclideanSpace ℝ (Fin d)) :=
  liftProductMeasure fun j : Fin d ↦ ProbabilityTheory.gaussianReal (μ j) (v j)

instance isProbabilityMeasure_productGaussianMeasure {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ≥0) : IsProbabilityMeasure (productGaussianMeasure μ v) := by
  unfold productGaussianMeasure
  infer_instance

/-- **Corollary (Gaussian Mixtures, `main.tex:181-183, 712`)**:
for any $k$-mixture of non-degenerate multivariate product Gaussians in $\mathbb{R}^d$
(`k ≥ 2`, `d ≥ 1`, `n ≥ 2`), with probability at least $1 - 2 / n$ the online center complexity
satisfies `OC_k(X) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n`, where `D > 0` upper-bounds each
component trace variance `∑ j, v i j` and `ρ > 0` upper-bounds each peak density
`∏ j, (√(2 * π * v i j))⁻¹`. -/
theorem gaussian_mixture_oc_bound {k d n : ℕ} {D ρ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 2 ≤ n) (hD : 0 < D) (hρ : 0 < ρ)
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (μ : Fin k → EuclideanSpace ℝ (Fin d))
    (v : Fin k → Fin d → ℝ≥0)
    (hv_pos : ∀ i j, v i j ≠ 0)
    (hvar_le : ∀ i : Fin k, ∑ j : Fin d, (v i j : ℝ) ≤ D)
    (hdens_le : ∀ i : Fin k, ∏ j : Fin d, (Real.sqrt (2 * Real.pi * (v i j : ℝ)))⁻¹ ≤ ρ) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)) ≤
      jointSampleMeasure n w (fun i ↦ productGaussianMeasure (μ i) (v i))
        {ω | (onlineCenterMeasure k (sampleSet ω) : ℝ) ≤
          mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} := by
  have hint_var : ∀ i : Fin k,
      Integrable (fun x ↦ dist x (μ i) ^ 2) (productGaussianMeasure (μ i) (v i)) ∧
        ∫ x, dist x (μ i) ^ 2 ∂(productGaussianMeasure (μ i) (v i)) ≤ D := by
    intro i
    have hcoord : ∀ j : Fin d,
        Integrable (fun t : ℝ ↦ (t - μ i j) ^ 2)
          (ProbabilityTheory.gaussianReal (μ i j) (v i j)) ∧
        ∫ t : ℝ, (t - μ i j) ^ 2 ∂(ProbabilityTheory.gaussianReal (μ i j) (v i j)) =
          (v i j : ℝ) := by
      intro j
      have hmlp : MemLp (fun t : ℝ ↦ t - μ i j) 2
          (ProbabilityTheory.gaussianReal (μ i j) (v i j)) :=
        (ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)).sub (memLp_const _)
      have hint_j : Integrable (fun t : ℝ ↦ (t - μ i j) ^ 2)
          (ProbabilityTheory.gaussianReal (μ i j) (v i j)) := by
        simpa [Real.norm_eq_abs, sq_abs] using hmlp.integrable_sq
      have hmean : ∫ t : ℝ, t ∂(ProbabilityTheory.gaussianReal (μ i j) (v i j)) = μ i j :=
        ProbabilityTheory.integral_id_gaussianReal
      have hvar_eq :
          Var[id; ProbabilityTheory.gaussianReal (μ i j) (v i j)] =
            ∫ t : ℝ, (t - μ i j) ^ 2 ∂(ProbabilityTheory.gaussianReal (μ i j) (v i j)) := by
        rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
        simp [hmean]
      rw [← hvar_eq, ProbabilityTheory.variance_id_gaussianReal]
      exact ⟨hint_j, rfl⟩
    have hprod := liftProductMeasure_dist_sq
      (fun j ↦ ProbabilityTheory.gaussianReal (μ i j) (v i j)) (μ i)
      (fun j ↦ (hcoord j).1)
    refine ⟨hprod.1, ?_⟩
    unfold productGaussianMeasure
    rw [hprod.2]
    have hsum_eq : ∑ j : Fin d,
        ∫ t : ℝ, (t - μ i j) ^ 2 ∂(ProbabilityTheory.gaussianReal (μ i j) (v i j)) =
        ∑ j : Fin d, (v i j : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ (hcoord j).2
    rw [hsum_eq]
    exact hvar_le i
  have hcomp_dens : ∀ i : Fin k,
      productGaussianMeasure (μ i) (v i) ≤ ENNReal.ofReal ρ • volume := by
    intro i
    have hle1 := liftProductMeasure_le_volume
      (fun j ↦ ProbabilityTheory.gaussianReal (μ i j) (v i j))
      (fun j ↦ ProbabilityTheory.gaussianPDF (μ i j) (v i j))
      (fun j ↦ (Real.sqrt (2 * Real.pi * (v i j : ℝ)))⁻¹)
      (fun j ↦ (ProbabilityTheory.measurable_gaussianPDFReal (μ i j) (v i j)).ennreal_ofReal)
      (fun j ↦ ProbabilityTheory.gaussianReal_of_var_ne_zero (μ i j) (hv_pos i j))
      (fun j ↦ by positivity)
      (fun j x ↦ by
        apply ENNReal.ofReal_le_ofReal
        rw [ProbabilityTheory.gaussianPDFReal_def]
        have hexp_le : Real.exp (-(x - μ i j) ^ 2 / (2 * (v i j : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hv0 : (0 : ℝ) ≤ 2 * (v i j : ℝ) := by positivity
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hv0
        have hinv_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi * (v i j : ℝ)))⁻¹ := by positivity
        nlinarith)
    intro s
    calc productGaussianMeasure (μ i) (v i) s
        ≤ (ENNReal.ofReal (∏ j : Fin d, (Real.sqrt (2 * Real.pi * (v i j : ℝ)))⁻¹) • volume) s :=
          hle1 s
      _ ≤ (ENNReal.ofReal ρ • volume) s := by
          simp only [smul_apply, smul_eq_mul]
          gcongr
          exact hdens_le i
  exact mixture_oc_bound hk hd hn hD hρ w (fun i ↦ productGaussianMeasure (μ i) (v i)) μ
    (fun i ↦ (hint_var i).1) (fun i ↦ (hint_var i).2)
    (finiteMixtureMeasure_le_volume w _ hcomp_dens)

/-! ### Specialization 2: Mixtures of Uniform Distributions on Boxes (`main.tex:182, 712`) -/

/-- 1D uniform probability measure on `[a, b)` for `a < b`. -/
noncomputable def intervalUniformMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ Set.indicator (Set.Ico a b) (fun _ ↦ ENNReal.ofReal ((b - a)⁻¹)) t

private theorem isProbabilityMeasure_intervalUniformMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalUniformMeasure a b) := by
  constructor
  unfold intervalUniformMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (sub_pos.2 hab).ne', ENNReal.ofReal_one]

/-- Multivariate uniform probability distribution on the axis-aligned box `∏ j, [a j, b j)`. -/
noncomputable def boxUniformMeasure {d : ℕ} (a b : Fin d → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  liftProductMeasure fun j : Fin d ↦ intervalUniformMeasure (a j) (b j)

/-- **Corollary (Uniform Box Mixtures, `main.tex:182, 712`)**:
for any $k$-mixture of uniform distributions on non-degenerate boxes `∏ j, [a i j, b i j)` in
$\mathbb{R}^d$ (`k ≥ 2`, `d ≥ 1`, `n ≥ 2`), with probability at least $1 - 2 / n$ the online center
complexity satisfies `OC_k(X) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n`. -/
theorem uniform_box_mixture_oc_bound {k d n : ℕ} {D ρ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 2 ≤ n) (hD : 0 < D) (hρ : 0 < ρ)
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (a b : Fin k → Fin d → ℝ)
    (hab : ∀ i j, a i j < b i j)
    (hvar_le : ∀ i : Fin k, ∑ j : Fin d, (b i j - a i j) ^ 2 ≤ D)
    (hdens_le : ∀ i : Fin k, ∏ j : Fin d, (b i j - a i j)⁻¹ ≤ ρ) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)) ≤
      jointSampleMeasure n w (fun i ↦ boxUniformMeasure (a i) (b i))
        {ω | (onlineCenterMeasure k (sampleSet ω) : ℝ) ≤
          mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} := by
  have : ∀ i j, IsProbabilityMeasure (intervalUniformMeasure (a i j) (b i j)) :=
    fun i j ↦ isProbabilityMeasure_intervalUniformMeasure (hab i j)
  have : ∀ i, IsProbabilityMeasure (boxUniformMeasure (a i) (b i)) := fun i ↦ by
    unfold boxUniformMeasure; infer_instance
  let μ_corner : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (a i)
  have hint_var : ∀ i : Fin k,
      Integrable (fun x ↦ dist x (μ_corner i) ^ 2) (boxUniformMeasure (a i) (b i)) ∧
        ∫ x, dist x (μ_corner i) ^ 2 ∂(boxUniformMeasure (a i) (b i)) ≤ D := by
    intro i
    have hcoord : ∀ j : Fin d,
        Integrable (fun t : ℝ ↦ (t - a i j) ^ 2) (intervalUniformMeasure (a i j) (b i j)) ∧
        ∫ t : ℝ, (t - a i j) ^ 2 ∂(intervalUniformMeasure (a i j) (b i j)) ≤
          (b i j - a i j) ^ 2 := by
      intro j
      have hae : ∀ᵐ t ∂(intervalUniformMeasure (a i j) (b i j)),
          t ∈ Set.Ico (a i j) (b i j) := by
        rw [ae_iff]
        unfold intervalUniformMeasure
        change (volume.withDensity _) (Set.Ico (a i j) (b i j))ᶜ = 0
        rw [withDensity_apply _ measurableSet_Ico.compl]
        have hzero : ∀ t ∈ (Set.Ico (a i j) (b i j))ᶜ,
            Set.indicator (Set.Ico (a i j) (b i j))
              (fun _ ↦ ENNReal.ofReal ((b i j - a i j)⁻¹)) t = 0 :=
          fun t ht ↦ Set.indicator_of_notMem ht _
        exact setLIntegral_eq_zero measurableSet_Ico.compl hzero
      have hbd : ∀ᵐ t ∂(intervalUniformMeasure (a i j) (b i j)),
          ‖(t - a i j) ^ 2‖ ≤ (b i j - a i j) ^ 2 := by
        filter_upwards [hae] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (sub_nonneg.2 ht.1) (by linarith [ht.2]) 2
      have hm : Measurable fun t : ℝ ↦ (t - a i j) ^ 2 :=
        (measurable_id.sub measurable_const).pow_const 2
      have hint_j : Integrable (fun t : ℝ ↦ (t - a i j) ^ 2)
          (intervalUniformMeasure (a i j) (b i j)) :=
        Integrable.of_bound hm.aestronglyMeasurable ((b i j - a i j) ^ 2) hbd
      have hle_j : ∫ t : ℝ, (t - a i j) ^ 2 ∂(intervalUniformMeasure (a i j) (b i j)) ≤
          (b i j - a i j) ^ 2 := by
        have h1 : ∀ᵐ t ∂(intervalUniformMeasure (a i j) (b i j)),
            (t - a i j) ^ 2 ≤ (b i j - a i j) ^ 2 := by
          filter_upwards [hbd] with t ht
          rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at ht
        calc ∫ t : ℝ, (t - a i j) ^ 2 ∂(intervalUniformMeasure (a i j) (b i j))
            ≤ ∫ _t : ℝ, (b i j - a i j) ^ 2 ∂(intervalUniformMeasure (a i j) (b i j)) :=
              integral_mono_ae hint_j (integrable_const _) h1
          _ = (b i j - a i j) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      exact ⟨hint_j, hle_j⟩
    have hprod := liftProductMeasure_dist_sq
      (fun j ↦ intervalUniformMeasure (a i j) (b i j)) (μ_corner i)
      (fun j ↦ (hcoord j).1)
    refine ⟨hprod.1, ?_⟩
    unfold boxUniformMeasure
    rw [hprod.2]
    exact (Finset.sum_le_sum fun j _ ↦ (hcoord j).2).trans (hvar_le i)
  have hcomp_dens : ∀ i : Fin k,
      boxUniformMeasure (a i) (b i) ≤ ENNReal.ofReal ρ • volume := by
    intro i
    have hle1 := liftProductMeasure_le_volume
      (fun j ↦ intervalUniformMeasure (a i j) (b i j))
      (fun j t ↦ Set.indicator (Set.Ico (a i j) (b i j))
        (fun _ ↦ ENNReal.ofReal ((b i j - a i j)⁻¹)) t)
      (fun j ↦ (b i j - a i j)⁻¹)
      (fun j ↦ measurable_const.indicator measurableSet_Ico)
      (fun _ ↦ rfl)
      (fun j ↦ inv_nonneg.2 (sub_pos.2 (hab i j)).le)
      (fun j t ↦ by
        by_cases ht : t ∈ Set.Ico (a i j) (b i j)
        · simp [ht]
        · simp [ht])
    intro s
    calc boxUniformMeasure (a i) (b i) s
        ≤ (ENNReal.ofReal (∏ j : Fin d, (b i j - a i j)⁻¹) • volume) s := hle1 s
      _ ≤ (ENNReal.ofReal ρ • volume) s := by
          simp only [smul_apply, smul_eq_mul]
          gcongr
          exact hdens_le i
  exact mixture_oc_bound hk hd hn hD hρ w (fun i ↦ boxUniformMeasure (a i) (b i)) μ_corner
    (fun i ↦ (hint_var i).1) (fun i ↦ (hint_var i).2)
    (finiteMixtureMeasure_le_volume w _ hcomp_dens)

/-! ### Specialization 3: Mixtures of Product Exponential Distributions (`main.tex:182`) -/

/-- Multivariate product exponential distribution on `EuclideanSpace ℝ (Fin d)` with coordinate
rates `r : Fin d → ℝ` (`TauCeti.Probability.Distributions.Exponential.Basic`). -/
noncomputable def productExpMeasure {d : ℕ} (r : Fin d → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  liftProductMeasure fun j : Fin d ↦ ProbabilityTheory.expMeasure (r j)

/-- **Corollary (Exponential Mixtures, `main.tex:182`)**:
for any $k$-mixture of multivariate product exponential distributions with positive rates
`r i j > 0` in $\mathbb{R}^d$ (`k ≥ 2`, `d ≥ 1`, `n ≥ 2`), with probability at least $1 - 2 / n$
the online center complexity satisfies `OC_k(X) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n`. -/
theorem exponential_mixture_oc_bound {k d n : ℕ} {D ρ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 2 ≤ n) (hD : 0 < D) (hρ : 0 < ρ)
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (r : Fin k → Fin d → ℝ)
    (hr_pos : ∀ i j, 0 < r i j)
    (hvar_le : ∀ i : Fin k, ∑ j : Fin d, ((r i j) ^ 2)⁻¹ ≤ D)
    (hdens_le : ∀ i : Fin k, ∏ j : Fin d, r i j ≤ ρ) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)) ≤
      jointSampleMeasure n w (fun i ↦ productExpMeasure (r i))
        {ω | (onlineCenterMeasure k (sampleSet ω) : ℝ) ≤
          mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} := by
  have : ∀ i j, IsProbabilityMeasure (ProbabilityTheory.expMeasure (r i j)) :=
    fun i j ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (hr_pos i j)
  have : ∀ i, IsProbabilityMeasure (productExpMeasure (r i)) := fun i ↦ by
    unfold productExpMeasure; infer_instance
  let μ_exp : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun j ↦ (r i j)⁻¹
  have hint_var : ∀ i : Fin k,
      Integrable (fun x ↦ dist x (μ_exp i) ^ 2) (productExpMeasure (r i)) ∧
        ∫ x, dist x (μ_exp i) ^ 2 ∂(productExpMeasure (r i)) ≤ D := by
    intro i
    have hcoord : ∀ j : Fin d,
        Integrable (fun t : ℝ ↦ (t - (r i j)⁻¹) ^ 2) (ProbabilityTheory.expMeasure (r i j)) ∧
        ∫ t : ℝ, (t - (r i j)⁻¹) ^ 2 ∂(ProbabilityTheory.expMeasure (r i j)) =
          ((r i j) ^ 2)⁻¹ := by
      intro j
      have hmlp : MemLp (fun t : ℝ ↦ t - (r i j)⁻¹) 2 (ProbabilityTheory.expMeasure (r i j)) :=
        (TauCeti.Probability.memLp_id_expMeasure (hr_pos i j)).sub (memLp_const _)
      have hint_j : Integrable (fun t : ℝ ↦ (t - (r i j)⁻¹) ^ 2)
          (ProbabilityTheory.expMeasure (r i j)) := by
        simpa [Real.norm_eq_abs, sq_abs] using hmlp.integrable_sq
      have hmean : ∫ t : ℝ, t ∂(ProbabilityTheory.expMeasure (r i j)) = (r i j)⁻¹ :=
        TauCeti.Probability.integral_id_expMeasure (hr_pos i j)
      have hvar_eq :
          Var[id; ProbabilityTheory.expMeasure (r i j)] =
            ∫ t : ℝ, (t - (r i j)⁻¹) ^ 2 ∂(ProbabilityTheory.expMeasure (r i j)) := by
        rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
        simp [hmean]
      rw [← hvar_eq, TauCeti.Probability.variance_id_expMeasure (hr_pos i j)]
      exact ⟨hint_j, rfl⟩
    have hprod := liftProductMeasure_dist_sq
      (fun j ↦ ProbabilityTheory.expMeasure (r i j)) (μ_exp i)
      (fun j ↦ (hcoord j).1)
    refine ⟨hprod.1, ?_⟩
    unfold productExpMeasure
    rw [hprod.2]
    have hsum_eq : ∑ j : Fin d,
        ∫ t : ℝ, (t - (r i j)⁻¹) ^ 2 ∂(ProbabilityTheory.expMeasure (r i j)) =
        ∑ j : Fin d, ((r i j) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ (hcoord j).2
    rw [hsum_eq]
    exact hvar_le i
  have hcomp_dens : ∀ i : Fin k, productExpMeasure (r i) ≤ ENNReal.ofReal ρ • volume := by
    intro i
    have hle1 := liftProductMeasure_le_volume
      (fun j ↦ ProbabilityTheory.expMeasure (r i j))
      (fun j ↦ ProbabilityTheory.exponentialPDF (r i j))
      (fun j ↦ r i j)
      (fun j ↦ (ProbabilityTheory.measurable_exponentialPDFReal (r i j)).ennreal_ofReal)
      (fun j ↦ TauCeti.Probability.expMeasure_eq_withDensity (r i j))
      (fun j ↦ (hr_pos i j).le)
      (fun j t ↦ by
        rw [ProbabilityTheory.exponentialPDF_eq]
        apply ENNReal.ofReal_le_ofReal
        split_ifs with ht
        · have hexp_le : Real.exp (-(r i j * t)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [hr_pos i j]
          nlinarith [hr_pos i j]
        · exact (hr_pos i j).le)
    intro s
    calc productExpMeasure (r i) s
        ≤ (ENNReal.ofReal (∏ j : Fin d, r i j) • volume) s := hle1 s
      _ ≤ (ENNReal.ofReal ρ • volume) s := by
          simp only [smul_apply, smul_eq_mul]
          gcongr
          exact hdens_le i
  exact mixture_oc_bound hk hd hn hD hρ w (fun i ↦ productExpMeasure (r i)) μ_exp
    (fun i ↦ (hint_var i).1) (fun i ↦ (hint_var i).2)
    (finiteMixtureMeasure_le_volume w _ hcomp_dens)

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Exact offline `1`-approximation `k`-means algorithm on any real inner product space `E` for
`k ≥ 1`, choosing an optimal `k`-clustering via `exists_opt_kClustering`. -/
noncomputable def exactOfflineAlg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) : OfflineApproxAlg E k 1 where
  cluster X := (exists_opt_kClustering hk X).choose
  cost_le X := by
    rw [one_mul]
    exact le_of_eq (exists_opt_kClustering hk X).choose_spec.1

/-- Non-vacuity witness for `main_theorem`, `alg_approx_guarantee`, and `alg_expected_centers_le`
on a concrete 4-point dataset in `ℝ²` (`k = 2, n = 4, α = 1`). -/
theorem nonvacuous_main_theorem :
    ∃ (A : OfflineApproxAlg (EuclideanSpace ℝ (Fin 2)) 2 1)
      (x : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧
      (9 / 10 : ℝ≥0∞) ≤
        algMeasure A x (by omega)
          {b | (algOutput x b).Nonempty ∧
            centersCost (streamDataset x) (algOutput x b) ≤
              1358 * 1 * (2 : ℝ) ^ 3 * optKMeansCost 2 (streamDataset x)} ∧
      ∫ b, ((algOutput x b).card : ℝ) ∂(algMeasure A x (by omega)) ≤
        160 * (onlineCenterMeasure 2 (streamDataset x) : ℝ) *
          (2 : ℝ) * Real.log (2 : ℝ) * (Real.log (4 : ℝ) + 1) := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![(i.val : ℝ), (i.val ^ 2 : ℝ)]
  have hx : Function.Injective x := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    simp only [x, Matrix.cons_val_zero] at h0
    exact Fin.ext (by exact_mod_cast h0)
  let A : OfflineApproxAlg (EuclideanSpace ℝ (Fin 2)) 2 1 := exactOfflineAlg (by omega)
  exact ⟨A, x, hx, main_theorem A hx (by omega) (by omega) le_rfl⟩

/-- Non-vacuity witness for `thm_lower_bound` and `lower_bound_asymptotic` on a concrete 17-point
dataset in `ℝ²` (`k = 2, α = 1, 16 < 17 * 1`) together with a concrete globally valid
`1`-approximation online streaming algorithm (`IsAlphaApproxAlg`). -/
theorem nonvacuous_thm_lower_bound :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2)))
      (alg : OnlineClusteringAlg (EuclideanSpace ℝ (Fin 2))),
      16 < (X.card : ℝ) * 1 ∧
      IsAlphaApproxAlg alg 2 1 ∧
      ∃ ord : List (EuclideanSpace ℝ (Fin 2)),
        ord.Nodup ∧ listToFinset ord = X ∧
        (9 / 10 : ℝ) *
          (Nat.floor ((onlineCenterMeasure 2 X : ℝ) /
            ((2 : ℝ) *
              (Nat.ceil (Real.logb 2 ((1 / 2 : ℝ) * Real.sqrt ((X.card : ℝ) * 1))) : ℝ))) : ℝ) ≤
          ∫ ω, ((alg.selectedCenters ω ord).card : ℝ) ∂alg.μ := by
  classical
  let pts : Fin 17 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![(i.val : ℝ), 0]
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    simp only [pts, Matrix.cons_val_zero] at h0
    exact Fin.ext (by exact_mod_cast h0)
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image pts
  have hX_card : X.card = 17 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
  have hbig : 16 < (X.card : ℝ) * 1 := by rw [hX_card]; norm_num
  let alg : OnlineClusteringAlg (EuclideanSpace ℝ (Fin 2)) :=
    { Ω := Unit
      instMeas := ⊤
      μ := Measure.dirac ()
      instProb := Measure.dirac.isProbabilityMeasure
      select := fun _ _ ↦ true
      measurable_select := fun _ ↦ measurable_const }
  have happrox : IsAlphaApproxAlg alg 2 1 := by
    rw [isAlphaApproxAlg_iff]
    intro l hl_ne _
    have hall : ∀ y ∈ listToFinset l, y ∈ alg.selectedCenters () l := by
      intro y hy
      rcases List.mem_iff_getElem.1 ((mem_listToFinset_iff l y).1 hy) with ⟨idx, hidx, rfl⟩
      rw [alg.mem_selectedCenters_iff]
      exact ⟨⟨idx, hidx⟩, rfl, rfl⟩
    have hx0 : l[0]'(List.length_pos_of_ne_nil hl_ne) ∈ listToFinset l :=
      (mem_listToFinset_iff l _).2 (List.getElem_mem _)
    have hcost0 : centersCost (listToFinset l) (alg.selectedCenters () l) = 0 := by
      rw [centersCost_eq_sum]
      apply Finset.sum_eq_zero
      intro y hy
      apply le_antisymm
      · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩ ⟨y, hall y hy, by simp⟩
      · exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
    have hmem : () ∈ {ω : alg.Ω | (alg.selectedCenters ω l).Nonempty ∧
        centersCost (listToFinset l) (alg.selectedCenters ω l) ≤
          1 * optKMeansCost 2 (listToFinset l)} := by
      refine ⟨⟨_, hall _ hx0⟩, ?_⟩
      rw [hcost0, one_mul]
      exact optKMeansCost_nonneg 2 _
    have huniv : {ω : alg.Ω | (alg.selectedCenters ω l).Nonempty ∧
        centersCost (listToFinset l) (alg.selectedCenters ω l) ≤
          1 * optKMeansCost 2 (listToFinset l)} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun ω ↦ by cases ω; exact hmem
    rw [huniv, measure_univ]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  obtain ⟨ord, hnodup, hset, hlb⟩ := thm_lower_bound (by omega : 2 ≤ 2) le_rfl X hbig
  exact ⟨X, alg, hbig, happrox, ord, hnodup, hset, hlb alg happrox⟩

/-- Non-vacuity witness for Lemma `lem_VC` (`vc_openBall_relative_deviation` and
`vc_closedBall_relative_deviation`) on the standard 2D Gaussian measure with `n = 10, δ = 1 / 2`. -/
theorem nonvacuous_vc_ball_relative_deviation :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      productGaussianMeasure (WithLp.toLp 2 ![(0 : ℝ), 0]) (fun _ ↦ 1)
    ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      Measure.pi (fun _ : Fin 10 ↦ μ)
        {S | ∀ (a : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
          (empiricalBallCount S (Metric.ball a r) : ℝ) / (10 : ℝ) ≤
            μ.real (Metric.ball a r) + vcAlpha 2 10 (1 / 2) ^ 2 +
              vcAlpha 2 10 (1 / 2) * Real.sqrt (μ.real (Metric.ball a r))} :=
  vc_openBall_relative_deviation (d := 2) (n := 10) (δ := 1 / 2) (by omega)
    (by norm_num) (by norm_num) _

/-- Non-vacuity witness for Theorem `thm:asp_ratio_bound` (`mixture_oc_bound` and
`gaussian_mixture_oc_bound`) on an equal-weight 2-component Gaussian mixture in `ℝ²` (`n = 4`). -/
theorem nonvacuous_mixture_oc_bound :
    ∃ (w : Convexity.StdSimplex ℝ≥0 (Fin 2))
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → Fin 2 → ℝ≥0),
      ENNReal.ofReal (1 - 2 / (4 : ℝ)) ≤
        jointSampleMeasure 4 w (fun i ↦ productGaussianMeasure (μ i) (v i))
          {ω | (onlineCenterMeasure 2 (sampleSet ω) : ℝ) ≤
            mixOCConst 2 2 1 * (2 : ℝ) ^ 2 * Real.log (4 : ℝ)} := by
  let w : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
      nonneg := zero_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp }
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![(i.val : ℝ), 0]
  let v : Fin 2 → Fin 2 → ℝ≥0 := fun _ _ ↦ 1
  refine ⟨w, μ, v, gaussian_mixture_oc_bound (k := 2) (d := 2) (n := 4)
    (by omega) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) w μ v
    (fun _ _ ↦ one_ne_zero) ?_ ?_⟩
  · intro _; simp [v]
  · intro _
    simp only [v, NNReal.coe_one, mul_one, Fin.prod_univ_two]
    have h2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.two_le_pi]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
    nlinarith [inv_nonneg.2 (Real.sqrt_nonneg (2 * Real.pi))]

end Papers.arxiv_2012_14512
