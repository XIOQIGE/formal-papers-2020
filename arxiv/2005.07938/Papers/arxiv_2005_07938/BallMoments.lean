module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Efficient quantization and weak covering of high dimensional cubes", arXiv:2005.07938,
   https://arxiv.org/abs/2005.07938. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2005_07938.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Coordinate i.i.d. Law, Exact Central Moments, and Normal/Petrov-Edgeworth Approximations

Probabilistic representation of $C_{d, Z, r}$, mutual independence and marginal law of coordinates
under `uniformCubeMeasure d`, exact 1D and $d$-dimensional central moments of
$\lVert U - Z \rVert^2$ for $U$ uniform on $[-1, 1]^d$, and the normal and one-term
Petrov-Edgeworth approximations for $C_{d, Z, r}$ and $C_d(\mathbb{D}_{n, \delta}, r)$, formalizing
Section 3.3 and Appendix D of Jack Noonan and Anatoly Zhigljavsky, *Efficient quantization and weak
covering of high dimensional cubes*, `arXiv:2005.07938` (`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.uniformIntervalMeasure`,
  `Papers.arxiv_2005_07938.map_ofLp_uniformCubeMeasure`,
  `Papers.arxiv_2005_07938.map_coord_uniformCubeMeasure`,
  `Papers.arxiv_2005_07938.iIndepFun_coord_uniformCubeMeasure`.
- `Papers.arxiv_2005_07938.ballCubeFraction_eq_prob_norm_le`,
  `Papers.arxiv_2005_07938.ballCubeFraction_eq_prob_norm_sq_le`,
  `Papers.arxiv_2005_07938.integral_sub_sq_uniformIntervalMeasure`,
  `Papers.arxiv_2005_07938.centralMoment_two_sub_sq_uniformIntervalMeasure`,
  `Papers.arxiv_2005_07938.variance_sub_sq_uniformIntervalMeasure`,
  `Papers.arxiv_2005_07938.centralMoment_three_sub_sq_uniformIntervalMeasure`,
  `Papers.arxiv_2005_07938.ballCubeMean`, `Papers.arxiv_2005_07938.ballCubeVar`,
  `Papers.arxiv_2005_07938.ballCubeThirdMoment`,
  `Papers.arxiv_2005_07938.integral_norm_sub_sq_uniformCubeMeasure`,
  `Papers.arxiv_2005_07938.centralMoment_two_norm_sub_sq_uniformCubeMeasure`,
  `Papers.arxiv_2005_07938.variance_norm_sub_sq_uniformCubeMeasure`,
  `Papers.arxiv_2005_07938.centralMoment_three_norm_sub_sq_uniformCubeMeasure`.
- `Papers.arxiv_2005_07938.ballCubeStdScore`,
  `Papers.arxiv_2005_07938.ballCubeNormalApprox`,
  `Papers.arxiv_2005_07938.ballCubeEdgeworthApprox`,
  `Papers.arxiv_2005_07938.ballCubeEdgeworthApprox_eq_petrov`,
  `Papers.arxiv_2005_07938.halfCubeCoverageEdgeworthApprox`.

## Source correspondence

- Appendix D:
  probabilistic representation, coordinate i.i.d. law, 1D/$d$-dimensional moments,
  `ballCubeStdScore`, `ballCubeNormalApprox`, `ballCubeEdgeworthApprox_eq_petrov`.
- Section 3.3: `ballCubeEdgeworthApprox`,
  `halfCubeCoverageEdgeworthApprox`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2005_07938

/-! ### 1. Probabilistic Representation, Coordinate i.i.d. Law, and Exact Moments -/

/-- Probabilistic representation $C_{d, z, r} = \mathbb{P}(\lVert U - z \rVert \le r)$ for $U$
uniform on $[-1, 1]^d$. -/
theorem ballCubeFraction_eq_prob_norm_le {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeFraction z r = (uniformCubeMeasure d).real {u | ‖u - z‖ ≤ r} := by
  rw [ballCubeFraction_def, uniformCubeMeasure_real_apply, show Metric.closedBall z r =
    {u | ‖u - z‖ ≤ r} from by ext u; simp [Metric.mem_closedBall, dist_eq_norm]]

/-- For $r \ge 0$, $C_{d, z, r} = \mathbb{P}(\sum_{j} (u_j - z_j)^2 \le r^2)$ for $U$ uniform on
$[-1, 1]^d$. -/
theorem ballCubeFraction_eq_prob_norm_sq_le {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    ballCubeFraction z r =
      (uniformCubeMeasure d).real {u | ∑ j : Fin d, (u.ofLp j - z.ofLp j) ^ 2 ≤ r ^ 2} := by
  rw [ballCubeFraction_eq_prob_norm_le]; congr 1; ext u; simp only [Set.mem_ofPred_eq]
  rw [show ∑ j : Fin d, (u.ofLp j - z.ofLp j) ^ 2 = ‖u - z‖ ^ 2 from by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]]
  exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ (sq_le_sq₀ (norm_nonneg _) hr).mp h⟩

/-- Normalized uniform probability measure $(2)^{-1} \, \mathrm{vol}|_{[-1, 1]}$ on $[-1, 1]$. -/
noncomputable def uniformIntervalMeasure : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal 2)⁻¹ • MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)
lemma uniformIntervalMeasure_def : uniformIntervalMeasure =
    (ENNReal.ofReal 2)⁻¹ • MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1) := by rfl

/-- Explicit scalar form of `uniformIntervalMeasure` using `(2 : ℝ≥0∞)⁻¹`. -/
theorem uniformIntervalMeasure_eq_inv_two_smul :
    uniformIntervalMeasure = (2 : ℝ≥0∞)⁻¹ • MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  rw [uniformIntervalMeasure_def]; norm_num

/-- The normalized uniform measure on $[-1, 1]$ is a probability measure. -/
instance instIsProbabilityMeasureUniformIntervalMeasure :
    MeasureTheory.IsProbabilityMeasure uniformIntervalMeasure where
  measure_univ := by
    rw [uniformIntervalMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num [ENNReal.inv_mul_cancel]

/-- Expectation under `uniformIntervalMeasure` equals $\frac{1}{2} \int_{-1}^1 f(u) \, du$. -/
theorem integral_uniformIntervalMeasure (f : ℝ → ℝ) :
    ∫ u, f u ∂uniformIntervalMeasure = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, f u := by
  rw [uniformIntervalMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal zero_le_two, one_div, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Pushing `uniformCubeMeasure d` forward along `WithLp.ofLp` yields the $d$-fold product of
`uniformIntervalMeasure`. -/
theorem map_ofLp_uniformCubeMeasure (d : ℕ) :
    (uniformCubeMeasure d).map (@WithLp.ofLp 2 (Fin d → ℝ)) =
      MeasureTheory.Measure.pi (fun _ : Fin d ↦ uniformIntervalMeasure) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (PiLp.volume_preserving_ofLp (Fin d)).measurable (MeasurableSet.univ_pi hs),
    uniformCubeMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_symmCube d),
    show (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi s ∩ symmCube d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun i ↦ s i ∩ Set.Icc (-1 : ℝ) 1) from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, mem_symmCube_iff]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun i ↦ (hs i).inter measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp_rw [uniformIntervalMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply (hs _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.inv_pow, ← ENNReal.ofReal_pow zero_le_two]

/-- Every coordinate projection `fun u ↦ u.ofLp j` under `uniformCubeMeasure d` has marginal
`uniformIntervalMeasure`. -/
theorem map_coord_uniformCubeMeasure {d : ℕ} (j : Fin d) :
    (uniformCubeMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j) =
      uniformIntervalMeasure := by
  rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j) =
      Function.eval j ∘ (@WithLp.ofLp 2 (Fin d → ℝ)) from rfl,
    ← Measure.map_map (measurable_pi_apply j) (PiLp.volume_preserving_ofLp (Fin d)).measurable,
    map_ofLp_uniformCubeMeasure,
    (measurePreserving_eval (fun _ : Fin d ↦ uniformIntervalMeasure) j).map_eq]

/-- Coordinate projections `fun j u ↦ u.ofLp j` are mutually independent under
`uniformCubeMeasure d`. -/
theorem iIndepFun_coord_uniformCubeMeasure (d : ℕ) :
    ProbabilityTheory.iIndepFun (fun (j : Fin d) (u : EuclideanSpace ℝ (Fin d)) ↦ u.ofLp j)
      (uniformCubeMeasure d) := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.aemeasurable]
  simp_rw [map_coord_uniformCubeMeasure]; exact map_ofLp_uniformCubeMeasure d

/-- Any two coordinate projections under `uniformCubeMeasure d` are identically distributed. -/
theorem identDistrib_coord_uniformCubeMeasure {d : ℕ} (j k : Fin d) :
    ProbabilityTheory.IdentDistrib (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp k)
      (uniformCubeMeasure d) (uniformCubeMeasure d) :=
  ⟨(PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.aemeasurable,
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.aemeasurable,
    (map_coord_uniformCubeMeasure j).trans (map_coord_uniformCubeMeasure k).symm⟩

/-- Every continuous function on $\mathbb{R}$ is integrable under `uniformIntervalMeasure`. -/
theorem integrable_uniformIntervalMeasure_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f uniformIntervalMeasure :=
  uniformIntervalMeasure_def ▸ (hf.continuousOn.integrableOn_Icc).integrable.smul_measure
    (ENNReal.inv_ne_top.mpr (by positivity))

private lemma memLp_uniformCubeMeasure_of_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (uniformCubeMeasure d) := by
  obtain ⟨M, hM⟩ := (isCompact_symmCube d).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  rw [ae_iff, uniformCubeMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_symmCube d),
    show {x | ¬‖f x‖ ≤ M} ∩ symmCube d = ∅ from
      Set.eq_empty_of_forall_notMem fun x ⟨h1, h2⟩ ↦ h1 (hM x h2), measure_empty, mul_zero]

/-- Every continuous function on $\mathbb{R}^d$ is integrable under `uniformCubeMeasure d`. -/
theorem integrable_uniformCubeMeasure_of_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f (uniformCubeMeasure d) :=
  (memLp_uniformCubeMeasure_of_continuous hf 1).integrable le_rfl

private lemma integral_pow_uniformIntervalMeasure (k : ℕ) :
    ∫ u : ℝ, u ^ k ∂uniformIntervalMeasure = (1 - (-1 : ℝ) ^ (k + 1)) / (2 * ((k : ℝ) + 1)) := by
  rw [integral_uniformIntervalMeasure, integral_pow, one_pow]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

private lemma integral_poly6_uniformIntervalMeasure (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ∫ u : ℝ, (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5 + c₆ * u ^ 6)
        ∂uniformIntervalMeasure = c₀ + c₂ / 3 + c₄ / 5 + c₆ / 7 := by
  let coeff : Fin 7 → ℝ := ![c₀, c₁, c₂, c₃, c₄, c₅, c₆]
  rw [show (fun u : ℝ ↦ c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + c₄ * u ^ 4 + c₅ * u ^ 5 +
      c₆ * u ^ 6) = fun u : ℝ ↦ ∑ k : Fin 7, coeff k * u ^ k.val from
      funext fun u ↦ by simp [Fin.sum_univ_seven, coeff],
    integral_finsetSum Finset.univ fun k _ ↦
      (integrable_uniformIntervalMeasure_of_continuous (continuous_pow k.val)).const_mul _]
  simp only [integral_const_mul, integral_pow_uniformIntervalMeasure, Fin.sum_univ_seven, coeff]
  norm_num; ring

/-- First moment $\mathbb{E}[(u - z)^2] = z^2 + \frac{1}{3}$ for $u \sim \mathrm{Unif}([-1, 1])$.
-/
theorem integral_sub_sq_uniformIntervalMeasure (z : ℝ) :
    ∫ u : ℝ, (u - z) ^ 2 ∂uniformIntervalMeasure = z ^ 2 + 1 / 3 := by
  rw [show (fun u : ℝ ↦ (u - z) ^ 2) = fun u : ℝ ↦ z ^ 2 + (-2 * z) * u + 1 * u ^ 2 +
      0 * u ^ 3 + 0 * u ^ 4 + 0 * u ^ 5 + 0 * u ^ 6 from by ext u; ring,
    integral_poly6_uniformIntervalMeasure]; ring

/-- Second central moment $\mathbb{E}[((u - z)^2 - (z^2 + \frac{1}{3}))^2] =
\frac{4}{3}(z^2 + \frac{1}{15})$ for $u \sim \mathrm{Unif}([-1, 1])$. -/
theorem centralMoment_two_sub_sq_uniformIntervalMeasure (z : ℝ) :
    ∫ u : ℝ, ((u - z) ^ 2 - (z ^ 2 + 1 / 3)) ^ 2 ∂uniformIntervalMeasure =
      (4 / 3) * (z ^ 2 + 1 / 15) := by
  rw [show (fun u : ℝ ↦ ((u - z) ^ 2 - (z ^ 2 + 1 / 3)) ^ 2) = fun u : ℝ ↦ (1 / 9 : ℝ) +
      (4 / 3 * z) * u + (4 * z ^ 2 - 2 / 3) * u ^ 2 + (-4 * z) * u ^ 3 + 1 * u ^ 4 + 0 * u ^ 5 +
      0 * u ^ 6 from by ext u; ring, integral_poly6_uniformIntervalMeasure]; ring

/-- Variance $\mathrm{var}((u - z)^2) = \frac{4}{3}(z^2 + \frac{1}{15})$ for
$u \sim \mathrm{Unif}([-1, 1])$. -/
theorem variance_sub_sq_uniformIntervalMeasure (z : ℝ) :
    ProbabilityTheory.variance (fun u : ℝ ↦ (u - z) ^ 2) uniformIntervalMeasure =
      (4 / 3) * (z ^ 2 + 1 / 15) := by
  rw [ProbabilityTheory.variance_eq_integral (X := fun u : ℝ ↦ (u - z) ^ 2)
    ((continuous_id.sub continuous_const).pow 2).measurable.aemeasurable,
    integral_sub_sq_uniformIntervalMeasure, centralMoment_two_sub_sq_uniformIntervalMeasure]

/-- Third central moment $\mathbb{E}[((u - z)^2 - (z^2 + \frac{1}{3}))^3] =
\frac{16}{15}(z^2 + \frac{1}{63})$ for $u \sim \mathrm{Unif}([-1, 1])$. -/
theorem centralMoment_three_sub_sq_uniformIntervalMeasure (z : ℝ) :
    ∫ u : ℝ, ((u - z) ^ 2 - (z ^ 2 + 1 / 3)) ^ 3 ∂uniformIntervalMeasure =
      (16 / 15) * (z ^ 2 + 1 / 63) := by
  rw [show (fun u : ℝ ↦ ((u - z) ^ 2 - (z ^ 2 + 1 / 3)) ^ 3) = fun u : ℝ ↦ (-1 / 27 : ℝ) +
      (-2 / 3 * z) * u + (1 / 3 - 4 * z ^ 2) * u ^ 2 + (4 * z - 8 * z ^ 3) * u ^ 3 +
      (12 * z ^ 2 - 1) * u ^ 4 + (-6 * z) * u ^ 5 + 1 * u ^ 6 from by ext u; ring,
    integral_poly6_uniformIntervalMeasure]; ring

/-- Mean $\mu_{d, z} = \lVert z \rVert^2 + d / 3$ of $\lVert U - z \rVert^2$ for $U$ uniform on
$[-1, 1]^d$. -/
noncomputable def ballCubeMean {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ℝ := ‖z‖ ^ 2 + (d : ℝ) / 3
lemma ballCubeMean_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ballCubeMean z = ‖z‖ ^ 2 + (d : ℝ) / 3 := by rfl

/-- Variance $\sigma_{d, z}^2 = \frac{4}{3} (\lVert z \rVert^2 + d / 15)$ of
$\lVert U - z \rVert^2$ for $U$ uniform on $[-1, 1]^d$. -/
noncomputable def ballCubeVar {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 / 3) * (‖z‖ ^ 2 + (d : ℝ) / 15)
lemma ballCubeVar_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ballCubeVar z = (4 / 3) * (‖z‖ ^ 2 + (d : ℝ) / 15) := by rfl

/-- Strict positivity of `ballCubeVar z` in positive dimension $d \ge 1$. -/
theorem ballCubeVar_pos {d : ℕ} (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    0 < ballCubeVar z := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [ballCubeVar_def]; positivity

/-- Third central moment $\mu_{d, z}^{(3)} = \frac{16}{15} (\lVert z \rVert^2 + d / 63)$ of
$\lVert U - z \rVert^2$ for $U$ uniform on $[-1, 1]^d$. -/
noncomputable def ballCubeThirdMoment {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (16 / 15) * (‖z‖ ^ 2 + (d : ℝ) / 63)
lemma ballCubeThirdMoment_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ballCubeThirdMoment z = (16 / 15) * (‖z‖ ^ 2 + (d : ℝ) / 63) := by rfl

private lemma norm_sub_sq_eq_sum {d : ℕ} (u z : EuclideanSpace ℝ (Fin d)) :
    ‖u - z‖ ^ 2 = ∑ j : Fin d, (u.ofLp j - z.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_sum {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 = ∑ j : Fin d, (z.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Expectation of a continuous function of the $j$-th coordinate under `uniformCubeMeasure d`
reduces to `uniformIntervalMeasure`. -/
theorem integral_coord_comp_uniformCubeMeasure {d : ℕ} (j : Fin d) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u : EuclideanSpace ℝ (Fin d), g (u.ofLp j) ∂(uniformCubeMeasure d) =
      ∫ t : ℝ, g t ∂uniformIntervalMeasure := by
  have hm : AEMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp j) (uniformCubeMeasure d) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.aemeasurable
  rw [← integral_map hm hg.aestronglyMeasurable, map_coord_uniformCubeMeasure j]

/-- Exact expectation $\mathbb{E}[\lVert U - z \rVert^2] = \lVert z \rVert^2 + d / 3$ for $U$
uniform on $[-1, 1]^d$. -/
theorem integral_norm_sub_sq_uniformCubeMeasure {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ∫ u, ‖u - z‖ ^ 2 ∂(uniformCubeMeasure d) = ballCubeMean z := by
  simp_rw [norm_sub_sq_eq_sum]
  rw [integral_finsetSum (f := fun j (u : EuclideanSpace ℝ (Fin d)) ↦ (u.ofLp j - z.ofLp j) ^ 2)
    Finset.univ fun j _ ↦ integrable_uniformCubeMeasure_of_continuous (by fun_prop)]
  simp_rw [fun j ↦ integral_coord_comp_uniformCubeMeasure j
      (g := fun t ↦ (t - z.ofLp j) ^ 2) (by fun_prop),
    integral_sub_sq_uniformIntervalMeasure, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← norm_sq_eq_sum, ballCubeMean_def]; ring

private lemma norm_sub_sq_sub_mean_eq_sum {d : ℕ} (u z : EuclideanSpace ℝ (Fin d)) :
    ‖u - z‖ ^ 2 - ballCubeMean z =
      ∑ j : Fin d, ((u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) := by
  rw [norm_sub_sq_eq_sum, ballCubeMean_def, norm_sq_eq_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma iIndepFun_centeredCoordSq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.iIndepFun (fun (j : Fin d) (u : EuclideanSpace ℝ (Fin d)) ↦
        (u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) (uniformCubeMeasure d) :=
  (iIndepFun_coord_uniformCubeMeasure d).comp
    (fun j t ↦ (t - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3))
    (fun _ ↦ ((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const).measurable)

/-- Every centered squared-coordinate deviation $(u_j - z_j)^2 - (z_j^2 + 1/3)$ has expectation
zero under `uniformCubeMeasure d`. -/
theorem integral_centeredCoordSq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∫ u, ((u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) ∂(uniformCubeMeasure d) = 0 := by
  rw [integral_coord_comp_uniformCubeMeasure j
    (g := fun t ↦ (t - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3))
    (by fun_prop), integral_sub (integrable_uniformIntervalMeasure_of_continuous (by fun_prop))
    (integrable_const _), integral_sub_sq_uniformIntervalMeasure, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]

/-- Second central moment $\mathbb{E}[(\lVert U - z \rVert^2 - \mu_{d, z})^2] =
\frac{4}{3}(\lVert z \rVert^2 + d / 15)$ for $U$ uniform on $[-1, 1]^d$. -/
theorem centralMoment_two_norm_sub_sq_uniformCubeMeasure {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ u, (‖u - z‖ ^ 2 - ballCubeMean z) ^ 2 ∂(uniformCubeMeasure d) = ballCubeVar z := by
  let X : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j u ↦ (u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)
  have hX_cont : ∀ j : Fin d, Continuous (X j) := fun j ↦ by dsimp [X]; fun_prop
  have hsum_var : ProbabilityTheory.variance (∑ j : Fin d, X j) (uniformCubeMeasure d) =
      ∑ j : Fin d, ProbabilityTheory.variance (X j) (uniformCubeMeasure d) :=
    ProbabilityTheory.IndepFun.variance_sum
      (fun j _ ↦ memLp_uniformCubeMeasure_of_continuous (hX_cont j) 2)
      (fun i _ j _ hij ↦ (iIndepFun_centeredCoordSq z).indepFun hij)
  have hS_eq : (∑ j : Fin d, X j) = fun u ↦ ∑ j : Fin d, X j u := funext fun u ↦ by simp
  have hS_cont : Continuous (∑ j : Fin d, X j) := by rw [hS_eq]; fun_prop
  have hsum_mean : ∫ u, (∑ j : Fin d, X j u) ∂(uniformCubeMeasure d) = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_uniformCubeMeasure_of_continuous (hX_cont j)]
    exact Finset.sum_eq_zero fun j _ ↦ integral_centeredCoordSq z j
  have hvar_lhs : ProbabilityTheory.variance (∑ j : Fin d, X j) (uniformCubeMeasure d) =
      ∫ u, (‖u - z‖ ^ 2 - ballCubeMean z) ^ 2 ∂(uniformCubeMeasure d) := by
    rw [ProbabilityTheory.variance_eq_integral hS_cont.measurable.aemeasurable, hS_eq]
    simp only [hsum_mean, sub_zero]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp [X]; rw [← norm_sub_sq_sub_mean_eq_sum])
  have hvar_term : ∀ j : Fin d, ProbabilityTheory.variance (X j) (uniformCubeMeasure d) =
      (4 / 3) * ((z.ofLp j) ^ 2 + 1 / 15) := fun j ↦ by
    rw [ProbabilityTheory.variance_eq_integral (hX_cont j).measurable.aemeasurable,
      integral_centeredCoordSq z j]; simp_rw [sub_zero]
    rw [integral_coord_comp_uniformCubeMeasure j
      (g := fun t ↦ ((t - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) ^ 2)
      (by fun_prop)]
    exact centralMoment_two_sub_sq_uniformIntervalMeasure (z.ofLp j)
  rw [← hvar_lhs, hsum_var]
  simp_rw [hvar_term, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← norm_sq_eq_sum, ballCubeVar_def]; ring

/-- Variance $\mathrm{var}(\lVert U - z \rVert^2) = \frac{4}{3}(\lVert z \rVert^2 + d / 15)$ for
$U$ uniform on $[-1, 1]^d$. -/
theorem variance_norm_sub_sq_uniformCubeMeasure {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.variance (fun u ↦ ‖u - z‖ ^ 2) (uniformCubeMeasure d) = ballCubeVar z := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop :
      Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u - z‖ ^ 2)).measurable.aemeasurable,
    integral_norm_sub_sq_uniformCubeMeasure, centralMoment_two_norm_sub_sq_uniformCubeMeasure]

/-- Third central moment $\mathbb{E}[(\lVert U - z \rVert^2 - \mu_{d, z})^3] =
\frac{16}{15}(\lVert z \rVert^2 + d / 63)$ for $U$ uniform on $[-1, 1]^d$. -/
theorem centralMoment_three_norm_sub_sq_uniformCubeMeasure {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ u, (‖u - z‖ ^ 2 - ballCubeMean z) ^ 3 ∂(uniformCubeMeasure d) =
      ballCubeThirdMoment z := by
  let P := uniformCubeMeasure d
  let X : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j u ↦ (u.ofLp j - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)
  have hX_cont : ∀ j : Fin d, Continuous (X j) := fun j ↦ by dsimp [X]; fun_prop
  have hadd : ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f → Continuous g →
      ∫ u, (f u + g u) ∂P = (∫ u, f u ∂P) + ∫ u, g u ∂P := fun hf hg ↦
    integral_add (integrable_uniformCubeMeasure_of_continuous hf)
      (integrable_uniformCubeMeasure_of_continuous hg)
  have hsum_cube : ∀ s : Finset (Fin d),
      ∫ u, (∑ j ∈ s, X j u) ^ 3 ∂P = ∑ j ∈ s, ∫ u, X j u ^ 3 ∂P := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      let S : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ j ∈ s, X j u
      have hS_cont : Continuous S := by dsimp [S]; fun_prop
      have hS_mean : ∫ u, S u ∂P = 0 := by
        dsimp only [S]
        rw [integral_finsetSum s fun j _ ↦ integrable_uniformCubeMeasure_of_continuous (hX_cont j)]
        exact Finset.sum_eq_zero fun j _ ↦ integral_centeredCoordSq z j
      have hind_Si : IndepFun S (X i) P := by
        have h := (iIndepFun_centeredCoordSq z).indepFun_finsetSum_of_notMem
          (fun j ↦ (hX_cont j).measurable) hi
        convert h using 1; ext u; simp only [S, Finset.sum_apply]; rfl
      have hcross1 : ∫ u, X i u ^ 2 * S u ∂P = 0 := by
        have hind1 : IndepFun (fun u ↦ X i u ^ 2) S P :=
          hind_Si.symm.comp (continuous_pow 2).measurable measurable_id
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind1
          ((hX_cont i).pow 2).aestronglyMeasurable hS_cont.aestronglyMeasurable]
        change (∫ u, X i u ^ 2 ∂P) * (∫ u, S u ∂P) = 0; rw [hS_mean, mul_zero]
      have hcross2 : ∫ u, X i u * S u ^ 2 ∂P = 0 := by
        have hind2 : IndepFun (X i) (fun u ↦ S u ^ 2) P :=
          hind_Si.symm.comp measurable_id (continuous_pow 2).measurable
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind2
          (hX_cont i).aestronglyMeasurable (hS_cont.pow 2).aestronglyMeasurable]
        change (∫ u, X i u ∂P) * (∫ u, S u ^ 2 ∂P) = 0; rw [integral_centeredCoordSq z i, zero_mul]
      rw [show (fun u ↦ (∑ j ∈ insert i s, X j u) ^ 3) =
          fun u ↦ ((X i u ^ 3 + 3 * (X i u ^ 2 * S u)) + 3 * (X i u * S u ^ 2)) + S u ^ 3 from
          funext fun u ↦ by rw [Finset.sum_insert hi]; change (X i u + S u) ^ 3 = _; ring,
        hadd (by fun_prop) (by fun_prop), hadd (by fun_prop) (by fun_prop),
        hadd (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
        hcross1, hcross2, mul_zero, add_zero, add_zero, Finset.sum_insert hi, ih]
  have hterm : ∀ j : Fin d, ∫ u, X j u ^ 3 ∂P = (16 / 15) * ((z.ofLp j) ^ 2 + 1 / 63) :=
    fun j ↦ by
      rw [integral_coord_comp_uniformCubeMeasure j (g := fun t ↦
        ((t - z.ofLp j) ^ 2 - ((z.ofLp j) ^ 2 + 1 / 3)) ^ 3) (by fun_prop)]
      exact centralMoment_three_sub_sq_uniformIntervalMeasure (z.ofLp j)
  rw [show (fun u ↦ (‖u - z‖ ^ 2 - ballCubeMean z) ^ 3) = fun u ↦ (∑ j : Fin d, X j u) ^ 3 from
    funext fun u ↦ by rw [norm_sub_sq_sub_mean_eq_sum], hsum_cube Finset.univ]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← norm_sq_eq_sum, ballCubeThirdMoment_def]; ring

/-! ### 2. Normal and Petrov-Edgeworth Approximations -/

/-- Standardized score $t_{d, z, r} = \frac{\sqrt{3} (r^2 - \lVert z \rVert^2 - d / 3)}
{2 \sqrt{\lVert z \rVert^2 + d / 15}}$ for the normal and Edgeworth approximations. -/
noncomputable def ballCubeStdScore {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  √3 * (r ^ 2 - ‖z‖ ^ 2 - (d : ℝ) / 3) / (2 * √(‖z‖ ^ 2 + (d : ℝ) / 15))
lemma ballCubeStdScore_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeStdScore z r =
      √3 * (r ^ 2 - ‖z‖ ^ 2 - (d : ℝ) / 3) / (2 * √(‖z‖ ^ 2 + (d : ℝ) / 15)) := by rfl

/-- In positive dimension $d \ge 1$, `ballCubeStdScore z r` equals
$(r^2 - \mu_{d, z}) / \sqrt{\sigma_{d, z}^2}$. -/
theorem ballCubeStdScore_eq_div_sqrt_ballCubeVar {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeStdScore z r = (r ^ 2 - ballCubeMean z) / √(ballCubeVar z) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ne : √(‖z‖ ^ 2 + (d : ℝ) / 15) ≠ 0 := by positivity
  have hsqrt3_ne : (√3 : ℝ) ≠ 0 := by positivity
  rw [ballCubeStdScore_def, ballCubeMean_def, ballCubeVar_def,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3), show √(4 / 3 : ℝ) = 2 / √3 by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  field_simp [hsqrt_ne, hsqrt3_ne]; ring

/-- Normal approximation $\Phi(t_{d, z, r})$ for $C_{d, z, r}$. -/
noncomputable def ballCubeNormalApprox {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (ballCubeStdScore z r)
lemma ballCubeNormalApprox_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeNormalApprox z r =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (ballCubeStdScore z r) := by rfl

/-- One-term Petrov-Edgeworth approximation for $C_{d, z, r}$. -/
noncomputable def ballCubeEdgeworthApprox {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  let t := ballCubeStdScore z r
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t +
    (‖z‖ ^ 2 + (d : ℝ) / 63) / (5 * √3 * (‖z‖ ^ 2 + (d : ℝ) / 15) ^ ((3 : ℝ) / 2)) *
      (1 - t ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 t
lemma ballCubeEdgeworthApprox_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeEdgeworthApprox z r =
      let t := ballCubeStdScore z r
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t +
        (‖z‖ ^ 2 + (d : ℝ) / 63) / (5 * √3 * (‖z‖ ^ 2 + (d : ℝ) / 15) ^ ((3 : ℝ) / 2)) *
          (1 - t ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 t := by rfl

/-- In positive dimension $d \ge 1$, `ballCubeEdgeworthApprox z r` matches Petrov's first-term
Edgeworth expansion $\Phi(t) + \frac{\mu_{d, z}^{(3)}}{6 (\sigma_{d, z}^2)^{3/2}} (1 - t^2)
\varphi(t)$. -/
theorem ballCubeEdgeworthApprox_eq_petrov {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCubeEdgeworthApprox z r =
      let t := ballCubeStdScore z r
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t +
        (ballCubeThirdMoment z / (6 * (ballCubeVar z) ^ ((3 : ℝ) / 2))) *
          (1 - t ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set A : ℝ := ‖z‖ ^ 2 + (d : ℝ) / 15
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_ne : A ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
  have hsqrt3_ne : (√3 : ℝ) ≠ 0 := by positivity
  have h43 : ((4 / 3 : ℝ)) ^ ((3 : ℝ) / 2) = 8 / (3 * √3) := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring
  have hconst : (16 / 15 : ℝ) / (6 * (8 / (3 * √3))) = (5 * √3)⁻¹ := by
    have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt3_ne]; nlinarith [hsq3]
  rw [ballCubeEdgeworthApprox_def, ballCubeThirdMoment_def, ballCubeVar_def]
  dsimp only; rw [Real.mul_rpow (by norm_num) hA_pos.le, h43]; congr 1
  rw [show (16 / 15 * (‖z‖ ^ 2 + (d : ℝ) / 63)) / (6 * (8 / (3 * √3) * A ^ ((3 : ℝ) / 2))) =
      ((16 / 15 : ℝ) / (6 * (8 / (3 * √3)))) * ((‖z‖ ^ 2 + (d : ℝ) / 63) / A ^ ((3 : ℝ) / 2)) by
        field_simp [hA_ne, hsqrt3_ne], hconst]; ring

/-- Edgeworth approximation for $C_d(\mathbb{D}_{n, \delta}, r)$ obtained by substituting
`ballCubeEdgeworthApprox` into the three regimes $r \le \delta$, $\delta < r \le 1 + \delta$, and
$1 + \delta < r$. -/
noncomputable def halfCubeCoverageEdgeworthApprox (d : ℕ) (δ r : ℝ) : ℝ :=
  let main := ballCubeEdgeworthApprox (constVec d (2 * δ - 1)) (2 * r)
  let integrand (t : ℝ) : ℝ :=
    ballCubeEdgeworthApprox (constVec (d - 1) ((2 * δ - 1 - t) / (1 - t)))
      (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ (d - 1)
  if r ≤ δ then (1 / 2 : ℝ) * main
  else if r ≤ 1 + δ then (1 / 2 : ℝ) * (main + (d : ℝ) * ∫ t in (0 : ℝ)..(r - δ), integrand t)
  else (1 / 2 : ℝ) * (main + (d : ℝ) * ∫ t in (0 : ℝ)..1, integrand t)
lemma halfCubeCoverageEdgeworthApprox_def (d : ℕ) (δ r : ℝ) :
    halfCubeCoverageEdgeworthApprox d δ r =
      let main := ballCubeEdgeworthApprox (constVec d (2 * δ - 1)) (2 * r)
      let integrand (t : ℝ) : ℝ :=
        ballCubeEdgeworthApprox (constVec (d - 1) ((2 * δ - 1 - t) / (1 - t)))
          (2 * √(r ^ 2 - (t + δ) ^ 2) / (1 - t)) * (1 - t) ^ (d - 1)
      if r ≤ δ then (1 / 2 : ℝ) * main
      else if r ≤ 1 + δ then (1 / 2 : ℝ) * (main + (d : ℝ) * ∫ t in (0 : ℝ)..(r - δ), integrand t)
      else (1 / 2 : ℝ) * (main + (d : ℝ) * ∫ t in (0 : ℝ)..1, integrand t) := by rfl

end Papers.arxiv_2005_07938
end
