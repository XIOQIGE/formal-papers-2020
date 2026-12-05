module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Cosentino, Randall Balestriero,
   Yanis Bahroun, Anirvan Sengupta, Richard Baraniuk, Behnaam Aazhang, "Interpretable Image
   Clustering via Diffeomorphism-Aware K-Means", arXiv:2012.09743 (v1),
   https://arxiv.org/abs/2012.09743. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09743.SimilarityInvariance
public import PaperLib.Optimization.Combinatorial.Hungarian
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Fréchet Centroid Updates, DI $K$-Means Descent, and Unsupervised Clustering Accuracy

Formalizes centroid optimization, alternating-minimization Lloyd descent, TPS parameter-dimension
and asymptotic complexity bounds, and Hungarian clustering accuracy for Cosentino et al.,
*"Interpretable Image Clustering via Diffeomorphism-Aware K-Means"* (`arXiv:2012.09743v1`), proved
under standard Lean axioms.

## Source correspondence & formalization notes (`arXiv:2012.09743v1`)
- `cvpr.tex` Sec. 3.1 (Eqs. (2)–(3)): `deformationSqDist`,
  `IsUnitSphereCentroids`, `diPartitionDistortion`, `diPartitionDistortion_voronoiCluster_le`.
- `cvpr.tex` Sec. 3.2 (Proposition 1, Eq. (4), Algorithms 1 & 2) & `appendix.tex:42-59`
  (Sec. 7.2, Eq. (7)): `alignedSample`,
  `alignedClusterMean`, `alignedClusterObjective`, `centroidLagrangian`,
  `hasFDerivAt_centroidLagrangian`, `sphericalAlignedCentroid`,
  `sphericalAlignedCentroid_optimality`, `diJointDistortion`, `unconstrainedCentroidUpdate`,
  `sphericalCentroidUpdate`, `diUnconstrainedStep`, `diSphericalStep`,
  `antitone_diJointDistortion_unconstrained_iterate`,
  `antitone_diJointDistortion_spherical_iterate`.
- `cvpr.tex:516-525` (Sec. 3.3) & `cvpr.tex:827-837` (Sec. 4.1, Eq. (5)): `diModelParamCount`,
  `finrank_tpsFlatParamTable`, `finrank_tpsLandmarkTable`, `card_tpsSaddleIndex`,
  `tpsSingleEvalCost`, `tpsPrecomputedEvalCost`, `diEpochCost`, `diPrecomputedEpochCost`,
  `isBigO_tps_and_diEpochCost`, `confusionCount`, `clusteringAccuracy`,
  `clusteringAccuracy_eq_one_iff`, `exists_optimal_hungarian_clusteringAccuracy`.
- **Formalization Notes**: (1) on `‖μ_k‖ = 1` (Proposition 1, Eq. (4)), `μ_k^* = c · m_k`
  needs `c > 0`, `m_k ≠ 0` (`errata_negative_proportionality_maximizes`,
  `errata_zero_aligned_mean_nonunique_on_sphere`); (2) in `appendix.tex:56`
  (Sec. 7.2, Eq. (7)), cross-term is `- 2 ∑`, not `+ 2 ∑`
  (`errata_lagrangian_grad_sign_counterexample`).
-/

@[expose] public section
namespace Papers.arxiv_2012_09743
open ProbabilityTheory Optimization
open scoped RealInnerProductSpace

/-! ### Section 1: DI $K$-Means Partition Distortion Objective -/
section DistortionObjective
variable {E P : Type*} [NormedAddCommGroup E]
/-- Predicate asserting that every centroid $\mu_k$ lies on `Metric.sphere 0 1`. -/
def IsUnitSphereCentroids {κ : Type*} (μ : κ → E) : Prop := ∀ k : κ, μ k ∈ Metric.sphere (0 : E) 1
lemma isUnitSphereCentroids_def {κ} (μ : κ → E) :
    IsUnitSphereCentroids μ = ∀ k, μ k ∈ Metric.sphere (0 : E) 1 := rfl
@[simp] lemma isUnitSphereCentroids_iff {κ} (μ : κ → E) :
    IsUnitSphereCentroids μ ↔ ∀ k, μ k ∈ Metric.sphere (0 : E) 1 := Iff.rfl
section WithDeformation
variable (Φ : E → P → E)
/-- Finite-set DI $K$-means partition distortion $\sum_{k=1}^{K} \sum_{x \in C_k} d(x, \mu_k)$
built on the squared deformation similarity `deformationSqDist Φ`. -/
noncomputable def diPartitionDistortion (K : ℕ) (C : Fin K → Finset E) (μ : Fin K → E) : ℝ :=
  genCVTEnergy (deformationSqDist Φ) Finset.univ C μ
lemma diPartitionDistortion_def (K : ℕ) : diPartitionDistortion Φ K =
    fun C μ ↦ genCVTEnergy (deformationSqDist Φ) Finset.univ C μ := rfl
@[simp] lemma diPartitionDistortion_apply (K : ℕ) (C : Fin K → Finset E) (μ : Fin K → E) :
    diPartitionDistortion Φ K C μ = genCVTEnergy (deformationSqDist Φ) Finset.univ C μ := rfl
/-- Explicit double-sum expansion of `diPartitionDistortion`. -/
theorem diPartitionDistortion_eq_sum (K : ℕ) (C : Fin K → Finset E) (μ : Fin K → E) :
    diPartitionDistortion Φ K C μ = ∑ k : Fin K, ∑ x ∈ C k, deformationSqDist Φ x (μ k) := by
  simp [genCVTEnergy_apply, genClusterLoss_apply]
/-- Nearest-centroid Voronoi assignment minimizes `diPartitionDistortion` over all partitions. -/
theorem diPartitionDistortion_voronoiCluster_le [DecidableEq E] {K : ℕ} [NeZero K] {S : Finset E}
    {C : Fin K → Finset E} (hC : IsClusterPartition S Finset.univ C) (μ : Fin K → E) :
    IsClusterPartition S Finset.univ (voronoiCluster S (genVoronoiAssign (deformationSqDist Φ) μ)) ∧
      diPartitionDistortion Φ K (voronoiCluster S (genVoronoiAssign (deformationSqDist Φ) μ)) μ ≤
        diPartitionDistortion Φ K C μ :=
  ⟨isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _,
    genCVTEnergy_voronoi_le hC (fun _ _ ↦ Finset.mem_univ _) fun x _ k _ ↦
      isInGenVoronoiCell_genVoronoiAssign (deformationSqDist Φ) μ x k⟩
end WithDeformation
end DistortionObjective
/-! ### Section 2: Unconstrained & Spherical Centroid Updates, Gradient, and Errata Witnesses -/
section CentroidUpdates
variable {E P ι : Type*}
section SampleMap
variable (Φ : E → P → E) (x : ι → E) (νStar : ι → P)
/-- Deformed sample vector $\Phi(x_i, \nu^*_i)$ aligned to a cluster centroid. -/
def alignedSample (i : ι) : E := Φ (x i) (νStar i)
lemma alignedSample_def : alignedSample Φ x νStar = fun i ↦ Φ (x i) (νStar i) := rfl
@[simp] lemma alignedSample_apply (i : ι) : alignedSample Φ x νStar i = Φ (x i) (νStar i) := rfl
end SampleMap
section NormedOnly
variable [NormedAddCommGroup E] (Φ : E → P → E) (C_k : Finset ι) (x : ι → E) (νStar : ι → P)
/-- Aligned within-cluster distortion $\sum_{i \in C_k} \|\Phi(x_i, \nu^*_i) - \mu\|^2$. -/
noncomputable def alignedClusterObjective (μ : E) : ℝ := ∑ i ∈ C_k, ‖Φ (x i) (νStar i) - μ‖ ^ 2
lemma alignedClusterObjective_def :
    alignedClusterObjective Φ C_k x νStar = fun μ ↦ ∑ i ∈ C_k, ‖Φ (x i) (νStar i) - μ‖ ^ 2 := rfl
@[simp] lemma alignedClusterObjective_apply (μ : E) :
    alignedClusterObjective Φ C_k x νStar μ = ∑ i ∈ C_k, ‖Φ (x i) (νStar i) - μ‖ ^ 2 := rfl
/-- Identification of `alignedClusterObjective` with `ProbabilityTheory.clusterWCSS`. -/
theorem alignedClusterObjective_eq_clusterWCSS (μ : E) : alignedClusterObjective Φ C_k x νStar μ =
    clusterWCSS C_k (alignedSample Φ x νStar) μ := by simp [clusterWCSS_apply]
/-- Regularized Lagrangian `alignedClusterObjective + lam * ‖μ‖ ^ 2`. -/
noncomputable def centroidLagrangian (lam : ℝ) (μ : E) : ℝ :=
  alignedClusterObjective Φ C_k x νStar μ + lam * ‖μ‖ ^ 2
lemma centroidLagrangian_def (lam : ℝ) : centroidLagrangian Φ C_k x νStar lam =
    fun μ ↦ alignedClusterObjective Φ C_k x νStar μ + lam * ‖μ‖ ^ 2 := rfl
@[simp] lemma centroidLagrangian_apply (lam : ℝ) (μ : E) :
    centroidLagrangian Φ C_k x νStar lam μ =
      alignedClusterObjective Φ C_k x νStar μ + lam * ‖μ‖ ^ 2 := rfl
end NormedOnly
section HilbertSpace
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → P → E)
section MeanAndLagrangian
variable (C_k : Finset ι) (x : ι → E)
/-- Unconstrained Euclidean average $|C_k|^{-1} \sum_{i \in C_k} \Phi(x_i, \nu^*_i)$. -/
noncomputable def alignedClusterMean (νStar : ι → P) : E :=
  (C_k.card : ℝ)⁻¹ • ∑ i ∈ C_k, Φ (x i) (νStar i)
lemma alignedClusterMean_def : alignedClusterMean Φ C_k x =
    fun νStar ↦ (C_k.card : ℝ)⁻¹ • ∑ i ∈ C_k, Φ (x i) (νStar i) := rfl
@[simp] lemma alignedClusterMean_apply (νStar : ι → P) :
    alignedClusterMean Φ C_k x νStar = (C_k.card : ℝ)⁻¹ • ∑ i ∈ C_k, Φ (x i) (νStar i) := rfl
/-- Unit-sphere normalized aligned centroid update $\mu_k^* = \|\bar{m}_k\|^{-1} \bar{m}_k$. -/
noncomputable def sphericalAlignedCentroid (νStar : ι → P) : E :=
  ‖alignedClusterMean Φ C_k x νStar‖⁻¹ • alignedClusterMean Φ C_k x νStar
lemma sphericalAlignedCentroid_def : sphericalAlignedCentroid Φ C_k x =
    fun νStar ↦ ‖alignedClusterMean Φ C_k x νStar‖⁻¹ • alignedClusterMean Φ C_k x νStar := rfl
@[simp] lemma sphericalAlignedCentroid_apply (νStar : ι → P) :
    sphericalAlignedCentroid Φ C_k x νStar =
      ‖alignedClusterMean Φ C_k x νStar‖⁻¹ • alignedClusterMean Φ C_k x νStar := rfl
/-- **Exact Fréchet derivative of `centroidLagrangian`** and sign discrepancy from `+ 2 • ∑`. -/
theorem hasFDerivAt_centroidLagrangian (νStar : ι → P) (lam : ℝ) (μ : E) :
    let g := (2 * ((C_k.card : ℝ) + lam)) • μ - (2 : ℝ) • ∑ i ∈ C_k, Φ (x i) (νStar i)
    HasFDerivAt (centroidLagrangian Φ C_k x νStar lam) (innerSL ℝ g) μ ∧
      (g = 0 ↔ ((C_k.card : ℝ) + lam) • μ = ∑ i ∈ C_k, Φ (x i) (νStar i)) ∧
      (∑ i ∈ C_k, Φ (x i) (νStar i) ≠ 0 →
        g ≠ (2 * ((C_k.card : ℝ) + lam)) • μ + (2 : ℝ) • ∑ i ∈ C_k, Φ (x i) (νStar i)) := by
  intro g; refine ⟨?_, ?_, fun hsum heq ↦
    hsum ((smul_eq_zero.mp ?_).resolve_left (by norm_num : (4 : ℝ) ≠ 0))⟩
  · refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ C_k) ↦ by
        simpa using
          ((hasFDerivAt_const (Φ (x i) (νStar i)) μ).sub (hasFDerivAt_id μ)).norm_sq).add
      (by simpa using (hasStrictFDerivAt_norm_sq μ).hasFDerivAt.const_mul lam)).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [add_apply, sum_apply, smul_apply, sub_apply, innerSL_apply_apply, g,
      inner_sub_left, inner_smul_left, sum_inner, RCLike.conj_to_real, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.mul_sum]; ring
  · dsimp only [g]; rw [sub_eq_zero, mul_smul]; exact smul_right_inj two_ne_zero
  · simpa [g, show ((2 * ((C_k.card : ℝ) + lam)) • μ + (2 : ℝ) • ∑ i ∈ C_k, Φ (x i) (νStar i)) -
        ((2 * ((C_k.card : ℝ) + lam)) • μ - (2 : ℝ) • ∑ i ∈ C_k, Φ (x i) (νStar i)) =
        (4 : ℝ) • ∑ i ∈ C_k, Φ (x i) (νStar i) by module] using sub_eq_zero.mpr heq.symm
end MeanAndLagrangian
section NonemptyCluster
variable {C_k : Finset ι} (hCk : C_k.Nonempty) (x : ι → E) (νStar : ι → P)
include hCk
/-- On any nonempty cluster `C_k`, `alignedClusterMean` equals `Finset.centroid ℝ`. -/
theorem alignedClusterMean_eq_centroid :
    alignedClusterMean Φ C_k x νStar = C_k.centroid ℝ (alignedSample Φ x νStar) := by
  simpa [alignedClusterMean_apply, alignedSample_apply] using
    (C_k.centroid_vsub_eq_smul_sum_vsub ℝ (p := alignedSample Φ x νStar) hCk 0).symm
/-- On nonempty `C_k`, `alignedClusterMean ≠ 0` iff the aligned cluster sum is nonzero. -/
theorem alignedClusterMean_ne_zero_iff :
    alignedClusterMean Φ C_k x νStar ≠ 0 ↔ ∑ i ∈ C_k, Φ (x i) (νStar i) ≠ 0 := by
  rw [alignedClusterMean_apply, smul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inv_ne_zero (Nat.cast_ne_zero.mpr hCk.card_ne_zero), h⟩⟩
/-- **Steiner decomposition**: orthogonal expansion around `alignedClusterMean`. -/
theorem alignedClusterObjective_eq_mean_add (μ : E) : alignedClusterObjective Φ C_k x νStar μ =
    alignedClusterObjective Φ C_k x νStar (alignedClusterMean Φ C_k x νStar) +
      (C_k.card : ℝ) * ‖alignedClusterMean Φ C_k x νStar - μ‖ ^ 2 := by
  simpa only [alignedClusterObjective_eq_clusterWCSS, alignedClusterMean_eq_centroid Φ hCk _ _]
    using clusterWCSS_eq_centroid_add hCk (alignedSample Φ x νStar) μ
/-- **Unconstrained centroid uniqueness**: unique global minimizer on `E` when `C_k.Nonempty`. -/
theorem alignedClusterObjective_eq_mean_iff (μ : E) : alignedClusterObjective Φ C_k x νStar μ =
    alignedClusterObjective Φ C_k x νStar (alignedClusterMean Φ C_k x νStar) ↔
      μ = alignedClusterMean Φ C_k x νStar := by
  simpa only [alignedClusterObjective_eq_clusterWCSS, alignedClusterMean_eq_centroid Φ hCk _ _]
    using clusterWCSS_eq_centroid_iff hCk (alignedSample Φ x νStar) μ
end NonemptyCluster
/-- **Unconstrained centroid optimality**: `alignedClusterMean` minimizes the objective on `E`. -/
theorem alignedClusterObjective_mean_le (C_k : Finset ι) (x : ι → E) (νStar : ι → P) (μ : E) :
    alignedClusterObjective Φ C_k x νStar (alignedClusterMean Φ C_k x νStar) ≤
      alignedClusterObjective Φ C_k x νStar μ := by
  by_cases hCk : C_k.Nonempty
  · rw [alignedClusterObjective_eq_mean_add Φ hCk x νStar μ]
    linarith [show 0 ≤ (C_k.card : ℝ) * ‖alignedClusterMean Φ C_k x νStar - μ‖ ^ 2 by positivity]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hCk]
private lemma sphericalAlignedCentroid_mem_sphere {C_k : Finset ι} {x : ι → E} {νStar : ι → P}
    (hm : alignedClusterMean Φ C_k x νStar ≠ 0) :
    sphericalAlignedCentroid Φ C_k x νStar ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, sphericalAlignedCentroid_apply, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
/-- **Spherical Fréchet centroid optimality and uniqueness** on `Metric.sphere 0 1`. -/
theorem sphericalAlignedCentroid_optimality {C_k : Finset ι} (hCk : C_k.Nonempty) {x : ι → E}
    {νStar : ι → P} (hm : alignedClusterMean Φ C_k x νStar ≠ 0) :
    let μStar := sphericalAlignedCentroid Φ C_k x νStar
    μStar ∈ Metric.sphere (0 : E) 1 ∧
      (∃ c : ℝ, 0 < c ∧ μStar = c • alignedClusterMean Φ C_k x νStar) ∧
      IsMinOn (alignedClusterObjective Φ C_k x νStar) (Metric.sphere (0 : E) 1) μStar ∧
      IsIndexedGenCentroid (fun a b : E ↦ ‖a - b‖ ^ 2) (alignedSample Φ x νStar)
        (Metric.sphere (0 : E) 1) C_k μStar ∧
      ∀ μ ∈ Metric.sphere (0 : E) 1,
        (alignedClusterObjective Φ C_k x νStar μ =
          alignedClusterObjective Φ C_k x νStar μStar ↔ μ = μStar) := by
  intro μStar; set m := alignedClusterMean Φ C_k x νStar with hm_def
  have hmem : μStar ∈ Metric.sphere (0 : E) 1 := sphericalAlignedCentroid_mem_sphere Φ hm
  have hinner : ⟪m, μStar⟫ = ‖m‖ := by
    dsimp only [μStar]; rw [sphericalAlignedCentroid_apply, ← hm_def, inner_smul_right,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm),
      one_mul]
  have hgap : ∀ {μ : E}, μ ∈ Metric.sphere (0 : E) 1 →
      alignedClusterObjective Φ C_k x νStar μ - alignedClusterObjective Φ C_k x νStar μStar =
        2 * (C_k.card : ℝ) * (‖m‖ - ⟪m, μ⟫) := fun {μ} hμ ↦ by
    rw [alignedClusterObjective_eq_mean_add Φ hCk x νStar μ,
      alignedClusterObjective_eq_mean_add Φ hCk x νStar μStar, ← hm_def, norm_sub_sq_real,
      norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hμ, mem_sphere_zero_iff_norm.mp hmem, hinner]
    ring
  have hmin : IsMinOn (alignedClusterObjective Φ C_k x νStar) (Metric.sphere (0 : E) 1) μStar :=
    isMinOn_iff.mpr fun μ hμ ↦ by
      have hcs : ⟪m, μ⟫ ≤ ‖m‖ := by
        simpa [mem_sphere_zero_iff_norm.mp hμ] using real_inner_le_norm m μ
      linarith [hgap hμ, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * C_k.card) (sub_nonneg.mpr hcs)]
  refine ⟨hmem, ⟨‖m‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hm), rfl⟩, hmin, ⟨hmem, fun μ hμ ↦ by
    simpa only [indexedGenClusterLoss_apply, alignedSample_apply, ← alignedClusterObjective_apply]
      using isMinOn_iff.mp hmin μ hμ⟩, fun μ hμ ↦ ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have h0 : 2 * (C_k.card : ℝ) * (‖m‖ - ⟪m, μ⟫) = 0 := by linarith [hgap hμ]
  have heq_m := sub_eq_zero.mp <| (mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hCk.card_ne_zero))
  have hnorm_μ : ‖μ‖ = 1 := mem_sphere_zero_iff_norm.mp hμ
  have hsmul := inner_eq_norm_mul_iff_real.mp (by rw [hnorm_μ, mul_one, heq_m] : ⟪m, μ⟫ = ‖m‖ * _)
  rw [hnorm_μ, one_smul] at hsmul; change μ = ‖m‖⁻¹ • m
  exact ((congrArg (‖m‖⁻¹ • ·) hsmul).trans (inv_smul_smul₀ (norm_ne_zero_iff.mpr hm) μ)).symm
end HilbertSpace
/-- **Errata witness 1**: Lagrangian derivative at `0` is `-2 • e₀`, not `2 • e₀`. -/
theorem errata_lagrangian_grad_sign_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let L := centroidLagrangian (fun v (_ : Unit) ↦ v) {0} (fun _ : Fin 1 ↦ e₀) (fun _ ↦ ()) 0
    fderiv ℝ L 0 = innerSL ℝ (-(2 : ℝ) • e₀) ∧ fderiv ℝ L 0 ≠ innerSL ℝ ((2 : ℝ) • e₀) := by
  intro e₀ L; have hf := ((hasFDerivAt_centroidLagrangian (fun v (_ : Unit) ↦ v)
    ({0} : Finset (Fin 1)) (fun _ ↦ e₀) (fun _ ↦ ()) 0 0).1).fderiv
  simp only [Finset.card_singleton, Nat.cast_one, add_zero, mul_one, smul_zero,
    Finset.sum_singleton, zero_sub, ← neg_smul] at hf
  refine ⟨hf, fun heq ↦ ?_⟩; have happ := ContinuousLinearMap.ext_iff.mp (hf.symm.trans heq) e₀
  have h1 : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, one_pow]
  simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, h1] at happ; linarith
/-- **Errata witness 2**: `-e₀ = (-1) • alignedClusterMean` maximizes on `Metric.sphere 0 1`. -/
theorem errata_negative_proportionality_maximizes :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Φ : EuclideanSpace ℝ (Fin 2) → Unit → EuclideanSpace ℝ (Fin 2) := fun v _ ↦ v
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀; let S := Metric.sphere (0 : _) 1
    let f := alignedClusterObjective Φ {0} x (fun _ ↦ ())
    (-e₀) ∈ S ∧ -e₀ = (-1 : ℝ) • alignedClusterMean Φ {0} x (fun _ ↦ ()) ∧
      f (sphericalAlignedCentroid Φ {0} x (fun _ ↦ ())) < f (-e₀) ∧ IsMaxOn f S (-e₀) := by
  intro e₀ Φ x S f; have hnorm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hmean : alignedClusterMean Φ {0} x (fun _ ↦ ()) = e₀ := by
    simp [alignedClusterMean_apply, x, Φ]
  have hneg : f (-e₀) = 4 := by
    simp only [f, alignedClusterObjective_apply, Finset.sum_singleton, x, Φ, sub_neg_eq_add,
      ← two_smul ℝ e₀, norm_smul, Real.norm_ofNat, hnorm]; norm_num
  refine ⟨by simp [S, hnorm], by rw [hmean, neg_one_smul], ?_, isMaxOn_iff.mpr fun μ hμ ↦ ?_⟩
  · rw [sphericalAlignedCentroid_apply, hmean, hnorm, inv_one, one_smul, hneg]
    simp [f, alignedClusterObjective_apply, x, Φ]
  · rw [hneg]; simp only [f, alignedClusterObjective_apply, Finset.sum_singleton, x, Φ]
    nlinarith [norm_nonneg (e₀ - μ), (norm_sub_le e₀ μ).trans
      (by rw [hnorm, mem_sphere_zero_iff_norm.mp hμ]; norm_num : ‖e₀‖ + ‖μ‖ ≤ 2)]
/-- **Errata witness 3**: zero aligned mean gives off-sphere `0` and nonunique optima. -/
theorem errata_zero_aligned_mean_nonunique_on_sphere :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Φ : EuclideanSpace ℝ (Fin 2) → Unit → EuclideanSpace ℝ (Fin 2) := fun v _ ↦ v
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]; let S := Metric.sphere (0 : _) 1
    let f := alignedClusterObjective Φ Finset.univ x (fun _ ↦ ())
    alignedClusterMean Φ Finset.univ x (fun _ ↦ ()) = 0 ∧
      alignedClusterMean Φ Finset.univ x (fun _ ↦ ()) ∉ S ∧ (∀ μ ∈ S, f μ = 4) ∧
      e₀ ∈ S ∧ e₁ ∈ S ∧ e₀ ≠ e₁ ∧ IsMinOn f S e₀ ∧ IsMinOn f S e₁ := by
  intro e₀ e₁ Φ x S f; have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have hnorm0 : ‖e₀‖ = 1 := horth.1 0; have hnorm1 : ‖e₁‖ = 1 := horth.1 1
  have hmean : alignedClusterMean Φ Finset.univ x (fun _ ↦ ()) = 0 := by
    simp [alignedClusterMean_apply, Fin.sum_univ_two, x, Φ]
  have hconst : ∀ μ ∈ S, f μ = 4 := fun μ hμ ↦ by
    rw [show f μ = _ from alignedClusterObjective_eq_mean_add Φ Finset.univ_nonempty x _ μ, hmean]
    simp only [alignedClusterObjective_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, x, Φ, sub_zero, zero_sub, norm_neg, hnorm0,
      mem_sphere_zero_iff_norm.mp hμ, Finset.card_univ, Fintype.card_fin]; norm_num
  have ⟨he0, he1⟩ : e₀ ∈ S ∧ e₁ ∈ S := ⟨by simp [S, hnorm0], by simp [S, hnorm1]⟩
  refine ⟨hmean, by rw [hmean]; simp [S], hconst, he0, he1, fun heq ↦ one_ne_zero (α := ℝ) ?_,
    isMinOn_iff.mpr fun μ hμ ↦ by rw [hconst μ hμ, hconst e₀ he0],
    isMinOn_iff.mpr fun μ hμ ↦ by rw [hconst μ hμ, hconst e₁ he1]⟩
  have h01 : ⟪e₀, e₁⟫ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
  rwa [heq, real_inner_self_eq_norm_sq, hnorm1, one_pow] at h01
end CentroidUpdates
/-! ### Section 3: Joint Alternating-Minimization Descent of DI $K$-Means -/
section AlternatingDescent
variable {E P ι : Type*} [Fintype ι]
section JointDistortion
variable [NormedAddCommGroup E] (Φ : E → P → E) {K : ℕ} (x : ι → E)
/-- Joint distortion $\sum_{i \in \iota} \|\Phi(x_i, \nu_{i, c(i)}) - \mu_{c(i)}\|^2$. -/
noncomputable def diJointDistortion (c : ι → Fin K) (ν : ι → Fin K → P) (μ : Fin K → E) : ℝ :=
  ∑ i : ι, ‖Φ (x i) (ν i (c i)) - μ (c i)‖ ^ 2
lemma diJointDistortion_def : diJointDistortion Φ x =
    fun (c : ι → Fin K) ν μ ↦ ∑ i : ι, ‖Φ (x i) (ν i (c i)) - μ (c i)‖ ^ 2 := rfl
@[simp] lemma diJointDistortion_apply (c : ι → Fin K) (ν : ι → Fin K → P) (μ : Fin K → E) :
    diJointDistortion Φ x c ν μ = ∑ i : ι, ‖Φ (x i) (ν i (c i)) - μ (c i)‖ ^ 2 := rfl
/-- Cluster-fiber decomposition of `diJointDistortion` into `alignedClusterObjective` terms. -/
theorem diJointDistortion_eq_sum_clusterFiber (c : ι → Fin K) (ν : ι → Fin K → P)
    (μ : Fin K → E) : diJointDistortion Φ x c ν μ =
      ∑ k : Fin K, alignedClusterObjective Φ (clusterFiber c k) x (fun i ↦ ν i k) (μ k) := by
  rw [diJointDistortion_apply, ← sum_clusterFiber c]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [(mem_clusterFiber_iff c k i).mp hi]
/-- Optimal-alignment `indexedGenCVTEnergy` lower-bounds `diJointDistortion`. -/
theorem indexedGenCVTEnergy_le_diJointDistortion (c : ι → Fin K) (ν : ι → Fin K → P)
    (μ : Fin K → E) :
    indexedGenCVTEnergy (deformationSqDist Φ) x c μ ≤ diJointDistortion Φ x c ν μ := by
  rw [indexedGenCVTEnergy_eq_sum_assign, diJointDistortion_apply]
  exact Finset.sum_le_sum fun i _ ↦ deformationSqDist_le Φ (x i) (μ (c i)) (ν i (c i))
end JointDistortion
section StepLemmas
variable [NormedAddCommGroup E] (Φ : E → P → E) {K : ℕ} {x : ι → E} {c c' : ι → Fin K}
private lemma diJointDistortion_step_of_centroid_le {ν ν' : ι → Fin K → P} {μ μ' : Fin K → E}
    (hcent : ∀ k, alignedClusterObjective Φ (clusterFiber c' k) x (fun i ↦ ν' i k) (μ' k) ≤
      alignedClusterObjective Φ (clusterFiber c' k) x (fun i ↦ ν' i k) (μ k))
    (halign : ∀ i k, ‖Φ (x i) (ν' i k) - μ k‖ ^ 2 ≤ ‖Φ (x i) (ν i k) - μ k‖ ^ 2)
    (hvor : ∀ i k, ‖Φ (x i) (ν' i (c' i)) - μ (c' i)‖ ^ 2 ≤ ‖Φ (x i) (ν' i k) - μ k‖ ^ 2) :
    diJointDistortion Φ x c' ν' μ' ≤ diJointDistortion Φ x c ν μ := by
  refine (?_ : _ ≤ diJointDistortion Φ x c' ν' μ).trans
    (Finset.sum_le_sum fun i _ ↦ (hvor i (c i)).trans (halign i (c i)))
  rw [diJointDistortion_eq_sum_clusterFiber, diJointDistortion_eq_sum_clusterFiber]
  exact Finset.sum_le_sum fun k _ ↦ hcent k
private lemma indexedGenCVTEnergy_step_of_joint_le {ν' : ι → Fin K → P} {μ μ' : Fin K → E}
    (hjoint : diJointDistortion Φ x c' ν' μ' ≤ diJointDistortion Φ x c' ν' μ)
    (hopt : ∀ i k, ‖Φ (x i) (ν' i k) - μ k‖ ^ 2 = deformationSqDist Φ (x i) (μ k))
    (hc' : IsGenVoronoiAssignment (deformationSqDist Φ) μ x c') :
    indexedGenCVTEnergy (deformationSqDist Φ) x c' μ' ≤
      indexedGenCVTEnergy (deformationSqDist Φ) x c μ := by
  have h3 : diJointDistortion Φ x c' ν' μ = indexedGenCVTEnergy (deformationSqDist Φ) x c' μ := by
    rw [diJointDistortion_apply, indexedGenCVTEnergy_eq_sum_assign]
    exact Finset.sum_congr rfl fun i _ ↦ hopt i (c' i)
  exact ((indexedGenCVTEnergy_le_diJointDistortion Φ x c' ν' μ').trans
    (hjoint.trans_eq h3)).trans (indexedGenCVTEnergy_voronoi_le hc')
end StepLemmas
section LloydSteps
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : E → P → E)
section CentroidMap
variable {K : ℕ} (x : ι → E) (ν' : ι → Fin K → P) (μ : Fin K → E) (c' : ι → Fin K)
/-- Unconstrained centroid update: `alignedClusterMean` on nonempty fibers, else `μ k`. -/
noncomputable def unconstrainedCentroidUpdate (k : Fin K) : E :=
  if (clusterFiber c' k).Nonempty then
    alignedClusterMean Φ (clusterFiber c' k) x (fun i ↦ ν' i k) else μ k
lemma unconstrainedCentroidUpdate_def : unconstrainedCentroidUpdate Φ x ν' μ c' = fun k ↦
    if (clusterFiber c' k).Nonempty then
      alignedClusterMean Φ (clusterFiber c' k) x (fun i ↦ ν' i k) else μ k := rfl
@[simp] lemma unconstrainedCentroidUpdate_apply (k : Fin K) :
    unconstrainedCentroidUpdate Φ x ν' μ c' k = if (clusterFiber c' k).Nonempty then
      alignedClusterMean Φ (clusterFiber c' k) x (fun i ↦ ν' i k) else μ k := rfl
/-- Unit-sphere centroid update: `sphericalAlignedCentroid` when nonempty with nonzero mean. -/
noncomputable def sphericalCentroidUpdate (k : Fin K) : E := by
  classical exact if (clusterFiber c' k).Nonempty ∧
      alignedClusterMean Φ (clusterFiber c' k) x (fun i ↦ ν' i k) ≠ 0 then
    sphericalAlignedCentroid Φ (clusterFiber c' k) x (fun i ↦ ν' i k) else μ k
end CentroidMap
/-- `sphericalCentroidUpdate` preserves `IsUnitSphereCentroids`. -/
theorem isUnitSphereCentroids_sphericalCentroidUpdate {K : ℕ} (x : ι → E) (ν' : ι → Fin K → P)
    {μ : Fin K → E} (hμ : IsUnitSphereCentroids μ) (c' : ι → Fin K) :
    IsUnitSphereCentroids (sphericalCentroidUpdate Φ x ν' μ c') := fun k ↦ by
  classical unfold sphericalCentroidUpdate; split_ifs with h <;>
    [exact sphericalAlignedCentroid_mem_sphere Φ h.2; exact hμ k]
section StepInequalities
variable {K : ℕ} {x : ι → E} {c c' : ι → Fin K} {ν' : ι → Fin K → P} {μ : Fin K → E}
/-- **Unconstrained DI $K$-means one-step joint descent**. -/
theorem diJointDistortion_unconstrained_step_le {ν : ι → Fin K → P}
    (halign : ∀ i k, ‖Φ (x i) (ν' i k) - μ k‖ ^ 2 ≤ ‖Φ (x i) (ν i k) - μ k‖ ^ 2)
    (hvor : ∀ i k, ‖Φ (x i) (ν' i (c' i)) - μ (c' i)‖ ^ 2 ≤ ‖Φ (x i) (ν' i k) - μ k‖ ^ 2) :
    diJointDistortion Φ x c' ν' (unconstrainedCentroidUpdate Φ x ν' μ c') ≤
      diJointDistortion Φ x c ν μ :=
  diJointDistortion_step_of_centroid_le Φ (fun k ↦ by
    rw [unconstrainedCentroidUpdate_apply]; split_ifs <;>
      [exact alignedClusterObjective_mean_le Φ _ x _ _; exact le_rfl]) halign hvor
/-- **Unconstrained DI $K$-means `indexedGenCVTEnergy` descent**. -/
theorem indexedGenCVTEnergy_unconstrained_step_le
    (hopt : ∀ i k, ‖Φ (x i) (ν' i k) - μ k‖ ^ 2 = deformationSqDist Φ (x i) (μ k))
    (hc' : IsGenVoronoiAssignment (deformationSqDist Φ) μ x c') :
    indexedGenCVTEnergy (deformationSqDist Φ) x c' (unconstrainedCentroidUpdate Φ x ν' μ c') ≤
      indexedGenCVTEnergy (deformationSqDist Φ) x c μ :=
  indexedGenCVTEnergy_step_of_joint_le Φ
    (diJointDistortion_unconstrained_step_le Φ (fun _ _ ↦ le_rfl) fun i k ↦ by
      rw [hopt i (c' i), hopt i k]; exact hc' i k) hopt hc'
/-- **Unit-sphere DI $K$-means one-step joint descent**. -/
theorem diJointDistortion_spherical_step_le {ν : ι → Fin K → P} (hμ : IsUnitSphereCentroids μ)
    (halign : ∀ i k, ‖Φ (x i) (ν' i k) - μ k‖ ^ 2 ≤ ‖Φ (x i) (ν i k) - μ k‖ ^ 2)
    (hvor : ∀ i k, ‖Φ (x i) (ν' i (c' i)) - μ (c' i)‖ ^ 2 ≤ ‖Φ (x i) (ν' i k) - μ k‖ ^ 2) :
    diJointDistortion Φ x c' ν' (sphericalCentroidUpdate Φ x ν' μ c') ≤
      diJointDistortion Φ x c ν μ := by
  classical exact diJointDistortion_step_of_centroid_le Φ (fun k ↦ by
    unfold sphericalCentroidUpdate; split_ifs with h <;>
      [exact isMinOn_iff.mp (sphericalAlignedCentroid_optimality Φ h.1 h.2).2.2.1 _ (hμ k);
        exact le_rfl]) halign hvor
/-- **Unit-sphere DI $K$-means `indexedGenCVTEnergy` descent**. -/
theorem indexedGenCVTEnergy_spherical_step_le (hμ : IsUnitSphereCentroids μ)
    (hopt : ∀ i k, ‖Φ (x i) (ν' i k) - μ k‖ ^ 2 = deformationSqDist Φ (x i) (μ k))
    (hc' : IsGenVoronoiAssignment (deformationSqDist Φ) μ x c') :
    indexedGenCVTEnergy (deformationSqDist Φ) x c' (sphericalCentroidUpdate Φ x ν' μ c') ≤
      indexedGenCVTEnergy (deformationSqDist Φ) x c μ :=
  indexedGenCVTEnergy_step_of_joint_le Φ
    (diJointDistortion_spherical_step_le Φ hμ (fun _ _ ↦ le_rfl) fun i k ↦ by
      rw [hopt i (c' i), hopt i k]; exact hc' i k) hopt hc'
end StepInequalities
section Iteration
variable {K : ℕ} [NeZero K]
/-- One iteration of unconstrained DI $K$-means alternating minimization on `(c, ν, μ)`. -/
noncomputable def diUnconstrainedStep (align : E → E → P → P) (x : ι → E)
    (s : (ι → Fin K) × (ι → Fin K → P) × (Fin K → E)) :
    (ι → Fin K) × (ι → Fin K → P) × (Fin K → E) :=
  let ν' : ι → Fin K → P := fun i k ↦ align (x i) (s.2.2 k) (s.2.1 i k)
  let c' : ι → Fin K := fun i ↦ genVoronoiAssign (fun j k ↦ ‖Φ (x j) (ν' j k) - s.2.2 k‖ ^ 2) id i
  (c', ν', unconstrainedCentroidUpdate Φ x ν' s.2.2 c')
/-- One iteration of unit-sphere DI $K$-means alternating minimization on `(c, ν, μ)`. -/
noncomputable def diSphericalStep (align : E → E → P → P) (x : ι → E)
    (s : (ι → Fin K) × (ι → Fin K → P) × (Fin K → E)) :
    (ι → Fin K) × (ι → Fin K → P) × (Fin K → E) :=
  let ν' : ι → Fin K → P := fun i k ↦ align (x i) (s.2.2 k) (s.2.1 i k)
  let c' : ι → Fin K := fun i ↦ genVoronoiAssign (fun j k ↦ ‖Φ (x j) (ν' j k) - s.2.2 k‖ ^ 2) id i
  (c', ν', sphericalCentroidUpdate Φ x ν' s.2.2 c')
/-- **Antitone unconstrained DI $K$-means iteration**. -/
theorem antitone_diJointDistortion_unconstrained_iterate {align : E → E → P → P}
    (halign : ∀ y m p, ‖Φ y (align y m p) - m‖ ^ 2 ≤ ‖Φ y p - m‖ ^ 2) (x : ι → E)
    (s₀ : (ι → Fin K) × (ι → Fin K → P) × (Fin K → E)) :
    Antitone fun t : ℕ ↦
      let s := (diUnconstrainedStep Φ align x)^[t] s₀; diJointDistortion Φ x s.1 s.2.1 s.2.2 :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']; let s := (diUnconstrainedStep Φ align x)^[t] s₀
    exact diJointDistortion_unconstrained_step_le Φ (fun i k ↦ halign _ _ _) fun i k ↦
      isInGenVoronoiCell_genVoronoiAssign
        (fun j l ↦ ‖Φ (x j) (align (x j) (s.2.2 l) (s.2.1 j l)) - s.2.2 l‖ ^ 2) id i k
/-- **Antitone unit-sphere DI $K$-means iteration** with unit-sphere invariance. -/
theorem antitone_diJointDistortion_spherical_iterate {align : E → E → P → P}
    (halign : ∀ y m p, ‖Φ y (align y m p) - m‖ ^ 2 ≤ ‖Φ y p - m‖ ^ 2) (x : ι → E)
    {s₀ : (ι → Fin K) × (ι → Fin K → P) × (Fin K → E)} (hμ₀ : IsUnitSphereCentroids s₀.2.2) :
    (∀ t : ℕ, IsUnitSphereCentroids (((diSphericalStep Φ align x)^[t] s₀).2.2)) ∧
      Antitone fun t : ℕ ↦
        let s := (diSphericalStep Φ align x)^[t] s₀; diJointDistortion Φ x s.1 s.2.1 s.2.2 := by
  have hadm : ∀ t : ℕ, IsUnitSphereCentroids (((diSphericalStep Φ align x)^[t] s₀).2.2) :=
    Nat.rec (by simpa using hμ₀) fun t iht ↦ by
      rw [Function.iterate_succ_apply']
      exact isUnitSphereCentroids_sphericalCentroidUpdate Φ x _ iht _
  refine ⟨hadm, antitone_nat_of_succ_le fun t ↦ ?_⟩
  rw [Function.iterate_succ_apply']; let s := (diSphericalStep Φ align x)^[t] s₀
  exact diJointDistortion_spherical_step_le Φ (hadm t) (fun i k ↦ halign _ _ _) fun i k ↦
    isInGenVoronoiCell_genVoronoiAssign
      (fun j l ↦ ‖Φ (x j) (align (x j) (s.2.2 l) (s.2.1 j l)) - s.2.2 l‖ ^ 2) id i k
end Iteration
end LloydSteps
end AlternatingDescent
/-! ### Section 4: Landmark Parameter Space Dimension and TPS Asymptotic Complexity -/
section Complexity
/-- Total number of learnable TPS landmark parameters $2 \ell N K$ across $N$ samples and $K$
clusters with $\ell$ planar landmarks per sample-centroid pair. -/
def diModelParamCount (N K ℓ : ℕ) : ℕ := 2 * ℓ * N * K
lemma diModelParamCount_def : diModelParamCount = fun N K ℓ ↦ 2 * ℓ * N * K := rfl
@[simp] lemma diModelParamCount_apply (N K ℓ : ℕ) : diModelParamCount N K ℓ = 2 * ℓ * N * K := rfl
/-- The real vector-space dimension of the flattened DI $K$-means landmark parameter table
`Fin N → Fin K → EuclideanSpace ℝ (Fin (2 * ℓ))` equals `diModelParamCount N K ℓ`. -/
theorem finrank_tpsFlatParamTable (N K ℓ : ℕ) :
    Module.finrank ℝ (Fin N → Fin K → EuclideanSpace ℝ (Fin (2 * ℓ))) =
      diModelParamCount N K ℓ := by
  simp [Module.finrank_pi_fintype, diModelParamCount_apply]; ring
/-- The real vector-space dimension of the unflattened landmark parameter table
`Fin N → Fin K → Fin ℓ → PlanarPt` equals `diModelParamCount N K ℓ`. -/
theorem finrank_tpsLandmarkTable (N K ℓ : ℕ) :
    Module.finrank ℝ (Fin N → Fin K → Fin ℓ → PlanarPt) = diModelParamCount N K ℓ := by
  simp [Module.finrank_pi_fintype, diModelParamCount_apply]; ring
/-- Monotonicity of `diModelParamCount` in sample, cluster, and landmark counts. -/
theorem diModelParamCount_mono {N₁ N₂ K₁ K₂ ℓ₁ ℓ₂ : ℕ} (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂)
    (hℓ : ℓ₁ ≤ ℓ₂) : diModelParamCount N₁ K₁ ℓ₁ ≤ diModelParamCount N₂ K₂ ℓ₂ := by
  simp only [diModelParamCount_apply]; gcongr
/-- Index cardinality `ℓ + 3` of the `(Fin ℓ ⊕ Fin 3)` block TPS saddle matrix
`tpsSaddleMatrix distFn ν_s`. -/
theorem card_tpsSaddleIndex (ℓ : ℕ) : Fintype.card (Fin ℓ ⊕ Fin 3) = ℓ + 3 := by simp
/-- Unprecomputed per-(sample, centroid) TPS operation count: an $(\ell + 3)^3$ block-system solve,
a $2(\ell + 3)^2$ right-hand-side multiply (`tpsParamMatrix`), and $n(2(\ell + 3) + 4)$ coordinate
and $4$-corner bilinear resampling operations across $n$ pixels (`tpsTransform`). -/
def tpsSingleEvalCost (ℓ n : ℕ) : ℕ := (ℓ + 3) ^ 3 + 2 * (ℓ + 3) ^ 2 + n * (2 * (ℓ + 3) + 4)
lemma tpsSingleEvalCost_def : tpsSingleEvalCost =
    fun ℓ n ↦ (ℓ + 3) ^ 3 + 2 * (ℓ + 3) ^ 2 + n * (2 * (ℓ + 3) + 4) := rfl
@[simp] lemma tpsSingleEvalCost_apply (ℓ n : ℕ) :
    tpsSingleEvalCost ℓ n = (ℓ + 3) ^ 3 + 2 * (ℓ + 3) ^ 2 + n * (2 * (ℓ + 3) + 4) := rfl
/-- Identification of `tpsSingleEvalCost` on a $W \times H$ image with the index cardinalities of
`tpsSaddleMatrix` (`Fin ℓ ⊕ Fin 3`) and `EuclideanSpace ℝ (Fin W × Fin H)` (`Fin W × Fin H`). -/
theorem tpsSingleEvalCost_eq_card (W H ℓ : ℕ) :
    tpsSingleEvalCost ℓ (Fintype.card (Fin W × Fin H)) =
      Fintype.card (Fin ℓ ⊕ Fin 3) ^ 3 + 2 * Fintype.card (Fin ℓ ⊕ Fin 3) ^ 2 +
        (W * H) * (2 * Fintype.card (Fin ℓ ⊕ Fin 3) + 4) := by simp
/-- Precomputed-inverse per-(sample, centroid) TPS operation count when
`(tpsSaddleMatrix distFn ν_s)⁻¹` (which depends only on `ν_s`) is cached once. -/
def tpsPrecomputedEvalCost (ℓ n : ℕ) : ℕ := 2 * (ℓ + 3) ^ 2 + n * (2 * (ℓ + 3) + 4)
lemma tpsPrecomputedEvalCost_def : tpsPrecomputedEvalCost =
    fun ℓ n ↦ 2 * (ℓ + 3) ^ 2 + n * (2 * (ℓ + 3) + 4) := rfl
@[simp] lemma tpsPrecomputedEvalCost_apply (ℓ n : ℕ) :
    tpsPrecomputedEvalCost ℓ n = 2 * (ℓ + 3) ^ 2 + n * (2 * (ℓ + 3) + 4) := rfl
/-- Unprecomputed full DI $K$-means epoch operation count across all $N \times K$ pairs. -/
def diEpochCost (N K ℓ n : ℕ) : ℕ := N * K * tpsSingleEvalCost ℓ n
lemma diEpochCost_def : diEpochCost = fun N K ℓ n ↦ N * K * tpsSingleEvalCost ℓ n := rfl
@[simp] lemma diEpochCost_apply (N K ℓ n : ℕ) :
    diEpochCost N K ℓ n = N * K * tpsSingleEvalCost ℓ n := rfl
/-- Precomputed-inverse full DI $K$-means epoch operation count: one shared $(\ell + 3)^3$
inversion of `tpsSaddleMatrix distFn ν_s` plus $N K$ precomputed evaluations. -/
def diPrecomputedEpochCost (N K ℓ n : ℕ) : ℕ := (ℓ + 3) ^ 3 + N * K * tpsPrecomputedEvalCost ℓ n
lemma diPrecomputedEpochCost_def : diPrecomputedEpochCost =
    fun N K ℓ n ↦ (ℓ + 3) ^ 3 + N * K * tpsPrecomputedEvalCost ℓ n := rfl
@[simp] lemma diPrecomputedEpochCost_apply (N K ℓ n : ℕ) :
    diPrecomputedEpochCost N K ℓ n = (ℓ + 3) ^ 3 + N * K * tpsPrecomputedEvalCost ℓ n := rfl
/-- Precomputing `(tpsSaddleMatrix distFn ν_s)⁻¹` strictly reduces per-pair cost for every
`ℓ, n` and strictly reduces full-epoch cost whenever `2 ≤ N * K`. -/
theorem tpsPrecomputedEvalCost_and_diEpochCost_le {N K ℓ n : ℕ} :
    tpsPrecomputedEvalCost ℓ n < tpsSingleEvalCost ℓ n ∧
      (1 ≤ N * K → diPrecomputedEpochCost N K ℓ n ≤ diEpochCost N K ℓ n) ∧
      (2 ≤ N * K → diPrecomputedEpochCost N K ℓ n < diEpochCost N K ℓ n) := by
  have hpos : 0 < (ℓ + 3) ^ 3 := by positivity
  simp only [tpsPrecomputedEvalCost_apply, tpsSingleEvalCost_apply,
    diPrecomputedEpochCost_apply, diEpochCost_apply]
  refine ⟨by omega, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · nlinarith
  · nlinarith
/-- Non-tautological asymptotic big-$O$ bounds: for fixed pixel count $n$, single-pair TPS cost is
$O(\ell^3)$ and precomputed TPS cost is $O(\ell^2)$; jointly in $(N, K, \ell, n)$, both
`diEpochCost` and `diPrecomputedEpochCost` are $O(N K (\ell^3 + \ell n))$. -/
theorem isBigO_tps_and_diEpochCost (n : ℕ) :
    ((fun ℓ : ℕ ↦ (tpsSingleEvalCost ℓ n : ℝ)) =O[Filter.atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 3))) ∧
      ((fun ℓ : ℕ ↦ (tpsPrecomputedEvalCost ℓ n : ℝ)) =O[Filter.atTop]
        (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2))) ∧
      ((fun p : ℕ × ℕ × ℕ × ℕ ↦ (diEpochCost p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[Filter.atTop]
        (fun p : ℕ × ℕ × ℕ × ℕ ↦
          ((p.1 : ℝ) * (p.2.1 : ℝ) * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ))))) ∧
      ((fun p : ℕ × ℕ × ℕ × ℕ ↦
          (diPrecomputedEpochCost p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)) =O[Filter.atTop]
        (fun p : ℕ × ℕ × ℕ × ℕ ↦
          ((p.1 : ℝ) * (p.2.1 : ℝ) * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ))))) := by
  have hcube : ∀ {L : ℝ}, 1 ≤ L → (L + 3) ^ 3 + 2 * (L + 3) ^ 2 ≤ 96 * L ^ 3 := fun {L} hL ↦ by
    nlinarith [sq_nonneg (L - 1)]
  have hquad : ∀ {L : ℝ}, 1 ≤ L → 2 * (L + 3) ^ 2 ≤ 32 * L ^ 2 := fun {L} hL ↦ by
    nlinarith [sq_nonneg (L - 1)]
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨96 + 12 * (n : ℝ), Filter.eventually_atTop.mpr ⟨1,
    fun ℓ hℓ ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨32 + 12 * (n : ℝ), Filter.eventually_atTop.mpr ⟨1,
      fun ℓ hℓ ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨96, Filter.eventually_atTop.mpr ⟨(0, 0, 1, 1), fun p hp ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨96, Filter.eventually_atTop.mpr ⟨(1, 1, 1, 1), fun p hp ↦ ?_⟩⟩⟩
  · have hL : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hL2 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    have hL3 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := by nlinarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [tpsSingleEvalCost_apply, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((ℓ : ℝ) + 3) ^ 3 + 2 * ((ℓ : ℝ) + 3) ^ 2 +
        (n : ℝ) * (2 * ((ℓ : ℝ) + 3) + 4)),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 3)]
    nlinarith [hcube hL]
  · have hL : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hL2 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [tpsPrecomputedEvalCost_apply, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((ℓ : ℝ) + 3) ^ 2 +
        (n : ℝ) * (2 * ((ℓ : ℝ) + 3) + 4)),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2)]
    nlinarith [hquad hL]
  · have hL : (1 : ℝ) ≤ p.2.2.1 := by exact_mod_cast hp.2.2.1
    have hM : (0 : ℝ) ≤ p.2.2.2 := Nat.cast_nonneg _
    have hNK : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2.1 : ℝ) := by positivity
    have hstep : (((p.2.2.1 : ℝ) + 3) ^ 3 + 2 * ((p.2.2.1 : ℝ) + 3) ^ 2 +
        (p.2.2.2 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) + 4)) ≤
        96 * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) := by nlinarith [hcube hL]
    simp only [diEpochCost_apply, tpsSingleEvalCost_apply, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) *
        (p.2.1 : ℝ) * (((p.2.2.1 : ℝ) + 3) ^ 3 + 2 * ((p.2.2.1 : ℝ) + 3) ^ 2 +
          (p.2.2.2 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) + 4))),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2.1 : ℝ) *
        ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)))]
    nlinarith [mul_le_mul_of_nonneg_left hstep hNK]
  · have hN : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
    have hK : (1 : ℝ) ≤ p.2.1 := by exact_mod_cast hp.2.1
    have hL : (1 : ℝ) ≤ p.2.2.1 := by exact_mod_cast hp.2.2.1
    have hM : (0 : ℝ) ≤ p.2.2.2 := Nat.cast_nonneg _
    have h1NK : (1 : ℝ) ≤ (p.1 : ℝ) * (p.2.1 : ℝ) := by nlinarith
    have hNK : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2.1 : ℝ) := by positivity
    have hL23 : (p.2.2.1 : ℝ) ^ 2 ≤ (p.2.2.1 : ℝ) ^ 3 := by nlinarith
    have hc3 : ((p.2.2.1 : ℝ) + 3) ^ 3 ≤ 64 * (p.2.2.1 : ℝ) ^ 3 := by
      nlinarith [sq_nonneg ((p.2.2.1 : ℝ) - 1)]
    have hpre : 2 * ((p.2.2.1 : ℝ) + 3) ^ 2 + (p.2.2.2 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) + 4) ≤
        32 * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) := by nlinarith [hquad hL]
    have hLM : (0 : ℝ) ≤ (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ) := by positivity
    have hA : (p.2.2.1 : ℝ) ^ 3 ≤ (p.1 : ℝ) * (p.2.1 : ℝ) *
        ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) := calc
      (p.2.2.1 : ℝ) ^ 3 ≤ 1 * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) := by linarith
      _ ≤ (p.1 : ℝ) * (p.2.1 : ℝ) * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1NK (by positivity)
    have hB : (p.1 : ℝ) * (p.2.1 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) ^ 2 +
          (p.2.2.2 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) + 4)) ≤
        32 * ((p.1 : ℝ) * (p.2.1 : ℝ) * ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ))) :=
      (mul_le_mul_of_nonneg_left hpre hNK).trans_eq (by ring)
    simp only [diPrecomputedEpochCost_apply, tpsPrecomputedEvalCost_apply, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤
        ((p.2.2.1 : ℝ) + 3) ^ 3 + (p.1 : ℝ) * (p.2.1 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) ^ 2 +
          (p.2.2.2 : ℝ) * (2 * ((p.2.2.1 : ℝ) + 3) + 4))),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2.1 : ℝ) *
        ((p.2.2.1 : ℝ) ^ 3 + (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)))]
    linarith
end Complexity
/-! ### Section 5: Unsupervised Clustering Accuracy and Hungarian Assignment -/
section ClusteringAccuracy
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] (truth pred : ι → κ)
/-- Confusion count $|\{i \in \iota : \mathrm{pred}(i) = k \wedge \mathrm{truth}(i) = l\}|$. -/
def confusionCount (k l : κ) : ℕ := (Finset.univ.filter fun i ↦ pred i = k ∧ truth i = l).card
lemma confusionCount_def : confusionCount truth pred =
    fun k l ↦ (Finset.univ.filter fun i ↦ pred i = k ∧ truth i = l).card := rfl
@[simp] lemma confusionCount_apply (k l : κ) : confusionCount truth pred k l =
    (Finset.univ.filter fun i : ι ↦ pred i = k ∧ truth i = l).card := rfl
section WithFintypeKappa
variable [Fintype κ]
/-- Unsupervised clustering accuracy over label bijections `m : Equiv.Perm κ`. -/
noncomputable def clusteringAccuracy : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : Equiv.Perm κ ↦
    (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, if truth i = m (pred i) then (1 : ℝ) else 0
lemma clusteringAccuracy_def : clusteringAccuracy truth pred =
    Finset.univ.sup' Finset.univ_nonempty fun m : Equiv.Perm κ ↦
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, if truth i = m (pred i) then (1 : ℝ) else 0 := rfl
@[simp] lemma clusteringAccuracy_apply : clusteringAccuracy truth pred =
    Finset.univ.sup' Finset.univ_nonempty fun m : Equiv.Perm κ ↦
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, if truth i = m (pred i) then (1 : ℝ) else 0 := rfl
/-- Sample match sum decomposes as the bipartite assignment weight of `confusionCount`. -/
theorem sum_ite_eq_sum_confusionCount (m : κ → κ) :
    (∑ i : ι, if truth i = m (pred i) then (1 : ℝ) else 0) =
      ∑ k : κ, (confusionCount truth pred k (m k) : ℝ) := by
  rw [← sum_clusterFiber pred]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ show (if truth i = m (pred i) then (1 : ℝ) else 0) =
    if truth i = m k then 1 else 0 by rw [(mem_clusterFiber_iff pred k i).mp hi],
    Finset.sum_boole, confusionCount_apply]; congr 2; ext i; simp [mem_clusterFiber_iff]
/-- Identification of `clusteringAccuracy` with maximum `classificationAccuracy`. -/
theorem clusteringAccuracy_eq_sup'_classificationAccuracy :
    clusteringAccuracy truth pred = Finset.univ.sup' Finset.univ_nonempty fun m : Equiv.Perm κ ↦
      classificationAccuracy Finset.univ (m ∘ pred) truth := by
  rw [clusteringAccuracy_apply]; refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦ ?_
  have hfilt : (Finset.univ.filter fun i : ι ↦ truth i = m (pred i)) =
      Finset.univ.filter fun i : ι ↦ (m ∘ pred) i = truth i := by ext i; simp [eq_comm]
  rw [classificationAccuracy_apply, Finset.sum_boole, Finset.card_univ, one_div_mul_eq_div, hfilt]
/-- Nonnegativity `0 ≤ clusteringAccuracy truth pred`. -/
theorem clusteringAccuracy_nonneg : 0 ≤ clusteringAccuracy truth pred := by
  rw [clusteringAccuracy_eq_sup'_classificationAccuracy]
  exact (classificationAccuracy_nonneg Finset.univ ((1 : Equiv.Perm κ) ∘ pred) truth).trans
    (Finset.le_sup' (fun m : Equiv.Perm κ ↦ classificationAccuracy Finset.univ (m ∘ pred) truth)
      (Finset.mem_univ (1 : Equiv.Perm κ)))
/-- Upper bound `clusteringAccuracy truth pred ≤ 1`. -/
theorem clusteringAccuracy_le_one : clusteringAccuracy truth pred ≤ 1 := by
  rw [clusteringAccuracy_eq_sup'_classificationAccuracy]
  exact Finset.sup'_le _ _ fun m _ ↦ classificationAccuracy_le_one Finset.univ (m ∘ pred) truth
private lemma clusteringAccuracy_comp_right_le (σ : Equiv.Perm κ) :
    clusteringAccuracy truth (σ ∘ pred) ≤ clusteringAccuracy truth pred := by
  simp only [clusteringAccuracy_eq_sup'_classificationAccuracy]
  exact Finset.sup'_le _ _ fun m _ ↦ Finset.le_sup'
    (fun m' : Equiv.Perm κ ↦ classificationAccuracy Finset.univ (m' ∘ pred) truth)
    (Finset.mem_univ (m * σ))
/-- Right label-permutation invariance of `clusteringAccuracy`. -/
theorem clusteringAccuracy_comp_right (σ : Equiv.Perm κ) :
    clusteringAccuracy truth (σ ∘ pred) = clusteringAccuracy truth pred :=
  le_antisymm (clusteringAccuracy_comp_right_le truth pred σ) <| by
    simpa only [show (σ⁻¹ : Equiv.Perm κ) ∘ (σ ∘ pred) = pred by ext i; simp] using
      clusteringAccuracy_comp_right_le truth (σ ∘ pred) σ⁻¹
private lemma clusteringAccuracy_comp_left_le (σ : Equiv.Perm κ) :
    clusteringAccuracy (σ ∘ truth) pred ≤ clusteringAccuracy truth pred := by
  simp only [clusteringAccuracy_eq_sup'_classificationAccuracy]
  refine Finset.sup'_le _ _ fun m _ ↦ ?_
  have hfilt : (Finset.univ.filter fun i : ι ↦ (m ∘ pred) i = (σ ∘ truth) i) =
      Finset.univ.filter fun i : ι ↦ (((σ⁻¹ * m) : Equiv.Perm κ) ∘ pred) i = truth i := by
    ext i; simp [Equiv.Perm.inv_def, σ.symm_apply_eq]
  exact (by rw [classificationAccuracy_apply, classificationAccuracy_apply, hfilt] :
    classificationAccuracy Finset.univ (m ∘ pred) (σ ∘ truth) = _).trans_le (Finset.le_sup'
      (fun m' : Equiv.Perm κ ↦ classificationAccuracy Finset.univ (m' ∘ pred) truth)
      (Finset.mem_univ (σ⁻¹ * m)))
/-- Left label-permutation invariance of `clusteringAccuracy`. -/
theorem clusteringAccuracy_comp_left (σ : Equiv.Perm κ) :
    clusteringAccuracy (σ ∘ truth) pred = clusteringAccuracy truth pred :=
  le_antisymm (clusteringAccuracy_comp_left_le truth pred σ) <| by
    simpa only [show (σ⁻¹ : Equiv.Perm κ) ∘ (σ ∘ truth) = truth by ext i; simp] using
      clusteringAccuracy_comp_left_le (σ ∘ truth) pred σ⁻¹
/-- Attainment of `clusteringAccuracy` by an optimal label bijection `m : Equiv.Perm κ`. -/
theorem exists_perm_clusteringAccuracy : ∃ m : Equiv.Perm κ,
    clusteringAccuracy truth pred = classificationAccuracy Finset.univ (m ∘ pred) truth := by
  rw [clusteringAccuracy_eq_sup'_classificationAccuracy]
  exact (Finset.exists_mem_eq_sup' Finset.univ_nonempty fun m : Equiv.Perm κ ↦
    classificationAccuracy Finset.univ (m ∘ pred) truth).imp fun _ h ↦ h.2
section NonemptySample
variable [Nonempty ι]
/-- **Perfect clustering accuracy (permutation form)** on `Equiv.Perm κ`. -/
theorem clusteringAccuracy_eq_one_iff :
    clusteringAccuracy truth pred = 1 ↔ ∃ m : Equiv.Perm κ, ∀ i : ι, truth i = m (pred i) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨m, hm⟩ ↦ le_antisymm (clusteringAccuracy_le_one truth pred) ?_⟩
  · obtain ⟨m, hm⟩ := exists_perm_clusteringAccuracy truth pred
    rw [h1, eq_comm, classificationAccuracy_eq_one_iff Finset.univ_nonempty] at hm
    exact ⟨m, fun i ↦ (hm i (Finset.mem_univ i)).symm⟩
  · rw [clusteringAccuracy_eq_sup'_classificationAccuracy,
      ← (classificationAccuracy_eq_one_iff Finset.univ_nonempty (m ∘ pred) truth).mpr
        fun i _ ↦ (hm i).symm]
    exact Finset.le_sup' (f := fun m' : Equiv.Perm κ ↦
      classificationAccuracy Finset.univ (m' ∘ pred) truth) (Finset.mem_univ m)
/-- **Perfect clustering accuracy (fiber form)**: `clusteringAccuracy = 1` iff equal fibers. -/
theorem clusteringAccuracy_eq_one_iff_clusterFiber_eq :
    clusteringAccuracy truth pred = 1 ↔
      ∀ i : ι, clusterFiber pred (pred i) = clusterFiber truth (truth i) := by
  classical rw [clusteringAccuracy_eq_one_iff]
  refine ⟨fun ⟨m, hm⟩ i ↦ by ext j; simp [hm i, hm j, m.injective.eq_iff], fun hfib ↦ ?_⟩
  have hiff : ∀ i j : ι, pred i = pred j ↔ truth i = truth j := fun i j ↦ by
    simpa only [mem_clusterFiber_iff] using Finset.ext_iff.mp (hfib j) i
  let p (k : κ) : Prop := ∃ i, pred i = k; let q (l : κ) : Prop := ∃ i, truth i = l
  let e₁ : {k // p k} ≃ {l // q l} := Equiv.ofBijective
    (fun ⟨_, hk⟩ ↦ ⟨truth hk.choose, ⟨hk.choose, rfl⟩⟩)
    ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ h ↦ Subtype.ext <|
        h₁.choose_spec.symm.trans (((hiff _ _).mpr (Subtype.mk.inj h)).trans h₂.choose_spec),
      fun ⟨_, i, rfl⟩ ↦ ⟨⟨pred i, i, rfl⟩,
        Subtype.ext ((hiff _ i).mp (⟨pred i, i, rfl⟩ : {k // p k}).2.choose_spec)⟩⟩
  let e₂ : {k // ¬ p k} ≃ {l // ¬ q l} := Fintype.equivOfCardEq <| by
    simp [Fintype.card_subtype_compl, Fintype.card_congr e₁]
  refine ⟨(Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl q)),
    fun i ↦ ?_⟩
  change truth i = Sum.elim Subtype.val Subtype.val
    (Sum.map e₁ e₂ (if h : p (pred i) then Sum.inl ⟨pred i, h⟩ else Sum.inr ⟨pred i, h⟩))
  split_ifs with h
  · exact (hiff i h.choose).mp h.choose_spec.symm
  · exact False.elim (h ⟨i, rfl⟩)
/-- **Bridge to Hungarian maximum-weight bipartite assignment (`IsFullAssignment`)**. -/
theorem exists_optimal_hungarian_clusteringAccuracy :
    let w : κ → κ → ℝ := fun k l ↦ (confusionCount truth pred k l : ℝ)
    ∃ (m : Equiv.Perm κ) (u v : κ → ℝ),
      IsFullAssignment (assignmentMatrix m.toEmbedding) ∧
        IsDualAssignmentFeasible w u v ∧ (∀ k, 0 ≤ u k) ∧
        (Fintype.card ι : ℝ) * clusteringAccuracy truth pred = ∑ k, w k (m k) ∧
        ∑ k, w k (m k) = ∑ k, u k + ∑ l, v l ∧
        ∀ ρ : κ → κ → ℝ, IsFullAssignment ρ →
          (∑ k, ∑ l, ρ k l * w k l) ≤ (Fintype.card ι : ℝ) * clusteringAccuracy truth pred := by
  intro w; obtain ⟨σ, u, v, huv, hu, heq⟩ :=
    exists_optimal_bipartite_assignment_of_nonneg (w := w) (fun _ _ ↦ Nat.cast_nonneg _) le_rfl
  let m := Equiv.ofBijective σ ⟨σ.injective, Finite.surjective_of_injective σ.injective⟩
  have hsum_m : ∑ k, w k (m k) = ∑ k, w k (σ k) := rfl
  let obj (m' : Equiv.Perm κ) : ℝ :=
    (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, if truth i = m' (pred i) then (1 : ℝ) else 0
  have hacc : clusteringAccuracy truth pred = (1 / (Fintype.card ι : ℝ)) * ∑ k, w k (m k) := by
    rw [clusteringAccuracy_apply]; refine le_antisymm (Finset.sup'_le _ _ fun m' _ ↦ ?_) ?_
    · rw [sum_ite_eq_sum_confusionCount]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hsum_m, heq]; exact bipartite_assignment_weak_duality huv m'.toEmbedding
    · simpa only [obj, sum_ite_eq_sum_confusionCount] using Finset.le_sup' obj (Finset.mem_univ m)
  have hacc_eq : (Fintype.card ι : ℝ) * clusteringAccuracy truth pred = ∑ k, w k (m k) := by
    rw [hacc, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      one_mul]
  refine ⟨m, u, v, isFullAssignment_assignmentMatrix m.toEmbedding, huv, hu, hacc_eq,
    hsum_m.trans heq, fun ρ hρ ↦ ?_⟩
  rw [hacc_eq, hsum_m, heq]; exact isFullAssignment_weak_duality huv hρ
end NonemptySample
end WithFintypeKappa
end ClusteringAccuracy
end Papers.arxiv_2012_09743
