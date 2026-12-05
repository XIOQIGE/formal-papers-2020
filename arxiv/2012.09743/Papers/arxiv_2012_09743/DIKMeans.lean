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

public import Papers.arxiv_2012_09743.ThinPlateSpline
public import Papers.arxiv_2012_09743.SimilarityInvariance
public import Papers.arxiv_2012_09743.CentroidClustering

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End TPS Deformation-Invariant $K$-Means Integration and $2 \times 2$ Image Witnesses

Connects the Thin-Plate Spline (TPS) resampling operator, the deformation-invariant (DI)
quasipseudosemimetric similarity, and spherical Fréchet centroid clustering end-to-end on discrete
$W \times H$ images `EuclideanSpace ℝ (Fin W × Fin H)` for `arXiv:2012.09743v1`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `planarAffineLinearEquiv`, `finrank_planarAffineMap`, `imageCoordShift`,
  `not_isLinear_imageCoordShift`: $6$-dimensional planar affine space and nonlinearity of image
  coordinate translation.
* `tpsFlatTransform`, `tpsOrbit`, `tpsDist`, `tpsSqDist`,
  `tpsDist_isPremetric_and_eq_zero_iff`, `tpsDist_isPremetric_stdTriangleLandmarks`,
  `tpsDist_isPremetric_squareGridLandmarks`, `exists_isMinOn_tpsSqDist`: flattened
  $\mathbb{R}^{2\ell}$ TPS operator, orbit, premetric and orbit-closure zero-distance theorem, and
  compact attainment.
* `tpsDist_nonSeparation_and_asymmetry`, `tpsDist_nonSeparation_and_asymmetry_stdTriangle`,
  `tpsDist_threeOrbit_triangle_failure`, `tpsDist_threeOrbit_triangle_failure_stdTriangle`:
  concrete $2 \times 2$ TPS image witnesses for non-separation, orbit/distance asymmetry, and
  three-orbit triangle-inequality failure (including $\ell = 4$ `squareGridLandmarks`).
* `eq_sphericalAlignedCentroid_of_isMinOn_deformationSqDist`,
  `tps_sphericalAlignedCentroid_optimality`,
  `tps_antitone_diJointDistortion_spherical_iterate`, `tps_diKMeans_squareGrid_witness`,
  `tps_diKMeans_squareGrid_dist_and_planarL1Dist_witness`,
  `tps_centroid_errata_witnesses`: spherical envelope theorem, TPS Lloyd descent, non-affine
  $\ell = 4$ (`squareGridLandmarks` / `squareShearLandmarks`) $4$-image $2$-cluster recovery
  witnesses, and $2 \times 2$ TPS centroid counterexamples.

## Source correspondence
* `arXiv:2012.09743v1`, `cvpr.tex:182-185` (Sec. 2.1): `finrank_planarAffineMap`,
  `not_isLinear_imageCoordShift`.
* `arXiv:2012.09743v1`, `cvpr.tex` Secs. 2–3 (Eq. (1), Eq. (3), Proposition 1, Eq. (4),
  `cvpr.tex:452-461`) & `appendix.tex:13-59` (Sec. 7.1 Definition 1, Sec. 7.2 Eq. (7)):
  `tpsFlatTransform`, `tpsOrbit`, `tpsDist`, `tpsSqDist`,
  `tpsDist_isPremetric_and_eq_zero_iff`, `tpsDist_isPremetric_squareGridLandmarks`,
  `tpsDist_nonSeparation_and_asymmetry`, `tpsDist_threeOrbit_triangle_failure`,
  `eq_sphericalAlignedCentroid_of_isMinOn_deformationSqDist`, `tps_diKMeans_squareGrid_witness`,
  `tps_diKMeans_squareGrid_dist_and_planarL1Dist_witness`,
  `tps_centroid_errata_witnesses`.

## Formalization Notes
* `arXiv:2012.09743v1` (`appendix.tex:13-36`, Sec. 7.1): `tpsDist` vanishes iff
  $\mu \in \overline{\mathcal{O}(x)}$, and `tpsOrbit` on $2 \times 2$ images is asymmetric.
* `arXiv:2012.09743v1` (`cvpr.tex:452-461`, Sec. 3.2 Proposition 1): unit-sphere minimization of
  $\sum_{i \in C_k} d(x_i, \mu)$ requires a nonzero aligned mean and positive proportionality.
-/

@[expose] public section
namespace Papers.arxiv_2012_09743
open Set Function ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Planar Affine 6-Parameter Dimension and Nonlinearity of Image Translation -/

/-- Linear equivalence identifying `PlanarPt →ᵃ[ℝ] PlanarPt` with
`(PlanarPt →ₗ[ℝ] PlanarPt) × PlanarPt` via `A ↦ (A.linear, A 0)`. -/
noncomputable def planarAffineLinearEquiv :
    (PlanarPt →ᵃ[ℝ] PlanarPt) ≃ₗ[ℝ] (PlanarPt →ₗ[ℝ] PlanarPt) × PlanarPt where
  toFun A := (A.linear, A 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    { toFun := fun q ↦ p.1 q + p.2
      linear := p.1
      map_vadd' := fun q v ↦ by simp [vadd_eq_add, add_assoc, add_left_comm] }
  left_inv A := by
    ext q c; simpa [vadd_eq_add, add_zero] using congrArg (fun v ↦ v c) (A.map_vadd 0 q).symm
  right_inv p := Prod.ext rfl (by simp)
/-- Forward evaluation of `planarAffineLinearEquiv`. -/
@[simp] theorem planarAffineLinearEquiv_apply (A : PlanarPt →ᵃ[ℝ] PlanarPt) :
    planarAffineLinearEquiv A = (A.linear, A 0) := rfl
/-- Inverse evaluation of `planarAffineLinearEquiv` at a planar point `q`. -/
@[simp] theorem planarAffineLinearEquiv_symm_apply
    (p : (PlanarPt →ₗ[ℝ] PlanarPt) × PlanarPt) (q : PlanarPt) :
    planarAffineLinearEquiv.symm p q = p.1 q + p.2 := rfl
/-- Planar affine maps `PlanarPt →ᵃ[ℝ] PlanarPt` form a $6$-dimensional real vector space. -/
theorem finrank_planarAffineMap : Module.finrank ℝ (PlanarPt →ᵃ[ℝ] PlanarPt) = 6 := by
  rw [planarAffineLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_linearMap,
    finrank_euclideanSpace_fin]
/-- Image resampling operator induced by shifting pixel coordinates by `v : PlanarPt`. -/
noncomputable def imageCoordShift {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H))
    (v : PlanarPt) : EuclideanSpace ℝ (Fin W × Fin H) :=
  WithLp.toLp 2 fun idx ↦ bilinearInterp x (pixelCoord idx - v)
/-- Definitional formula for `imageCoordShift`. -/
theorem imageCoordShift_def {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H)) (v : PlanarPt) :
    imageCoordShift x v = WithLp.toLp 2 fun idx ↦ bilinearInterp x (pixelCoord idx - v) := rfl
/-- Pixelwise evaluation of `imageCoordShift`. -/
@[simp] theorem imageCoordShift_apply {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H))
    (v : PlanarPt) (idx : Fin W × Fin H) :
    imageCoordShift x v idx = bilinearInterp x (pixelCoord idx - v) := rfl
/-- Zero coordinate shift reproduces the input image `x`. -/
@[simp] theorem imageCoordShift_zero {W H : ℕ} (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    imageCoordShift x 0 = x := by
  ext idx; rw [imageCoordShift_apply, sub_zero, bilinearInterp_pixelCoord]
/-- Coordinate translation induces a genuinely nonlinear operator in image space: for
$x = e_{(0,0)}$ on `EuclideanSpace ℝ (Fin 2 × Fin 2)`, even the origin-centered shift map
$v \mapsto \mathrm{imageCoordShift}\, x\, v - \mathrm{imageCoordShift}\, x\, 0$ fails
additivity. -/
theorem not_isLinear_imageCoordShift :
    let x : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let e₀ : PlanarPt := EuclideanSpace.single 0 1
    let f := fun v : PlanarPt ↦ imageCoordShift x v - imageCoordShift x 0
    f (e₀ + e₀) ≠ f e₀ + f e₀ ∧ ¬ IsLinearMap ℝ f ∧ ¬ IsLinearMap ℝ (imageCoordShift x) := by
  intro x e₀ f
  have htent : ∀ p : PlanarPt,
      bilinearInterp x p = max 0 (1 - |p 0 - 1|) * max 0 (1 - |p 1 - 1|) := fun p ↦ by
    rw [bilinearInterp_eq_sum_tent, Finset.sum_eq_single (0, 0)]
    · simp [x]
    · intro idx _ hne; simp [x, hne]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hf1 : f e₀ (0, 0) = -1 := by simp [f, htent, x, e₀, pixelCoord_apply]
  have hf2 : f (e₀ + e₀) (0, 0) = -1 := by simp [f, htent, x, e₀, pixelCoord_apply]; norm_num
  have hne : f (e₀ + e₀) ≠ f e₀ + f e₀ := fun heq ↦ by
    have hval := congrArg (fun y : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ y (0, 0)) heq
    simp only [PiLp.add_apply, hf1, hf2] at hval; norm_num at hval
  refine ⟨hne, fun hlin ↦ hne (hlin.map_add e₀ e₀), fun hlin ↦ ?_⟩
  have h0 : imageCoordShift x 0 (0, 0) = 0 := by rw [hlin.map_zero]; rfl
  rw [imageCoordShift_zero] at h0; simp [x] at h0

/-! ### 2. Flattened `ℝ^{2ℓ}` TPS Operator, TPS Orbit, and TPS Similarity -/

/-- Flattened TPS image operator $\mathrm{TPS}_\ell(x; \nu)$ parameterized by
`ν : EuclideanSpace ℝ (Fin (2 * ℓ))` via `landmarkFlattenEquiv ℓ`. -/
noncomputable def tpsFlatTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H))
    (ν : EuclideanSpace ℝ (Fin (2 * ℓ))) : EuclideanSpace ℝ (Fin W × Fin H) :=
  tpsTransform distFn ν_s x ((landmarkFlattenEquiv ℓ).symm ν)
/-- Definitional formula for `tpsFlatTransform`. -/
theorem tpsFlatTransform_def {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H))
    (ν : EuclideanSpace ℝ (Fin (2 * ℓ))) : tpsFlatTransform distFn ν_s x ν =
      tpsTransform distFn ν_s x ((landmarkFlattenEquiv ℓ).symm ν) := rfl
/-- Pixelwise evaluation of `tpsFlatTransform`. -/
@[simp] theorem tpsFlatTransform_apply {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H))
    (ν : EuclideanSpace ℝ (Fin (2 * ℓ))) (idx : Fin W × Fin H) :
    tpsFlatTransform distFn ν_s x ν idx = bilinearInterp x
      (tpsCoordMap distFn ν_s ((landmarkFlattenEquiv ℓ).symm ν) (pixelCoord idx)) := rfl
/-- Compatibility of `tpsFlatTransform` with `landmarkFlattenEquiv ℓ`. -/
@[simp] theorem tpsFlatTransform_landmarkFlattenEquiv {W H ℓ : ℕ}
    (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    (x : EuclideanSpace ℝ (Fin W × Fin H)) (ν_t : Fin ℓ → PlanarPt) :
    tpsFlatTransform distFn ν_s x (landmarkFlattenEquiv ℓ ν_t) =
      tpsTransform distFn ν_s x ν_t := by
  rw [tpsFlatTransform_def, LinearEquiv.symm_apply_apply]
/-- Identity reproduction of `tpsFlatTransform` at `landmarkFlattenEquiv ℓ ν_s`. -/
theorem tpsFlatTransform_self {W H ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    tpsFlatTransform distFn ν_s x (landmarkFlattenEquiv ℓ ν_s) = x := by
  rw [tpsFlatTransform_landmarkFlattenEquiv, tpsTransform_self hUnit]
/-- Continuity of `tpsFlatTransform distFn ν_s x` on `EuclideanSpace ℝ (Fin (2 * ℓ))`. -/
theorem continuous_tpsFlatTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    Continuous (tpsFlatTransform distFn ν_s x) :=
  (continuous_tpsTransform distFn ν_s x).comp
    (landmarkFlattenEquiv ℓ).symm.toLinearMap.continuous_of_finiteDimensional
private lemma range_comp_tpsFlatTransform {W H ℓ : ℕ} {α : Type*}
    (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    (x : EuclideanSpace ℝ (Fin W × Fin H)) (g : EuclideanSpace ℝ (Fin W × Fin H) → α) :
    (Set.range fun ν ↦ g (tpsFlatTransform distFn ν_s x ν)) =
      Set.range fun ν_t ↦ g (tpsTransform distFn ν_s x ν_t) := by
  ext r; refine ⟨fun ⟨ν, h⟩ ↦ ?_, fun ⟨ν_t, h⟩ ↦ ?_⟩
  · exact ⟨(landmarkFlattenEquiv ℓ).symm ν, by dsimp only at h ⊢; rwa [tpsFlatTransform_def] at h⟩
  · refine ⟨landmarkFlattenEquiv ℓ ν_t, ?_⟩
    dsimp only at h ⊢; rwa [tpsFlatTransform_landmarkFlattenEquiv]
/-- TPS deformation orbit $\mathcal{O}(x) = \{\mathrm{TPS}_\ell(x; \nu) \mid \nu \in
\mathbb{R}^{2\ell}\}$. -/
noncomputable def tpsOrbit {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    Set (EuclideanSpace ℝ (Fin W × Fin H)) := deformationOrbit (tpsFlatTransform distFn ν_s) x
/-- Definitional formula for `tpsOrbit`. -/
theorem tpsOrbit_def {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    tpsOrbit distFn ν_s x = deformationOrbit (tpsFlatTransform distFn ν_s) x := rfl
/-- Membership characterization for `tpsOrbit`. -/
@[simp] theorem mem_tpsOrbit_iff {W H ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} {x y : EuclideanSpace ℝ (Fin W × Fin H)} :
    y ∈ tpsOrbit distFn ν_s x ↔
      ∃ ν : EuclideanSpace ℝ (Fin (2 * ℓ)), tpsFlatTransform distFn ν_s x ν = y := by
  rw [tpsOrbit_def, mem_deformationOrbit_iff]
/-- Equivalence between flattened and unflattened landmark ranges in `tpsOrbit`. -/
theorem tpsOrbit_eq_range_tpsTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x : EuclideanSpace ℝ (Fin W × Fin H)) :
    tpsOrbit distFn ν_s x = Set.range (tpsTransform distFn ν_s x) := by
  rw [tpsOrbit_def, deformationOrbit_def]; exact range_comp_tpsFlatTransform distFn ν_s x id
/-- Every image `x` belongs to its own `tpsOrbit` when `tpsSaddleMatrix distFn ν_s` is a unit. -/
theorem mem_tpsOrbit_self {W H ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (x : EuclideanSpace ℝ (Fin W × Fin H)) : x ∈ tpsOrbit distFn ν_s x :=
  mem_tpsOrbit_iff.mpr ⟨landmarkFlattenEquiv ℓ ν_s, tpsFlatTransform_self hUnit x⟩
/-- Unsquared TPS deformation similarity $\inf_{\nu \in \mathbb{R}^{2\ell}}
\|\mathrm{TPS}_\ell(x; \nu) - \mu\|$. -/
noncomputable def tpsDist {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x μ : EuclideanSpace ℝ (Fin W × Fin H)) : ℝ :=
  deformationDist (tpsFlatTransform distFn ν_s) x μ
/-- Definitional formula for `tpsDist`. -/
theorem tpsDist_def {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    (x μ : EuclideanSpace ℝ (Fin W × Fin H)) :
    tpsDist distFn ν_s x μ = deformationDist (tpsFlatTransform distFn ν_s) x μ := rfl
/-- Squared TPS deformation similarity $\inf_{\nu \in \mathbb{R}^{2\ell}}
\|\mathrm{TPS}_\ell(x; \nu) - \mu\|^2$. -/
noncomputable def tpsSqDist {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x μ : EuclideanSpace ℝ (Fin W × Fin H)) : ℝ :=
  deformationSqDist (tpsFlatTransform distFn ν_s) x μ
/-- Definitional formula for `tpsSqDist`. -/
theorem tpsSqDist_def {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    (x μ : EuclideanSpace ℝ (Fin W × Fin H)) :
    tpsSqDist distFn ν_s x μ = deformationSqDist (tpsFlatTransform distFn ν_s) x μ := rfl
/-- Squared TPS similarity equals the square of unsquared TPS similarity. -/
theorem tpsSqDist_eq_sq_tpsDist {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x μ : EuclideanSpace ℝ (Fin W × Fin H)) :
    tpsSqDist distFn ν_s x μ = (tpsDist distFn ν_s x μ) ^ 2 := by
  rw [tpsSqDist_def, tpsDist_def]
  exact deformationSqDist_eq_sq_deformationDist (tpsFlatTransform distFn ν_s) x μ
/-- Unflattened landmark-tuple infimum representation of `tpsDist`. -/
theorem tpsDist_eq_sInf_tpsTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x μ : EuclideanSpace ℝ (Fin W × Fin H)) : tpsDist distFn ν_s x μ =
      sInf (Set.range fun ν_t : Fin ℓ → PlanarPt ↦ ‖tpsTransform distFn ν_s x ν_t - μ‖) := by
  rw [tpsDist_def, deformationDist_def]
  exact congrArg sInf (range_comp_tpsFlatTransform distFn ν_s x fun y ↦ ‖y - μ‖)
/-- Unflattened landmark-tuple infimum representation of `tpsSqDist`. -/
theorem tpsSqDist_eq_sInf_tpsTransform {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x μ : EuclideanSpace ℝ (Fin W × Fin H)) : tpsSqDist distFn ν_s x μ =
      sInf (Set.range fun ν_t : Fin ℓ → PlanarPt ↦ ‖tpsTransform distFn ν_s x ν_t - μ‖ ^ 2) := by
  rw [tpsSqDist_def, deformationSqDist_def]
  exact congrArg sInf (range_comp_tpsFlatTransform distFn ν_s x fun y ↦ ‖y - μ‖ ^ 2)
/-- Compact attainment of the squared TPS alignment objective on any nonempty compact set `K`. -/
theorem exists_isMinOn_tpsSqDist {W H ℓ : ℕ} (distFn : PlanarPt → PlanarPt → ℝ)
    (ν_s : Fin ℓ → PlanarPt) (x μ : EuclideanSpace ℝ (Fin W × Fin H))
    {K : Set (EuclideanSpace ℝ (Fin (2 * ℓ)))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ νStar ∈ K, IsMinOn (fun ν ↦ ‖tpsFlatTransform distFn ν_s x ν - μ‖ ^ 2) K νStar :=
  exists_isMinOn_deformationSqDist hK hne (continuous_tpsFlatTransform distFn ν_s x)
/-- End-to-end TPS premetric and orbit-closure zero-distance theorem whenever
`tpsSaddleMatrix distFn ν_s` is invertible. -/
theorem tpsDist_isPremetric_and_eq_zero_iff {W H ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s)) :
    QuasiUniformity.IsPremetric (tpsDist (W := W) (H := H) distFn ν_s) ∧
      QuasiUniformity.IsPremetric (tpsSqDist (W := W) (H := H) distFn ν_s) ∧
      ∀ x μ : EuclideanSpace ℝ (Fin W × Fin H),
        tpsDist distFn ν_s x μ = 0 ↔ μ ∈ closure (tpsOrbit distFn ν_s x) := by
  have hid : ∀ x : EuclideanSpace ℝ (Fin W × Fin H),
      x ∈ closure (deformationOrbit (tpsFlatTransform distFn ν_s) x) :=
    fun x ↦ subset_closure (by rw [← tpsOrbit_def]; exact mem_tpsOrbit_self hUnit x)
  refine ⟨isPremetric_deformationDist hid, isPremetric_deformationSqDist hid, fun x μ ↦ ?_⟩
  rw [tpsDist_def, tpsOrbit_def]
  exact deformationDist_eq_zero_iff_mem_closure (tpsFlatTransform distFn ν_s) x μ
/-- Unconditional premetric and orbit-closure zero-distance theorem for `stdTriangleLandmarks`
under any radial distance function `distFn` (including `dist` and `planarL1Dist`). -/
theorem tpsDist_isPremetric_stdTriangleLandmarks {W H : ℕ} (distFn : PlanarPt → PlanarPt → ℝ) :
    QuasiUniformity.IsPremetric (tpsDist (W := W) (H := H) distFn stdTriangleLandmarks) ∧
      QuasiUniformity.IsPremetric (tpsSqDist (W := W) (H := H) distFn stdTriangleLandmarks) ∧
      ∀ x μ : EuclideanSpace ℝ (Fin W × Fin H),
        tpsDist distFn stdTriangleLandmarks x μ = 0 ↔
          μ ∈ closure (tpsOrbit distFn stdTriangleLandmarks x) :=
  tpsDist_isPremetric_and_eq_zero_iff (isUnit_tpsSaddleMatrix_stdTriangleLandmarks distFn)
/-- Unconditional premetric and orbit-closure zero-distance theorem on the $4$-landmark
`squareGridLandmarks` for both Euclidean `dist` and `planarL1Dist`. -/
theorem tpsDist_isPremetric_squareGridLandmarks {W H : ℕ} :
    (QuasiUniformity.IsPremetric (tpsDist (W := W) (H := H) dist squareGridLandmarks) ∧
      QuasiUniformity.IsPremetric (tpsSqDist (W := W) (H := H) dist squareGridLandmarks) ∧
      ∀ x μ : EuclideanSpace ℝ (Fin W × Fin H),
        tpsDist dist squareGridLandmarks x μ = 0 ↔
          μ ∈ closure (tpsOrbit dist squareGridLandmarks x)) ∧
    (QuasiUniformity.IsPremetric (tpsDist (W := W) (H := H) planarL1Dist squareGridLandmarks) ∧
      QuasiUniformity.IsPremetric (tpsSqDist (W := W) (H := H) planarL1Dist squareGridLandmarks) ∧
      ∀ x μ : EuclideanSpace ℝ (Fin W × Fin H),
        tpsDist planarL1Dist squareGridLandmarks x μ = 0 ↔
          μ ∈ closure (tpsOrbit planarL1Dist squareGridLandmarks x)) :=
  ⟨tpsDist_isPremetric_and_eq_zero_iff
    isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks.1,
    tpsDist_isPremetric_and_eq_zero_iff
      isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks.2⟩

/-! ### 3. Concrete `2 × 2` TPS Image Witnesses for Non-Separation and Asymmetry -/

/-- Nonnegativity preservation of `bilinearInterp` for pixelwise nonnegative images. -/
theorem bilinearInterp_nonneg {W H : ℕ} {x : EuclideanSpace ℝ (Fin W × Fin H)}
    (hx : ∀ idx, 0 ≤ x idx) (p : PlanarPt) : 0 ≤ bilinearInterp x p := by
  rw [bilinearInterp_eq_sum_tent]; exact Finset.sum_nonneg fun idx _ ↦
    mul_nonneg (mul_nonneg (hx idx) (le_max_left _ _)) (le_max_left _ _)
/-- Nonpositivity preservation of `bilinearInterp` for pixelwise nonpositive images. -/
theorem bilinearInterp_nonpos {W H : ℕ} {x : EuclideanSpace ℝ (Fin W × Fin H)}
    (hx : ∀ idx, x idx ≤ 0) (p : PlanarPt) : bilinearInterp x p ≤ 0 := by
  rw [bilinearInterp_eq_sum_tent]; exact Finset.sum_nonpos fun idx _ ↦
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hx idx) (le_max_left _ _)) (le_max_left _ _)
/-- Global upper-bound preservation of `bilinearInterp`: if all pixels lie in `[0, M]` (`0 ≤ M`),
then `bilinearInterp x p ≤ M` at every planar point `p` (including out-of-grid coordinates). -/
theorem bilinearInterp_le_of_le {W H : ℕ} {x : EuclideanSpace ℝ (Fin W × Fin H)} (M : ℝ)
    (hM : 0 ≤ M) (hx : ∀ idx, 0 ≤ x idx ∧ x idx ≤ M) (p : PlanarPt) :
    bilinearInterp x p ≤ M := by
  rw [bilinearInterp_def]
  have hcell : ∀ t h : Fin 2, (∑ idx : Fin W × Fin H,
      if ⌊p 0⌋ + (t.val : ℤ) = (idx.1.val : ℤ) + 1 ∧
          ⌊p 1⌋ + (h.val : ℤ) = (idx.2.val : ℤ) + 1 then
        x idx * bilinearCornerWeight p t h else 0) ≤ M * bilinearCornerWeight p t h := by
    intro t h; have hw : 0 ≤ bilinearCornerWeight p t h := bilinearCornerWeight_nonneg p t h
    by_cases hex : ∃ idx : Fin W × Fin H,
        ⌊p 0⌋ + (t.val : ℤ) = (idx.1.val : ℤ) + 1 ∧ ⌊p 1⌋ + (h.val : ℤ) = (idx.2.val : ℤ) + 1
    · rcases hex with ⟨idx₀, h₀⟩; rw [Finset.sum_eq_single idx₀]
      · simp only [h₀, and_self, ↓reduceIte]; exact mul_le_mul_of_nonneg_right (hx idx₀).2 hw
      · exact fun idx _ hne ↦ ite_eq_right_iff.mpr fun ⟨hu, hv⟩ ↦
          (hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))).elim
      · exact fun hmem ↦ (hmem (Finset.mem_univ idx₀)).elim
    · rw [Finset.sum_eq_zero fun idx _ ↦ ite_eq_right_iff.mpr fun h ↦ (hex ⟨idx, h⟩).elim]
      exact mul_nonneg hM hw
  calc (∑ t : Fin 2, ∑ h : Fin 2, _)
      ≤ ∑ t : Fin 2, ∑ h : Fin 2, M * bilinearCornerWeight p t h :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun h _ ↦ hcell t h
    _ = M * ∑ t : Fin 2, ∑ h : Fin 2, bilinearCornerWeight p t h := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_bilinearCornerWeight, mul_one]
/-- Out-of-bounds vanishing of `bilinearInterp` whenever `p 0 ≥ W + 1`. -/
theorem bilinearInterp_eq_zero_of_width_add_one_le {W H : ℕ}
    (x : EuclideanSpace ℝ (Fin W × Fin H)) {p : PlanarPt} (hp : (W : ℝ) + 1 ≤ p 0) :
    bilinearInterp x p = 0 := by
  rw [bilinearInterp_eq_sum_tent]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hi : (idx.1.val : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast Nat.succ_le_of_lt idx.1.isLt
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), mul_zero, zero_mul]
private lemma norm_sq_image2x2 (z : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    ‖z‖ ^ 2 = z (0, 0) ^ 2 + z (0, 1) ^ 2 + z (1, 0) ^ 2 + z (1, 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
private lemma two_le_norm_sub_const_two {y : EuclideanSpace ℝ (Fin 2 × Fin 2)}
    (hy : ∀ idx, y idx ≤ 1) :
    (2 : ℝ) ≤ ‖y - WithLp.toLp 2 fun _ : Fin 2 × Fin 2 ↦ (2 : ℝ)‖ := by
  let x₂ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  have hsq : 4 ≤ ‖y - x₂‖ ^ 2 := by
    rw [norm_sq_image2x2]; simp only [PiLp.sub_apply, x₂]
    have h00 := hy (0, 0); have h01 := hy (0, 1); have h10 := hy (1, 0); have h11 := hy (1, 1)
    change 4 ≤ (y (0, 0) - 2) ^ 2 + (y (0, 1) - 2) ^ 2 + (y (1, 0) - 2) ^ 2 + (y (1, 1) - 2) ^ 2
    nlinarith
  nlinarith [norm_nonneg (y - x₂)]
private lemma tpsTransform_const_affine {W H ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s))
    (x : EuclideanSpace ℝ (Fin W × Fin H)) (q : PlanarPt) :
    tpsTransform distFn ν_s x (fun i ↦ AffineMap.const ℝ PlanarPt q (ν_s i)) =
      WithLp.toLp 2 fun _ ↦ bilinearInterp x q := by
  ext idx; rw [tpsTransform_apply,
    tpsCoordMap_affine_eq hUnit (AffineMap.const ℝ PlanarPt q) (fun _ ↦ rfl)]; rfl
/-- Concrete $2 \times 2$ TPS witness for non-separation, orbit asymmetry, and distance asymmetry
for any source landmark grid `ν_s` with invertible `tpsSaddleMatrix distFn ν_s`: for
$x_1 = e_{(0,0)}$ and $x_0 = 0$, $x_0 \in \mathcal{O}(x_1)$ and $d(x_1, x_0) = 0$, whereas
$x_1 \notin \mathcal{O}(x_0)$ and $d(x_0, x_1) = 1$. -/
theorem tpsDist_nonSeparation_and_asymmetry {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s)) :
    let x₁ : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let x₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := 0
    x₁ ≠ x₀ ∧ x₀ ∈ tpsOrbit distFn ν_s x₁ ∧ x₁ ∉ tpsOrbit distFn ν_s x₀ ∧
      tpsDist distFn ν_s x₁ x₀ = 0 ∧ tpsDist distFn ν_s x₀ x₁ = 1 ∧
      tpsDist distFn ν_s x₁ x₀ ≠ tpsDist distFn ν_s x₀ x₁ := by
  intro x₁ x₀
  have hx10 : x₁ ≠ x₀ := fun h ↦ by
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) h
    simp [x₁, x₀] at h00
  have hmem10 : x₀ ∈ tpsOrbit distFn ν_s x₁ := by
    rw [tpsOrbit_eq_range_tpsTransform]; let q : PlanarPt := WithLp.toLp 2 ![10, 10]
    refine ⟨fun i ↦ AffineMap.const ℝ PlanarPt q (ν_s i), ?_⟩
    rw [tpsTransform_const_affine hUnit x₁ q]
    have hq0 := bilinearInterp_eq_zero_of_width_add_one_le x₁ (p := q)
      (by change (2 : ℝ) + 1 ≤ 10; norm_num)
    ext idx; simp [hq0, x₀]
  have hflat0 : ∀ ν, tpsFlatTransform distFn ν_s x₀ ν = 0 := fun ν ↦ by
    ext idx; rw [tpsFlatTransform_apply, bilinearInterp_eq_sum_tent]; simp [x₀]
  have hnot01 : x₁ ∉ tpsOrbit distFn ν_s x₀ := by
    rw [mem_tpsOrbit_iff]; rintro ⟨ν, hν⟩; rw [hflat0 ν] at hν; exact hx10 hν.symm
  have hd10 : tpsDist distFn ν_s x₁ x₀ = 0 :=
    ((tpsDist_isPremetric_and_eq_zero_iff hUnit).2.2 x₁ x₀).mpr (subset_closure hmem10)
  have hd01 : tpsDist distFn ν_s x₀ x₁ = 1 := by
    rw [tpsDist_def, deformationDist_def]
    have hnorm : ∀ ν, ‖tpsFlatTransform distFn ν_s x₀ ν - x₁‖ = 1 := fun ν ↦ by
      rw [hflat0 ν, zero_sub, norm_neg]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2 × Fin 2)).1 (0, 0)
    simp only [hnorm, Set.range_const, csInf_singleton]
  exact ⟨hx10, hmem10, hnot01, hd10, hd01, by rw [hd10, hd01]; norm_num⟩
/-- Specialization of `tpsDist_nonSeparation_and_asymmetry` to `stdTriangleLandmarks`. -/
theorem tpsDist_nonSeparation_and_asymmetry_stdTriangle (distFn : PlanarPt → PlanarPt → ℝ) :
    let x₁ : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let x₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := 0
    x₁ ≠ x₀ ∧ x₀ ∈ tpsOrbit distFn stdTriangleLandmarks x₁ ∧
      x₁ ∉ tpsOrbit distFn stdTriangleLandmarks x₀ ∧
      tpsDist distFn stdTriangleLandmarks x₁ x₀ = 0 ∧
      tpsDist distFn stdTriangleLandmarks x₀ x₁ = 1 ∧
      tpsDist distFn stdTriangleLandmarks x₁ x₀ ≠ tpsDist distFn stdTriangleLandmarks x₀ x₁ :=
  tpsDist_nonSeparation_and_asymmetry (isUnit_tpsSaddleMatrix_stdTriangleLandmarks distFn)
/-- Concrete $2 \times 2$ TPS witness for three-orbit triangle-inequality failure for any source
landmark grid `ν_s` with invertible `tpsSaddleMatrix distFn ν_s`: $x, x', x''$ lie on three
pairwise distinct TPS orbits, yet $d(x, x') + d(x', x'') < 3/2 + 0 < 2 \le d(x, x'')$. -/
theorem tpsDist_threeOrbit_triangle_failure {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s)) :
    let x : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let x' : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      (2 : ℝ) • EuclideanSpace.single (0, 0) 1 - (1 / 2 : ℝ) • EuclideanSpace.single (0, 1) 1
    let x'' : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    tpsOrbit distFn ν_s x ≠ tpsOrbit distFn ν_s x' ∧
      tpsOrbit distFn ν_s x ≠ tpsOrbit distFn ν_s x'' ∧
      tpsOrbit distFn ν_s x' ≠ tpsOrbit distFn ν_s x'' ∧
      tpsDist distFn ν_s x x' + tpsDist distFn ν_s x' x'' < tpsDist distFn ν_s x x'' := by
  intro x x' x''
  have hx_le : ∀ y ∈ tpsOrbit distFn ν_s x, ∀ idx, y idx ≤ 1 := by
    rintro y ⟨ν, rfl⟩ idx; rw [tpsFlatTransform_apply]
    refine bilinearInterp_le_of_le 1 zero_le_one (fun j ↦ ?_) _
    rcases j with ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [x]
  have hx'_00 : x' (0, 0) = 2 := by simp [x']
  have hx'_01 : x' (0, 1) = -1 / 2 := by simp [x']; norm_num
  have horb_xx' : tpsOrbit distFn ν_s x ≠ tpsOrbit distFn ν_s x' := fun h ↦ by
    linarith [hx_le x' (h ▸ mem_tpsOrbit_self hUnit x') (0, 0)]
  have horb_xx'' : tpsOrbit distFn ν_s x ≠ tpsOrbit distFn ν_s x'' := fun h ↦ by
    have hle := hx_le x'' (h ▸ mem_tpsOrbit_self hUnit x'') (0, 0)
    change (2 : ℝ) ≤ 1 at hle; linarith
  have horb_x'x'' : tpsOrbit distFn ν_s x' ≠ tpsOrbit distFn ν_s x'' := fun h ↦ by
    rcases mem_tpsOrbit_iff.mp (h.symm ▸ mem_tpsOrbit_self hUnit x') with ⟨ν, hν⟩
    have hnn : 0 ≤ tpsFlatTransform distFn ν_s x'' ν (0, 1) := by
      rw [tpsFlatTransform_apply]
      exact bilinearInterp_nonneg (fun _ ↦ by change (0 : ℝ) ≤ 2; norm_num) _
    rw [hν, hx'_01] at hnn; linarith
  have hd_xx' : tpsDist distFn ν_s x x' < 3 / 2 := by
    have hle : tpsDist distFn ν_s x x' ≤ ‖x - x'‖ := by
      rw [tpsDist_def]; exact (deformationDist_le (tpsFlatTransform distFn ν_s)
        x x' (landmarkFlattenEquiv ℓ ν_s)).trans_eq (by rw [tpsFlatTransform_self hUnit])
    have hsq : ‖x - x'‖ ^ 2 = 5 / 4 := by rw [norm_sq_image2x2]; simp [x, x']; norm_num
    exact lt_of_le_of_lt hle (by nlinarith [norm_nonneg (x - x')])
  have hd_x'x'' : tpsDist distFn ν_s x' x'' = 0 := by
    refine ((tpsDist_isPremetric_and_eq_zero_iff hUnit).2.2 x' x'').mpr (subset_closure ?_)
    let p₀ := pixelCoord ((0 : Fin 2), (0 : Fin 2)); rw [tpsOrbit_eq_range_tpsTransform]
    refine ⟨fun i ↦ AffineMap.const ℝ PlanarPt p₀ (ν_s i), ?_⟩
    rw [tpsTransform_const_affine hUnit x' p₀, bilinearInterp_pixelCoord, hx'_00]
  have hd_xx'' : 2 ≤ tpsDist distFn ν_s x x'' := by
    rw [tpsDist_def, le_deformationDist_iff]; intro ν
    exact two_le_norm_sub_const_two (hx_le _ (mem_tpsOrbit_iff.mpr ⟨ν, rfl⟩))
  exact ⟨horb_xx', horb_xx'', horb_x'x'', by linarith⟩
/-- Specialization of `tpsDist_threeOrbit_triangle_failure` to `stdTriangleLandmarks`. -/
theorem tpsDist_threeOrbit_triangle_failure_stdTriangle (distFn : PlanarPt → PlanarPt → ℝ) :
    let x : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let x' : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      (2 : ℝ) • EuclideanSpace.single (0, 0) 1 - (1 / 2 : ℝ) • EuclideanSpace.single (0, 1) 1
    let x'' : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    tpsOrbit distFn stdTriangleLandmarks x ≠ tpsOrbit distFn stdTriangleLandmarks x' ∧
      tpsOrbit distFn stdTriangleLandmarks x ≠ tpsOrbit distFn stdTriangleLandmarks x'' ∧
      tpsOrbit distFn stdTriangleLandmarks x' ≠ tpsOrbit distFn stdTriangleLandmarks x'' ∧
      tpsDist distFn stdTriangleLandmarks x x' + tpsDist distFn stdTriangleLandmarks x' x'' <
        tpsDist distFn stdTriangleLandmarks x x'' :=
  tpsDist_threeOrbit_triangle_failure (isUnit_tpsSaddleMatrix_stdTriangleLandmarks distFn)

/-! ### 4. Envelope Spherical Centroid Theorem and Non-Affine `ℓ = 4` TPS DI $K$-Means Witnesses -/

/-- Envelope characterization of the unit-sphere DI centroid problem: if $\mu^*$ minimizes
$\mu \mapsto \sum_{i \in C_k} \mathrm{deformationSqDist}\, \Phi\, x_i\, \mu$ on `Metric.sphere 0 1`
and $\nu^*_i$ attains `deformationSqDist Φ (x i) μStar` on `C_k` with nonzero aligned cluster mean,
then $\mu^*$ equals `sphericalAlignedCentroid Φ C_k x νStar`. -/
theorem eq_sphericalAlignedCentroid_of_isMinOn_deformationSqDist
    {E P ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : E → P → E) {C_k : Finset ι} (hCk : C_k.Nonempty) {x : ι → E}
    {μStar : E} (hμ : μStar ∈ Metric.sphere (0 : E) 1)
    (hmin : IsMinOn (fun μ : E ↦ ∑ i ∈ C_k, deformationSqDist Φ (x i) μ)
      (Metric.sphere (0 : E) 1) μStar)
    {νStar : ι → P}
    (hν : ∀ i ∈ C_k, ‖Φ (x i) (νStar i) - μStar‖ ^ 2 = deformationSqDist Φ (x i) μStar)
    (hm : alignedClusterMean Φ C_k x νStar ≠ 0) :
    μStar = sphericalAlignedCentroid Φ C_k x νStar ∧
      ∃ c : ℝ, 0 < c ∧ μStar = c • alignedClusterMean Φ C_k x νStar := by
  obtain ⟨hmem, hc, hmin_obj, _, huniq⟩ := sphericalAlignedCentroid_optimality Φ hCk hm
  set μHat := sphericalAlignedCentroid Φ C_k x νStar
  have hle1 : alignedClusterObjective Φ C_k x νStar μStar ≤
      alignedClusterObjective Φ C_k x νStar μHat := by
    calc alignedClusterObjective Φ C_k x νStar μStar
        = ∑ i ∈ C_k, deformationSqDist Φ (x i) μStar := by
          rw [alignedClusterObjective_apply]; exact Finset.sum_congr rfl fun i hi ↦ hν i hi
      _ ≤ ∑ i ∈ C_k, deformationSqDist Φ (x i) μHat := isMinOn_iff.mp hmin μHat hmem
      _ ≤ alignedClusterObjective Φ C_k x νStar μHat := by
          rw [alignedClusterObjective_apply]
          exact Finset.sum_le_sum fun i _ ↦ deformationSqDist_le Φ (x i) μHat (νStar i)
  have heq : μStar = μHat :=
    (huniq μStar hμ).mp (le_antisymm hle1 (isMinOn_iff.mp hmin_obj μStar hμ))
  exact ⟨heq, by rwa [heq]⟩
/-- Unit-sphere aligned centroid existence, positive proportionality, and uniqueness specialized
directly to `tpsFlatTransform distFn ν_s`. -/
theorem tps_sphericalAlignedCentroid_optimality {W H ℓ : ℕ} {ι : Type*}
    (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    {C_k : Finset ι} (hCk : C_k.Nonempty) {x : ι → EuclideanSpace ℝ (Fin W × Fin H)}
    {νStar : ι → EuclideanSpace ℝ (Fin (2 * ℓ))}
    (hm : alignedClusterMean (tpsFlatTransform distFn ν_s) C_k x νStar ≠ 0) :
    let Φ := tpsFlatTransform distFn ν_s
    let μStar := sphericalAlignedCentroid Φ C_k x νStar
    μStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin W × Fin H)) 1 ∧
      (∃ c : ℝ, 0 < c ∧ μStar = c • alignedClusterMean Φ C_k x νStar) ∧
      IsMinOn (alignedClusterObjective Φ C_k x νStar)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin W × Fin H)) 1) μStar ∧
      ∀ μ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin W × Fin H)) 1,
        (alignedClusterObjective Φ C_k x νStar μ =
          alignedClusterObjective Φ C_k x νStar μStar ↔ μ = μStar) := by
  obtain ⟨h1, h2, h3, _, h5⟩ :=
    sphericalAlignedCentroid_optimality (tpsFlatTransform distFn ν_s) hCk hm
  exact ⟨h1, h2, h3, h5⟩
/-- Alternating-minimization spherical DI $K$-means descent specialized directly to
`tpsFlatTransform distFn ν_s`. -/
theorem tps_antitone_diJointDistortion_spherical_iterate {W H ℓ K : ℕ} [NeZero K]
    {ι : Type*} [Fintype ι] (distFn : PlanarPt → PlanarPt → ℝ) (ν_s : Fin ℓ → PlanarPt)
    {align : EuclideanSpace ℝ (Fin W × Fin H) → EuclideanSpace ℝ (Fin W × Fin H) →
      EuclideanSpace ℝ (Fin (2 * ℓ)) → EuclideanSpace ℝ (Fin (2 * ℓ))}
    (halign : ∀ y m p, ‖tpsFlatTransform distFn ν_s y (align y m p) - m‖ ^ 2 ≤
      ‖tpsFlatTransform distFn ν_s y p - m‖ ^ 2)
    (x : ι → EuclideanSpace ℝ (Fin W × Fin H))
    {s₀ : (ι → Fin K) × (ι → Fin K → EuclideanSpace ℝ (Fin (2 * ℓ))) ×
      (Fin K → EuclideanSpace ℝ (Fin W × Fin H))} (hμ₀ : IsUnitSphereCentroids s₀.2.2) :
    let Φ := tpsFlatTransform distFn ν_s
    (∀ t : ℕ, IsUnitSphereCentroids (((diSphericalStep Φ align x)^[t] s₀).2.2)) ∧
      Antitone fun t : ℕ ↦
        let s := (diSphericalStep Φ align x)^[t] s₀
        diJointDistortion Φ x s.1 s.2.1 s.2.2 :=
  antitone_diJointDistortion_spherical_iterate (tpsFlatTransform distFn ν_s) halign x hμ₀

/-- Non-affine intended-domain TPS DI $K$-means witness (`N = 4, K = 2, ℓ = 4`) on $2 \times 2$
images over `squareGridLandmarks` and `squareShearLandmarks`: all four non-rigid `tpsProfile`
weights are nonzero, `tpsCoordMap` is genuinely non-affine, and the non-affine TPS warp aligns the
four images across two unit-sphere clusters with zero joint/CVT distortion and unit clustering
accuracy. -/
theorem tps_diKMeans_squareGrid_witness {distFn : PlanarPt → PlanarPt → ℝ}
    (hSymm : ∀ p q, distFn p q = distFn q p)
    (hUnit : IsUnit (tpsSaddleMatrix distFn squareGridLandmarks)) :
    let e₀₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let e₁₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (1, 0) 1
    let x : Fin 4 → EuclideanSpace ℝ (Fin 2 × Fin 2) := ![e₀₀, e₁₀, -e₀₀, -e₁₀]
    let truth : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) := ![e₀₀, -e₀₀]
    let Φ := tpsFlatTransform (W := 2) (H := 2) distFn squareGridLandmarks
    let d := tpsSqDist (W := 2) (H := 2) distFn squareGridLandmarks
    let pred : Fin 4 → Fin 2 := genVoronoiAssign d μ ∘ x
    let νId : EuclideanSpace ℝ (Fin (2 * 4)) := landmarkFlattenEquiv 4 squareGridLandmarks
    let νShear : EuclideanSpace ℝ (Fin (2 * 4)) := landmarkFlattenEquiv 4 squareShearLandmarks
    let νStar : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin (2 * 4)) :=
      ![fun _ ↦ νId, fun _ ↦ νShear, fun _ ↦ νId, fun _ ↦ νShear]
    (∀ j : Fin 4, tpsParamMatrix distFn squareGridLandmarks squareShearLandmarks (Sum.inl j) 0 ≠
        0) ∧
      (∀ A : PlanarPt →ᵃ[ℝ] PlanarPt,
        tpsCoordMap distFn squareGridLandmarks squareShearLandmarks ≠ A) ∧
      x 0 ≠ x 1 ∧ ‖x 1 - μ 0‖ ^ 2 = 2 ∧ Φ (x 1) νShear = μ 0 ∧ d (x 1) (μ 0) = 0 ∧
      1 ≤ d (x 0) (μ 1) ∧ 1 ≤ d (x 2) (μ 0) ∧ pred = truth ∧
      (clusterFiber pred 0).Nonempty ∧ (clusterFiber pred 1).Nonempty ∧
      alignedClusterMean Φ (clusterFiber pred 0) x (fun i ↦ νStar i 0) ≠ 0 ∧
      alignedClusterMean Φ (clusterFiber pred 1) x (fun i ↦ νStar i 1) ≠ 0 ∧
      IsUnitSphereCentroids μ ∧
      sphericalAlignedCentroid Φ (clusterFiber pred 0) x (fun i ↦ νStar i 0) = μ 0 ∧
      sphericalAlignedCentroid Φ (clusterFiber pred 1) x (fun i ↦ νStar i 1) = μ 1 ∧
      diJointDistortion Φ x pred νStar μ = 0 ∧
      indexedGenCVTEnergy (deformationSqDist Φ) x pred μ = 0 ∧
      clusteringAccuracy truth pred = 1 := by
  intro e₀₀ e₁₀ x truth μ Φ d pred νId νShear νStar
  obtain ⟨hw, hnonaff⟩ := nonAffine_tpsCoordMap_squareGridLandmarks hSymm hUnit
  have hpix : ∀ i₁ i₂ : Fin 2, ∃ k : Fin 4,
      pixelCoord (i₁, i₂) = squareGridLandmarks k ∧
        squareShearLandmarks k = pixelCoord (if i₂ = 0 then 1 - i₁ else i₁, i₂) := fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂
    · exact ⟨0, by ext c; fin_cases c <;> simp [pixelCoord_apply, squareGridLandmarks_apply],
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareShearLandmarks_apply]; norm_num⟩
    · exact ⟨2,
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareGridLandmarks_apply]; norm_num,
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareShearLandmarks_apply]; norm_num⟩
    · exact ⟨1,
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareGridLandmarks_apply]; norm_num,
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareShearLandmarks_apply]⟩
    · exact ⟨3,
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareGridLandmarks_apply] <;> norm_num,
        by ext c; fin_cases c <;> simp [pixelCoord_apply, squareShearLandmarks_apply] <;> norm_num⟩
  have hshear : ∀ y : EuclideanSpace ℝ (Fin 2 × Fin 2),
      Φ y νShear = WithLp.toLp 2 fun idx ↦
        y (if idx.2 = 0 then 1 - idx.1 else idx.1, idx.2) := fun y ↦ by
    dsimp only [Φ, νShear]; rw [tpsFlatTransform_landmarkFlattenEquiv]; ext ⟨i₁, i₂⟩
    obtain ⟨k, hk1, hk2⟩ := hpix i₁ i₂
    rw [tpsTransform_apply, hk1, tpsCoordMap_landmark hSymm hUnit squareShearLandmarks k, hk2,
      bilinearInterp_pixelCoord]
  have hnorm0 : ‖e₀₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2 × Fin 2)).1 _
  have hne01 : x 0 ≠ x 1 := fun h ↦ by
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) h
    simp [x, e₀₀, e₁₀] at hval
  have hraw : ‖x 1 - μ 0‖ ^ 2 = 2 := by rw [norm_sq_image2x2]; simp [x, μ, e₀₀, e₁₀]; norm_num
  have hΦ0 : Φ (x 0) νId = μ 0 := by dsimp only [Φ, νId]; rw [tpsFlatTransform_self hUnit]; rfl
  have hΦ1 : Φ (x 1) νShear = μ 0 := by
    change Φ e₁₀ νShear = e₀₀
    rw [hshear]; ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e₀₀, e₁₀]
  have hΦ2 : Φ (x 2) νId = μ 1 := by dsimp only [Φ, νId]; rw [tpsFlatTransform_self hUnit]; rfl
  have hΦ3 : Φ (x 3) νShear = μ 1 := by
    change Φ (-e₁₀) νShear = -e₀₀
    rw [hshear]; ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e₀₀, e₁₀]
  have hd_zero : ∀ {y m : EuclideanSpace ℝ (Fin 2 × Fin 2)} {ν}, Φ y ν = m → d y m = 0 := by
    intro y m ν hEq; dsimp only [d]; rw [tpsSqDist_def]
    refine le_antisymm ?_ (deformationSqDist_nonneg Φ y m)
    exact (deformationSqDist_le Φ y m ν).trans_eq
      (by rw [hEq, sub_self, norm_zero, zero_pow (by decide)])
  have hd00 : d (x 0) (μ 0) = 0 := hd_zero hΦ0; have hd10 : d (x 1) (μ 0) = 0 := hd_zero hΦ1
  have hd21 : d (x 2) (μ 1) = 0 := hd_zero hΦ2; have hd31 : d (x 3) (μ 1) = 0 := hd_zero hΦ3
  have hd_pos_nn : ∀ {y : EuclideanSpace ℝ (Fin 2 × Fin 2)},
      (∀ idx, 0 ≤ y idx) → 1 ≤ d y (μ 1) := fun {y} hy ↦ by
    dsimp only [d]; rw [tpsSqDist_def, le_deformationSqDist_iff]; intro ν
    have hnn : 0 ≤ Φ y ν (0, 0) := by
      dsimp only [Φ]; rw [tpsFlatTransform_apply]; exact bilinearInterp_nonneg hy _
    have h00 : 1 ≤ (Φ y ν - μ 1) (0, 0) := by simp [μ, e₀₀]; linarith
    nlinarith [norm_sq_image2x2 (Φ y ν - μ 1), sq_nonneg ((Φ y ν - μ 1) (0, 1)),
      sq_nonneg ((Φ y ν - μ 1) (1, 0)), sq_nonneg ((Φ y ν - μ 1) (1, 1))]
  have hd_pos_np : ∀ {y : EuclideanSpace ℝ (Fin 2 × Fin 2)},
      (∀ idx, y idx ≤ 0) → 1 ≤ d y (μ 0) := fun {y} hy ↦ by
    dsimp only [d]; rw [tpsSqDist_def, le_deformationSqDist_iff]; intro ν
    have hnp : Φ y ν (0, 0) ≤ 0 := by
      dsimp only [Φ]; rw [tpsFlatTransform_apply]; exact bilinearInterp_nonpos hy _
    have h00 : (Φ y ν - μ 0) (0, 0) ≤ -1 := by simp [μ, e₀₀]; linarith
    nlinarith [norm_sq_image2x2 (Φ y ν - μ 0), sq_nonneg ((Φ y ν - μ 0) (0, 1)),
      sq_nonneg ((Φ y ν - μ 0) (1, 0)), sq_nonneg ((Φ y ν - μ 0) (1, 1))]
  have hd01 : 1 ≤ d (x 0) (μ 1) :=
    hd_pos_nn fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> simp [x, e₀₀]
  have hd11 : 1 ≤ d (x 1) (μ 1) :=
    hd_pos_nn fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> simp [x, e₁₀]
  have hd20 : 1 ≤ d (x 2) (μ 0) :=
    hd_pos_np fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> simp [x, e₀₀]
  have hd30 : 1 ≤ d (x 3) (μ 0) :=
    hd_pos_np fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> simp [x, e₁₀]
  have hpred : pred = truth := funext fun i ↦ by
    fin_cases i
    · exact genVoronoiAssign_eq_of_strict d μ fun j hj ↦ by
        fin_cases j <;> [exact (hj rfl).elim; exact hd00.trans_lt (zero_lt_one.trans_le hd01)]
    · exact genVoronoiAssign_eq_of_strict d μ fun j hj ↦ by
        fin_cases j <;> [exact (hj rfl).elim; exact hd10.trans_lt (zero_lt_one.trans_le hd11)]
    · exact genVoronoiAssign_eq_of_strict d μ fun j hj ↦ by
        fin_cases j <;> [exact hd21.trans_lt (zero_lt_one.trans_le hd20); exact (hj rfl).elim]
    · exact genVoronoiAssign_eq_of_strict d μ fun j hj ↦ by
        fin_cases j <;> [exact hd31.trans_lt (zero_lt_one.trans_le hd30); exact (hj rfl).elim]
  have hfib0 : clusterFiber pred 0 = ({0, 1} : Finset (Fin 4)) := by
    rw [hpred]; ext i; fin_cases i <;> simp [mem_clusterFiber_iff, truth]
  have hfib1 : clusterFiber pred 1 = ({2, 3} : Finset (Fin 4)) := by
    rw [hpred]; ext i; fin_cases i <;> simp [mem_clusterFiber_iff, truth]
  have hmean0 : alignedClusterMean Φ (clusterFiber pred 0) x (fun i ↦ νStar i 0) = μ 0 := by
    rw [hfib0, alignedClusterMean_apply, Finset.sum_pair (by decide)]
    have hc0 : (({0, 1} : Finset (Fin 4)).card : ℝ) = 2 := by
      exact_mod_cast (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
    change (({0, 1} : Finset (Fin 4)).card : ℝ)⁻¹ • (Φ (x 0) νId + Φ (x 1) νShear) = μ 0
    rw [hc0, hΦ0, hΦ1, ← two_smul ℝ (μ 0), inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hmean1 : alignedClusterMean Φ (clusterFiber pred 1) x (fun i ↦ νStar i 1) = μ 1 := by
    rw [hfib1, alignedClusterMean_apply, Finset.sum_pair (by decide)]
    have hc1 : (({2, 3} : Finset (Fin 4)).card : ℝ) = 2 := by
      exact_mod_cast (by decide : ({2, 3} : Finset (Fin 4)).card = 2)
    change (({2, 3} : Finset (Fin 4)).card : ℝ)⁻¹ • (Φ (x 2) νId + Φ (x 3) νShear) = μ 1
    rw [hc1, hΦ2, hΦ3, ← two_smul ℝ (μ 1), inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hμ0 : ‖μ 0‖ = 1 := hnorm0; have hμ1 : ‖μ 1‖ = 1 := by simp [μ, norm_neg, hnorm0]
  have hsphere : IsUnitSphereCentroids μ := by
    rw [isUnitSphereCentroids_iff]; intro k; fin_cases k <;> simp [hμ0, hμ1]
  have hsph0 : sphericalAlignedCentroid Φ (clusterFiber pred 0) x (fun i ↦ νStar i 0) = μ 0 := by
    rw [sphericalAlignedCentroid_apply, hmean0, hμ0, inv_one, one_smul]
  have hsph1 : sphericalAlignedCentroid Φ (clusterFiber pred 1) x (fun i ↦ νStar i 1) = μ 1 := by
    rw [sphericalAlignedCentroid_apply, hmean1, hμ1, inv_one, one_smul]
  have hjoint : diJointDistortion Φ x pred νStar μ = 0 := by
    rw [diJointDistortion_apply, hpred, Fin.sum_univ_four]
    change ‖Φ (x 0) νId - μ 0‖ ^ 2 + ‖Φ (x 1) νShear - μ 0‖ ^ 2 +
      ‖Φ (x 2) νId - μ 1‖ ^ 2 + ‖Φ (x 3) νShear - μ 1‖ ^ 2 = 0; rw [hΦ0, hΦ1, hΦ2, hΦ3]; simp
  have hcvt : indexedGenCVTEnergy (deformationSqDist Φ) x pred μ = 0 :=
    le_antisymm ((indexedGenCVTEnergy_le_diJointDistortion Φ x pred νStar μ).trans_eq hjoint)
      (indexedGenCVTEnergy_eq_sum_assign (deformationSqDist Φ) x pred μ ▸
        Finset.sum_nonneg fun i _ ↦ deformationSqDist_nonneg Φ (x i) (μ (pred i)))
  exact ⟨hw, hnonaff, hne01, hraw, hΦ1, hd10, hd01, hd20, hpred,
    by rw [hfib0]; exact ⟨0, by simp⟩, by rw [hfib1]; exact ⟨2, by simp⟩,
    by rw [hmean0]; exact norm_ne_zero_iff.mp (by rw [hμ0]; exact one_ne_zero),
    by rw [hmean1]; exact norm_ne_zero_iff.mp (by rw [hμ1]; exact one_ne_zero),
    hsphere, hsph0, hsph1, hjoint, hcvt,
    (clusteringAccuracy_eq_one_iff truth pred).mpr ⟨1, fun i ↦ by rw [hpred]; rfl⟩⟩

/-- Unconditional $\ell = 4$ non-affine TPS DI $K$-means witness for both Euclidean `dist` and
`planarL1Dist` on `squareGridLandmarks`. -/
theorem tps_diKMeans_squareGrid_dist_and_planarL1Dist_witness :
    (∀ j : Fin 4, tpsParamMatrix dist squareGridLandmarks squareShearLandmarks (Sum.inl j) 0 ≠ 0) ∧
      (∀ A : PlanarPt →ᵃ[ℝ] PlanarPt,
        tpsCoordMap dist squareGridLandmarks squareShearLandmarks ≠ A) ∧
      (∀ j : Fin 4,
        tpsParamMatrix planarL1Dist squareGridLandmarks squareShearLandmarks (Sum.inl j) 0 ≠ 0) ∧
      (∀ A : PlanarPt →ᵃ[ℝ] PlanarPt,
        tpsCoordMap planarL1Dist squareGridLandmarks squareShearLandmarks ≠ A) ∧
      clusteringAccuracy (![0, 0, 1, 1] : Fin 4 → Fin 2)
        (genVoronoiAssign (tpsSqDist (W := 2) (H := 2) dist squareGridLandmarks)
          ![EuclideanSpace.single (0, 0) 1, -EuclideanSpace.single (0, 0) 1] ∘
          ![EuclideanSpace.single (0, 0) 1, EuclideanSpace.single (1, 0) 1,
            -EuclideanSpace.single (0, 0) 1, -EuclideanSpace.single (1, 0) 1]) = 1 ∧
      clusteringAccuracy (![0, 0, 1, 1] : Fin 4 → Fin 2)
        (genVoronoiAssign (tpsSqDist (W := 2) (H := 2) planarL1Dist squareGridLandmarks)
          ![EuclideanSpace.single (0, 0) 1, -EuclideanSpace.single (0, 0) 1] ∘
          ![EuclideanSpace.single (0, 0) 1, EuclideanSpace.single (1, 0) 1,
            -EuclideanSpace.single (0, 0) 1, -EuclideanSpace.single (1, 0) 1]) = 1 := by
  obtain ⟨hU_d, hU_l1⟩ := isUnit_tpsSaddleMatrix_dist_and_planarL1Dist_squareGridLandmarks
  have hd := tps_diKMeans_squareGrid_witness dist_comm hU_d
  have hl1 := tps_diKMeans_squareGrid_witness planarL1Dist_comm hU_l1
  exact ⟨hd.1, hd.2.1, hl1.1, hl1.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Concrete $2 \times 2$ TPS (`tpsFlatTransform`) witnesses for any invertible source landmark
grid `ν_s` showing that: (1) the Lagrangian derivative at $0$ has cross-term $-2 e_{(0,0)}$ rather
than $+2 e_{(0,0)}$, (2) the negatively proportional unit vector $-e_{(0,0)}$ maximizes rather than
minimizes `alignedClusterObjective` on the unit sphere, and (3) antipodal aligned TPS images yield
zero Euclidean mean and non-unique unit-sphere minimizers. -/
theorem tps_centroid_errata_witnesses {ℓ : ℕ} {distFn : PlanarPt → PlanarPt → ℝ}
    {ν_s : Fin ℓ → PlanarPt} (hUnit : IsUnit (tpsSaddleMatrix distFn ν_s)) :
    let e₀₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 0) 1
    let e₀₁ : EuclideanSpace ℝ (Fin 2 × Fin 2) := EuclideanSpace.single (0, 1) 1
    let Φ := tpsFlatTransform (W := 2) (H := 2) distFn ν_s
    let νId : EuclideanSpace ℝ (Fin (2 * ℓ)) := landmarkFlattenEquiv ℓ ν_s
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) 1
    let L1 := centroidLagrangian Φ ({0} : Finset (Fin 1)) (fun _ ↦ e₀₀) (fun _ ↦ νId) 0
    let f1 := alignedClusterObjective Φ ({0} : Finset (Fin 1)) (fun _ ↦ e₀₀) (fun _ ↦ νId)
    let x2 : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) := ![e₀₀, -e₀₀]
    let f2 := alignedClusterObjective Φ Finset.univ x2 (fun _ ↦ νId)
    (fderiv ℝ L1 0 = innerSL ℝ (-(2 : ℝ) • e₀₀) ∧
      fderiv ℝ L1 0 ≠ innerSL ℝ ((2 : ℝ) • e₀₀)) ∧
    ((-e₀₀) ∈ S ∧
      -e₀₀ = (-1 : ℝ) • alignedClusterMean Φ ({0} : Finset (Fin 1)) (fun _ ↦ e₀₀) (fun _ ↦ νId) ∧
      f1 (sphericalAlignedCentroid Φ ({0} : Finset (Fin 1)) (fun _ ↦ e₀₀) (fun _ ↦ νId)) <
        f1 (-e₀₀) ∧ IsMaxOn f1 S (-e₀₀)) ∧
    (alignedClusterMean Φ Finset.univ x2 (fun _ ↦ νId) = 0 ∧
      alignedClusterMean Φ Finset.univ x2 (fun _ ↦ νId) ∉ S ∧
      e₀₀ ∈ S ∧ e₀₁ ∈ S ∧ e₀₀ ≠ e₀₁ ∧ IsMinOn f2 S e₀₀ ∧ IsMinOn f2 S e₀₁) := by
  intro e₀₀ e₀₁ Φ νId S L1 f1 x2 f2
  have hId : ∀ y : EuclideanSpace ℝ (Fin 2 × Fin 2), Φ y νId = y := tpsFlatTransform_self hUnit
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2 × Fin 2)
  have hnorm00 : ‖e₀₀‖ = 1 := horth.1 (0, 0)
  have hnorm01 : ‖e₀₁‖ = 1 := horth.1 (0, 1)
  refine ⟨?_, ?_, ?_⟩
  · have hf := ((hasFDerivAt_centroidLagrangian Φ ({0} : Finset (Fin 1))
      (fun _ ↦ e₀₀) (fun _ ↦ νId) 0 0).1).fderiv
    simp only [Finset.card_singleton, Nat.cast_one, add_zero, mul_one, smul_zero,
      Finset.sum_singleton, hId, zero_sub, ← neg_smul] at hf
    refine ⟨hf, fun heq ↦ ?_⟩
    have happ := ContinuousLinearMap.ext_iff.mp (hf.symm.trans heq) e₀₀
    have h1 : ⟪e₀₀, e₀₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm00, one_pow]
    simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, h1] at happ; linarith
  · have hmean1 :
        alignedClusterMean Φ ({0} : Finset (Fin 1)) (fun _ ↦ e₀₀) (fun _ ↦ νId) = e₀₀ := by
      simp [alignedClusterMean_apply, hId]
    have hneg : f1 (-e₀₀) = 4 := by
      simp only [f1, alignedClusterObjective_apply, Finset.sum_singleton, hId, sub_neg_eq_add,
        ← two_smul ℝ e₀₀, norm_smul, Real.norm_ofNat, hnorm00]; norm_num
    refine ⟨by simp [S, hnorm00], by rw [hmean1, neg_one_smul], ?_, isMaxOn_iff.mpr fun μ hμ ↦ ?_⟩
    · rw [sphericalAlignedCentroid_apply, hmean1, hnorm00, inv_one, one_smul, hneg]
      simp [f1, alignedClusterObjective_apply, hId]
    · rw [hneg]; simp only [f1, alignedClusterObjective_apply, Finset.sum_singleton, hId]
      nlinarith [norm_nonneg (e₀₀ - μ), (norm_sub_le e₀₀ μ).trans
        (by rw [hnorm00, mem_sphere_zero_iff_norm.mp hμ]; norm_num : ‖e₀₀‖ + ‖μ‖ ≤ 2)]
  · have hmean2 : alignedClusterMean Φ Finset.univ x2 (fun _ ↦ νId) = 0 := by
      simp [alignedClusterMean_apply, Fin.sum_univ_two, x2, hId]
    have hconst : ∀ μ ∈ S, f2 μ = 4 := fun μ hμ ↦ by
      rw [show f2 μ = _ from alignedClusterObjective_eq_mean_add Φ Finset.univ_nonempty x2 _ μ,
        hmean2]
      simp only [alignedClusterObjective_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, x2, hId, sub_zero, zero_sub, norm_neg, hnorm00,
        mem_sphere_zero_iff_norm.mp hμ, Finset.card_univ, Fintype.card_fin]; norm_num
    have he00 : e₀₀ ∈ S := by simp [S, hnorm00]
    have he01 : e₀₁ ∈ S := by simp [S, hnorm01]
    refine ⟨hmean2, by rw [hmean2]; simp [S], he00, he01, fun heq ↦ ?_,
      isMinOn_iff.mpr fun μ hμ ↦ by rw [hconst μ hμ, hconst e₀₀ he00],
      isMinOn_iff.mpr fun μ hμ ↦ by rw [hconst μ hμ, hconst e₀₁ he01]⟩
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) heq
    simp [e₀₀, e₀₁] at hval

end Papers.arxiv_2012_09743
