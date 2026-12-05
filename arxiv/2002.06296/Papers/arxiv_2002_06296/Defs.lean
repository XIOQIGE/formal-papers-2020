module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Dan Feldman, Harry
   Lang, Daniela Rus, Adiel Statman, "Sparse Coresets for SVD on Infinite Streams",
   arXiv:2002.06296, https://arxiv.org/abs/2002.06296. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Core Definitions for Sparse Coresets for SVD on Infinite Streams (`arXiv:2002.06296`)

Core definitions and basic geometric/algebraic APIs for Braverman, Feldman, Lang, Rus, and
Statman, *Sparse Coresets for SVD on Infinite Streams* (`arXiv:2002.06296`).

## Main definitions

- `rowVec`, `sqDistPt`, `sqDistMat`, `sqDistWeighted`: Row vectors and squared Euclidean
  distances (Definition 1, `def:distance`, `main.tex:184-191`).
- `IsLinearHyperplane`, `IsAffineHyperplane`, `perpHyperplane`, `affineHyperplane`: Linear and
  affine `(d - 1)`-subspaces of `EuclideanSpace ℝ (Fin d)`.
- `IsLinearSVDCoreset`, `IsAffineSVDCoreset`, `IsWeightedLinearSVDCoreset`,
  `IsWeightedAffineSVDCoreset`, `IsWeightedSubset`, `scaledRowsMatrix`: `ε`-coresets for SVD
  (Definition 2, `main.tex:195-201`).
- `sensitivity`: Row sensitivity `s_A(a_i)` over linear `(d - 1)`-subspaces (Definition 3,
  `def:sensitivity`, `main.tex:212-216`).
- `ThinSVD`: Thin Singular Value Decomposition `A = U D Vᵀ` (Definition 4, `main.tex:292-298`).
- `IsOfflineOutput`: Specification of Algorithm 1 (`alg:offline`, `main.tex:362-377`).
- `prefixMatrix`, `gramPrefix`, `sampleSize`, `sampleSizeLog`, `keepThreshold`, `samplerState`,
  `singletonSamplers`, `totalStoredRows`, `streamingCoresetPoints`, `streamingCoresetWeights`,
  `streamingCoresetMatrix`, `svdStreamingAlgorithm`: Algorithm 2 (`alg:main`, `main.tex:402-465`)
  and streaming coreset definitions (Definition 5, `main.tex:386-389`).

## Main results

- `sqDistPt_perpHyperplane`, `sqDistPt_affineHyperplane`: Exact squared-distance formulas to
  linear and affine hyperplanes via unit normal vectors.
- `isLinearSVDCoreset_iff_gram`: Gram-matrix quadratic form characterization of linear SVD coresets.
- `isWeightedAffineSVDCoreset_of_lifted`: Reduction from affine `(d - 1)`-subspace coresets to
  linear `d`-subspace coresets via the homogeneous lift `a ↦ (a, 1) ∈ ℝ^{d+1}` (`main.tex:599`).
- `sensitivity_nonneg`, `sensitivity_le_one`, `sensitivity_prefix_step_antitone`: Basic properties
  and stream-prefix monotonicity of sensitivity.
- `gramPrefix_eq_transpose_mul`: Incremental Gram update invariant `Ψ_n = A_nᵀ A_n`.
-/

public section

namespace Papers.arxiv_2002_06296

open scoped Matrix RealInnerProductSpace

noncomputable section

private theorem norm_inv_smul_unit {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-! ### Row vectors and squared distances (Definition 1, `def:distance`) -/

/-- View the `i`-th row of `A : Matrix (Fin n) (Fin d) ℝ` as a vector in
`EuclideanSpace ℝ (Fin d)` (`a_i = A_{i•}ᵀ` in `main.tex:178`). -/
def rowVec {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A i)

/-- Entrywise evaluation of `rowVec`. -/
@[simp]
theorem rowVec_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    rowVec A i j = A i j := by
  rfl

/-- Squared Euclidean distance `μ(a', S) = (inf_{s ∈ S} ‖a' - s‖₂)²` between a point `a'` and a
subset `S ⊆ ℝ^d` (Definition 1, `def:distance`, `main.tex:184-191`). -/
def sqDistPt {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.infDist a S ^ 2

/-- Total squared Euclidean distance `μ(A, S) = ∑_{i=1}^n μ(a_i, S)` from the rows of `A` to
`S ⊆ ℝ^d` (Definition 1, `def:distance`, `main.tex:189`). -/
def sqDistMat {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i : Fin n, sqDistPt (rowVec A i) S

/-- Weighted squared Euclidean distance `∑_j w_j μ(q_j, S)` from a weighted family of points
`(q, w)` to `S ⊆ ℝ^d` (used by Algorithm 2's output `(Q_n, w_n)`, `main.tex:461`). -/
def sqDistWeighted {m d : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ j : Fin m, w j * sqDistPt (q j) S

/-- Expansion of `sqDistMat` as a sum of row distances. -/
theorem sqDistMat_eq_sum {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    sqDistMat A S = ∑ i : Fin n, sqDistPt (rowVec A i) S := by
  rfl

/-- Expansion of `sqDistWeighted` as a weighted sum of point distances. -/
theorem sqDistWeighted_eq_sum {m d : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    sqDistWeighted q w S = ∑ j : Fin m, w j * sqDistPt (q j) S := by
  rfl

/-- Point squared distance is always nonnegative. -/
theorem sqDistPt_nonneg {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ sqDistPt a S :=
  sq_nonneg _

/-- Matrix total squared distance is always nonnegative. -/
theorem sqDistMat_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ sqDistMat A S :=
  Finset.sum_nonneg fun _ _ ↦ sqDistPt_nonneg _ _

/-- Each row's squared distance is at most the matrix total squared distance. -/
theorem sqDistPt_le_sqDistMat {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (i : Fin n) :
    sqDistPt (rowVec A i) S ≤ sqDistMat A S :=
  Finset.single_le_sum (fun j _ ↦ sqDistPt_nonneg (rowVec A j) S) (Finset.mem_univ i)

/-- The squared distance from `0` to any set containing `0` is `0`. -/
theorem sqDistPt_zero_of_zero_mem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S) :
    sqDistPt 0 S = 0 := by
  simp [sqDistPt, Metric.infDist_zero_of_mem h0]

/-- Scaling a point scales its squared distance to any linear subspace by the square of the
scalar. -/
theorem sqDistPt_smul_submodule {d : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    sqDistPt (c • a) (S : Set (EuclideanSpace ℝ (Fin d))) =
      c ^ 2 * sqDistPt a (S : Set (EuclideanSpace ℝ (Fin d))) := by
  have h1 := Submodule.inner_starProjection_orthogonal_eq_infDist_sq (U := S) (𝕜 := ℝ) (c • a)
  have h2 := Submodule.inner_starProjection_orthogonal_eq_infDist_sq (U := S) (𝕜 := ℝ) a
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
  simp only [sqDistPt]
  rw [← h1, ← h2, map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-! ### Linear and affine hyperplanes (`(d - 1)`-subspaces of `ℝ^d`) -/

/-- A linear `(d - 1)`-dimensional subspace of `ℝ^d` (`S ∈ 𝒮_d`, `main.tex:211`). -/
def IsLinearHyperplane {d : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  Module.finrank ℝ S = d - 1

/-- A nonempty affine `(d - 1)`-dimensional subspace of `ℝ^d` (`main.tex:197`). -/
def IsAffineHyperplane {d : ℕ} (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ S.direction = d - 1

/-- The linear hyperplane `vᗮ = (span {v})ᗮ` orthogonal to a vector `v ∈ ℝ^d`. -/
def perpHyperplane {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d))))ᗮ

/-- The affine hyperplane `{x ∈ ℝ^d | ⟪x, v⟫ = c}` normal to `v` with offset `c`. -/
def affineHyperplane {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' (c • v) (perpHyperplane v)

/-- Membership in `perpHyperplane v` is orthogonality `⟪x, v⟫ = 0`. -/
theorem mem_perpHyperplane_iff {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} :
    x ∈ perpHyperplane v ↔ ⟪x, v⟫ = 0 := by
  simp only [perpHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- The orthogonal complement of any nonzero vector is a linear `(d - 1)`-subspace. -/
theorem isLinearHyperplane_perpHyperplane {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) :
    IsLinearHyperplane (perpHyperplane v) := by
  unfold IsLinearHyperplane perpHyperplane
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d)))) = 1 :=
    finrank_span_singleton hv
  have hadd := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d))))
  rw [finrank_euclideanSpace_fin, hspan] at hadd
  omega

/-- Every linear `(d - 1)`-subspace of `ℝ^d` (`d ≥ 1`) is the orthogonal complement of a unit
normal vector. -/
theorem exists_unit_normal_of_isLinearHyperplane {d : ℕ} (hd : 1 ≤ d)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : IsLinearHyperplane S) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ S = perpHyperplane v := by
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace_fin, hS] at hadd
  have h1 : Module.finrank ℝ Sᗮ = 1 := by omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_eq_succ h1
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : Sᗮ)
  have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  refine ⟨‖w‖⁻¹ • w, norm_inv_smul_unit hw_ne, ?_⟩
  have hv_mem : ‖w‖⁻¹ • w ∈ Sᗮ := Sᗮ.smul_mem _ hw
  have hspan_le : Submodule.span ℝ ({‖w‖⁻¹ • w} : Set (EuclideanSpace ℝ (Fin d))) ≤ Sᗮ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
  have hspan_eq : Submodule.span ℝ ({‖w‖⁻¹ • w} : Set (EuclideanSpace ℝ (Fin d))) = Sᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    rw [h1, finrank_span_singleton]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)) hw_ne
  rw [perpHyperplane, hspan_eq, S.orthogonal_orthogonal]

/-- For a unit vector `v`, the squared distance from `a` to the linear hyperplane `vᗮ` is
`⟪a, v⟫²`. -/
theorem sqDistPt_perpHyperplane {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (a : EuclideanSpace ℝ (Fin d)) :
    sqDistPt a (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) = ⟪a, v⟫ ^ 2 := by
  have hinner := Submodule.inner_starProjection_orthogonal_eq_infDist_sq
    (U := perpHyperplane v) (𝕜 := ℝ) a
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hinner
  have hspan_orth :
      (perpHyperplane v)ᗮ = Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.orthogonal_orthogonal _
  have hproj : (perpHyperplane v)ᗮ.starProjection a = ⟪a, v⟫ • v := by
    have hmem : ⟪a, v⟫ • v ∈ (perpHyperplane v)ᗮ := by
      rw [hspan_orth]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    have horth : a - ⟪a, v⟫ • v ∈ (perpHyperplane v)ᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal, mem_perpHyperplane_iff]
      rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]
    have hd1 : (perpHyperplane v)ᗮ.starProjection a - ⟪a, v⟫ • v ∈ (perpHyperplane v)ᗮ :=
      Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ a) hmem
    have hd2 : (perpHyperplane v)ᗮ.starProjection a - ⟪a, v⟫ • v ∈ (perpHyperplane v)ᗮᗮ := by
      have hsub := Submodule.sub_mem _ horth (Submodule.sub_starProjection_mem_orthogonal a)
      simpa only [sub_sub_sub_cancel_left] using hsub
    have h0 : ⟪(perpHyperplane v)ᗮ.starProjection a - ⟪a, v⟫ • v,
        (perpHyperplane v)ᗮ.starProjection a - ⟪a, v⟫ • v⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hd1 hd2
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  simp only [sqDistPt]
  rw [← hinner, hproj, inner_smul_right, sq]

/-- Total squared distance from rows of `A` to `vᗮ` for a unit vector `v`. -/
theorem sqDistMat_perpHyperplane {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    sqDistMat A (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) =
      ∑ i : Fin n, ⟪rowVec A i, v⟫ ^ 2 := by
  simp only [sqDistMat, sqDistPt_perpHyperplane hv]

/-- Express `⟪rowVec A i, v⟫` as the `i`-th entry of the matrix-vector product `A *ᵥ v.ofLp`. -/
theorem inner_rowVec_eq_mulVec {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪rowVec A i, v⟫ = (A *ᵥ v.ofLp) i := by
  rw [PiLp.inner_apply]
  simp only [Matrix.mulVec, dotProduct, rowVec_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Quadratic form identity `∑_i ⟪a_i, v⟫² = vᵀ Aᵀ A v` for any vector `v`. -/
theorem sum_inner_rowVec_sq_eq_gram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ⟪rowVec A i, v⟫ ^ 2 = dotProduct v.ofLp ((Aᵀ * A) *ᵥ v.ofLp) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [inner_rowVec_eq_mulVec, dotProduct, sq]

/-- Quadratic form identity `μ(A, vᗮ) = vᵀ Aᵀ A v` for any unit vector `v`. -/
theorem sqDistMat_perpHyperplane_eq_gram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    sqDistMat A (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) =
      dotProduct v.ofLp ((Aᵀ * A) *ᵥ v.ofLp) := by
  rw [sqDistMat_perpHyperplane A hv, sum_inner_rowVec_sq_eq_gram]

/-- Membership in `affineHyperplane v c` (for unit `v`) is `⟪x, v⟫ = c`. -/
theorem mem_affineHyperplane_iff {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (c : ℝ) :
    x ∈ affineHyperplane v c ↔ ⟪x, v⟫ = c := by
  simp only [affineHyperplane, AffineSubspace.mem_mk', vsub_eq_sub, mem_perpHyperplane_iff,
    inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow,
    mul_one, sub_eq_zero]

/-- For a unit vector `v`, `affineHyperplane v c` is a nonempty affine `(d - 1)`-subspace. -/
theorem isAffineHyperplane_affineHyperplane {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (c : ℝ) :
    IsAffineHyperplane (affineHyperplane v c) := by
  refine ⟨⟨c • v, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
  rw [affineHyperplane, AffineSubspace.direction_mk']
  exact isLinearHyperplane_perpHyperplane (by intro h; simp [h] at hv)

/-- Every nonempty affine `(d - 1)`-subspace of `ℝ^d` (`d ≥ 1`) has the form
`affineHyperplane v c` for a unit normal `v` and offset `c`. -/
theorem exists_unit_normal_of_isAffineHyperplane {d : ℕ} (hd : 1 ≤ d)
    {S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hS : IsAffineHyperplane S) :
    ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ), ‖v‖ = 1 ∧ S = affineHyperplane v c := by
  obtain ⟨p, hp⟩ := hS.1
  obtain ⟨v, hv, hdir⟩ := exists_unit_normal_of_isLinearHyperplane hd hS.2
  refine ⟨v, ⟪p, v⟫, hv, ?_⟩
  ext x
  rw [mem_affineHyperplane_iff hv]
  have hiff : x ∈ S ↔ x -ᵥ p ∈ S.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).symm
  rw [hiff, hdir, vsub_eq_sub, mem_perpHyperplane_iff, inner_sub_left, sub_eq_zero]

/-- For a unit normal `v` and offset `c`, the squared distance from `a` to the affine hyperplane
`{x | ⟪x, v⟫ = c}` is `(⟪a, v⟫ - c)²`. -/
theorem sqDistPt_affineHyperplane {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (c : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    sqDistPt a (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) = (⟪a, v⟫ - c) ^ 2 := by
  have htrans : (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ x + c • v) '' (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [SetLike.mem_coe, mem_affineHyperplane_iff hv, Set.mem_image,
      mem_perpHyperplane_iff]
    constructor
    · intro hx
      refine ⟨x - c • v, ?_, sub_add_cancel x (c • v)⟩
      rw [inner_sub_left, inner_smul_left]
      simp [hv, hx]
    · rintro ⟨y, hy, rfl⟩
      rw [inner_add_left, hy, zero_add, inner_smul_left]
      simp [hv]
  have hdist : Metric.infDist a (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.infDist (a - c • v) (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) := by
    have hne1 : (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      (isAffineHyperplane_affineHyperplane hv c).1
    have hne2 : (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      ⟨0, (perpHyperplane v).zero_mem⟩
    apply le_antisymm
    · rw [Metric.le_infDist hne2]
      intro y hy
      have hy' : y + c • v ∈ (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [htrans]; exact ⟨y, hy, rfl⟩
      have hle := Metric.infDist_le_dist_of_mem (x := a) hy'
      simpa only [dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm] using hle
    · rw [Metric.le_infDist hne1]
      intro x hx
      rw [htrans] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hle := Metric.infDist_le_dist_of_mem (x := a - c • v) hy
      simpa only [dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm] using hle
  simp only [sqDistPt, hdist]
  have hlin := sqDistPt_perpHyperplane hv (a - c • v)
  simp only [sqDistPt] at hlin
  rw [hlin, inner_sub_left, inner_smul_left]
  simp only [conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

/-- The squared distance `sqDistPt a S` is attained as a minimum on any nonempty affine
subspace `S` (matching `μ(a', S) = min_{s ∈ S} ‖a' - s‖₂²` in Definition 1). -/
theorem sqDistPt_attained_affine {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hS : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ s ∈ S, ‖a - s‖ ^ 2 = sqDistPt a (S : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ t ∈ S, sqDistPt a (S : Set (EuclideanSpace ℝ (Fin d))) ≤ ‖a - t‖ ^ 2 := by
  have hcl : IsClosed (S : Set (EuclideanSpace ℝ (Fin d))) := S.isClosed_of_finiteDimensional
  obtain ⟨s, hs, hmin⟩ := hcl.exists_infDist_eq_dist hS a
  refine ⟨s, hs, ?_, ?_⟩
  · simp only [sqDistPt, hmin, dist_eq_norm]
  · intro t ht
    simp only [sqDistPt]
    have hle : Metric.infDist a (S : Set (EuclideanSpace ℝ (Fin d))) ≤ dist a t :=
      Metric.infDist_le_dist_of_mem ht
    rw [dist_eq_norm] at hle
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2

/-! ### Coreset definitions (Definition 2, `main.tex:195-201`) -/

/-- `B` is a linear-subspace `ε`-coreset for `A`: `|μ(A, S) - μ(B, S)| ≤ ε μ(A, S)` for every
linear `(d - 1)`-subspace `S ⊆ ℝ^d`. -/
def IsLinearSVDCoreset {n m d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), IsLinearHyperplane S →
    |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
      sqDistMat B (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
      ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Characterization of `IsLinearSVDCoreset`. -/
theorem isLinearSVDCoreset_iff {n m d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    {B : Matrix (Fin m) (Fin d) ℝ} :
    IsLinearSVDCoreset A ε B ↔
      ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), IsLinearHyperplane S →
        |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
          sqDistMat B (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
          ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- `B` is an affine-subspace `ε`-coreset for `A` (Definition 2, `main.tex:195-201`):
`|μ(A, S) - μ(B, S)| ≤ ε μ(A, S)` for every nonempty affine `(d - 1)`-subspace `S ⊆ ℝ^d`. -/
def IsAffineSVDCoreset {n m d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsAffineHyperplane S →
    |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
      sqDistMat B (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
      ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Characterization of `IsAffineSVDCoreset`. -/
theorem isAffineSVDCoreset_iff {n m d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    {B : Matrix (Fin m) (Fin d) ℝ} :
    IsAffineSVDCoreset A ε B ↔
      ∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsAffineHyperplane S →
        |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
          sqDistMat B (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
          ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- Weighted-point-set linear-subspace `ε`-coreset for `A`. -/
def IsWeightedLinearSVDCoreset {n m d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (q : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) : Prop :=
  ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), IsLinearHyperplane S →
    |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
      sqDistWeighted q w (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
      ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Characterization of `IsWeightedLinearSVDCoreset`. -/
theorem isWeightedLinearSVDCoreset_iff {n m d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    {q : Fin m → EuclideanSpace ℝ (Fin d)} {w : Fin m → ℝ} :
    IsWeightedLinearSVDCoreset A ε q w ↔
      ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), IsLinearHyperplane S →
        |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
          sqDistWeighted q w (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
          ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- Weighted-point-set affine-subspace `ε`-coreset for `A` (matches Algorithm 2's `(Q_n, w_n)`
combined with the Section 4 affine-to-linear reduction of Maalouf–Jubran–Feldman 2019). -/
def IsWeightedAffineSVDCoreset {n m d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (q : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) : Prop :=
  ∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsAffineHyperplane S →
    |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
      sqDistWeighted q w (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
      ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Characterization of `IsWeightedAffineSVDCoreset`. -/
theorem isWeightedAffineSVDCoreset_iff {n m d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    {q : Fin m → EuclideanSpace ℝ (Fin d)} {w : Fin m → ℝ} :
    IsWeightedAffineSVDCoreset A ε q w ↔
      ∀ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsAffineHyperplane S →
        |sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) -
          sqDistWeighted q w (S : Set (EuclideanSpace ℝ (Fin d)))| ≤
          ε * sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- `B` is a weighted subset of the rows of `A`: every row of `B` is a strictly positive scalar
multiple of some row of `A` (Definition 2, `main.tex:200`). -/
def IsWeightedSubset {n m d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∀ j : Fin m, ∃ (w : ℝ) (i : Fin n), 0 < w ∧ rowVec B j = w • rowVec A i

/-- Characterization of `IsWeightedSubset`. -/
theorem isWeightedSubset_iff {n m d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {B : Matrix (Fin m) (Fin d) ℝ} :
    IsWeightedSubset A B ↔
      ∀ j : Fin m, ∃ (w : ℝ) (i : Fin n), 0 < w ∧ rowVec B j = w • rowVec A i := by
  rfl

/-- Build the matrix whose `j`-th row is `√(w j) • q j`. -/
def scaledRowsMatrix {m d : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun j k ↦ Real.sqrt (w j) * q j k

/-- Entrywise evaluation of `scaledRowsMatrix`. -/
@[simp]
theorem scaledRowsMatrix_apply {m d : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (j : Fin m) (k : Fin d) :
    scaledRowsMatrix q w j k = Real.sqrt (w j) * q j k := by
  rfl

/-- The `j`-th row of `scaledRowsMatrix q w` is `√(w j) • q j`. -/
theorem rowVec_scaledRowsMatrix {m d : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin d))
    (w : Fin m → ℝ) (j : Fin m) :
    rowVec (scaledRowsMatrix q w) j = Real.sqrt (w j) • q j := by
  ext k
  simp [rowVec, scaledRowsMatrix]

/-- For linear subspaces, squared distance to `scaledRowsMatrix q w` equals weighted squared
distance to `(q, w)`. -/
theorem sqDistMat_scaledRowsMatrix_submodule {m d : ℕ}
    (q : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    sqDistMat (scaledRowsMatrix q w) (S : Set (EuclideanSpace ℝ (Fin d))) =
      sqDistWeighted q w (S : Set (EuclideanSpace ℝ (Fin d))) := by
  simp only [sqDistMat, sqDistWeighted]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowVec_scaledRowsMatrix, sqDistPt_smul_submodule, Real.sq_sqrt (hw j)]

/-- For linear hyperplanes, a weighted point set `(q, w)` with nonnegative weights is an
`ε`-coreset iff the `√w`-scaled row matrix `scaledRowsMatrix q w` is an `ε`-coreset. -/
theorem isLinearSVDCoreset_scaledRowsMatrix_iff {n m d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (q : Fin m → EuclideanSpace ℝ (Fin d)) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsLinearSVDCoreset A ε (scaledRowsMatrix q w) ↔ IsWeightedLinearSVDCoreset A ε q w := by
  simp only [IsLinearSVDCoreset, IsWeightedLinearSVDCoreset,
    sqDistMat_scaledRowsMatrix_submodule q hw]

/-- Gram quadratic-form characterization of a linear SVD `ε`-coreset (`d ≥ 1`). -/
theorem isLinearSVDCoreset_iff_gram {n m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    IsLinearSVDCoreset A ε B ↔
      ∀ v : EuclideanSpace ℝ (Fin d),
        |dotProduct v.ofLp ((Aᵀ * A) *ᵥ v.ofLp) -
          dotProduct v.ofLp ((Bᵀ * B) *ᵥ v.ofLp)| ≤
          ε * dotProduct v.ofLp ((Aᵀ * A) *ᵥ v.ofLp) := by
  constructor
  · intro hC v
    by_cases hv : v = 0
    · simp [hv]
    · set u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := norm_inv_smul_unit hv
      have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
      have hS := hC (perpHyperplane u) (isLinearHyperplane_perpHyperplane hu_ne)
      rw [sqDistMat_perpHyperplane_eq_gram A hu, sqDistMat_perpHyperplane_eq_gram B hu] at hS
      have hscale : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin d) ℝ),
          dotProduct u.ofLp ((Mᵀ * M) *ᵥ u.ofLp) =
            (‖v‖⁻¹ ^ 2) * dotProduct v.ofLp ((Mᵀ * M) *ᵥ v.ofLp) := by
        intro k M
        have hof : u.ofLp = ‖v‖⁻¹ • v.ofLp := rfl
        rw [hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale n A, hscale m B, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)] at hS
      have hpos : 0 < ‖v‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv))
      nlinarith
  · intro hG S hS
    obtain ⟨v, hv, rfl⟩ := exists_unit_normal_of_isLinearHyperplane hd hS
    rw [sqDistMat_perpHyperplane_eq_gram A hv, sqDistMat_perpHyperplane_eq_gram B hv]
    exact hG v

/-! ### Affine-to-linear subspace lifting reduction (`main.tex:599`) -/

/-- Homogeneous lift `a ↦ (a, 1) ∈ ℝ^{d + 1}` reducing affine hyperplanes in `ℝ^d` to linear
hyperplanes in `ℝ^{d + 1}`. -/
def liftPoint {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc a.ofLp (1 : ℝ))

/-- Row-wise homogeneous lift of a matrix `A ∈ ℝ^{n × d}` to `ℝ^{n × (d + 1)}`. -/
def liftMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ liftPoint (rowVec A i) j

/-- The `i`-th row of `liftMatrix A` is `liftPoint (rowVec A i)`. -/
theorem rowVec_liftMatrix {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    rowVec (liftMatrix A) i = liftPoint (rowVec A i) := by
  ext j
  simp [rowVec, liftMatrix]

/-- The last entry of every row of `liftMatrix A` is `1`. -/
@[simp]
theorem liftMatrix_apply_last {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    liftMatrix A i (Fin.last d) = 1 := by
  simp [liftMatrix, liftPoint]

/-- The first `d` entries of row `i` of `liftMatrix A` agree with `A`. -/
@[simp]
theorem liftMatrix_apply_castSucc {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (j : Fin d) :
    liftMatrix A i j.castSucc = A i j := by
  simp [liftMatrix, liftPoint, rowVec]

/-- Lifting reduction (`main.tex:599`, Section 4 of Maalouf–Jubran–Feldman 2019): a weighted
linear `ε`-coreset for the lifted matrix `liftMatrix A ∈ ℝ^{n × (d + 1)}` yields a weighted
affine `ε`-coreset for `A ∈ ℝ^{n × d}`. -/
theorem isWeightedAffineSVDCoreset_of_lifted {n m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (q : Fin m → EuclideanSpace ℝ (Fin d)) (w : Fin m → ℝ)
    (h : IsWeightedLinearSVDCoreset (liftMatrix A) ε (fun j ↦ liftPoint (q j)) w) :
    IsWeightedAffineSVDCoreset A ε q w := by
  intro S hS
  obtain ⟨v, c, hv, rfl⟩ := exists_unit_normal_of_isAffineHyperplane hd hS
  let u : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc v.ofLp (-c))
  have hu_norm_sq : ‖u‖ ^ 2 = 1 + c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [u, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, neg_sq]
    have hv_sq : ∑ i : Fin d, (v i) ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq v
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [hv, one_pow] at h1
      exact h1.symm
    rw [hv_sq]
  have hu_pos : 0 < ‖u‖ := by
    have : 0 < ‖u‖ ^ 2 := by linarith [sq_nonneg c]
    exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
  let uHat : EuclideanSpace ℝ (Fin (d + 1)) := ‖u‖⁻¹ • u
  have huHat : ‖uHat‖ = 1 := norm_inv_smul_unit hu_ne
  have huHat_ne : uHat ≠ 0 := by intro h0; simp [h0] at huHat
  have hinner_lift : ∀ a : EuclideanSpace ℝ (Fin d),
      ⟪liftPoint a, u⟫ = ⟪a, v⟫ - c := by
    intro a
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [liftPoint, u, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last,
      RCLike.inner_apply, conj_trivial]
    ring
  have hdist_pt : ∀ a : EuclideanSpace ℝ (Fin d),
      sqDistPt a (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) =
        ‖u‖ ^ 2 * sqDistPt (liftPoint a)
          (perpHyperplane uHat : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro a
    rw [sqDistPt_affineHyperplane hv c a, sqDistPt_perpHyperplane huHat (liftPoint a)]
    have hsm : ⟪liftPoint a, uHat⟫ = ‖u‖⁻¹ * ⟪liftPoint a, u⟫ := by
      simp [uHat, inner_smul_right]
    rw [hsm, hinner_lift a]
    have hne : ‖u‖ ≠ 0 := hu_pos.ne'
    field_simp [hne]
  have hL := h (perpHyperplane uHat) (isLinearHyperplane_perpHyperplane huHat_ne)
  have hA_eq : sqDistMat A (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) =
      ‖u‖ ^ 2 * sqDistMat (liftMatrix A)
        (perpHyperplane uHat : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp only [sqDistMat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowVec_liftMatrix, hdist_pt]
  have hW_eq : sqDistWeighted q w (affineHyperplane v c : Set (EuclideanSpace ℝ (Fin d))) =
      ‖u‖ ^ 2 * sqDistWeighted (fun j ↦ liftPoint (q j)) w
        (perpHyperplane uHat : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp only [sqDistWeighted, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdist_pt]
    ring
  rw [hA_eq, hW_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left hL (sq_nonneg ‖u‖)
  linarith

/-! ### Row sensitivity (Definition 3, `def:sensitivity`, `main.tex:212-216`) -/

/-- The set of sensitivity ratios `μ(a_i, S) / μ(A, S)` over linear hyperplanes `S` with
`μ(A, S) > 0`. -/
def sensitivityRatioSet {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : Set ℝ :=
  { r : ℝ | ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
    IsLinearHyperplane S ∧
    0 < sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) ∧
    r = sqDistPt (rowVec A i) (S : Set (EuclideanSpace ℝ (Fin d))) /
      sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) }

/-- Sensitivity `s_A(a_i) = sup_{S ∈ 𝒮_d, μ(A, S) > 0} μ(a_i, S) / μ(A, S)` of row `i` with
respect to `A` (Definition 3, `def:sensitivity`, `main.tex:212-216`). Guarding `0 < μ(A, S)`
avoids `0 / 0` junk values and evaluates to `0` when `A = 0`. -/
def sensitivity {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : ℝ :=
  sSup (sensitivityRatioSet A i)

/-- The set of sensitivity ratios is bounded above by `1`. -/
theorem sensitivity_bddAbove {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    BddAbove (sensitivityRatioSet A i) := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, _, hpos, rfl⟩
  have hle : sqDistPt (rowVec A i) (S : Set (EuclideanSpace ℝ (Fin d))) ≤
      sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) :=
    sqDistPt_le_sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) i
  exact (div_le_one hpos).mpr hle

/-- Every row sensitivity is nonnegative (`main.tex:218`). -/
theorem sensitivity_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    0 ≤ sensitivity A i := by
  unfold sensitivity
  by_cases hne : (sensitivityRatioSet A i).Nonempty
  · obtain ⟨r, hr⟩ := hne
    rcases hr with ⟨S, hS, hpos, rfl⟩
    have h0 : 0 ≤ sqDistPt (rowVec A i) (S : Set (EuclideanSpace ℝ (Fin d))) /
        sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) :=
      div_nonneg (sqDistPt_nonneg _ _) hpos.le
    exact le_trans h0 (le_csSup (sensitivity_bddAbove A i) ⟨S, hS, hpos, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Every row sensitivity is at most `1` (`main.tex:218`). -/
theorem sensitivity_le_one {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    sensitivity A i ≤ 1 := by
  unfold sensitivity
  apply Real.sSup_le
  · rintro r ⟨S, _, hpos, rfl⟩
    have hle : sqDistPt (rowVec A i) (S : Set (EuclideanSpace ℝ (Fin d))) ≤
        sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) :=
      sqDistPt_le_sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) i
    exact (div_le_one hpos).mpr hle
  · norm_num

/-- A zero row has sensitivity `0`. -/
theorem sensitivity_eq_zero_of_row_eq_zero {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (hi : A i = 0) :
    sensitivity A i = 0 := by
  have hrow : rowVec A i = 0 := by ext j; simp [rowVec, hi]
  apply le_antisymm _ (sensitivity_nonneg A i)
  unfold sensitivity
  apply Real.sSup_le
  · rintro r ⟨S, _, _, rfl⟩
    rw [hrow, sqDistPt_zero_of_zero_mem S.zero_mem, zero_div]
  · exact le_refl 0

/-- The zero matrix has sensitivity `0` on every row. -/
theorem sensitivity_zero {n d : ℕ} (i : Fin n) :
    sensitivity (0 : Matrix (Fin n) (Fin d) ℝ) i = 0 :=
  sensitivity_eq_zero_of_row_eq_zero 0 i rfl

/-- Ratio bound: `μ(a_i, S) / μ(A, S) ≤ s_A(a_i)` for every linear hyperplane `S` with
`μ(A, S) > 0`. -/
theorem div_sqDistMat_le_sensitivity {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : IsLinearHyperplane S)
    (hpos : 0 < sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d)))) :
    sqDistPt (rowVec A i) (S : Set (EuclideanSpace ℝ (Fin d))) /
      sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) ≤ sensitivity A i :=
  le_csSup (sensitivity_bddAbove A i) ⟨S, hS, hpos, rfl⟩

/-- Upper-bound characterization of `sensitivity A i`: if every ratio is `≤ c` (with `0 ≤ c`),
then `sensitivity A i ≤ c`. -/
theorem sensitivity_le_of_forall {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), IsLinearHyperplane S →
      0 < sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) →
      sqDistPt (rowVec A i) (S : Set (EuclideanSpace ℝ (Fin d))) /
        sqDistMat A (S : Set (EuclideanSpace ℝ (Fin d))) ≤ c) :
    sensitivity A i ≤ c := by
  unfold sensitivity
  apply Real.sSup_le _ hc
  rintro r ⟨S, hS, hpos, rfl⟩
  exact h S hS hpos

/-! ### Thin Singular Value Decomposition (Definition 4, `main.tex:292-298`) -/

/-- A Thin Singular Value Decomposition `A = U D Vᵀ` of `A : Matrix (Fin n) (Fin d) ℝ` of order `r`
(Definition 4, `main.tex:292-298`): `Uᵀ U = I_r`, `Vᵀ V = I_r`, and `D = diag(singVals)` has
strictly positive diagonal entries in non-increasing order. -/
@[ext]
structure ThinSVD {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (r : ℕ) where
  /-- Left singular vector matrix `U ∈ ℝ^{n × r}` with orthonormal columns. -/
  U : Matrix (Fin n) (Fin r) ℝ
  /-- Positive singular values in non-increasing order. -/
  singVals : Fin r → ℝ
  /-- Right singular vector matrix `V ∈ ℝ^{d × r}` with orthonormal columns. -/
  V : Matrix (Fin d) (Fin r) ℝ
  /-- Orthonormality of the columns of `U`: `Uᵀ U = I_r`. -/
  U_orthonormal : Uᵀ * U = 1
  /-- Orthonormality of the columns of `V`: `Vᵀ V = I_r`. -/
  V_orthonormal : Vᵀ * V = 1
  /-- Positivity of all retained singular values. -/
  singVals_pos : ∀ k : Fin r, 0 < singVals k
  /-- Non-increasing order of singular values. -/
  singVals_antitone : Antitone singVals
  /-- Factorization identity `A = U D Vᵀ`. -/
  factor_eq : A = U * Matrix.diagonal singVals * Vᵀ

/-- The diagonal matrix `D ∈ ℝ^{r × r}` of a Thin SVD. -/
def ThinSVD.D {n d r : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} (svd : ThinSVD A r) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal svd.singVals

/-- Characterization of `ThinSVD.D` as `Matrix.diagonal svd.singVals`. -/
theorem ThinSVD.D_eq_diagonal {n d r : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} (svd : ThinSVD A r) :
    svd.D = Matrix.diagonal svd.singVals := by
  rfl

/-! ### Algorithm 1 (`alg:offline`, `main.tex:362-377`) -/

/-- Nondeterministic output specification of Algorithm 1 (`alg:offline`, `main.tex:362-377`):
given `Ψ ∈ ℝ^{d × d}`, `(U, Λ, V)` is a Thin SVD of `Ψ`, `D = √Λ`, and `Z ∈ ℝ^{d × r}` is a
right-inverse of `D Vᵀ`, i.e. `D Vᵀ Z = I_r`. -/
def IsOfflineOutput {d : ℕ} (Ψ : Matrix (Fin d) (Fin d) ℝ) (r : ℕ)
    (Z : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  ∃ svd : ThinSVD Ψ r,
    Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ * Z = 1

/-- Characterization of `IsOfflineOutput`. -/
theorem isOfflineOutput_iff {d : ℕ} {Ψ : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    {Z : Matrix (Fin d) (Fin r) ℝ} :
    IsOfflineOutput Ψ r Z ↔
      ∃ svd : ThinSVD Ψ r,
        Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ * Z = 1 := by
  rfl

/-! ### Streaming prefixes, Gram updates, and Algorithm 2 (`alg:main`, `main.tex:402-465`) -/

/-- Prefix matrix `A_n ∈ ℝ^{n × d}` formed by the first `n` rows of an infinite stream
`a : ℕ → ℝ^d` (`main.tex:393`). -/
def prefixMatrix {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ a i j

/-- Entrywise evaluation of `prefixMatrix`. -/
@[simp]
theorem prefixMatrix_apply {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (i : Fin n) (j : Fin d) :
    prefixMatrix a n i j = a i j := by
  rfl

/-- The `i`-th row of `prefixMatrix a n` is `a i`. -/
theorem rowVec_prefixMatrix {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n) :
    rowVec (prefixMatrix a n) i = a i := by
  ext j
  simp [rowVec, prefixMatrix]

/-- Incremental Gram matrix `Ψ_n` maintained by Algorithm 2 (Lines 418 and 426):
`Ψ_0 = 0`, `Ψ_{n+1} = Ψ_n + a_n a_nᵀ`. -/
def gramPrefix {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | n + 1 => gramPrefix a n + Matrix.vecMulVec (a n).ofLp (a n).ofLp

/-- Base equation `gramPrefix a 0 = 0`. -/
@[simp]
theorem gramPrefix_zero {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    gramPrefix a 0 = 0 := by
  rfl

/-- Step equation `gramPrefix a (n + 1) = gramPrefix a n + a_n a_nᵀ`. -/
@[simp]
theorem gramPrefix_succ {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    gramPrefix a (n + 1) = gramPrefix a n + Matrix.vecMulVec (a n).ofLp (a n).ofLp := by
  rfl

/-- Incremental Gram update invariant (`main.tex:418`): `Ψ_n = A_nᵀ A_n` for every `n`. -/
theorem gramPrefix_eq_transpose_mul {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    gramPrefix a n = (prefixMatrix a n)ᵀ * prefixMatrix a n := by
  induction n with
  | zero =>
    ext j k
    simp [gramPrefix, Matrix.mul_apply]
  | succ n ih =>
    ext j k
    rw [gramPrefix_succ, Matrix.add_apply, ih, Matrix.vecMulVec_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, prefixMatrix, Matrix.of_apply,
      Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- Sensitivity of an earlier row cannot increase as new rows arrive in the stream. -/
theorem sensitivity_prefix_step_antitone {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i : Fin n) :
    sensitivity (prefixMatrix a (n + 1)) i.castSucc ≤ sensitivity (prefixMatrix a n) i := by
  apply sensitivity_le_of_forall _ _ (sensitivity_nonneg _ _)
  intro S hS hpos
  have hsplit : sqDistMat (prefixMatrix a (n + 1)) (S : Set (EuclideanSpace ℝ (Fin d))) =
      sqDistMat (prefixMatrix a n) (S : Set (EuclideanSpace ℝ (Fin d))) +
        sqDistPt (a n) (S : Set (EuclideanSpace ℝ (Fin d))) := by
    simp only [sqDistMat, Fin.sum_univ_castSucc, rowVec_prefixMatrix, Fin.val_castSucc,
      Fin.val_last]
  have hrow : rowVec (prefixMatrix a (n + 1)) i.castSucc = rowVec (prefixMatrix a n) i := by
    simp [rowVec_prefixMatrix]
  by_cases hprev : sqDistMat (prefixMatrix a n) (S : Set (EuclideanSpace ℝ (Fin d))) = 0
  · have hi0 : sqDistPt (rowVec (prefixMatrix a n) i) (S : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      le_antisymm (hprev ▸ sqDistPt_le_sqDistMat _ _ i) (sqDistPt_nonneg _ _)
    rw [hrow, hi0, zero_div]
    exact sensitivity_nonneg _ _
  · have hprev_pos : 0 < sqDistMat (prefixMatrix a n) (S : Set (EuclideanSpace ℝ (Fin d))) :=
      lt_of_le_of_ne (sqDistMat_nonneg _ _) (Ne.symm hprev)
    have hle : sqDistMat (prefixMatrix a n) (S : Set (EuclideanSpace ℝ (Fin d))) ≤
        sqDistMat (prefixMatrix a (n + 1)) (S : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hsplit]
      linarith [sqDistPt_nonneg (a n) (S : Set (EuclideanSpace ℝ (Fin d)))]
    calc
      sqDistPt (rowVec (prefixMatrix a (n + 1)) i.castSucc) (S : Set (EuclideanSpace ℝ (Fin d))) /
          sqDistMat (prefixMatrix a (n + 1)) (S : Set (EuclideanSpace ℝ (Fin d)))
        = sqDistPt (rowVec (prefixMatrix a n) i) (S : Set (EuclideanSpace ℝ (Fin d))) /
            sqDistMat (prefixMatrix a (n + 1)) (S : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [hrow]
      _ ≤ sqDistPt (rowVec (prefixMatrix a n) i) (S : Set (EuclideanSpace ℝ (Fin d))) /
            sqDistMat (prefixMatrix a n) (S : Set (EuclideanSpace ℝ (Fin d))) :=
          div_le_div_of_nonneg_left (sqDistPt_nonneg _ _) hprev_pos hle
      _ ≤ sensitivity (prefixMatrix a n) i :=
          div_sqDistMat_le_sensitivity (prefixMatrix a n) i hS hprev_pos

/-- Sample-size parameter `m = ⌈3 d ε⁻² (log₂² d + ln(2 / δ))⌉` from Algorithm 2 Line 408
(`line:defM`). -/
def sampleSize (d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) ^ 2 + Real.log (2 / δ)))

/-- Tighter sample-size parameter `m' = ⌈3 d ε⁻² (log₂ d + ln(2 / δ))⌉` achieving the
`O(d log d / ε²)` space bound of Theorem 1 (`main.tex:93`). -/
def sampleSizeLog (d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)))

/-- Real lower bound for `sampleSize`. -/
theorem le_sampleSize (d : ℕ) (ε δ : ℝ) :
    3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) ^ 2 + Real.log (2 / δ)) ≤
      (sampleSize d ε δ : ℝ) :=
  Nat.le_ceil _

/-- Real lower bound for `sampleSizeLog`. -/
theorem le_sampleSizeLog (d : ℕ) (ε δ : ℝ) :
    3 * (d : ℝ) / ε ^ 2 * (Real.logb 2 (d : ℝ) + Real.log (2 / δ)) ≤
      (sampleSizeLog d ε δ : ℝ) :=
  Nat.le_ceil _

/-- For `d ≥ 1`, `sampleSizeLog d ε δ ≤ sampleSize d ε δ`. -/
theorem sampleSizeLog_le_sampleSize {d : ℕ} (hd : 1 ≤ d) {ε δ : ℝ} :
    sampleSizeLog d ε δ ≤ sampleSize d ε δ := by
  unfold sampleSizeLog sampleSize
  apply Nat.ceil_mono
  have hlog_nonneg : 0 ≤ Real.logb 2 (d : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  have hlog_le : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (d : ℝ) ^ 2 := by
    by_cases hd1 : d = 1
    · simp [hd1]
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
      have h1 : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2
      nlinarith
  have hfac : 0 ≤ 3 * (d : ℝ) / ε ^ 2 := by positivity
  gcongr

/-- Survival threshold `γ_i^{(n)} = s_n(a_i) / (s_n(a_i) + r_n)` used on Line 445 (`line:delete`)
of Algorithm 2 (guarded to `0` when `r_n = 0`). -/
def keepThreshold {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n) : ℝ :=
  let s := sensitivity (prefixMatrix a n) i
  let r : ℝ := ((prefixMatrix a n).rank : ℝ)
  if r = 0 then 0 else s / (s + r)

/-- Evaluation of `keepThreshold` when `prefixMatrix a n` has positive rank. -/
theorem keepThreshold_of_rank_pos {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n)
    (hr : 0 < (prefixMatrix a n).rank) :
    keepThreshold a n i =
      sensitivity (prefixMatrix a n) i /
        (sensitivity (prefixMatrix a n) i + ((prefixMatrix a n).rank : ℝ)) := by
  unfold keepThreshold
  have hr' : ((prefixMatrix a n).rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [hr']

/-- `keepThreshold` vanishes whenever row sensitivity vanishes. -/
theorem keepThreshold_eq_zero_of_sensitivity_eq_zero {d : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n)
    (hs : sensitivity (prefixMatrix a n) i = 0) :
    keepThreshold a n i = 0 := by
  unfold keepThreshold
  simp [hs]

/-- `keepThreshold` vanishes when the prefix matrix has rank `0`. -/
theorem keepThreshold_eq_zero_of_rank_eq_zero {d : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n)
    (hr : (prefixMatrix a n).rank = 0) :
    keepThreshold a n i = 0 := by
  unfold keepThreshold
  simp [hr]

/-- Every survival threshold is nonnegative. -/
theorem keepThreshold_nonneg {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n) :
    0 ≤ keepThreshold a n i := by
  unfold keepThreshold
  dsimp only
  split_ifs with hr
  · exact le_refl 0
  · have hr_pos : 0 < ((prefixMatrix a n).rank : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hr)
    have hs : 0 ≤ sensitivity (prefixMatrix a n) i := sensitivity_nonneg _ _
    exact div_nonneg hs (by linarith)

/-- Every survival threshold is strictly less than `1`. -/
theorem keepThreshold_lt_one {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n) :
    keepThreshold a n i < 1 := by
  unfold keepThreshold
  dsimp only
  split_ifs with hr
  · norm_num
  · have hr_pos : 0 < ((prefixMatrix a n).rank : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hr)
    have hs : 0 ≤ sensitivity (prefixMatrix a n) i := sensitivity_nonneg _ _
    rw [div_lt_one (by linarith)]
    linarith

/-- Every survival threshold is at most `1`. -/
theorem keepThreshold_le_one {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n) :
    keepThreshold a n i ≤ 1 :=
  (keepThreshold_lt_one a n i).le

/-- State `M_y^{(n)}` of a single sampler `y` after processing rows `a_0, ..., a_{n-1}` using coin
tape `u : ℕ → ℝ` (Lines 414–449 of Algorithm 2): at step `k + 1`, insert `a_k` and delete every
retained index `i` with `u i > s_{k+1}(a_i) / (s_{k+1}(a_i) + r_{k+1})`. -/
def samplerState {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : ℕ → ℝ) :
    (n : ℕ) → Finset (Fin n)
  | 0 => ∅
  | n + 1 =>
    let inserted := (samplerState a u n).map Fin.castSuccEmb ∪ {Fin.last n}
    inserted.filter fun i ↦ u i.val ≤ keepThreshold a (n + 1) i

/-- Initial sampler state `M_y^{(0)} = ∅`. -/
@[simp]
theorem samplerState_zero {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : ℕ → ℝ) :
    samplerState a u 0 = ∅ := by
  rfl

/-- One-step recurrence for `samplerState`. -/
theorem samplerState_succ {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : ℕ → ℝ) (n : ℕ) :
    samplerState a u (n + 1) =
      ((samplerState a u n).map Fin.castSuccEmb ∪ {Fin.last n}).filter
        fun i ↦ u i.val ≤ keepThreshold a (n + 1) i := by
  rfl

/-- Set `Γ_n = {y ∈ Y | |M_y^{(n)}| = 1}` of singleton samplers at step `n` (Line 451). -/
def singletonSamplers {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun y ↦ (samplerState a (u y) n).card = 1

/-- Membership characterization for `singletonSamplers`. -/
theorem mem_singletonSamplers_iff {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : Fin k) :
    y ∈ singletonSamplers a u n ↔ (samplerState a (u y) n).card = 1 := by
  simp [singletonSamplers]

/-- Total number of rows stored across all `k` samplers at step `n` (`X_n` in Lemma 8,
`main.tex:583`). -/
def totalStoredRows {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ y : Fin k, (samplerState a (u y) n).card

/-- Expansion of `totalStoredRows` as a sum over samplers. -/
theorem totalStoredRows_eq_sum {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) :
    totalStoredRows a u n = ∑ y : Fin k, (samplerState a (u y) n).card := by
  rfl

/-- Extract the unique row index from a singleton sampler `y ∈ Γ_n`. -/
def singletonRowIndex {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : singletonSamplers a u n) : Fin n :=
  have hy : (samplerState a (u y.1) n).card = 1 := (Finset.mem_filter.mp y.2).2
  (Finset.card_eq_one.mp hy).choose

/-- Specification of `singletonRowIndex`: `M_y^{(n)} = {singletonRowIndex a u n y}`. -/
theorem singletonRowIndex_spec {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : singletonSamplers a u n) :
    samplerState a (u y.1) n = {singletonRowIndex a u n y} :=
  (Finset.card_eq_one.mp (Finset.mem_filter.mp y.2).2).choose_spec

/-- Weighted coreset point `a_i` from a singleton sampler `y ∈ Γ_n` (Line 454). -/
def streamingCoresetPoint {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : singletonSamplers a u n) : EuclideanSpace ℝ (Fin d) :=
  a (singletonRowIndex a u n y).val

/-- Evaluation of `streamingCoresetPoint`. -/
theorem streamingCoresetPoint_eq {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : singletonSamplers a u n) :
    streamingCoresetPoint a u n y = a (singletonRowIndex a u n y).val := by
  rfl

/-- Weight `w_n(a_i) = r_n / (|Γ_n| · s_n(a_i))` assigned to each singleton sample on Line 458. -/
def streamingCoresetWeight {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : singletonSamplers a u n) : ℝ :=
  let i := singletonRowIndex a u n y
  let r : ℝ := ((prefixMatrix a n).rank : ℝ)
  let q : ℝ := ((singletonSamplers a u n).card : ℝ)
  r / (q * sensitivity (prefixMatrix a n) i)

/-- Evaluation of `streamingCoresetWeight`. -/
theorem streamingCoresetWeight_eq {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (y : singletonSamplers a u n) :
    streamingCoresetWeight a u n y =
      ((prefixMatrix a n).rank : ℝ) /
        (((singletonSamplers a u n).card : ℝ) *
          sensitivity (prefixMatrix a n) (singletonRowIndex a u n y)) := by
  rfl

/-- Re-indexed weighted coreset points on `Fin |Γ_n|`. -/
def streamingCoresetPoints {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) :
    Fin (singletonSamplers a u n).card → EuclideanSpace ℝ (Fin d) :=
  fun j ↦
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (singletonSamplers a u n))).symm
    streamingCoresetPoint a u n (e j)

/-- Evaluation of `streamingCoresetPoints`. -/
theorem streamingCoresetPoints_eq {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (j : Fin (singletonSamplers a u n).card) :
    streamingCoresetPoints a u n j =
      streamingCoresetPoint a u n
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (singletonSamplers a u n))).symm j) := by
  rfl

/-- Re-indexed coreset weights on `Fin |Γ_n|`. -/
def streamingCoresetWeights {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) :
    Fin (singletonSamplers a u n).card → ℝ :=
  fun j ↦
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (singletonSamplers a u n))).symm
    streamingCoresetWeight a u n (e j)

/-- Evaluation of `streamingCoresetWeights`. -/
theorem streamingCoresetWeights_eq {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) (j : Fin (singletonSamplers a u n).card) :
    streamingCoresetWeights a u n j =
      streamingCoresetWeight a u n
        ((Fintype.equivFinOfCardEq (Fintype.card_coe (singletonSamplers a u n))).symm j) := by
  rfl

/-- Scaled-row coreset matrix `C_n` associated to Algorithm 2's weighted output `(Q_n, w_n)`. -/
def streamingCoresetMatrix {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (singletonSamplers a u n).card) (Fin d) ℝ :=
  scaledRowsMatrix (streamingCoresetPoints a u n) (streamingCoresetWeights a u n)

/-- Expansion of `streamingCoresetMatrix` in terms of `scaledRowsMatrix`. -/
theorem streamingCoresetMatrix_eq {d k : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin k → ℕ → ℝ) (n : ℕ) :
    streamingCoresetMatrix a u n =
      scaledRowsMatrix (streamingCoresetPoints a u n) (streamingCoresetWeights a u n) := by
  rfl

/-! ### Integration with `Cslib.Streaming.Algorithm` (Definition 5, `main.tex:386-389`) -/

/-- Memory state of Algorithm 2 as a `Cslib.Streaming.Algorithm` on a fixed coin tape `u`:
stores the step count `n`, the `d × d` Gram matrix `Ψ_n`, and for each sampler `y` the kept list
of `(index, row)` pairs. -/
@[ext]
structure StreamState (d k : ℕ) where
  /-- Number of rows processed so far. -/
  step : ℕ
  /-- Running Gram matrix `Ψ_n = A_nᵀ A_n`. -/
  gram : Matrix (Fin d) (Fin d) ℝ
  /-- Retained `(index, row)` entries for each of the `k` samplers. -/
  samplers : Fin k → List (ℕ × EuclideanSpace ℝ (Fin d))

/-- Total number of `(index, row)` entries stored across all samplers in a `StreamState`. -/
def StreamState.storedRows {d k : ℕ} (st : StreamState d k) : ℕ :=
  ∑ y : Fin k, (st.samplers y).length

/-- Evaluation of `StreamState.storedRows`. -/
theorem StreamState.storedRows_eq {d k : ℕ} (st : StreamState d k) :
    st.storedRows = ∑ y : Fin k, (st.samplers y).length := by
  rfl

/-- Total row-equivalents stored by Algorithm 2 (`main.tex:575`): `d` rows for `Ψ_n`, at most `d`
rows for `Z_n`, plus the rows retained across all samplers. -/
def StreamState.totalRowSpace {d k : ℕ} (st : StreamState d k) : ℕ :=
  2 * d + st.storedRows

/-- Evaluation of `StreamState.totalRowSpace`. -/
theorem StreamState.totalRowSpace_eq {d k : ℕ} (st : StreamState d k) :
    st.totalRowSpace = 2 * d + st.storedRows := by
  rfl

/-- Package Algorithm 2 on a fixed coin tape `u` and sensitivity oracle `sens` (realized from
`Ψ_n` via Algorithm 1) as a deterministic `Cslib.Streaming.Algorithm`. -/
def svdStreamingAlgorithm {d k : ℕ}
    (sens : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin k → ℕ → ℝ) :
    Cslib.Streaming.Algorithm (StreamState d k) (EuclideanSpace ℝ (Fin d))
      (List (EuclideanSpace ℝ (Fin d) × ℝ)) where
  init := { step := 0, gram := 0, samplers := fun _ ↦ [] }
  update st a :=
    let Ψ' := st.gram + Matrix.vecMulVec a.ofLp a.ofLp
    let r : ℝ := (Ψ'.rank : ℝ)
    let keep (y : Fin k) (p : ℕ × EuclideanSpace ℝ (Fin d)) : Bool :=
      let s := sens Ψ' p.2
      decide (u y p.1 ≤ if r = 0 then 0 else s / (s + r))
    { step := st.step + 1
      gram := Ψ'
      samplers := fun y ↦ (st.samplers y ++ [(st.step, a)]).filter (keep y) }
  output st :=
    let r : ℝ := (st.gram.rank : ℝ)
    let singles := (List.finRange k).filterMap fun y ↦
      match st.samplers y with
      | [(_, v)] => some v
      | _ => none
    let q : ℝ := (singles.length : ℝ)
    singles.map fun v ↦ (v, r / (q * sens st.gram v))

/-- Initial state of `svdStreamingAlgorithm`. -/
theorem svdStreamingAlgorithm_init {d k : ℕ}
    (sens : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin k → ℕ → ℝ) :
    (svdStreamingAlgorithm sens u).init = { step := 0, gram := 0, samplers := fun _ ↦ [] } := by
  rfl

/-- Update transition of `svdStreamingAlgorithm`. -/
theorem svdStreamingAlgorithm_update {d k : ℕ}
    (sens : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin k → ℕ → ℝ) (st : StreamState d k) (a : EuclideanSpace ℝ (Fin d)) :
    (svdStreamingAlgorithm sens u).update st a =
      let Ψ' := st.gram + Matrix.vecMulVec a.ofLp a.ofLp
      let r : ℝ := (Ψ'.rank : ℝ)
      let keep (y : Fin k) (p : ℕ × EuclideanSpace ℝ (Fin d)) : Bool :=
        let s := sens Ψ' p.2
        decide (u y p.1 ≤ if r = 0 then 0 else s / (s + r))
      { step := st.step + 1
        gram := Ψ'
        samplers := fun y ↦ (st.samplers y ++ [(st.step, a)]).filter (keep y) } := by
  rfl

/-- Output function of `svdStreamingAlgorithm`. -/
theorem svdStreamingAlgorithm_output {d k : ℕ}
    (sens : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin k → ℕ → ℝ) (st : StreamState d k) :
    (svdStreamingAlgorithm sens u).output st =
      let r : ℝ := (st.gram.rank : ℝ)
      let singles := (List.finRange k).filterMap fun y ↦
        match st.samplers y with
        | [(_, v)] => some v
        | _ => none
      let q : ℝ := (singles.length : ℝ)
      singles.map fun v ↦ (v, r / (q * sens st.gram v)) := by
  rfl

/-- After reading a stream prefix `xs`, `svdStreamingAlgorithm` records `step = xs.length`. -/
theorem svdStreamingAlgorithm_step {d k : ℕ}
    (sens : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin k → ℕ → ℝ) (xs : List (EuclideanSpace ℝ (Fin d))) :
    ((svdStreamingAlgorithm sens u).state xs).step = xs.length := by
  have haux : ∀ (q : StreamState d k) (s : List (EuclideanSpace ℝ (Fin d))),
      ((svdStreamingAlgorithm sens u).stateFrom q s).step = q.step + s.length := by
    intro q s
    induction s generalizing q with
    | nil => simp [Cslib.Streaming.Algorithm.stateFrom]
    | cons x xs ih =>
      rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih]
      simp [svdStreamingAlgorithm]
      omega
  simpa [Cslib.Streaming.Algorithm.state, svdStreamingAlgorithm] using
    haux (svdStreamingAlgorithm sens u).init xs

end

end Papers.arxiv_2002_06296
