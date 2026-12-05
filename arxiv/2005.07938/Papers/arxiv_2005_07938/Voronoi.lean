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

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import Papers.arxiv_2005_07938.Designs

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Cube Voronoi Cells, Pointed Congruence, and Explicit Voronoi Geometry of $\mathbb{D}_{n, \delta}$

Cube-restricted Voronoi cells $V(Z_i)$, the Conway--Sloane space-quantization ratio identity for
$Q_d(\mathbb{Z}_n)$, pointed vs. unpointed Voronoi congruence, single-cell reductions for
$\theta(\mathbb{Z}_n)$ and $C_d(\mathbb{Z}_n, r)$, and the explicit Voronoi cell decompositions for
$\mathbb{D}_{n, \delta}^{(0)}$ and $\mathbb{D}_{n, \delta}$, formalizing Sections 2.1--2.3 and
Section 3.1 of Jack Noonan and Anatoly Zhigljavsky, *Efficient quantization and weak covering of
high dimensional cubes*, `arXiv:2005.07938` (`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.cubeVoronoiCell`, `Papers.arxiv_2005_07938.voronoiCoverageRatio`,
  `Papers.arxiv_2005_07938.IsIsometricSet`,
  `Papers.arxiv_2005_07938.IsPointedVoronoiCongruent`.
- `Papers.arxiv_2005_07938.sum_volume_real_cubeVoronoiCell`,
  `Papers.arxiv_2005_07938.quantError_eq_sum_setIntegral_cubeVoronoiCell`,
  `Papers.arxiv_2005_07938.normQuantError_eq_conway_ratio`,
  `Papers.arxiv_2005_07938.quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent`,
  `Papers.arxiv_2005_07938.cubeCoverage_eq_voronoiCoverageRatio_of_isPointedVoronoiCongruent`.
- `Papers.arxiv_2005_07938.signFlipIsometryEquiv`,
  `Papers.arxiv_2005_07938.isPointedVoronoiCongruent_fullCubeDesign`,
  `Papers.arxiv_2005_07938.cubeVoronoiCell_fullCubeDesign_zero`.
- `Papers.arxiv_2005_07938.adjacentCube`, `Papers.arxiv_2005_07938.voronoiSpike`,
  `Papers.arxiv_2005_07938.isPointedVoronoiCongruent_halfCubeDesign`,
  `Papers.arxiv_2005_07938.cubeVoronoiCell_halfCubeDesign_zero`,
  `Papers.arxiv_2005_07938.volume_real_cubeVoronoiCell_halfCubeDesign`,
  `Papers.arxiv_2005_07938.voronoiCoverageRatio_halfCubeDesign_zero_eq_cubeCoverage`.

## Source correspondence

- Section 2.1--2.2 and Section 3.1: `cubeVoronoiCell`, `voronoiCoverageRatio`, `IsIsometricSet`,
  `IsPointedVoronoiCongruent`, `sum_volume_real_cubeVoronoiCell`,
  `quantError_eq_sum_setIntegral_cubeVoronoiCell`, `normQuantError_eq_conway_ratio`,
  `quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent`,
  `cubeCoverage_eq_voronoiCoverageRatio_of_isPointedVoronoiCongruent`,
  `voronoiCoverageRatio_halfCubeDesign_zero_eq_cubeCoverage`.
- Section 2.3:
  `isPointedVoronoiCongruent_fullCubeDesign`, `cubeVoronoiCell_fullCubeDesign_zero`,
  `adjacentCube`, `voronoiSpike`, `isPointedVoronoiCongruent_halfCubeDesign`,
  `cubeVoronoiCell_halfCubeDesign_zero`, `volume_real_cubeVoronoiCell_halfCubeDesign`.

## Formalization Notes

In Section 2.1 eq.  and Section 3.1 Lemma 1,
unpointed Euclidean congruence of the Voronoi cells $V(Z_i)$ (`IsIsometricSet`) does not by itself
preserve $\int_{V(Z_i)} \lVert X - Z_i \rVert^2 \, dX$ or
$\mathrm{vol}(V(Z_i) \cap \mathcal{B}_d(Z_i, r))$ unless the ambient isometry maps $Z_i$ to $Z_j$
(`IsPointedVoronoiCongruent`) and the indexed sites are distinct (`Function.Injective Z`); see
`Papers/arxiv_2005_07938/UnpointedCongruence.lean` and `README.md#formalization-notes`. Both
repaired identities are proved here under `Function.Injective Z` and `IsPointedVoronoiCongruent Z`,
and `IsPointedVoronoiCongruent` is established unconditionally for $\mathbb{D}_{n, \delta}^{(0)}$
and $\mathbb{D}_{n, \delta}$.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2005_07938

/-! ### 1. Cube Voronoi Cells, Conway Ratio, and Pointed Congruence -/

section VoronoiGeneral

variable {d n : ℕ}

/-- Cube-restricted closed Voronoi cell
$V(Z_i) = [-1, 1]^d \cap \mathrm{voronoiCell}(\mathrm{range}\,Z, Z_i)$. -/
noncomputable def cubeVoronoiCell (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) := symmCube d ∩ Metric.voronoiCell (Set.range Z) (Z i)
lemma cubeVoronoiCell_def (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    cubeVoronoiCell Z i = symmCube d ∩ Metric.voronoiCell (Set.range Z) (Z i) := by rfl
/-- Every cube Voronoi cell $V(Z_i)$ is topologically closed. -/
theorem isClosed_cubeVoronoiCell (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    IsClosed (cubeVoronoiCell Z i) := by
  rw [cubeVoronoiCell_def]
  exact (isClosed_symmCube d).inter (Metric.isClosed_voronoiCell (Set.range Z) (Z i))
/-- Every cube Voronoi cell $V(Z_i)$ is Borel measurable. -/
theorem measurableSet_cubeVoronoiCell (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    MeasurableSet (cubeVoronoiCell Z i) := (isClosed_cubeVoronoiCell Z i).measurableSet
/-- Every cube Voronoi cell $V(Z_i)$ is convex. -/
theorem convex_cubeVoronoiCell (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Convex ℝ (cubeVoronoiCell Z i) := by
  rw [cubeVoronoiCell_def]
  exact (convex_symmCube d).inter (Metric.convex_voronoiCell (Set.range Z) (Z i))
@[simp, grind =] theorem mem_cubeVoronoiCell_iff {Z : Fin n → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} : x ∈ cubeVoronoiCell Z i ↔
      x ∈ symmCube d ∧ ∀ j : Fin n, j ≠ i → ‖Z i - x‖ ≤ ‖Z j - x‖ := by
  rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff]
  refine and_congr_right' ⟨fun h j _ ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa only [dist_comm x, dist_eq_norm] using h (Z j) ⟨j, rfl⟩
  · obtain ⟨j, rfl⟩ := hz
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · simpa only [dist_comm x, dist_eq_norm] using h j hji
/-- For any nonempty design $Z$, the cube Voronoi cells cover $[-1, 1]^d$. -/
theorem iUnion_cubeVoronoiCell [NeZero n] (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⋃ i : Fin n, cubeVoronoiCell Z i = symmCube d := by
  have hne : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  simp only [cubeVoronoiCell_def, ← Set.inter_iUnion]
  have hcov : (⋃ i : Fin n, Metric.voronoiCell (Set.range Z) (Z i)) = Set.univ := by
    rw [← Set.biUnion_range]
    exact Metric.iUnion_voronoiCell_of_finite (Set.finite_range Z) (Set.range_nonempty Z)
  rw [hcov, Set.inter_univ]

/-- Every affine hyperplane $\{x : \langle x - m, v \rangle = 0\}$ ($v \ne 0$) has Lebesgue measure
zero. -/
theorem volume_hyperplane_eq_zero {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (m : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin d) | ⟪x - m, v⟫ = 0} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have hv_mem : v ∈ K := htop ▸ Submodule.mem_top
    change (innerSL ℝ v) v = 0 at hv_mem
    rw [innerSL_apply_apply, inner_self_eq_zero] at hv_mem; exact hv hv_mem
  have hsub : {x : EuclideanSpace ℝ (Fin d) | ⟪x - m, v⟫ = 0} ⊆
      (fun x ↦ x + (-m)) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
    change (innerSL ℝ v) (x + -m) = 0
    rw [innerSL_apply_apply, real_inner_comm, ← sub_eq_add_neg]; exact hx
  have hvol : volume ((fun x ↦ x + (-m)) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [measure_preimage_add_right]; exact Measure.addHaar_submodule volume K hK_ne_top
  exact measure_mono_null hsub hvol

/-- For an injective design $Z$, distinct cube Voronoi cells $V(Z_i)$ and $V(Z_j)$ ($i \ne j$) are
almost everywhere disjoint under Lebesgue measure. -/
theorem aeDisjoint_cubeVoronoiCell {Z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hZ : Function.Injective Z) {i j : Fin n} (hij : i ≠ j) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (cubeVoronoiCell Z i) (cubeVoronoiCell Z j) := by
  let v : EuclideanSpace ℝ (Fin d) := Z j - Z i
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (hZ.ne hij).symm
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (Z i + Z j)
  have hsub : cubeVoronoiCell Z i ∩ cubeVoronoiCell Z j ⊆ {x | ⟪x - m, v⟫ = 0} := by
    rintro x ⟨hxi, hxj⟩
    rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff] at hxi hxj
    have h₁ := Metric.mem_bisectorHalfSpace_iff.mp <|
      Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp (hxi.2 (Z j) ⟨j, rfl⟩)
    have h₂ := Metric.mem_bisectorHalfSpace_iff.mp <|
      Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp (hxj.2 (Z i) ⟨i, rfl⟩)
    have hneg : ⟪x, Z i - Z j⟫ = -⟪x, Z j - Z i⟫ := by
      rw [← neg_sub (Z j) (Z i), inner_neg_right]
    have heq_ip : 2 * ⟪x, v⟫ = ‖Z j‖ ^ 2 - ‖Z i‖ ^ 2 := by dsimp [v]; linarith
    have hm_ip : 2 * ⟪m, v⟫ = ‖Z j‖ ^ 2 - ‖Z i‖ ^ 2 := by
      dsimp [m, v]
      rw [real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (Z i) (Z j)]; ring
    change ⟪x - m, v⟫ = 0; rw [inner_sub_left]; linarith
  exact measure_mono_null hsub (volume_hyperplane_eq_zero hv_ne m)

/-- For a nonempty injective design $Z$, $\sum_{i=1}^n \mathrm{vol}(V(Z_i)) = 2^d$. -/
theorem sum_volume_real_cubeVoronoiCell [NeZero n]
    {Z : Fin n → EuclideanSpace ℝ (Fin d)} (hZ : Function.Injective Z) :
    ∑ i : Fin n, MeasureTheory.volume.real (cubeVoronoiCell Z i) = (2 : ℝ) ^ d := by
  have hfin_cube : volume (symmCube d) ≠ ⊤ := by rw [volume_symmCube]; exact ENNReal.ofReal_ne_top
  have hfin : ∀ i : Fin n, volume (cubeVoronoiCell Z i) ≠ ⊤ := fun i ↦ by
    rw [cubeVoronoiCell_def]
    exact ne_top_of_le_ne_top hfin_cube (measure_mono Set.inter_subset_left)
  have hsum_enn : volume (symmCube d) = ∑ i : Fin n, volume (cubeVoronoiCell Z i) := by
    rw [← iUnion_cubeVoronoiCell Z,
      measure_iUnion₀ (fun _ _ hij ↦ aeDisjoint_cubeVoronoiCell hZ hij)
        (fun i ↦ (measurableSet_cubeVoronoiCell Z i).nullMeasurableSet), tsum_fintype]
  rw [← volume_real_symmCube d, Measure.real, hsum_enn, ENNReal.toReal_sum fun i _ ↦ hfin i]; rfl

/-- Voronoi partition formula $\theta(\mathbb{Z}_n) = 2^{-d} \sum_{i=1}^n
\int_{V(Z_i)} \lVert x - Z_i \rVert^2 \, dx$. -/
theorem quantError_eq_sum_setIntegral_cubeVoronoiCell [NeZero n]
    {Z : Fin n → EuclideanSpace ℝ (Fin d)} (hZ : Function.Injective Z) :
    quantError Z = ((2 : ℝ) ^ d)⁻¹ * ∑ i : Fin n, ∫ x in cubeVoronoiCell Z i, ‖x - Z i‖ ^ 2 := by
  have hint : IntegrableOn (designSqDist Z) (⋃ i : Fin n, cubeVoronoiCell Z i) volume :=
    (iUnion_cubeVoronoiCell Z).symm ▸ integrableOn_designSqDist Z
  rw [quantError_eq_setIntegral Z, ← iUnion_cubeVoronoiCell Z,
    integral_iUnion_ae (fun i ↦ (measurableSet_cubeVoronoiCell Z i).nullMeasurableSet)
      (fun _ _ hij ↦ aeDisjoint_cubeVoronoiCell hZ hij) hint, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_fun (measurableSet_cubeVoronoiCell Z i) fun x hx ↦ ?_
  rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff] at hx
  rw [designSqDist_def]
  refine le_antisymm (Finset.inf'_le (fun j ↦ ‖x - Z j‖ ^ 2) (Finset.mem_univ i)) ?_
  refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_
  have hdist : dist x (Z i) ≤ dist x (Z j) := hx.2 (Z j) ⟨j, rfl⟩
  rw [dist_eq_norm, dist_eq_norm] at hdist; exact pow_le_pow_left₀ (norm_nonneg _) hdist 2

/-- Conway--Sloane space-quantization ratio identity for $Q_d(\mathbb{Z}_n)$ when $d \ge 1$,
$n \ge 1$, and $Z$ is injective. -/
theorem normQuantError_eq_conway_ratio (hd : 1 ≤ d) [NeZero n]
    {Z : Fin n → EuclideanSpace ℝ (Fin d)} (hZ : Function.Injective Z) :
    normQuantError Z = (1 / (d : ℝ)) *
      (((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x in cubeVoronoiCell Z i, ‖x - Z i‖ ^ 2) /
        (((n : ℝ)⁻¹ * ∑ i : Fin n, MeasureTheory.volume.real (cubeVoronoiCell Z i)) ^
          ((1 : ℝ) + (2 : ℝ) / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  let S : ℝ := ∑ i : Fin n, ∫ x in cubeVoronoiCell Z i, ‖x - Z i‖ ^ 2
  rw [normQuantError_def, quantError_eq_sum_setIntegral_cubeVoronoiCell hZ,
    sum_volume_real_cubeVoronoiCell hZ]
  change (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (((2 : ℝ) ^ d)⁻¹ * S) / (4 * (d : ℝ)) =
    (1 / (d : ℝ)) * (((n : ℝ)⁻¹ * S) /
      (((n : ℝ)⁻¹ * (2 : ℝ) ^ d) ^ ((1 : ℝ) + (2 : ℝ) / (d : ℝ))))
  have hbase_pos : 0 < (n : ℝ)⁻¹ * (2 : ℝ) ^ d := mul_pos (inv_pos.mpr hn_pos) h2d_pos
  have h2pow : ((2 : ℝ) ^ d) ^ ((2 : ℝ) / (d : ℝ)) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_div_cancel₀ _ hd_pos.ne']; norm_num
  have hden : ((n : ℝ)⁻¹ * (2 : ℝ) ^ d) ^ ((1 : ℝ) + (2 : ℝ) / (d : ℝ)) =
      (n : ℝ)⁻¹ * (2 : ℝ) ^ d * (((n : ℝ) ^ ((2 : ℝ) / (d : ℝ)))⁻¹ * 4) := by
    rw [Real.rpow_add hbase_pos, Real.rpow_one,
      Real.mul_rpow (inv_nonneg.mpr hn_pos.le) h2d_pos.le, Real.inv_rpow hn_pos.le, h2pow]
  rw [hden]
  have hnrpow_ne : (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hd_pos.ne', hn_pos.ne', h2d_pos.ne', hnrpow_ne]

/-- Proportion $V_{d, Z_i, r} = \mathrm{vol}(V(Z_i) \cap \overline{B}(Z_i, r)) /
\mathrm{vol}(V(Z_i))$ of $V(Z_i)$ covered by $\overline{B}(Z_i, r)$. -/
noncomputable def voronoiCoverageRatio
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (r : ℝ) : ℝ :=
  MeasureTheory.volume.real (cubeVoronoiCell Z i ∩ Metric.closedBall (Z i) r) /
    MeasureTheory.volume.real (cubeVoronoiCell Z i)
lemma voronoiCoverageRatio_def (Z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (r : ℝ) :
    voronoiCoverageRatio Z i r =
      MeasureTheory.volume.real (cubeVoronoiCell Z i ∩ Metric.closedBall (Z i) r) /
        MeasureTheory.volume.real (cubeVoronoiCell Z i) := by rfl
/-- Standard Euclidean congruence of subsets $A, B \subseteq E$ via a global ambient isometry. -/
def IsIsometricSet {E : Type*} [PseudoMetricSpace E] (A B : Set E) : Prop :=
  ∃ φ : E ≃ᵢ E, φ '' A = B
lemma isIsometricSet_def {E : Type*} [PseudoMetricSpace E] (A B : Set E) :
    IsIsometricSet A B = (∃ φ : E ≃ᵢ E, φ '' A = B) := by rfl
@[simp, grind =] lemma isIsometricSet_iff {E : Type*} [PseudoMetricSpace E] {A B : Set E} :
    IsIsometricSet A B ↔ ∃ φ : E ≃ᵢ E, φ '' A = B := by rfl
/-- Pointed Voronoi congruence: for all $i, j$, some ambient Euclidean isometry maps $V(Z_i)$ onto
$V(Z_j)$ and $Z_i$ to $Z_j$. -/
def IsPointedVoronoiCongruent (Z : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin n, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
    φ '' cubeVoronoiCell Z i = cubeVoronoiCell Z j ∧ φ (Z i) = Z j
lemma isPointedVoronoiCongruent_def (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsPointedVoronoiCongruent Z =
      (∀ i j : Fin n, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        φ '' cubeVoronoiCell Z i = cubeVoronoiCell Z j ∧ φ (Z i) = Z j) := by rfl
@[simp, grind =] lemma isPointedVoronoiCongruent_iff {Z : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsPointedVoronoiCongruent Z ↔
      ∀ i j : Fin n, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        φ '' cubeVoronoiCell Z i = cubeVoronoiCell Z j ∧ φ (Z i) = Z j := by rfl
/-- Pointed Voronoi congruence implies unpointed set congruence of all cube Voronoi cells. -/
theorem IsPointedVoronoiCongruent.isIsometricSet
    {Z : Fin n → EuclideanSpace ℝ (Fin d)} (h : IsPointedVoronoiCongruent Z) (i j : Fin n) :
    IsIsometricSet (cubeVoronoiCell Z i) (cubeVoronoiCell Z j) := by
  obtain ⟨φ, hφ, _⟩ := isPointedVoronoiCongruent_iff.mp h i j
  exact isIsometricSet_iff.mpr ⟨φ, hφ⟩

/-- Every Euclidean isometry preserves Lebesgue measure. -/
theorem measurePreserving_isometryEquiv
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving φ volume volume := by
  have heq : (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (fun y ↦ y + φ 0) ∘ φ.toRealLinearIsometryEquiv := by
    ext x; simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  exact heq ▸ (measurePreserving_add_right volume (φ 0)).comp
    φ.toRealLinearIsometryEquiv.measurePreserving

/-- Real Lebesgue volume of a measurable set is invariant under ambient Euclidean isometries. -/
theorem volume_real_image_isometryEquiv
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    volume.real (φ '' A) = volume.real A := by
  have himg : φ '' A = φ.symm ⁻¹' A := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  rw [Measure.real, Measure.real, himg,
    (measurePreserving_isometryEquiv φ.symm).measure_preimage hA.nullMeasurableSet]

/-- Under `Function.Injective Z` and `IsPointedVoronoiCongruent Z`, every cube Voronoi cell has
Lebesgue volume $2^d / n$. -/
theorem IsPointedVoronoiCongruent.volume_real_eq [NeZero n]
    {Z : Fin n → EuclideanSpace ℝ (Fin d)} (hZ : Function.Injective Z)
    (hcong : IsPointedVoronoiCongruent Z) (i : Fin n) :
    MeasureTheory.volume.real (cubeVoronoiCell Z i) = (2 : ℝ) ^ d / (n : ℝ) := by
  have hsum := sum_volume_real_cubeVoronoiCell hZ
  have heq : ∀ j : Fin n,
      volume.real (cubeVoronoiCell Z j) = volume.real (cubeVoronoiCell Z i) := fun j ↦ by
    obtain ⟨φ, hφ, _⟩ := isPointedVoronoiCongruent_iff.mp hcong i j
    rw [← hφ, volume_real_image_isometryEquiv φ (measurableSet_cubeVoronoiCell Z i)]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact eq_div_of_mul_eq hn_ne (by linarith)

/-- Single-cell reduction of $\theta(\mathbb{Z}_n)$ under `Function.Injective Z` and
`IsPointedVoronoiCongruent Z`. -/
theorem quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent
    [NeZero n] {Z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hZ : Function.Injective Z) (hcong : IsPointedVoronoiCongruent Z) (i : Fin n) :
    quantError Z = (MeasureTheory.volume.real (cubeVoronoiCell Z i))⁻¹ *
      ∫ x in cubeVoronoiCell Z i, ‖x - Z i‖ ^ 2 := by
  have hint_eq : ∀ j : Fin n, (∫ y in cubeVoronoiCell Z j, ‖y - Z j‖ ^ 2) =
      ∫ x in cubeVoronoiCell Z i, ‖x - Z i‖ ^ 2 := fun j ↦ by
    obtain ⟨φ, hφ, hφZ⟩ := isPointedVoronoiCongruent_iff.mp hcong i j
    rw [← hφ, ← hφZ,
      (measurePreserving_isometryEquiv φ).setIntegral_image_emb
        φ.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_cubeVoronoiCell Z i) fun x _ ↦ ?_
    simp only [← dist_eq_norm, φ.dist_eq]
  rw [quantError_eq_sum_setIntegral_cubeVoronoiCell hZ]
  simp only [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcong.volume_real_eq hZ i]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [hn_ne, h2d_ne]

private lemma symmCube_inter_designBallUnion_eq_iUnion [NeZero n]
    (Z : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    symmCube d ∩ designBallUnion Z r =
      ⋃ j : Fin n, (cubeVoronoiCell Z j ∩ Metric.closedBall (Z j) r) := by
  ext x; constructor
  · rintro ⟨hcube, hball⟩
    obtain ⟨k, hk⟩ := mem_designBallUnion_iff.mp hball
    have hx_u : x ∈ ⋃ j : Fin n, cubeVoronoiCell Z j := by rwa [iUnion_cubeVoronoiCell Z]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx_u
    refine Set.mem_iUnion.mpr ⟨j, hj, ?_⟩
    rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff] at hj
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle : dist x (Z j) ≤ dist x (Z k) := hj.2 (Z k) ⟨k, rfl⟩
    rw [dist_eq_norm, dist_eq_norm] at hle; exact hle.trans hk
  · intro hx
    obtain ⟨j, hj_cell, hj_ball⟩ := Set.mem_iUnion.mp hx
    rw [cubeVoronoiCell_def] at hj_cell; rw [designBallUnion_def]
    exact ⟨hj_cell.1, Set.mem_iUnion.mpr ⟨j, hj_ball⟩⟩

/-- Single-cell reduction $C_d(\mathbb{Z}_n, r) = V_{d, Z_i, r}$ under `Function.Injective Z` and
`IsPointedVoronoiCongruent Z`. -/
theorem cubeCoverage_eq_voronoiCoverageRatio_of_isPointedVoronoiCongruent
    [NeZero n] {Z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hZ : Function.Injective Z) (hcong : IsPointedVoronoiCongruent Z) (i : Fin n) (r : ℝ) :
    cubeCoverage Z r = voronoiCoverageRatio Z i r := by
  have hfin_cube : volume (symmCube d) ≠ ⊤ := by rw [volume_symmCube]; exact ENNReal.ofReal_ne_top
  let B : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ cubeVoronoiCell Z j ∩ Metric.closedBall (Z j) r
  have hmeasB : ∀ j : Fin n, MeasurableSet (B j) := fun j ↦
    (measurableSet_cubeVoronoiCell Z j).inter measurableSet_closedBall
  have hfinB : ∀ j : Fin n, volume (B j) ≠ ⊤ := fun j ↦ by
    have hsub : B j ⊆ symmCube d := fun _ hx ↦ by
      have hc := hx.1; rw [cubeVoronoiCell_def] at hc; exact hc.1
    exact ne_top_of_le_ne_top hfin_cube (measure_mono hsub)
  have haeB : Pairwise (AEDisjoint volume on B) := fun _ _ hj ↦
    (aeDisjoint_cubeVoronoiCell hZ hj).mono Set.inter_subset_left Set.inter_subset_left
  have hsum_enn : volume (symmCube d ∩ designBallUnion Z r) = ∑ j : Fin n, volume (B j) := by
    rw [symmCube_inter_designBallUnion_eq_iUnion Z r,
      measure_iUnion₀ haeB (fun j ↦ (hmeasB j).nullMeasurableSet), tsum_fintype]
  have hsum_real :
      volume.real (symmCube d ∩ designBallUnion Z r) = ∑ j : Fin n, volume.real (B j) := by
    simpa only [Measure.real, ENNReal.toReal_sum fun j _ ↦ hfinB j] using
      congrArg ENNReal.toReal hsum_enn
  have hB_eq : ∀ j : Fin n, volume.real (B j) = volume.real (B i) := fun j ↦ by
    obtain ⟨φ, hφ, hφZ⟩ := isPointedVoronoiCongruent_iff.mp hcong i j
    have himg : φ '' B i = B j := by
      dsimp [B]; rw [Set.image_inter φ.injective, hφ, φ.image_closedBall, hφZ]
    rw [← himg, volume_real_image_isometryEquiv φ (hmeasB i)]
  rw [cubeCoverage_def, hsum_real]
  simp only [hB_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [voronoiCoverageRatio_def, hcong.volume_real_eq hZ i]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  dsimp only [B]; field_simp [hn_ne, h2d_ne]

end VoronoiGeneral

/-! ### 2. Signed Coordinate Reflections and Explicit Voronoi Cells of
$\mathbb{D}_{n, \delta}^{(0)}$ and $\mathbb{D}_{n, \delta}$ -/

/-- Signed coordinate reflection negating coordinates in $s \subseteq \mathrm{Fin}\,d$ as an
ambient Euclidean isometry. -/
noncomputable def signFlipIsometryEquiv {d : ℕ} (s : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) :=
  { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -x.ofLp i else x.ofLp i)
    invFun := fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -x.ofLp i else x.ofLp i)
    left_inv := fun x ↦ by ext i; simp only; split_ifs <;> simp
    right_inv := fun x ↦ by ext i; simp only; split_ifs <;> simp
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      let fx : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -x.ofLp i else x.ofLp i)
      let fy : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -y.ofLp i else y.ofLp i)
      have hsq : ‖fx - fy‖ ^ 2 = ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [fx, fy, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
      change dist fx fy = dist x y
      rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (fx - fy)),
        ← Real.sqrt_sq (norm_nonneg (x - y)), hsq] }

@[simp, grind =] lemma signFlipIsometryEquiv_ofLp {d : ℕ} (s : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (signFlipIsometryEquiv s x).ofLp i = if i ∈ s then -x.ofLp i else x.ofLp i := by rfl

@[simp, grind =] lemma signFlipIsometryEquiv_symm {d : ℕ} (s : Finset (Fin d)) :
    (signFlipIsometryEquiv s).symm = signFlipIsometryEquiv s := by rfl

@[simp, grind =] lemma signFlipIsometryEquiv_self {d : ℕ} (s : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    signFlipIsometryEquiv s (signFlipIsometryEquiv s x) = x :=
  (signFlipIsometryEquiv s).left_inv x

private lemma image_symmCube_signFlipIsometryEquiv {d : ℕ} (s : Finset (Fin d)) :
    signFlipIsometryEquiv s '' symmCube d = symmCube d := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_symmCube_iff]; intro i
    have hxi := Set.mem_Icc.mp (mem_symmCube_iff.mp hx i)
    rw [signFlipIsometryEquiv_ofLp]; split_ifs <;> exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  · intro hy; refine ⟨signFlipIsometryEquiv s y, ?_, signFlipIsometryEquiv_self s y⟩
    rw [mem_symmCube_iff]; intro i
    have hyi := Set.mem_Icc.mp (mem_symmCube_iff.mp hy i)
    rw [signFlipIsometryEquiv_ofLp]; split_ifs <;> exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩

private lemma image_cubeVoronoiCell_of_perm {d n : ℕ} (Z : Fin n → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (hcube : φ '' symmCube d = symmCube d) (hrange : φ '' Set.range Z = Set.range Z)
    {i j : Fin n} (hZ : φ (Z i) = Z j) :
    φ '' cubeVoronoiCell Z i = cubeVoronoiCell Z j := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff] at hx ⊢
    refine ⟨hcube ▸ ⟨x, hx.1, rfl⟩, fun w hw ↦ ?_⟩
    have hw' : φ.symm w ∈ Set.range Z := by
      rw [← hrange] at hw; obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
    calc
      dist (φ x) (Z j) = dist (φ x) (φ (Z i)) := by rw [hZ]
      _ = dist x (Z i) := φ.dist_eq x (Z i)
      _ ≤ dist x (φ.symm w) := hx.2 (φ.symm w) hw'
      _ = dist (φ x) (φ (φ.symm w)) := (φ.dist_eq x (φ.symm w)).symm
      _ = dist (φ x) w := by rw [φ.apply_symm_apply]
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff] at hy ⊢
    refine ⟨by rw [← hcube] at hy; obtain ⟨x, hx, hxy⟩ := hy.1; simpa [← hxy] using hx,
      fun u hu ↦ ?_⟩
    have hu' : φ u ∈ Set.range Z := hrange ▸ ⟨u, hu, rfl⟩
    calc
      dist (φ.symm y) (Z i) = dist (φ (φ.symm y)) (φ (Z i)) := (φ.dist_eq _ _).symm
      _ = dist y (Z j) := by rw [φ.apply_symm_apply, hZ]
      _ ≤ dist y (φ u) := hy.2 (φ u) hu'
      _ = dist (φ (φ.symm y)) (φ u) := by rw [φ.apply_symm_apply]
      _ = dist (φ.symm y) u := φ.dist_eq _ _

/-- **Pointed congruence for $\mathbb{D}_{n, \delta}^{(0)}$**: all Voronoi cells of
`fullCubeDesign d δ` are pointed-congruent (and hence congruent as Euclidean sets). -/
theorem isPointedVoronoiCongruent_fullCubeDesign (d : ℕ) (δ : ℝ) :
    IsPointedVoronoiCongruent (fullCubeDesign d δ) := by
  have hcell : ∀ k : Fin (2 ^ d), ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      φ '' cubeVoronoiCell (fullCubeDesign d δ) 0 = cubeVoronoiCell (fullCubeDesign d δ) k ∧
        φ (fullCubeDesign d δ 0) = fullCubeDesign d δ k := fun k ↦ by
    let s : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k.val.testBit i.val
    let φ := signFlipIsometryEquiv s
    have h0k : φ (fullCubeDesign d δ 0) = fullCubeDesign d δ k := by
      ext i; simp [φ, s, fullCubeDesign_ofLp]
    have hrange : φ '' Set.range (fullCubeDesign d δ) = Set.range (fullCubeDesign d δ) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; rw [range_fullCubeDesign] at hx ⊢; intro i
        rw [signFlipIsometryEquiv_ofLp]
        rcases hx i with h | h <;> split_ifs <;> [right; left; left; right] <;> linarith
      · intro hy; refine ⟨φ y, ?_, signFlipIsometryEquiv_self s y⟩
        rw [range_fullCubeDesign] at hy ⊢; intro i
        rw [signFlipIsometryEquiv_ofLp]
        rcases hy i with h | h <;> split_ifs <;> [right; left; left; right] <;> linarith
    exact ⟨φ, image_cubeVoronoiCell_of_perm _ φ (image_symmCube_signFlipIsometryEquiv s) hrange h0k,
      h0k⟩
  rw [isPointedVoronoiCongruent_iff]; intro i j
  obtain ⟨φi, hφi, hZi⟩ := hcell i; obtain ⟨φj, hφj, hZj⟩ := hcell j
  refine ⟨φi.symm.trans φj, ?_, ?_⟩
  · change (⇑φj ∘ ⇑φi.symm) '' cubeVoronoiCell (fullCubeDesign d δ) i = _
    rw [Set.image_comp, ← hφi]
    simp only [Set.image_image, IsometryEquiv.symm_apply_apply, hφj]
  · change φj (φi.symm (fullCubeDesign d δ i)) = fullCubeDesign d δ j
    rw [← hZi, φi.symm_apply_apply, hZj]

/-- **Explicit Voronoi cell for $\mathbb{D}_{n, \delta}^{(0)}$**: for any $\delta > 0$, the cube
Voronoi cell of $\boldsymbol{\delta}$ in `fullCubeDesign d δ` is $C_0 = [0, 1]^d$. -/
theorem cubeVoronoiCell_fullCubeDesign_zero (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    cubeVoronoiCell (fullCubeDesign d δ) 0 = nonnegCube d := by
  ext x
  rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff, fullCubeDesign_zero]
  constructor
  · rintro ⟨hcube, hvor⟩
    rw [mem_nonnegCube_iff]; intro i
    have hci := Set.mem_Icc.mp (mem_symmCube_iff.mp hcube i)
    refine Set.mem_Icc.mpr ⟨?_, hci.2⟩
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun m : Fin d ↦ if m = i then -δ else δ)
    have hy : y ∈ Set.range (fullCubeDesign d δ) := by
      rw [range_fullCubeDesign]; intro m; dsimp [y]; split_ifs <;> simp
    have hd : ‖x - constVec d δ‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have h1 := hvor y hy; rw [dist_eq_norm, dist_eq_norm] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hd
    have hrest : ∑ m ∈ Finset.univ.erase i, ‖(x - constVec d δ).ofLp m‖ ^ 2 =
        ∑ m ∈ Finset.univ.erase i, ‖(x - y).ofLp m‖ ^ 2 :=
      Finset.sum_congr rfl fun m hm ↦ by simp [y, (Finset.mem_erase.mp hm).1]
    rw [hrest, add_le_add_iff_right] at hd
    simp only [PiLp.sub_apply, constVec_ofLp, y, ↓reduceIte, Real.norm_eq_abs, sq_abs] at hd
    nlinarith
  · intro hx
    refine ⟨nonnegCube_subset_symmCube d hx, fun y hy ↦ ?_⟩
    rw [range_fullCubeDesign] at hy
    rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - constVec d δ)),
      ← Real.sqrt_sq (norm_nonneg (x - y))]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := (Set.mem_Icc.mp (mem_nonnegCube_iff.mp hx i)).1
    simp only [PiLp.sub_apply, constVec_ofLp, Real.norm_eq_abs, sq_abs]
    rcases hy i with h | h
    · rw [h]
    · rw [h]; nlinarith

/-- Adjacent unit cube $C_j = \{x \in \mathbb{R}^d : -1 \le x_j \le 0 \text{ and }
0 \le x_i \le 1 \text{ for } i \ne j\}$. -/
def adjacentCube (d : ℕ) (j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x.ofLp j ∈ Set.Icc (-1 : ℝ) 0 ∧ ∀ i : Fin d, i ≠ j → x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
lemma adjacentCube_def (d : ℕ) (j : Fin d) : adjacentCube d j =
    {x | x.ofLp j ∈ Set.Icc (-1 : ℝ) 0 ∧ ∀ i : Fin d, i ≠ j → x.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl
@[simp, grind =] lemma mem_adjacentCube_iff {d : ℕ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ adjacentCube d j ↔
      x.ofLp j ∈ Set.Icc (-1 : ℝ) 0 ∧ ∀ i : Fin d, i ≠ j → x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Voronoi spike $U_j = \{x \in \mathbb{R}^d : -1 \le x_j \le 0 \text{ and }
|x_j| \le x_k \le 1 \text{ for all } k \ne j\}$. -/
def voronoiSpike (d : ℕ) (j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x.ofLp j ∈ Set.Icc (-1 : ℝ) 0 ∧ ∀ k : Fin d, k ≠ j → x.ofLp k ∈ Set.Icc |x.ofLp j| 1}
lemma voronoiSpike_def (d : ℕ) (j : Fin d) : voronoiSpike d j =
    {x | x.ofLp j ∈ Set.Icc (-1 : ℝ) 0 ∧
      ∀ k : Fin d, k ≠ j → x.ofLp k ∈ Set.Icc |x.ofLp j| 1} := by rfl
@[simp, grind =] lemma mem_voronoiSpike_iff {d : ℕ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ voronoiSpike d j ↔
      x.ofLp j ∈ Set.Icc (-1 : ℝ) 0 ∧ ∀ k : Fin d, k ≠ j → x.ofLp k ∈ Set.Icc |x.ofLp j| 1 := by
  rfl

/-- Every Voronoi spike $U_j$ is contained in $C_j$ and hence in $[-1, 1]^d$. -/
theorem voronoiSpike_subset_adjacentCube (d : ℕ) (j : Fin d) :
    voronoiSpike d j ⊆ adjacentCube d j := fun _ hx ↦
  ⟨hx.1, fun i hij ↦ ⟨(abs_nonneg _).trans (hx.2 i hij).1, (hx.2 i hij).2⟩⟩

/-- Every adjacent cube $C_j$ is contained in $[-1, 1]^d$. -/
theorem adjacentCube_subset_symmCube (d : ℕ) (j : Fin d) :
    adjacentCube d j ⊆ symmCube d := fun x hx ↦ by
  rw [mem_symmCube_iff]; intro i
  by_cases hij : i = j
  · subst hij; exact ⟨hx.1.1, by linarith [hx.1.2]⟩
  · exact ⟨by linarith [(hx.2 i hij).1], (hx.2 i hij).2⟩

/-- Every Voronoi spike $U_j$ is topologically closed and Borel measurable. -/
theorem isClosed_voronoiSpike (d : ℕ) (j : Fin d) : IsClosed (voronoiSpike d j) := by
  have heq : voronoiSpike d j =
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) ⁻¹' Set.Icc (-1 : ℝ) 0) ∩
        ⋂ (k : Fin d) (_ : k ≠ j),
          {x : EuclideanSpace ℝ (Fin d) | |x.ofLp j| ≤ x.ofLp k ∧ x.ofLp k ≤ 1} := by
    ext x; simp [Set.mem_Icc]
  rw [heq]
  refine (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)).inter <|
    isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosed_le (PiLp.continuous_apply 2 _ j).abs (PiLp.continuous_apply 2 _ k)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ k) continuous_const)

/-- Every Voronoi spike $U_j$ is Borel measurable. -/
theorem measurableSet_voronoiSpike (d : ℕ) (j : Fin d) : MeasurableSet (voronoiSpike d j) :=
  (isClosed_voronoiSpike d j).measurableSet

/-- $C_0 = [0, 1]^d$ and $U_j$ are almost everywhere disjoint under Lebesgue measure. -/
theorem aeDisjoint_nonnegCube_voronoiSpike (d : ℕ) (j : Fin d) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (nonnegCube d) (voronoiSpike d j) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have he : e ≠ 0 := by
    intro h; have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) h
    simp [e] at hc
  refine measure_mono_null (t := {x | ⟪x - 0, e⟫ = 0}) (fun x ⟨hx0, hxj⟩ ↦ ?_)
    (volume_hyperplane_eq_zero he 0)
  have h1 := (Set.mem_Icc.mp (mem_nonnegCube_iff.mp hx0 j)).1
  have h2 := (Set.mem_Icc.mp hxj.1).2
  change ⟪x - 0, e⟫ = 0; rw [sub_zero, EuclideanSpace.inner_single_right]; simp; linarith

/-- Distinct spikes $U_i$ and $U_j$ ($i \ne j$) are almost everywhere disjoint under Lebesgue
measure. -/
theorem aeDisjoint_voronoiSpike (d : ℕ) {i j : Fin d} (hij : i ≠ j) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (voronoiSpike d i) (voronoiSpike d j) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have he : e ≠ 0 := by
    intro h; have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp j) h
    simp [e] at hc
  refine measure_mono_null (t := {x | ⟪x - 0, e⟫ = 0}) (fun x ⟨hxi, hxj⟩ ↦ ?_)
    (volume_hyperplane_eq_zero he 0)
  have h1 : 0 ≤ x.ofLp j := (abs_nonneg _).trans (hxi.2 j hij.symm).1
  have h2 : x.ofLp j ≤ 0 := hxj.1.2
  change ⟪x - 0, e⟫ = 0; rw [sub_zero, EuclideanSpace.inner_single_right]; simp; linarith

private lemma even_card_symmDiff {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : Even s.card) (ht : Even t.card) : Even (symmDiff s t).card := by
  have hsd : symmDiff s t = (s \ t) ∪ (t \ s) := Finset.symmDiff_def s t
  have hdisj : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  have hc1 := Finset.card_sdiff_add_card_inter s t
  have hc2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at hc2
  have hsum : (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
    rw [hsd, Finset.card_union_of_disjoint hdisj]; omega
  obtain ⟨a, ha⟩ := hs; obtain ⟨b, hb⟩ := ht
  exact ⟨a + b - (s ∩ t).card, by omega⟩

/-- **Pointed congruence for $\mathbb{D}_{n, \delta}$**: for every $d$ and $\delta$, all Voronoi
cells of `halfCubeDesign d δ` are pointed-congruent (and hence congruent as Euclidean sets). -/
theorem isPointedVoronoiCongruent_halfCubeDesign (d : ℕ) (δ : ℝ) :
    IsPointedVoronoiCongruent (halfCubeDesign d δ) := by
  by_cases hd : 1 ≤ d
  · have hcell : ∀ k : Fin (2 ^ (d - 1)),
        ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
          φ '' cubeVoronoiCell (halfCubeDesign d δ) 0 = cubeVoronoiCell (halfCubeDesign d δ) k ∧
            φ (halfCubeDesign d δ 0) = halfCubeDesign d δ k := fun k ↦ by
      classical
      let s := halfCubeNegSet d k
      have hs : Even s.card := even_card_halfCubeNegSet hd k
      let φ := signFlipIsometryEquiv s
      have h0k : φ (halfCubeDesign d δ 0) = halfCubeDesign d δ k := by
        ext i; simp [φ, s, halfCubeDesign_ofLp]
      have himg_sub : ∀ x ∈ Set.range (halfCubeDesign d δ),
          φ x ∈ Set.range (halfCubeDesign d δ) := by
        intro x hx; rw [range_halfCubeDesign hd δ] at hx ⊢
        obtain ⟨t, ht, rfl⟩ := hx
        refine ⟨symmDiff t s, even_card_symmDiff ht hs, ?_⟩
        ext i; simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_symmDiff]
        by_cases hit : i ∈ t <;> by_cases his : i ∈ s <;> simp [hit, his]
      have hrange : φ '' Set.range (halfCubeDesign d δ) = Set.range (halfCubeDesign d δ) := by
        ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ himg_sub x hx,
          fun hy ↦ ⟨φ y, himg_sub y hy, signFlipIsometryEquiv_self s y⟩⟩
      exact ⟨φ, image_cubeVoronoiCell_of_perm _ φ (image_symmCube_signFlipIsometryEquiv s)
        hrange h0k, h0k⟩
    rw [isPointedVoronoiCongruent_iff]; intro i j
    obtain ⟨φi, hφi, hZi⟩ := hcell i; obtain ⟨φj, hφj, hZj⟩ := hcell j
    refine ⟨φi.symm.trans φj, ?_, ?_⟩
    · change (⇑φj ∘ ⇑φi.symm) '' cubeVoronoiCell (halfCubeDesign d δ) i = _
      rw [Set.image_comp, ← hφi]
      simp only [Set.image_image, IsometryEquiv.symm_apply_apply, hφj]
    · change φj (φi.symm (halfCubeDesign d δ i)) = halfCubeDesign d δ j
      rw [← hZi, φi.symm_apply_apply, hZj]
  · have hd0 : d = 0 := by omega
    subst hd0; rw [isPointedVoronoiCongruent_iff]; intro i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact ⟨IsometryEquiv.refl _, Set.image_id _, rfl⟩

/-- **Explicit Voronoi cell for $\mathbb{D}_{n, \delta}$**: for $d \ge 1$ and $\delta > 0$, the cube
Voronoi cell of $\boldsymbol{\delta}$ in `halfCubeDesign d δ` equals
$C_0 \cup \bigcup_{j=1}^d U_j$. -/
theorem cubeVoronoiCell_halfCubeDesign_zero {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    cubeVoronoiCell (halfCubeDesign d δ) 0 = nonnegCube d ∪ ⋃ j : Fin d, voronoiSpike d j := by
  classical
  have hchar : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ cubeVoronoiCell (halfCubeDesign d δ) 0 ↔
        x ∈ symmCube d ∧ ∀ s : Finset (Fin d), Even s.card → 0 ≤ ∑ i ∈ s, x.ofLp i := fun x ↦ by
    rw [cubeVoronoiCell_def, Set.mem_inter_iff, Metric.mem_voronoiCell_iff, halfCubeDesign_zero,
      range_halfCubeDesign hd δ]
    refine and_congr_right' ⟨fun h s hs ↦ ?_, fun h y hy ↦ ?_⟩
    · let ys : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -δ else δ)
      have hd_le : ‖x - constVec d δ‖ ^ 2 ≤ ‖x - ys‖ ^ 2 := by
        have h1 := h ys ⟨s, hs, rfl⟩; rw [dist_eq_norm, dist_eq_norm] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hdiff : ‖x - ys‖ ^ 2 - ‖x - constVec d δ‖ ^ 2 = 4 * δ * ∑ i ∈ s, x.ofLp i := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        have hterm : ∀ i : Fin d,
            ‖(x - ys).ofLp i‖ ^ 2 - ‖(x - constVec d δ).ofLp i‖ ^ 2 =
              if i ∈ s then 4 * δ * x.ofLp i else 0 := fun i ↦ by
          simp only [PiLp.sub_apply, ys, constVec_ofLp, Real.norm_eq_abs, sq_abs]
          split_ifs <;> ring
        simp_rw [hterm]; simp
      nlinarith
    · obtain ⟨s, hs, rfl⟩ := hy
      let ys : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ s then -δ else δ)
      change dist x (constVec d δ) ≤ dist x ys
      rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - constVec d δ)),
        ← Real.sqrt_sq (norm_nonneg (x - ys))]
      refine Real.sqrt_le_sqrt ?_
      have hdiff : ‖x - ys‖ ^ 2 - ‖x - constVec d δ‖ ^ 2 = 4 * δ * ∑ i ∈ s, x.ofLp i := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        have hterm : ∀ i : Fin d,
            ‖(x - ys).ofLp i‖ ^ 2 - ‖(x - constVec d δ).ofLp i‖ ^ 2 =
              if i ∈ s then 4 * δ * x.ofLp i else 0 := fun i ↦ by
          simp only [PiLp.sub_apply, ys, constVec_ofLp, Real.norm_eq_abs, sq_abs]
          split_ifs <;> ring
        simp_rw [hterm]; simp
      have hsum := h s hs; nlinarith
  ext x; rw [hchar x]; constructor
  · rintro ⟨hcube, heven⟩
    by_cases hall : ∀ i : Fin d, 0 ≤ x.ofLp i
    · exact Or.inl (mem_nonnegCube_iff.mpr fun i ↦ ⟨hall i, (mem_symmCube_iff.mp hcube i).2⟩)
    · push Not at hall; obtain ⟨j, hj⟩ := hall
      refine Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨⟨(mem_symmCube_iff.mp hcube j).1, hj.le⟩,
        fun k hkj ↦ ⟨?_, (mem_symmCube_iff.mp hcube k).2⟩⟩⟩)
      have hpair : Even ({j, k} : Finset (Fin d)).card := by
        rw [Finset.card_pair hkj.symm]; exact even_two
      have hsum := heven {j, k} hpair
      rw [Finset.sum_pair hkj.symm] at hsum
      rw [abs_of_neg hj]; linarith
  · rintro (h0 | hspike)
    · refine ⟨nonnegCube_subset_symmCube d h0, fun s _ ↦ Finset.sum_nonneg fun i _ ↦
        (mem_nonnegCube_iff.mp h0 i).1⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hspike
      refine ⟨adjacentCube_subset_symmCube d j (voronoiSpike_subset_adjacentCube d j hj),
        fun s hs ↦ ?_⟩
      by_cases hjs : j ∈ s
      · obtain ⟨m, hm⟩ := hs
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨j, hjs⟩
        have herase_ne : (s.erase j).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hjs]; omega
        obtain ⟨k, hk⟩ := herase_ne
        obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
        have hpair : 0 ≤ x.ofLp j + x.ofLp k := by
          have hk_ge := (hj.2 k hkj).1; rw [abs_of_nonpos hj.1.2] at hk_ge; linarith
        have hrest : 0 ≤ ∑ i ∈ (s.erase j).erase k, x.ofLp i :=
          Finset.sum_nonneg fun i hi ↦ by
            have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            exact (abs_nonneg _).trans (hj.2 i hij).1
        rw [← Finset.add_sum_erase s _ hjs, ← Finset.add_sum_erase (s.erase j) _ hk]
        linarith
      · exact Finset.sum_nonneg fun i hi ↦
          (abs_nonneg _).trans (hj.2 i (fun h ↦ hjs (h ▸ hi))).1

/-- **Volume of Voronoi cells of $\mathbb{D}_{n, \delta}$**: for $d \ge 1$ and $\delta \ne 0$, every
cube Voronoi cell of `halfCubeDesign d δ` has Lebesgue volume $2$. -/
theorem volume_real_cubeVoronoiCell_halfCubeDesign {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : δ ≠ 0)
    (k : Fin (2 ^ (d - 1))) :
    MeasureTheory.volume.real (cubeVoronoiCell (halfCubeDesign d δ) k) = 2 := by
  have hne : NeZero (2 ^ (d - 1)) := ⟨pow_ne_zero (d - 1) (by norm_num)⟩
  rw [(isPointedVoronoiCongruent_halfCubeDesign d δ).volume_real_eq
    (injective_halfCubeDesign hd hδ) k]
  have hpow : (2 : ℝ) ^ d = 2 * ((2 ^ (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  rw [hpow, mul_div_cancel_right₀ _ (by positivity)]

/-- For $d \ge 1$ and every $\delta \in \mathbb{R}$ and $r \in \mathbb{R}$,
$V_{d, \boldsymbol{\delta}, r} = C_d(\mathbb{D}_{n, \delta}, r)$. -/
theorem voronoiCoverageRatio_halfCubeDesign_zero_eq_cubeCoverage {d : ℕ} (hd : 1 ≤ d)
    (δ r : ℝ) :
    voronoiCoverageRatio (halfCubeDesign d δ) 0 r = cubeCoverage (halfCubeDesign d δ) r := by
  have hne : NeZero (2 ^ (d - 1)) := ⟨pow_ne_zero (d - 1) (by norm_num)⟩
  by_cases hδ : δ = 0
  · subst hδ
    have hall : ∀ k : Fin (2 ^ (d - 1)), halfCubeDesign d 0 k = 0 := fun k ↦ by
      ext i; simp [halfCubeDesign_ofLp]
    have hcell : cubeVoronoiCell (halfCubeDesign d 0) 0 = symmCube d := by
      ext x; simp [mem_cubeVoronoiCell_iff, hall]
    have hunion : designBallUnion (halfCubeDesign d 0) r = Metric.closedBall 0 r := by
      ext x; simp only [designBallUnion_def, Set.mem_iUnion, hall]
      exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hx ↦ ⟨0, hx⟩⟩
    rw [voronoiCoverageRatio_def, hcell, hall 0, volume_real_symmCube, cubeCoverage_def, hunion]
  · exact (cubeCoverage_eq_voronoiCoverageRatio_of_isPointedVoronoiCongruent
      (injective_halfCubeDesign hd hδ) (isPointedVoronoiCongruent_halfCubeDesign d δ) 0 r).symm

end Papers.arxiv_2005_07938
end
