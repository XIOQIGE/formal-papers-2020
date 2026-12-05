module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Lu, "A Note on John Simplex with
   Positive Dilation", arXiv:2012.03427, https://arxiv.org/abs/2012.03427. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03427.MaxVolumeSimplex

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.AffineNormalization

/-!
# Positive Dilation Upper Bound (`d + 2`) for John Simplices

Formalization of Section 3 (`d + 2` upper bound) of Zhou Lu, *A Note on John Simplex with
Positive Dilation* (`arXiv:2012.03427`), under standard Lean axioms.

## Main declarations

- **Slab sets, opposite-facet centroids, and reflected vertices**:
  `slabTilde`, `slabPrime`, `slabHat`, `oppositeFaceCentroid`, `reflectedVertex`, together with
  `_def` lemmas, `@[simp, grind =]` membership characterizations, the barycentric homothety
  identities `slabTilde_eq_vadd_neg_dim_smul` and `slabPrime_eq_vadd_add_two_smul`, and the
  median/reflection formulas `reflectedVertex_eq_neg_add_two_div_dim_smul`,
  `coord_self_reflectedVertex`, and `vertex_eq_dim_div_add_one_smul_sub_oppositeFaceCentroid`.
- **Full-dimensional slab inclusion (Equation (2))**:
  `IsMaxVolSimplex.subset_slabHat_and_slabPrime_of_affineSpan_eq_top` and
  `IsMaxVolSimplex.subset_vadd_add_two_smul_of_affineSpan_eq_top`.
- **Three-dimensional example and regular tetrahedron**:
  `dim_three_centroid_zero_slab_and_waste`, `regTetrahedron3`, `centroid_regTetrahedron3`,
  `dist_sq_regTetrahedron3`, `affineSpan_range_regTetrahedron3`,
  `isMaxVolSimplex_regTetrahedron3`, `regTetrahedron3Basis`, and `regTetrahedron3_slab_and_waste`.
- **Unconditional `(d + 2)` covering theorem (Theorem 3.1) and degenerate witness**:
  `exists_simplex_subset_vadd_add_two_smul` (proved for all `d : ℕ` and all nonempty compact
  `X ⊆ ℝ^d` via affine-span dimension reduction) and `degenerate_segment_theorem_3_1`.

## Source correspondence

- `main.tex:96-102` (`d = 3` regular tetrahedron example): `dim_three_centroid_zero_slab_and_waste`,
  `regTetrahedron3`, and `regTetrahedron3_slab_and_waste`.
- `main.tex:106-108` (Theorem 3.1): `exists_simplex_subset_vadd_add_two_smul`.
- `main.tex:111-114` (reflected vertices $\hat{v}_i$, facet centroids $w_i$, and dilation factor
  $d + 2$): `oppositeFaceCentroid`, `reflectedVertex`, `coord_self_reflectedVertex`,
  `reflectedVertex_eq_neg_add_two_div_dim_smul`,
  `vertex_eq_dim_div_add_one_smul_sub_oppositeFaceCentroid`, and `slabPrime_eq_vadd_add_two_smul`.
- `main.tex:115-119` (Equation (2), $X \subset \hat{T} = T' \cap \tilde{T} \subset T'$):
  `slabHat_eq_slabPrime_inter_slabTilde`, `slabHat_subset_slabPrime`, and
  `IsMaxVolSimplex.subset_slabHat_and_slabPrime_of_affineSpan_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped Matrix Pointwise

namespace Papers.arxiv_2012_03427

/-! ### 1. Slab/hyperplane geometry, opposite-facet centroids, and Equation `(2)` -/

section SlabGeometry

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The upper-slab simplex `\tilde{T}` consisting of points whose barycentric coordinates with
respect to `b` are at most `1`. -/
def slabTilde (b : AffineBasis (Fin (d + 1)) ℝ E) : Set E :=
  {x | ∀ i, b.coord i x ≤ 1}

/-- Definitional unfolding of `slabTilde`. -/
theorem slabTilde_def (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabTilde b = {x | ∀ i, b.coord i x ≤ 1} :=
  rfl

/-- Membership characterization for `slabTilde`. -/
@[simp, grind =]
theorem mem_slabTilde_iff (b : AffineBasis (Fin (d + 1)) ℝ E) (x : E) :
    x ∈ slabTilde b ↔ ∀ i, b.coord i x ≤ 1 :=
  Iff.rfl

/-- The lower-slab dilated simplex `T'` consisting of points whose barycentric coordinates with
respect to `b` are at least `-1`. -/
def slabPrime (b : AffineBasis (Fin (d + 1)) ℝ E) : Set E :=
  {x | ∀ i, -1 ≤ b.coord i x}

/-- Definitional unfolding of `slabPrime`. -/
theorem slabPrime_def (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabPrime b = {x | ∀ i, -1 ≤ b.coord i x} :=
  rfl

/-- Membership characterization for `slabPrime`. -/
@[simp, grind =]
theorem mem_slabPrime_iff (b : AffineBasis (Fin (d + 1)) ℝ E) (x : E) :
    x ∈ slabPrime b ↔ ∀ i, -1 ≤ b.coord i x :=
  Iff.rfl

/-- The slab intersection `\hat{T}` consisting of points whose barycentric coordinates with
respect to `b` lie in `[-1, 1]`. -/
def slabHat (b : AffineBasis (Fin (d + 1)) ℝ E) : Set E :=
  {x | ∀ i, -1 ≤ b.coord i x ∧ b.coord i x ≤ 1}

/-- Definitional unfolding of `slabHat`. -/
theorem slabHat_def (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabHat b = {x | ∀ i, -1 ≤ b.coord i x ∧ b.coord i x ≤ 1} :=
  rfl

/-- Membership characterization for `slabHat`. -/
@[simp, grind =]
theorem mem_slabHat_iff (b : AffineBasis (Fin (d + 1)) ℝ E) (x : E) :
    x ∈ slabHat b ↔ ∀ i, -1 ≤ b.coord i x ∧ b.coord i x ≤ 1 :=
  Iff.rfl

/-- `slabHat b` equals the intersection `slabPrime b ∩ slabTilde b`. -/
theorem slabHat_eq_slabPrime_inter_slabTilde (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabHat b = slabPrime b ∩ slabTilde b := by
  ext x
  simp [forall_and]

/-- `slabHat b` is contained in `slabPrime b`. -/
theorem slabHat_subset_slabPrime (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabHat b ⊆ slabPrime b := by
  rw [slabHat_eq_slabPrime_inter_slabTilde]
  exact Set.inter_subset_left

/-- `slabHat b` is contained in `slabTilde b`. -/
theorem slabHat_subset_slabTilde (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabHat b ⊆ slabTilde b := by
  rw [slabHat_eq_slabPrime_inter_slabTilde]
  exact Set.inter_subset_right

/-- Centroid `w_i` of the facet opposite vertex `b i` for `d ≥ 1` (and `b i` when `d = 0`). -/
noncomputable def oppositeFaceCentroid (b : AffineBasis (Fin (d + 1)) ℝ E)
    (i : Fin (d + 1)) : E :=
  if d = 0 then b i else ((d : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, b j

/-- Definitional unfolding of `oppositeFaceCentroid`. -/
theorem oppositeFaceCentroid_def (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    oppositeFaceCentroid b i =
      if d = 0 then b i else ((d : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, b j :=
  rfl

/-- In dimension `0`, `oppositeFaceCentroid b i` equals `b i`. -/
theorem oppositeFaceCentroid_zero {b : AffineBasis (Fin 1) ℝ E} (i : Fin 1) :
    oppositeFaceCentroid b i = b i := by
  simp [oppositeFaceCentroid_def]

/-- For `0 < d`, `oppositeFaceCentroid b i` equals
`((d : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, b j`. -/
theorem oppositeFaceCentroid_eq_inv_dim_smul_sum (hd : 0 < d)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    oppositeFaceCentroid b i = ((d : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, b j := by
  simp [oppositeFaceCentroid_def, hd.ne']

/-- For `0 < d`, `oppositeFaceCentroid b i` equals the `Finset.centroid` of the opposite facet
`Finset.univ.erase i`. -/
theorem oppositeFaceCentroid_eq_centroid (hd : 0 < d)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    oppositeFaceCentroid b i = (Finset.univ.erase i).centroid ℝ b := by
  have hcard : (Finset.univ.erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by omega)
  have hw := (Finset.univ.erase i).sum_centroidWeights_eq_one_of_nonempty ℝ hne
  rw [oppositeFaceCentroid_eq_inv_dim_smul_sum hd, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _ hw, Finset.smul_sum]
  simp only [Finset.centroidWeights_apply, hcard]

/-- Reflection `\hat{v}_i = 2 w_i - v_i` of vertex `b i` across the centroid `w_i` of the
opposite facet (equal to `b i` when `d = 0`). -/
noncomputable def reflectedVertex (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) : E :=
  (2 : ℝ) • oppositeFaceCentroid b i - b i

/-- Definitional unfolding of `reflectedVertex`. -/
theorem reflectedVertex_def (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    reflectedVertex b i = (2 : ℝ) • oppositeFaceCentroid b i - b i :=
  rfl

/-- In dimension `0`, `reflectedVertex b i` equals `b i`. -/
theorem reflectedVertex_zero {b : AffineBasis (Fin 1) ℝ E} (i : Fin 1) :
    reflectedVertex b i = b i := by
  simp [reflectedVertex_def, oppositeFaceCentroid_zero]
  module

/-- `reflectedVertex b i` as the affine line-map point at parameter `2` from `b i` through
`oppositeFaceCentroid b i`. -/
theorem reflectedVertex_eq_lineMap (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    reflectedVertex b i = AffineMap.lineMap (b i) (oppositeFaceCentroid b i) (2 : ℝ) := by
  rw [reflectedVertex_def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- For `0 < d`, the `i`-th barycentric coordinate of `oppositeFaceCentroid b i` is `0`. -/
theorem coord_self_oppositeFaceCentroid (hd : 0 < d) (b : AffineBasis (Fin (d + 1)) ℝ E)
    (i : Fin (d + 1)) :
    b.coord i (oppositeFaceCentroid b i) = 0 := by
  have hcard : (Finset.univ.erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by omega)
  have hw := (Finset.univ.erase i).sum_centroidWeights_eq_one_of_nonempty ℝ hne
  rw [oppositeFaceCentroid_eq_centroid hd, Finset.centroid_def,
    b.coord_apply_combination_of_notMem (Finset.notMem_erase i _) hw]

/-- For `0 < d` and `j ≠ i`, the `j`-th barycentric coordinate of `oppositeFaceCentroid b i` is
`d⁻¹`. -/
theorem coord_ne_oppositeFaceCentroid (hd : 0 < d) (b : AffineBasis (Fin (d + 1)) ℝ E)
    {i j : Fin (d + 1)} (hji : j ≠ i) :
    b.coord j (oppositeFaceCentroid b i) = (d : ℝ)⁻¹ := by
  have hcard : (Finset.univ.erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel]
  rw [oppositeFaceCentroid_eq_centroid hd,
    b.coord_apply_centroid (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), hcard]

/-- For `0 < d`, the `i`-th barycentric coordinate of `reflectedVertex b i` is `-1`. -/
theorem coord_self_reflectedVertex (hd : 0 < d) (b : AffineBasis (Fin (d + 1)) ℝ E)
    (i : Fin (d + 1)) :
    b.coord i (reflectedVertex b i) = -1 := by
  rw [reflectedVertex_eq_lineMap, (b.coord i).apply_lineMap, b.coord_apply_eq,
    coord_self_oppositeFaceCentroid hd, AffineMap.lineMap_apply_ring']
  norm_num

/-- For `0 < d` and `j ≠ i`, the `j`-th barycentric coordinate of `reflectedVertex b i` is
`2 / d`. -/
theorem coord_ne_reflectedVertex (hd : 0 < d) (b : AffineBasis (Fin (d + 1)) ℝ E)
    {i j : Fin (d + 1)} (hji : j ≠ i) :
    b.coord j (reflectedVertex b i) = 2 / (d : ℝ) := by
  rw [reflectedVertex_eq_lineMap, (b.coord j).apply_lineMap, b.coord_apply_ne hji,
    coord_ne_oppositeFaceCentroid hd b hji, AffineMap.lineMap_apply_ring']
  ring

/-- `slabTilde b` equals the translate by `(d + 1) • centroid ℝ b` of `(-d)` times the simplex
`convexHull ℝ (Set.range b)`. -/
theorem slabTilde_eq_vadd_neg_dim_smul (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabTilde b = ((d + 1 : ℝ) • Finset.univ.centroid ℝ b) +ᵥ
      ((-(d : ℝ)) • convexHull ℝ (Set.range b)) := by
  have hfin : Module.finrank ℝ E = d := by
    have hcard := b.card_eq_finrank_add_one
    rw [Fintype.card_fin] at hcard
    omega
  ext x
  rw [mem_slabTilde_iff, ← b.mem_image_homothety_convexHull_iff, hfin]
  simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, AffineMap.homothety_apply,
    vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(-(d : ℝ)) • z, ⟨z, hz, rfl⟩, ?_⟩
    module
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    module

/-- `slabPrime b` equals the translate by `-(d + 1) • centroid ℝ b` of `(d + 2)` times the
simplex `convexHull ℝ (Set.range b)`. -/
theorem slabPrime_eq_vadd_add_two_smul (b : AffineBasis (Fin (d + 1)) ℝ E) :
    slabPrime b = (-(d + 1 : ℝ) • Finset.univ.centroid ℝ b) +ᵥ
      (((d + 2 : ℝ)) • convexHull ℝ (Set.range b)) := by
  let c : E := Finset.univ.centroid ℝ b
  have hd2 : (d + 2 : ℝ) ≠ 0 := by positivity
  have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
  ext x
  rw [mem_slabPrime_iff, Set.mem_vadd_set]
  constructor
  · intro hx
    let z : E := AffineMap.lineMap c x ((d + 2 : ℝ)⁻¹)
    have hz_mem : z ∈ convexHull ℝ (Set.range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      intro i
      have hcoord_z : b.coord i z = (1 + b.coord i x) / (d + 2 : ℝ) := by
        simp only [z, AffineMap.apply_lineMap]
        rw [b.coord_apply_centroid (Finset.mem_univ i), Finset.card_fin, Nat.cast_add_one,
          AffineMap.lineMap_apply_ring']
        field_simp [hd1, hd2]
        ring
      rw [hcoord_z]
      exact div_nonneg (by linarith [hx i]) (by positivity)
    refine ⟨((d + 2 : ℝ)) • z, Set.smul_mem_smul_set hz_mem, ?_⟩
    simp only [z, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_add, smul_smul,
      mul_inv_cancel₀ hd2, one_smul, vadd_eq_add]
    module
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩ i
    rw [b.convexHull_eq_nonneg_coord] at hz
    have hline : z = AffineMap.lineMap c x ((d + 2 : ℝ)⁻¹) := by
      have h1 : (d + 2 : ℝ) • z = x + (d + 1 : ℝ) • c := by
        simp only [vadd_eq_add] at hzx
        rw [← hzx]
        module
      have h2 : z = ((d + 2 : ℝ)⁻¹) • (x + (d + 1 : ℝ) • c) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hd2, one_smul]
      rw [h2, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have hsub : (1 : ℝ) - (d + 2 : ℝ)⁻¹ = (d + 2 : ℝ)⁻¹ * (d + 1 : ℝ) := by
        field_simp [hd2]
        ring
      calc
        ((d + 2 : ℝ)⁻¹) • (x + (d + 1 : ℝ) • c)
            = ((d + 2 : ℝ)⁻¹) • x + (((d + 2 : ℝ)⁻¹) * (d + 1 : ℝ)) • c := by
              rw [smul_add, smul_smul]
        _ = ((d + 2 : ℝ)⁻¹) • x + ((1 : ℝ) - (d + 2 : ℝ)⁻¹) • c := by rw [hsub]
        _ = ((d + 2 : ℝ)⁻¹) • (x - c) + c := by module
    have hcoord_z : b.coord i z = (1 + b.coord i x) / (d + 2 : ℝ) := by
      rw [hline, AffineMap.apply_lineMap, b.coord_apply_centroid (Finset.mem_univ i),
        Finset.card_fin, Nat.cast_add_one, AffineMap.lineMap_apply_ring']
      field_simp [hd1, hd2]
      ring
    have hnonneg := hz i
    rw [hcoord_z, div_nonneg_iff] at hnonneg
    rcases hnonneg with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith [(by positivity : (0 : ℝ) < d + 2)]

/-- When `Finset.univ.centroid ℝ b = 0`, the sum of the vertices `∑ j, b j` vanishes. -/
theorem sum_eq_zero_of_centroid_eq_zero (b : AffineBasis (Fin (d + 1)) ℝ E)
    (hc : Finset.univ.centroid ℝ b = 0) :
    ∑ j : Fin (d + 1), b j = 0 := by
  have hw := (Finset.univ : Finset (Fin (d + 1))).sum_centroidWeights_eq_one_of_nonempty ℝ
    Finset.univ_nonempty
  have hcent : Finset.univ.centroid ℝ b = ((d + 1 : ℝ)⁻¹) • ∑ j : Fin (d + 1), b j := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp [Finset.centroidWeights_apply, Finset.smul_sum]
  rw [hc] at hcent
  have hinv : (d + 1 : ℝ)⁻¹ ≠ 0 := by positivity
  exact (smul_eq_zero_iff_right hinv).mp hcent.symm

/-- When `0 < d` and `Finset.univ.centroid ℝ b = 0`, the opposite-facet centroid satisfies
`oppositeFaceCentroid b i = -((d : ℝ)⁻¹) • b i`. -/
theorem oppositeFaceCentroid_eq_neg_inv_dim_smul (hd : 0 < d)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hc : Finset.univ.centroid ℝ b = 0)
    (i : Fin (d + 1)) :
    oppositeFaceCentroid b i = -((d : ℝ)⁻¹) • b i := by
  have hsum : ∑ j ∈ Finset.univ.erase i, b j = -b i := by
    have hsplit := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
    rw [sum_eq_zero_of_centroid_eq_zero b hc] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  rw [oppositeFaceCentroid_eq_inv_dim_smul_sum hd, hsum, smul_neg, neg_smul]

/-- When `0 < d` and `Finset.univ.centroid ℝ b = 0`, the reflected vertex satisfies
`reflectedVertex b i = -(((d + 2 : ℝ) / (d : ℝ)) • b i)`. -/
theorem reflectedVertex_eq_neg_add_two_div_dim_smul (hd : 0 < d)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hc : Finset.univ.centroid ℝ b = 0)
    (i : Fin (d + 1)) :
    reflectedVertex b i = -(((d + 2 : ℝ) / (d : ℝ)) • b i) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [reflectedVertex_def, oppositeFaceCentroid_eq_neg_inv_dim_smul hd b hc i]
  have hcoeff : -((2 : ℝ) * (d : ℝ)⁻¹ + 1) = -((d + 2 : ℝ) / (d : ℝ)) := by
    field_simp [hd0]
    ring
  calc
    (2 : ℝ) • (-((d : ℝ)⁻¹) • b i) - b i
        = (-((2 : ℝ) * (d : ℝ)⁻¹ + 1)) • b i := by module
    _ = -(((d + 2 : ℝ) / (d : ℝ)) • b i) := by rw [hcoeff, neg_smul]

/-- When `0 < d` and `Finset.univ.centroid ℝ b = 0`, the vertex `b i` is `(d / (d + 1))` times
the median vector `b i - oppositeFaceCentroid b i`. -/
theorem vertex_eq_dim_div_add_one_smul_sub_oppositeFaceCentroid (hd : 0 < d)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hc : Finset.univ.centroid ℝ b = 0)
    (i : Fin (d + 1)) :
    b i = ((d : ℝ) / (d + 1 : ℝ)) • (b i - oppositeFaceCentroid b i) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [oppositeFaceCentroid_eq_neg_inv_dim_smul hd b hc i]
  have hcoeff : ((d : ℝ) / (d + 1 : ℝ)) * (1 + (d : ℝ)⁻¹) = 1 := by
    field_simp [hd0, hd1]
  calc
    b i = (1 : ℝ) • b i := (one_smul ℝ (b i)).symm
    _ = (((d : ℝ) / (d + 1 : ℝ)) * (1 + (d : ℝ)⁻¹)) • b i := by rw [hcoeff]
    _ = ((d : ℝ) / (d + 1 : ℝ)) • (b i - (-((d : ℝ)⁻¹) • b i)) := by module

/-- Under full affine span (`affineSpan ℝ X = ⊤`), every maximum volume simplex `v` for `X`
yields the slab chain `X ⊆ slabHat b = slabPrime b ∩ slabTilde b ⊆ slabPrime b` and hence
`X ⊆ (-(d + 1) • centroid ℝ v) +ᵥ ((d + 2) • convexHull ℝ (Set.range v))`. -/
theorem IsMaxVolSimplex.subset_slabHat_and_slabPrime_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    let b := hv.affineBasis_of_affineSpan_eq_top hspan
    (X ⊆ slabHat b ∧ slabHat b = slabPrime b ∩ slabTilde b ∧
      slabPrime b ∩ slabTilde b ⊆ slabPrime b) ∧
      X ⊆ (-(d + 1 : ℝ) • Finset.univ.centroid ℝ v) +ᵥ
        (((d + 2 : ℝ)) • convexHull ℝ (Set.range v)) := by
  intro b
  have hX_hat : X ⊆ slabHat b := fun x hx ↦
    (mem_slabHat_iff b x).mpr fun i ↦
      abs_le.mp (hv.abs_coord_le_one_of_affineSpan_eq_top hspan hx i)
  have h_eq := slabHat_eq_slabPrime_inter_slabTilde b
  have h_sub : slabPrime b ∩ slabTilde b ⊆ slabPrime b := Set.inter_subset_left
  have hX_prime : X ⊆ slabPrime b := hX_hat.trans (slabHat_subset_slabPrime b)
  rw [slabPrime_eq_vadd_add_two_smul b] at hX_prime
  have hbv : (b : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) = v :=
    hv.coe_affineBasis_of_affineSpan_eq_top hspan
  rw [hbv] at hX_prime
  exact ⟨⟨hX_hat, h_eq, h_sub⟩, hX_prime⟩

/-- Under full affine span (`affineSpan ℝ X = ⊤`), any maximum volume simplex `v` for `X`
covers `X` by a translate of `(d + 2)` times `convexHull ℝ (Set.range v)`. -/
theorem IsMaxVolSimplex.subset_vadd_add_two_smul_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    X ⊆ (-(d + 1 : ℝ) • Finset.univ.centroid ℝ v) +ᵥ
      (((d + 2 : ℝ)) • convexHull ℝ (Set.range v)) :=
  (hv.subset_slabHat_and_slabPrime_of_affineSpan_eq_top hspan).2

end SlabGeometry

/-! ### 2. Three-dimensional slab example and regular tetrahedron -/

section DimThreeExample

/-- In dimension `3`, if an affine basis `b` has centroid `0` and every `x ∈ X` satisfies
`|b.coord i x| ≤ 1`, then the reflected vertices are `-(5 / 3) • b i`,
`X ⊆ slabHat b ⊆ 5 • convexHull ℝ (Set.range b)`, and each `-3 • b i` lies in `-3 • T` yet
outside `slabHat b` because its `i`-th barycentric coordinate is `-2 < -1`. -/
theorem dim_three_centroid_zero_slab_and_waste
    {X : Set (EuclideanSpace ℝ (Fin 3))}
    (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hc : Finset.univ.centroid ℝ b = 0)
    (hX : ∀ x ∈ X, ∀ i, |b.coord i x| ≤ 1) :
    (∀ i, reflectedVertex b i = -((5 / 3 : ℝ) • b i)) ∧
      (X ⊆ slabHat b ∧ slabHat b ⊆ (5 : ℝ) • convexHull ℝ (Set.range b)) ∧
      (∀ i, (-(3 : ℝ)) • b i ∈ (-(3 : ℝ)) • convexHull ℝ (Set.range b)) ∧
      (∀ i, b.coord i ((-(3 : ℝ)) • b i) = -2 ∧ (-(3 : ℝ)) • b i ∉ slabHat b) := by
  have hrefl : ∀ i, reflectedVertex b i = -((5 / 3 : ℝ) • b i) := fun i ↦ by
    have h := reflectedVertex_eq_neg_add_two_div_dim_smul (by decide : 0 < 3) b hc i
    norm_num at h ⊢
    exact h
  have hX_hat : X ⊆ slabHat b := fun x hx ↦
    (mem_slabHat_iff b x).mpr fun i ↦ abs_le.mp (hX x hx i)
  have hhat_five : slabHat b ⊆ (5 : ℝ) • convexHull ℝ (Set.range b) := by
    have hsub := slabHat_subset_slabPrime b
    have hprime := slabPrime_eq_vadd_add_two_smul b
    rw [hc, smul_zero, zero_vadd] at hprime
    norm_num at hprime
    rwa [hprime] at hsub
  have hwaste_in : ∀ i, (-(3 : ℝ)) • b i ∈ (-(3 : ℝ)) • convexHull ℝ (Set.range b) := fun i ↦
    Set.smul_mem_smul_set (subset_convexHull ℝ (Set.range b) (Set.mem_range_self i))
  have hwaste_out : ∀ i, b.coord i ((-(3 : ℝ)) • b i) = -2 ∧ (-(3 : ℝ)) • b i ∉ slabHat b := by
    intro i
    have hhom : (-(3 : ℝ)) • b i =
        AffineMap.homothety (Finset.univ.centroid ℝ b) (-(3 : ℝ)) (b i) := by
      rw [hc, AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    have hcoord : b.coord i ((-(3 : ℝ)) • b i) = -2 := by
      rw [hhom, b.coord_homothety_centroid, Fintype.card_fin, b.coord_apply_eq]
      norm_num
    refine ⟨hcoord, fun hmem ↦ ?_⟩
    have hge := ((mem_slabHat_iff b _).mp hmem i).1
    linarith
  exact ⟨hrefl, ⟨hX_hat, hhat_five⟩, hwaste_in, hwaste_out⟩

/-- Regular tetrahedron in `ℝ^3` centered at the origin with vertices `(1, 1, 1)`, `(1, -1, -1)`,
`(-1, 1, -1)`, and `(-1, -1, 1)`. -/
def regTetrahedron3 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
    WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]]

/-- Definitional unfolding of `regTetrahedron3`. -/
theorem regTetrahedron3_def :
    regTetrahedron3 = ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
      WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]] :=
  rfl

/-- Evaluation of `regTetrahedron3` at index `0`. -/
@[simp]
theorem regTetrahedron3_zero : regTetrahedron3 0 = WithLp.toLp 2 ![1, 1, 1] :=
  rfl

/-- Evaluation of `regTetrahedron3` at index `1`. -/
@[simp]
theorem regTetrahedron3_one : regTetrahedron3 1 = WithLp.toLp 2 ![1, -1, -1] :=
  rfl

/-- Evaluation of `regTetrahedron3` at index `2`. -/
@[simp]
theorem regTetrahedron3_two : regTetrahedron3 2 = WithLp.toLp 2 ![-1, 1, -1] :=
  rfl

/-- Evaluation of `regTetrahedron3` at index `3`. -/
@[simp]
theorem regTetrahedron3_three : regTetrahedron3 3 = WithLp.toLp 2 ![-1, -1, 1] :=
  rfl

/-- The centroid of `regTetrahedron3` is `0`. -/
theorem centroid_regTetrahedron3 :
    Finset.univ.centroid ℝ regTetrahedron3 = 0 := by
  have hw := (Finset.univ : Finset (Fin 4)).sum_centroidWeights_eq_one_of_nonempty ℝ
    Finset.univ_nonempty
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  ext k
  fin_cases k <;> simp [Finset.centroidWeights_apply, Fin.sum_univ_four]

/-- Every pair of distinct vertices of `regTetrahedron3` has squared Euclidean distance `8`. -/
theorem dist_sq_regTetrahedron3 {i j : Fin 4} (hij : i ≠ j) :
    dist (regTetrahedron3 i) (regTetrahedron3 j) ^ 2 = 8 := by
  rw [EuclideanSpace.dist_sq_eq]
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | (simp [Fin.sum_univ_three, Real.dist_eq]; norm_num)

/-- The vertices of `regTetrahedron3` affinely span `EuclideanSpace ℝ (Fin 3)`. -/
theorem affineSpan_range_regTetrahedron3 :
    affineSpan ℝ (Set.range regTetrahedron3) = ⊤ := by
  have hmem_range : ∀ i : Fin 4, regTetrahedron3 i ∈ affineSpan ℝ (Set.range regTetrahedron3) :=
    fun i ↦ subset_affineSpan ℝ _ (Set.mem_range_self i)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ (Set.range regTetrahedron3) := by
    rw [← centroid_regTetrahedron3]
    exact centroid_mem_affineSpan_of_card_eq_add_one ℝ _ (Finset.card_fin 4)
  have hbasis_mem : ∀ k : Fin 3,
      EuclideanSpace.single k (1 : ℝ) ∈ affineSpan ℝ (Set.range regTetrahedron3) := by
    intro k
    have hline : AffineMap.lineMap (regTetrahedron3 0) (regTetrahedron3 k.succ) (1 / 2 : ℝ) ∈
        affineSpan ℝ (Set.range regTetrahedron3) :=
      AffineMap.lineMap_mem (1 / 2 : ℝ) (hmem_range 0) (hmem_range k.succ)
    have heq : AffineMap.lineMap (regTetrahedron3 0) (regTetrahedron3 k.succ) (1 / 2 : ℝ) =
        EuclideanSpace.single k (1 : ℝ) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      fin_cases k <;> ext j <;> fin_cases j <;> simp <;> norm_num
    rwa [heq] at hline
  have hdir : (affineSpan ℝ (Set.range regTetrahedron3)).direction = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ k : Fin 3, x k • EuclideanSpace.single k (1 : ℝ) := by
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [Fin.sum_univ_three]
    rw [hx]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    have hv := AffineSubspace.vsub_mem_direction (hbasis_mem k) h0_mem
    rw [vsub_eq_sub, sub_zero] at hv
    exact hv
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨0, h0_mem⟩).mp hdir

/-- `regTetrahedron3` is a maximum volume simplex of its own convex hull. -/
theorem isMaxVolSimplex_regTetrahedron3 :
    IsMaxVolSimplex (convexHull ℝ (Set.range regTetrahedron3)) regTetrahedron3 :=
  isMaxVolSimplex_convexHull_range regTetrahedron3

/-- `regTetrahedron3` as an `AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def regTetrahedron3Basis : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  have hspan_hull : affineSpan ℝ (convexHull ℝ (Set.range regTetrahedron3)) = ⊤ := by
    rw [affineSpan_convexHull]
    exact affineSpan_range_regTetrahedron3
  isMaxVolSimplex_regTetrahedron3.affineBasis_of_affineSpan_eq_top hspan_hull

/-- Coercing `regTetrahedron3Basis` to a function recovers `regTetrahedron3`. -/
@[simp, grind =]
theorem coe_regTetrahedron3Basis :
    (regTetrahedron3Basis : Fin 4 → EuclideanSpace ℝ (Fin 3)) = regTetrahedron3 :=
  rfl

/-- `regTetrahedron3` is affinely independent. -/
theorem affineIndependent_regTetrahedron3 : AffineIndependent ℝ regTetrahedron3 :=
  regTetrahedron3Basis.ind

/-- Instantiation of the `d = 3` cone-waste and `5 • T` covering properties on the regular
tetrahedron `regTetrahedron3`. -/
theorem regTetrahedron3_slab_and_waste :
    let T := convexHull ℝ (Set.range regTetrahedron3)
    IsMaxVolSimplex T regTetrahedron3 ∧
      (∀ i, reflectedVertex regTetrahedron3Basis i = -((5 / 3 : ℝ) • regTetrahedron3 i)) ∧
      (T ⊆ slabHat regTetrahedron3Basis ∧ slabHat regTetrahedron3Basis ⊆ (5 : ℝ) • T) ∧
      (∀ i, (-(3 : ℝ)) • regTetrahedron3 i ∈ (-(3 : ℝ)) • T) ∧
      (∀ i, regTetrahedron3Basis.coord i ((-(3 : ℝ)) • regTetrahedron3 i) = -2 ∧
        (-(3 : ℝ)) • regTetrahedron3 i ∉ slabHat regTetrahedron3Basis) := by
  intro T
  have hcent : Finset.univ.centroid ℝ regTetrahedron3Basis = 0 := by
    simpa [coe_regTetrahedron3Basis] using centroid_regTetrahedron3
  have hcoords : ∀ x ∈ T, ∀ i, |regTetrahedron3Basis.coord i x| ≤ 1 := by
    intro x hx i
    have hx' : x ∈ convexHull ℝ (Set.range regTetrahedron3Basis) := by
      simpa [T, coe_regTetrahedron3Basis] using hx
    rw [regTetrahedron3Basis.convexHull_eq_nonneg_coord] at hx'
    have hle1 : regTetrahedron3Basis.coord i x ≤ 1 := by
      rw [← regTetrahedron3Basis.sum_coord_apply_eq_one x]
      exact Finset.single_le_sum (fun j _ ↦ hx' j) (Finset.mem_univ i)
    exact abs_le.mpr ⟨by linarith [hx' i], hle1⟩
  have hmain := dim_three_centroid_zero_slab_and_waste regTetrahedron3Basis hcent hcoords
  rw [coe_regTetrahedron3Basis] at hmain
  exact ⟨isMaxVolSimplex_regTetrahedron3, hmain⟩

end DimThreeExample

/-! ### 3. Unconditional `(d + 2)` positive dilation theorem and degenerate witness -/

section UnconditionalTheorem

/-- Any nonempty compact subset `X ⊆ EuclideanSpace ℝ (Fin d)` admits `(d + 1)` vertices in `X`
forming a simplex `T` such that `X` is contained in a translate of `(d + 2) • T`, without
requiring full affine span. -/
theorem exists_simplex_subset_vadd_add_two_smul {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    ∃ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)),
      (∀ i, v i ∈ X) ∧ X ⊆ t +ᵥ (((d + 2 : ℝ)) • convexHull ℝ (Set.range v)) := by
  obtain ⟨p₀, hp₀⟩ := hX_ne
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ X).direction
  let k : ℕ := Module.finrank ℝ W
  have hk_le : k ≤ d := by
    simpa [k, finrank_euclideanSpace_fin] using Submodule.finrank_le W
  let X_W : Set W := Subtype.val ⁻¹' ((-p₀) +ᵥ X)
  have hX_shift_sub : (-p₀) +ᵥ X ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨x, hx, rfl⟩
    change -p₀ + x ∈ (affineSpan ℝ X).direction
    rw [direction_affineSpan, neg_add_eq_sub]
    exact vsub_mem_vectorSpan ℝ hx hp₀
  have hX_W_img : Subtype.val '' X_W = (-p₀) +ᵥ X := by
    ext y
    simp only [X_W, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hX_shift_sub hy, hy⟩⟩
  have hX_W_comp : IsCompact X_W := by
    have hclosed : IsClosed (W : Set (EuclideanSpace ℝ (Fin d))) :=
      W.isClosed_of_finiteDimensional
    exact (IsClosed.isClosedEmbedding_subtypeVal hclosed).isCompact_preimage
      (hX_comp.vadd (-p₀))
  have hX_W_span : affineSpan ℝ X_W = ⊤ := by
    have h0_mem : (0 : W) ∈ X_W := by
      refine ⟨p₀, hp₀, ?_⟩
      simp [vadd_eq_add]
    have hvec_map : (vectorSpan ℝ X_W).map W.subtype = W := by
      have haff : W.subtype.toAffineMap '' X_W = (-p₀) +ᵥ X := hX_W_img
      let g := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-p₀)).toAffineMap
      have hg_img : g '' X = (-p₀) +ᵥ X := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
      change (vectorSpan ℝ X_W).map W.subtype.toAffineMap.linear = W
      rw [AffineMap.map_vectorSpan, haff, ← hg_img, ← AffineMap.map_vectorSpan]
      change (vectorSpan ℝ X).map LinearMap.id = W
      rw [Submodule.map_id, ← direction_affineSpan]
    have hvec_top : vectorSpan ℝ X_W = ⊤ := by
      apply Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
      rw [hvec_map, Submodule.map_top, Submodule.range_subtype]
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨0, subset_affineSpan ℝ X_W h0_mem⟩).mp (by rwa [direction_affineSpan])
  obtain ⟨b, hb_mem, hb_coord⟩ :=
    hX_W_comp.exists_affineBasis_abs_coord_le_one hX_W_span (Fintype.card_fin (k + 1))
  let idx : Fin (d + 1) → Fin (k + 1) :=
    fun j ↦ ⟨min j.val k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ p₀ + (b (idx j) : EuclideanSpace ℝ (Fin d))
  have hv_mem : ∀ j, v j ∈ X := fun j ↦ by
    have hb_shift := hb_mem (idx j)
    rw [Set.mem_preimage, Set.mem_vadd_set] at hb_shift
    rcases hb_shift with ⟨x, hx, hbx⟩
    have hEq : p₀ + (b (idx j) : EuclideanSpace ℝ (Fin d)) = x := by
      rw [← hbx, vadd_eq_add]
      module
    simpa [v, hEq] using hx
  let f : W →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) p₀).toAffineMap.comp
      W.subtype.toAffineMap
  have hf_apply (w : W) : f w = p₀ + (w : EuclideanSpace ℝ (Fin d)) := by
    simp [f, vadd_eq_add]
  have hf_range : f '' Set.range b ⊆ Set.range v := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    let j : Fin (d + 1) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk_le)⟩
    have hidx : idx j = i := Fin.ext (min_eq_left (Nat.lt_succ_iff.mp i.isLt))
    refine ⟨j, ?_⟩
    simp [v, hf_apply, hidx]
  have hlift_hull : ∀ w ∈ convexHull ℝ (Set.range b),
      p₀ + (w : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v) := by
    intro w hw
    have hw_img : f w ∈ f '' convexHull ℝ (Set.range b) := ⟨w, hw, rfl⟩
    rw [f.image_convexHull] at hw_img
    rw [← hf_apply]
    exact convexHull_mono hf_range hw_img
  let c_W : W := Finset.univ.centroid ℝ b
  let t : EuclideanSpace ℝ (Fin d) :=
    p₀ - (d + 2 : ℝ) • p₀ - (k + 1 : ℝ) • (c_W : EuclideanSpace ℝ (Fin d)) -
      ((d - k : ℕ) : ℝ) • (b 0 : EuclideanSpace ℝ (Fin d))
  refine ⟨v, t, hv_mem, fun x hx ↦ ?_⟩
  have hxw_mem : x - p₀ ∈ W := by
    change x - p₀ ∈ (affineSpan ℝ X).direction
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hx hp₀
  let w : W := ⟨x - p₀, hxw_mem⟩
  have hw_X : w ∈ X_W := by
    refine ⟨x, hx, ?_⟩
    simp [w, vadd_eq_add, sub_eq_neg_add]
  have hw_prime : w ∈ slabPrime b :=
    (mem_slabPrime_iff b w).mpr fun i ↦ (abs_le.mp (hb_coord w hw_X i)).1
  rw [slabPrime_eq_vadd_add_two_smul b] at hw_prime
  rcases hw_prime with ⟨_, ⟨z_W, hz_W, rfl⟩, hzw⟩
  have hsum_weights :
      (k + 2 : ℝ) / (d + 2 : ℝ) + ((d - k : ℕ) : ℝ) / (d + 2 : ℝ) = 1 := by
    have hd2 : (d + 2 : ℝ) ≠ 0 := by positivity
    rw [← add_div, Nat.cast_sub hk_le]
    field_simp [hd2]
    ring
  let z'_W : W :=
    ((k + 2 : ℝ) / (d + 2 : ℝ)) • z_W + (((d - k : ℕ) : ℝ) / (d + 2 : ℝ)) • b 0
  have hz'_mem : z'_W ∈ convexHull ℝ (Set.range b) :=
    convex_convexHull ℝ (Set.range b) hz_W
      (subset_convexHull ℝ (Set.range b) (Set.mem_range_self 0))
      (by positivity) (by positivity) hsum_weights
  have hy_mem : p₀ + (z'_W : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v) :=
    hlift_hull z'_W hz'_mem
  refine ⟨(d + 2 : ℝ) • (p₀ + (z'_W : EuclideanSpace ℝ (Fin d))),
    Set.smul_mem_smul_set hy_mem, ?_⟩
  have hd2 : (d + 2 : ℝ) ≠ 0 := by positivity
  have hdz' : (d + 2 : ℝ) • (z'_W : EuclideanSpace ℝ (Fin d)) =
      (k + 2 : ℝ) • (z_W : EuclideanSpace ℝ (Fin d)) +
        ((d - k : ℕ) : ℝ) • (b 0 : EuclideanSpace ℝ (Fin d)) := by
    have hW : (d + 2 : ℝ) • z'_W =
        (k + 2 : ℝ) • z_W + ((d - k : ℕ) : ℝ) • b 0 := by
      simp only [z'_W, smul_add, smul_smul, mul_div_cancel₀ _ hd2]
    exact congr_arg Subtype.val hW
  have hzw' : -(k + 1 : ℝ) • (c_W : EuclideanSpace ℝ (Fin d)) +
      (k + 2 : ℝ) • (z_W : EuclideanSpace ℝ (Fin d)) = x - p₀ := by
    have hw_eq : -(k + 1 : ℝ) • c_W + (k + 2 : ℝ) • z_W = w := by
      simpa [c_W, vadd_eq_add] using hzw
    exact congr_arg Subtype.val hw_eq
  dsimp only
  rw [vadd_eq_add, smul_add, hdz']
  calc
    t + ((d + 2 : ℝ) • p₀ +
        ((k + 2 : ℝ) • (z_W : EuclideanSpace ℝ (Fin d)) +
          ((d - k : ℕ) : ℝ) • (b 0 : EuclideanSpace ℝ (Fin d))))
        = p₀ + (-(k + 1 : ℝ) • (c_W : EuclideanSpace ℝ (Fin d)) +
            (k + 2 : ℝ) • (z_W : EuclideanSpace ℝ (Fin d))) := by
          simp only [t]
          module
    _ = p₀ + (x - p₀) := by rw [hzw']
    _ = x := by module

/-- Degenerate non-spanning witness: on the two-point compact segment `{0, e₀} ⊂ ℝ^2` with
`affineSpan ℝ X ≠ ⊤`, the unconditional `(d + 2)` positive-dilation covering still holds. -/
theorem degenerate_segment_theorem_3_1 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {0, EuclideanSpace.single 0 1}
    IsCompact X ∧ X.Nonempty ∧ affineSpan ℝ X ≠ ⊤ ∧
      ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 2)),
        (∀ i, v i ∈ X) ∧ X ⊆ t +ᵥ (((4 : ℝ)) • convexHull ℝ (Set.range v)) := by
  intro X
  have hX_comp : IsCompact X := (Set.finite_singleton _ |>.insert _).isCompact
  have hX_ne : X.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hX_not_top : affineSpan ℝ X ≠ ⊤ := by
    intro htop
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.ker.toAffineSubspace
    have hXH : X ⊆ H := by
      intro x hx
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;>
        simp [H, LinearMap.mem_ker]
    have htop_le : (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ≤ H :=
      htop ▸ affineSpan_le.mpr hXH
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ H := htop_le trivial
    simp [H, LinearMap.mem_ker] at he1
  obtain ⟨v, t, hv, hcov⟩ := exists_simplex_subset_vadd_add_two_smul hX_comp hX_ne
  refine ⟨hX_comp, hX_ne, hX_not_top, v, t, hv, ?_⟩
  norm_num at hcov
  exact hcov

end UnconditionalTheorem

end Papers.arxiv_2012_03427
