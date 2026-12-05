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

public import PaperLib.Geometry.Convex.Polytope.MakaiVolume
public import Mathlib.LinearAlgebra.AffineSpace.Basis

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Convex.AffineNormalization

/-!
# Maximum Volume Simplices and Negative-Dilation Covering

Formalization of Section 2 (maximum volume simplices, existence on nonempty compact sets, the
`-d` covering lemma, and the naive `d^2` positive dilation corollary) of Zhou Lu,
*A Note on John Simplex with Positive Dilation* (`arXiv:2012.03427`).

## Main declarations

- `IsMaxVolSimplex`, `isMaxVolSimplex_def`, `isMaxVolSimplex_iff`,
  `isMaxVolSimplex_iff_volumeReal`, `isMaxVolSimplex_iff_abs_det_vertexDiffLinearMap`:
  maximum volume simplex predicate for `(d + 1)`-tuples of vertices in `X ⊆ ℝ^d` and
  equivalences with `volume.real` and `|det (Convex.vertexDiffLinearMap v)|`.
- `exists_isMaxVolSimplex`: every nonempty compact `X ⊆ ℝ^d` admits a maximum volume simplex.
- `IsMaxVolSimplex.volumeReal_pos_of_affineSpan_eq_top`,
  `IsMaxVolSimplex.affineBasis_of_affineSpan_eq_top`,
  `IsMaxVolSimplex.abs_coord_le_one_of_affineSpan_eq_top`: when `affineSpan ℝ X = ⊤`, any
  maximum volume simplex `v` has positive volume, forms an affine basis `b`, and satisfies
  `|b.coord i x| ≤ 1` for all `x ∈ X` and `i`.
- `IsMaxVolSimplex.subset_vadd_neg_dim_smul`, `IsMaxVolSimplex.exists_subset_vadd_neg_dim_smul`:
  when `affineSpan ℝ X = ⊤`, `X` is contained in the translate by `(d + 1) • centroid` of `-d`
  times the maximum volume simplex.
- `IsMaxVolSimplex.subset_vadd_sq_dim_smul_centroid`, `IsMaxVolSimplex.subset_vadd_sq_dim_smul`:
  applying the `-d` covering twice yields a translate of `d^2` times the maximum volume simplex.
- Positive, non-maximal, and degenerate non-spanning witnesses (`isMaxVolSimplex_fullSimplex`,
  `not_isMaxVolSimplex_half_fullSimplex_one`,
  `exists_isMaxVolSimplex_not_subset_vadd_neg_dim_smul`).

## Source correspondence

- `main.tex:53-55`: simplex `convexHull ℝ (Set.range v)`.
- `main.tex:61-63`: `IsMaxVolSimplex`.
- `main.tex:65-73` (Proposition): `exists_isMaxVolSimplex`.
- `main.tex:77-79`: `IsMaxVolSimplex.volumeReal_pos_of_affineSpan_eq_top`,
  `IsMaxVolSimplex.affineBasis_of_affineSpan_eq_top`,
  `IsMaxVolSimplex.abs_coord_le_one_of_affineSpan_eq_top`,
  `IsMaxVolSimplex.subset_vadd_neg_dim_smul`, `IsMaxVolSimplex.exists_subset_vadd_neg_dim_smul`
  (with explicit full affine-span hypothesis `affineSpan ℝ X = ⊤`).
- `main.tex:81, 94`: `IsMaxVolSimplex.subset_vadd_sq_dim_smul_centroid`,
  `IsMaxVolSimplex.subset_vadd_sq_dim_smul`.

## Formalization Notes

Lemma `\ref{lem1}` (`main.tex:77-79`) requires the full-dimensionality assumption
`affineSpan ℝ X = ⊤`: on degenerate sets (`exists_isMaxVolSimplex_not_subset_vadd_neg_dim_smul`),
a repeated-vertex tuple is a maximum volume simplex of volume `0` whose `-d` dilation is a
singleton and cannot cover `X`.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal InnerProductSpace Matrix Nat Pointwise

namespace Papers.arxiv_2012_03427

/-! ### 1. Maximum volume simplex definition and volume equivalences -/

section Definition

/-- A `(d + 1)`-tuple of points `v` in `EuclideanSpace ℝ (Fin d)` is a **maximum volume simplex**
(MVS) for `X` if every vertex `v i` lies in `X` and `convexHull ℝ (Set.range v)` maximizes
Lebesgue volume among all simplices with vertices in `X`. -/
def IsMaxVolSimplex {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, v i ∈ X) ∧
    ∀ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, w i ∈ X) →
      volume (convexHull ℝ (Set.range w)) ≤ volume (convexHull ℝ (Set.range v))

/-- Definitional unfolding of `IsMaxVolSimplex`. -/
theorem isMaxVolSimplex_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsMaxVolSimplex X v = ((∀ i, v i ∈ X) ∧
      ∀ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, w i ∈ X) →
        volume (convexHull ℝ (Set.range w)) ≤ volume (convexHull ℝ (Set.range v))) := rfl

/-- Characterization of `IsMaxVolSimplex` in terms of vertex membership and simplex volume. -/
@[simp, grind =]
theorem isMaxVolSimplex_iff {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsMaxVolSimplex X v ↔ (∀ i, v i ∈ X) ∧
      ∀ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, w i ∈ X) →
        volume (convexHull ℝ (Set.range w)) ≤ volume (convexHull ℝ (Set.range v)) := Iff.rfl

private lemma isCompact_convexHull_range {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsCompact (convexHull ℝ (Set.range p)) :=
  (Set.finite_range p).isCompact_convexHull ℝ

private lemma volume_convexHull_range_ne_top {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    volume (convexHull ℝ (Set.range p)) ≠ ⊤ :=
  (isCompact_convexHull_range p).measure_lt_top.ne

/-- Equivalence between `IsMaxVolSimplex` and maximizing the real Lebesgue volume `volume.real`. -/
theorem isMaxVolSimplex_iff_volumeReal {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    IsMaxVolSimplex X v ↔ (∀ i, v i ∈ X) ∧
      ∀ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, w i ∈ X) →
        volume.real (convexHull ℝ (Set.range w)) ≤
          volume.real (convexHull ℝ (Set.range v)) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  simp only [measureReal_def]
  exact (ENNReal.toReal_le_toReal (volume_convexHull_range_ne_top w)
    (volume_convexHull_range_ne_top v)).symm

/-- Equivalence between `IsMaxVolSimplex` and maximizing the absolute vertex-difference
determinant `|det (Convex.vertexDiffLinearMap v)|`. -/
theorem isMaxVolSimplex_iff_abs_det_vertexDiffLinearMap {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    IsMaxVolSimplex X v ↔ (∀ i, v i ∈ X) ∧
      ∀ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, w i ∈ X) →
        |LinearMap.det (Convex.vertexDiffLinearMap w)| ≤
          |LinearMap.det (Convex.vertexDiffLinearMap v)| := by
  rw [isMaxVolSimplex_iff_volumeReal]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap w,
    Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap v]
  exact mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < ((d ! : ℝ))⁻¹)

end Definition

/-! ### 2. Existence of a maximum volume simplex on nonempty compact sets -/

section Existence

/-- Any nonempty compact subset `X ⊆ EuclideanSpace ℝ (Fin d)` admits a maximum volume
simplex. -/
theorem exists_isMaxVolSimplex {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d), IsMaxVolSimplex X v := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let f : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun w ↦ |LinearMap.det (Convex.vertexDiffLinearMap w)|
  have hmat (w : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (k j : Fin d) :
      LinearMap.toMatrix b b (Convex.vertexDiffLinearMap w) k j = w k.castSucc j - w k.succ j := by
    rw [LinearMap.toMatrix_apply, show b j = EuclideanSpace.single j 1 by simp [b]]
    simp [b, EuclideanSpace.basisFun_repr, Convex.vertexDiffLinearMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  have hf_eq : f = fun w ↦
      |(Matrix.of fun k j : Fin d ↦ w k.castSucc j - w k.succ j).det| := by
    ext w
    dsimp [f]
    rw [← LinearMap.det_toMatrix b]
    congr 2
    ext k j
    exact hmat w k j
  have hf_cont : Continuous f := by
    rw [hf_eq]
    refine Continuous.abs (Continuous.matrix_det ?_)
    refine continuous_matrix fun k j ↦ ?_
    exact ((EuclideanSpace.proj j).continuous.comp (continuous_apply k.castSucc)).sub
      ((EuclideanSpace.proj j).continuous.comp (continuous_apply k.succ))
  let S : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Set.univ.pi fun _ ↦ X
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨v, hvS, hvmax⟩ := (isCompact_univ_pi fun _ ↦ hX_comp).exists_isMaxOn
    ⟨fun _ ↦ x₀, fun _ _ ↦ hx₀⟩ hf_cont.continuousOn
  exact ⟨v, isMaxVolSimplex_iff_abs_det_vertexDiffLinearMap.mpr
    ⟨fun i ↦ hvS i (Set.mem_univ i), fun w hw ↦ hvmax fun i _ ↦ hw i⟩⟩

end Existence

/-! ### 3. Full-dimensionality, affine basis, and coordinate bounds -/

section AffineBasisAndCoords

private lemma span_consecutive_vsub_eq_vectorSpan {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ (Set.range fun k : Fin d ↦ p k.castSucc - p k.succ) =
      vectorSpan ℝ (Set.range p) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun k : Fin d ↦ p k.castSucc - p k.succ)
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self k.castSucc) (Set.mem_range_self k.succ)
  · have h0_sub : ∀ i : Fin (d + 1), p 0 - p i ∈ S := by
      refine Fin.induction ?_ (fun k ih ↦ ?_)
      · simp
      · rw [show p 0 - p k.succ = (p 0 - p k.castSucc) + (p k.castSucc - p k.succ) by abel]
        exact S.add_mem ih (Submodule.subset_span ⟨k, rfl⟩)
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, show p i - p j = (p 0 - p j) - (p 0 - p i) by abel]
    exact S.sub_mem (h0_sub j) (h0_sub i)

private lemma det_vertexDiffLinearMap_ne_zero_iff_affineSpan_eq_top {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (Convex.vertexDiffLinearMap p) ≠ 0 ↔ affineSpan ℝ (Set.range p) = ⊤ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun k : Fin d ↦ p k.castSucc - p k.succ)
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  constructor
  · intro hker
    have hSperp : Sᗮ = ⊥ := by
      refine eq_bot_iff.mpr fun t ht ↦ ?_
      have htv : Convex.vertexDiffLinearMap p t = 0 := by
        ext k
        rw [Convex.vertexDiffLinearMap_apply, PiLp.zero_apply]
        exact (Submodule.mem_orthogonal' S t).mp ht _ (Submodule.subset_span ⟨k, rfl⟩)
      have ht_ker : t ∈ LinearMap.ker (Convex.vertexDiffLinearMap p) := htv
      rwa [hker] at ht_ker
    have hStop : S = ⊤ := by
      rw [← S.orthogonal_orthogonal, hSperp, Submodule.bot_orthogonal_eq_top]
    have hvec : vectorSpan ℝ (Set.range p) = ⊤ := by
      rwa [← span_consecutive_vsub_eq_vectorSpan p]
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨p 0, subset_affineSpan ℝ (Set.range p) ⟨0, rfl⟩⟩).mp
      (by rwa [direction_affineSpan])
  · intro hspan
    have hvec : vectorSpan ℝ (Set.range p) = ⊤ := by
      rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
    have hStop : S = ⊤ := (span_consecutive_vsub_eq_vectorSpan p).trans hvec
    refine eq_bot_iff.mpr fun t ht ↦ ?_
    have ht_ortho : t ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction (p := fun y _ ↦ ⟪t, y⟫_ℝ = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨k, rfl⟩
      have hk := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (LinearMap.mem_ker.mp ht)
      simpa [Convex.vertexDiffLinearMap_apply] using hk
    rwa [hStop, Submodule.top_orthogonal_eq_bot] at ht_ortho

private lemma affineIndependent_of_affineSpan_range_eq_top {d : ℕ}
    {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    AffineIndependent ℝ p := by
  have hvec : vectorSpan ℝ (Set.range p) = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  have hspan_vsub :
      Submodule.span ℝ (Set.range fun j : {j : Fin (d + 1) // j ≠ 0} ↦ p j -ᵥ p 0) = ⊤ := by
    rw [← hvec]
    conv_rhs =>
      rw [← Set.image_univ, vectorSpan_image_eq_span_vsub_set_right_ne ℝ p (Set.mem_univ 0)]
    congr 1
    ext v
    simp
  have hcard : Fintype.card {j : Fin (d + 1) // j ≠ 0} =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  exact (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mpr
    (linearIndependent_of_top_le_span_of_card_eq_finrank hspan_vsub.ge hcard)

private lemma volumeReal_convexHull_update_eq_abs_coord_mul {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)))
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    volume.real (convexHull ℝ (Set.range (Function.update b i x))) =
      |b.coord i x| * volume.real (convexHull ℝ (Set.range b)) := by
  let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ z + (b.coord i z) • (x - b i)
      linear := LinearMap.id + (b.coord i).linear.smulRight (x - b i)
      map_vadd' := fun z u ↦ by
        rw [(b.coord i).map_vadd]
        simp only [vadd_eq_add, add_smul, LinearMap.add_apply, LinearMap.id_apply,
          LinearMap.smulRight_apply]
        module }
  have hf_comp : f ∘ b = Function.update b i x := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [f]
    · simp [f, hj, b.coord_apply_ne hj.symm]
  have himg_hull : f '' convexHull ℝ (Set.range b) =
      convexHull ℝ (Set.range (Function.update b i x)) := by
    rw [f.image_convexHull, ← Set.range_comp, hf_comp]
  have himg_set : f '' convexHull ℝ (Set.range b) =
      f 0 +ᵥ (f.linear '' convexHull ℝ (Set.range b)) := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨f.linear z, ⟨z, hz, rfl⟩, ?_⟩
      simpa [vadd_eq_add, add_comm] using (f.map_vadd 0 z).symm
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      simpa [vadd_eq_add, add_comm] using f.map_vadd 0 z
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let u : Fin d → ℝ := fun k ↦ e.repr (x - b i) k
  let w : Fin d → ℝ := fun k ↦ (b.coord i).linear (e k)
  have hmat : LinearMap.toMatrix e e f.linear =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit w := by
    ext j k
    have hj : e.repr (e k) j = if j = k then (1 : ℝ) else 0 := by
      rw [e.repr_self]
      simp [Finsupp.single_apply, eq_comm]
    simp only [f, LinearMap.toMatrix_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, u, w, mul_comm]
  have hdot : w ⬝ᵥ u = (b.coord i).linear (x - b i) := by
    simp only [dotProduct, w, u]
    simp_rw [mul_comm ((b.coord i).linear _), ← smul_eq_mul, ← map_smul]
    rw [← map_sum, e.sum_repr]
  have hdet : LinearMap.det f.linear = b.coord i x := by
    rw [← LinearMap.det_toMatrix e f.linear, hmat, Matrix.det_one_add_replicateCol_mul_replicateRow,
      hdot]
    have hcoord := (b.coord i).map_vadd (b i) (x - b i)
    simp only [vadd_eq_add, sub_add_cancel, AffineBasis.coord_apply_eq] at hcoord
    linarith
  rw [← himg_hull, himg_set, measureReal_def, measure_vadd, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, hdet]

/-- If `X` has full affine span (`affineSpan ℝ X = ⊤`), then any maximum volume simplex `v` for
`X` has strictly positive real Lebesgue volume. -/
theorem IsMaxVolSimplex.volumeReal_pos_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    0 < volume.real (convexHull ℝ (Set.range v)) := by
  obtain ⟨s, hsX, b₀, hb₀⟩ := AffineBasis.exists_affine_subbasis hspan
  lift s to Finset (EuclideanSpace ℝ (Fin d)) using b₀.setFinite
  let b₁ : AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    b₀.reindex (Fintype.equivOfCardEq (by
      rw [b₀.card_eq_finrank_add_one, finrank_euclideanSpace_fin, Fintype.card_fin]))
  have hb₁X : ∀ i, b₁ i ∈ X := fun i ↦ by
    simp only [b₁, AffineBasis.reindex_apply, hb₀]
    exact hsX (Subtype.prop _)
  have hdet : LinearMap.det (Convex.vertexDiffLinearMap b₁) ≠ 0 :=
    (det_vertexDiffLinearMap_ne_zero_iff_affineSpan_eq_top b₁).mpr b₁.tot
  have hb₁_pos : 0 < volume.real (convexHull ℝ (Set.range b₁)) := by
    rw [Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap]
    exact mul_pos (by positivity) (abs_pos.mpr hdet)
  exact lt_of_lt_of_le hb₁_pos ((isMaxVolSimplex_iff_volumeReal.mp hv).2 b₁ hb₁X)

/-- If `X` has full affine span (`affineSpan ℝ X = ⊤`), then the vertices of any maximum volume
simplex `v` span the whole ambient space. -/
theorem IsMaxVolSimplex.affineSpan_range_eq_top_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    affineSpan ℝ (Set.range v) = ⊤ := by
  have hpos := hv.volumeReal_pos_of_affineSpan_eq_top hspan
  rw [Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap] at hpos
  have hdet : LinearMap.det (Convex.vertexDiffLinearMap v) ≠ 0 := by
    intro h0
    simp [h0] at hpos
  exact (det_vertexDiffLinearMap_ne_zero_iff_affineSpan_eq_top v).mp hdet

/-- If `X` has full affine span (`affineSpan ℝ X = ⊤`), then the vertices of any maximum volume
simplex `v` are affine independent. -/
theorem IsMaxVolSimplex.affineIndependent_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    AffineIndependent ℝ v :=
  affineIndependent_of_affineSpan_range_eq_top
    (hv.affineSpan_range_eq_top_of_affineSpan_eq_top hspan)

/-- When `affineSpan ℝ X = ⊤`, any maximum volume simplex `v` for `X` forms an `AffineBasis` of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def IsMaxVolSimplex.affineBasis_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨v, hv.affineIndependent_of_affineSpan_eq_top hspan,
    hv.affineSpan_range_eq_top_of_affineSpan_eq_top hspan⟩

/-- Coercing `hv.affineBasis_of_affineSpan_eq_top hspan` to a function recovers `v`. -/
@[simp, grind =]
theorem IsMaxVolSimplex.coe_affineBasis_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    ⇑(hv.affineBasis_of_affineSpan_eq_top hspan) = v := rfl

/-- When `affineSpan ℝ X = ⊤`, every point `x ∈ X` has all barycentric coordinates relative to the
affine basis `hv.affineBasis_of_affineSpan_eq_top hspan` bounded in absolute value by `1`. -/
theorem IsMaxVolSimplex.abs_coord_le_one_of_affineSpan_eq_top {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (i : Fin (d + 1)) :
    |(hv.affineBasis_of_affineSpan_eq_top hspan).coord i x| ≤ 1 := by
  let b := hv.affineBasis_of_affineSpan_eq_top hspan
  have hb_mvs : IsMaxVolSimplex X b := by simpa [b] using hv
  have hupd_mem : ∀ j : Fin (d + 1), Function.update b i x j ∈ X := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simpa [hj] using hb_mvs.1 j
  have hle := (isMaxVolSimplex_iff_volumeReal.mp hb_mvs).2 (Function.update b i x) hupd_mem
  rw [volumeReal_convexHull_update_eq_abs_coord_mul b i x] at hle
  have hpos : 0 < volume.real (convexHull ℝ (Set.range b)) :=
    hb_mvs.volumeReal_pos_of_affineSpan_eq_top hspan
  exact (mul_le_iff_le_one_left hpos).mp hle

end AffineBasisAndCoords

/-! ### 4. Negative-dilation `-d` covering and naive `d^2` positive dilation -/

section DilationCovering

/-- When `affineSpan ℝ X = ⊤`, any maximum volume simplex `v` for `X` satisfies the `-d`
homothety covering `X ⊆ ((d + 1) • centroid ℝ v) +ᵥ ((-d) • convexHull ℝ (Set.range v))`. -/
theorem IsMaxVolSimplex.subset_vadd_neg_dim_smul {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    X ⊆ ((d + 1 : ℝ) • Finset.univ.centroid ℝ v) +ᵥ
      ((-(d : ℝ)) • convexHull ℝ (Set.range v)) := by
  let b := hv.affineBasis_of_affineSpan_eq_top hspan
  intro x hx
  have hx_coord : ∀ i, b.coord i x ≤ 1 := fun i ↦
    (le_abs_self _).trans (hv.abs_coord_le_one_of_affineSpan_eq_top hspan hx i)
  have hx_hom := b.mem_image_homothety_convexHull_iff.mpr hx_coord
  rw [finrank_euclideanSpace_fin] at hx_hom
  obtain ⟨z, hz, hzx⟩ := hx_hom
  refine ⟨(-(d : ℝ)) • z, Set.smul_mem_smul_set hz, ?_⟩
  dsimp only
  rw [vadd_eq_add, ← hzx, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  change ((d + 1 : ℝ) • Finset.univ.centroid ℝ v) + (-(d : ℝ)) • z =
    (-(d : ℝ)) • (z - Finset.univ.centroid ℝ v) + Finset.univ.centroid ℝ v
  module

/-- Existential form of the `-d` covering lemma: when `affineSpan ℝ X = ⊤`, `X` is contained in a
translate of `(-d) • convexHull ℝ (Set.range v)` for any maximum volume simplex `v`. -/
theorem IsMaxVolSimplex.exists_subset_vadd_neg_dim_smul {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      X ⊆ c +ᵥ ((-(d : ℝ)) • convexHull ℝ (Set.range v)) :=
  ⟨_, hv.subset_vadd_neg_dim_smul hspan⟩

/-- Every `(d + 1)`-tuple `v` is a maximum volume simplex of its own convex hull. -/
theorem isMaxVolSimplex_convexHull_range {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    IsMaxVolSimplex (convexHull ℝ (Set.range v)) v := by
  refine ⟨fun i ↦ subset_convexHull ℝ (Set.range v) (Set.mem_range_self i), fun w hw ↦ ?_⟩
  exact measure_mono (convexHull_min (Set.range_subset_iff.mpr hw) (convex_convexHull ℝ _))

/-- Explicit-center naive `d^2` positive dilation covering: applying the `-d` covering twice
shows that `X` lies in the translate by `(1 - d^2) • centroid ℝ v` of `d^2` times the maximum
volume simplex. -/
theorem IsMaxVolSimplex.subset_vadd_sq_dim_smul_centroid {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    X ⊆ ((1 - (d : ℝ) ^ 2) • Finset.univ.centroid ℝ v) +ᵥ
      (((d : ℝ) ^ 2) • convexHull ℝ (Set.range v)) := by
  have hX_cov := hv.subset_vadd_neg_dim_smul hspan
  have hspan_hull : affineSpan ℝ (convexHull ℝ (Set.range v)) = ⊤ := by
    rw [affineSpan_convexHull]
    exact hv.affineSpan_range_eq_top_of_affineSpan_eq_top hspan
  have hT_cov := (isMaxVolSimplex_convexHull_range v).subset_vadd_neg_dim_smul hspan_hull
  intro x hx
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hX_cov hx
  obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := hT_cov ht
  refine ⟨((d : ℝ) ^ 2) • s, Set.smul_mem_smul_set hs, ?_⟩
  simp only [vadd_eq_add] at hts ⊢
  rw [← hts]
  module

/-- Naive `d^2` positive dilation corollary: when `affineSpan ℝ X = ⊤` and `v` is a maximum volume
simplex for `X`, `X` is contained in some translate of `d^2 • convexHull ℝ (Set.range v)`. -/
theorem IsMaxVolSimplex.subset_vadd_sq_dim_smul {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv : IsMaxVolSimplex X v) (hspan : affineSpan ℝ X = ⊤) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      X ⊆ c +ᵥ (((d : ℝ) ^ 2) • convexHull ℝ (Set.range v)) :=
  ⟨_, hv.subset_vadd_sq_dim_smul_centroid hspan⟩

end DilationCovering

/-! ### 5. Positive, non-maximal, and degenerate witnesses -/

section Witnesses

/-- Standard vertices `0, e₀, ..., e_{d-1}` of `TauCeti.fullSimplex d`. -/
noncomputable def standardSimplexVertices (d : ℕ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun i ↦ EuclideanSpace.single i 1)

/-- The convex hull of `standardSimplexVertices d` is `TauCeti.fullSimplex d`. -/
theorem convexHull_range_standardSimplexVertices (d : ℕ) :
    convexHull ℝ (Set.range (standardSimplexVertices d)) = TauCeti.fullSimplex d := by
  refine Set.Subset.antisymm (convexHull_min (Set.range_subset_iff.mpr ?_)
    (TauCeti.convex_fullSimplex d)) fun x hx ↦ ?_
  · refine Fin.cases (TauCeti.zero_mem_fullSimplex d) fun i ↦ ?_
    rw [TauCeti.mem_fullSimplex_iff]
    refine ⟨fun j ↦ ?_, by simp [standardSimplexVertices, PiLp.single_apply]⟩
    simp only [standardSimplexVertices, Fin.cases_succ, PiLp.single_apply]
    split_ifs <;> norm_num
  · rw [TauCeti.mem_fullSimplex_iff] at hx
    let w : Fin (d + 1) → ℝ := Fin.cases (1 - ∑ i : Fin d, x i) (fun i ↦ x i)
    have hw0 : ∀ a, 0 ≤ w a := Fin.cases (sub_nonneg.mpr hx.2) hx.1
    have hw1 : ∑ a : Fin (d + 1), w a = 1 := by simp [w, Fin.sum_univ_succ]
    have hcm : Finset.univ.centerMass w (standardSimplexVertices d) = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Fin.sum_univ_succ]
      simp only [w, standardSimplexVertices, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add]
      ext j
      simp [Pi.single_apply]
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun a _ ↦ hw0 a) (by rw [hw1]; positivity)
      fun a _ ↦ Set.mem_range_self a

/-- Positive witness: `standardSimplexVertices d` is a maximum volume simplex of
`TauCeti.fullSimplex d` in every dimension `d`. -/
theorem isMaxVolSimplex_fullSimplex (d : ℕ) :
    IsMaxVolSimplex (TauCeti.fullSimplex d) (standardSimplexVertices d) := by
  have h := isMaxVolSimplex_convexHull_range (standardSimplexVertices d)
  rwa [convexHull_range_standardSimplexVertices] at h

/-- Negative witness: in dimension `1`, scaling the second vertex of `standardSimplexVertices 1`
by `1 / 2` stays inside `TauCeti.fullSimplex 1` and has positive volume `1 / 2`, yet is not a
maximum volume simplex. -/
theorem not_isMaxVolSimplex_half_fullSimplex_one :
    let w : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      Fin.cases 0 (fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.single 0 1)
    (∀ i, w i ∈ TauCeti.fullSimplex 1) ∧
      0 < volume.real (convexHull ℝ (Set.range w)) ∧
      ¬ IsMaxVolSimplex (TauCeti.fullSimplex 1) w := by
  intro w
  have hw_mem : ∀ i, w i ∈ TauCeti.fullSimplex 1 := Fin.cases (TauCeti.zero_mem_fullSimplex 1)
    fun i ↦ TauCeti.mem_fullSimplex_iff.mpr
      ⟨fun j ↦ by simp [w, Fin.eq_zero j], by simp [w]; norm_num⟩
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  have hw0 : w 0 = 0 := rfl
  have hw1 : w 1 = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
    dsimp only [w]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
  have hdet_w : LinearMap.det (Convex.vertexDiffLinearMap w) = -(1 / 2 : ℝ) := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one, LinearMap.toMatrix_apply,
      show b 0 = EuclideanSpace.single 0 1 by simp [b]]
    simp [b, hw0, hw1, EuclideanSpace.basisFun_repr, Convex.vertexDiffLinearMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hvol_w : volume.real (convexHull ℝ (Set.range w)) = 1 / 2 := by
    rw [Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap, hdet_w]
    norm_num
  have hs0 : standardSimplexVertices 1 0 = 0 := rfl
  have hs1 : standardSimplexVertices 1 1 = EuclideanSpace.single 0 1 := by
    dsimp only [standardSimplexVertices]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
  have hdet_std : LinearMap.det (Convex.vertexDiffLinearMap (standardSimplexVertices 1)) = -1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one, LinearMap.toMatrix_apply,
      show b 0 = EuclideanSpace.single 0 1 by simp [b]]
    simp [b, hs0, hs1, EuclideanSpace.basisFun_repr, Convex.vertexDiffLinearMap_apply]
  have hvol_std :
      volume.real (convexHull ℝ (Set.range (standardSimplexVertices 1))) = 1 := by
    rw [Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap, hdet_std]
    norm_num
  refine ⟨hw_mem, by linarith, fun hmax ↦ ?_⟩
  have hle := (isMaxVolSimplex_iff_volumeReal.mp hmax).2 (standardSimplexVertices 1)
    (isMaxVolSimplex_fullSimplex 1).1
  linarith

/-- Sharpness witness for the full affine-span hypothesis: on the two-point degenerate compact set
`{0, e₀} ⊂ ℝ^2`, the constant zero tuple `v = 0` is a maximum volume simplex of volume `0`, yet no
translate of `(-2) • convexHull ℝ (Set.range v)` can contain `X`. -/
theorem exists_isMaxVolSimplex_not_subset_vadd_neg_dim_smul :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {0, EuclideanSpace.single 0 1}
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsCompact X ∧ X.Nonempty ∧ IsMaxVolSimplex X v ∧
      ∀ c : EuclideanSpace ℝ (Fin 2),
        ¬ (X ⊆ c +ᵥ ((-(2 : ℝ)) • convexHull ℝ (Set.range v))) := by
  intro X v
  have hX_comp : IsCompact X := (Set.finite_singleton _ |>.insert _).isCompact
  have hX_ne : X.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hv_mvs : IsMaxVolSimplex X v := by
    rw [isMaxVolSimplex_iff_abs_det_vertexDiffLinearMap]
    refine ⟨fun _ ↦ Set.mem_insert _ _, fun w hw ↦ ?_⟩
    have hker : LinearMap.ker (Convex.vertexDiffLinearMap w) ≠ ⊥ := by
      intro hbot
      have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
          LinearMap.ker (Convex.vertexDiffLinearMap w) := by
        rw [LinearMap.mem_ker]
        ext k
        rw [Convex.vertexDiffLinearMap_apply, PiLp.zero_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        have hcoord1 (j : Fin 3) : w j 1 = 0 := by
          have hj := hw j
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          rcases hj with hj | hj <;> simp [hj]
        simp [hcoord1]
      rw [hbot, Submodule.mem_bot] at he1
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) he1
      simp at h1
    have hdet0 : LinearMap.det (Convex.vertexDiffLinearMap w) = 0 :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker
    simp [hdet0]
  refine ⟨hX_comp, hX_ne, hv_mvs, fun c hc ↦ ?_⟩
  have hhull : convexHull ℝ (Set.range v) = {0} := by
    rw [show Set.range v = {0} from Set.range_const, convexHull_singleton]
  have hcov : c +ᵥ ((-(2 : ℝ)) • convexHull ℝ (Set.range v)) = {c} := by
    rw [hhull, Set.smul_set_singleton, smul_zero, Set.vadd_set_singleton, vadd_eq_add, add_zero]
  rw [hcov] at hc
  have hc0 : (0 : EuclideanSpace ℝ (Fin 2)) = c :=
    Set.mem_singleton_iff.mp (hc (Set.mem_insert _ _))
  have hc1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = c :=
    Set.mem_singleton_iff.mp (hc (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h01 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hc0.trans hc1.symm)
  simp at h01

end Witnesses

end Papers.arxiv_2012_03427
