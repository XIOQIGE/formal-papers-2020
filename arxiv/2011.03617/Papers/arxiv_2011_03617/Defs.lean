module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Georg Osang, "A
   Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes", arXiv:2011.03617,
   https://arxiv.org/abs/2011.03617. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Topology.LocallyFinite
public import PaperLib.Geometry.Euclidean.CrescentConfiguration

import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions for Higher-Order Delaunay Mosaics, Rhomboid Tilings, and Alpha Shapes

This module defines the geometric and combinatorial objects from Herbert Edelsbrunner and Georg
Osang, *"A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes"*
(`arXiv:2011.03617`, Sections 2, 3, and 5) on canonical `Mathlib` and `PaperLib` Euclidean
carriers (`EuclideanSpace ℝ (Fin d)`, `EuclideanGeometry.Sphere`,
`EuclideanSpace.InCrescentGeneralPosition`, `LocallyFinite`, and `convexHull`).

## Main definitions

* `IsLocallyFinite`, `InGeneralPosition`: local finiteness and affine/spherical general position
  for subsets of `EuclideanSpace ℝ (Fin d)`.
* `orderVoronoiDomain`, `openOrderVoronoiDomain`, `orderVoronoiTessellation`: order-$k$ Voronoi
  domains and tessellations (Section 2).
* `IsRealizingSphere`, `IsRealizedBySphere`, `Rhomboid`, `Rhomboid.vertices`, `Rhomboid.IsFace`,
  `Rhomboid.geom`, `Rhomboid.sliceVertices`, `Rhomboid.generation`: the rhomboid tiling
  $\mathrm{Rho}(A)$ and its horizontal depth-$k$ slices (Section 2, Eq. (1)).
* `IsOrderKVertex`, `IsOrderKCell`, `IsOrderKDCell`, `IsOrderKDCellOfGen`, `IsFirstGenDCell`:
  combinatorial vertices, cells, $d$-cells, and first-generation $d$-cells of $\mathrm{Del}_k(A)$.
* `tangentAffine`, `halfTangentAffine`, `arrCell`, `arrOpenCell`, `halfArrCell`, `IsChamber`,
  `IsUpperFacet`, `IsLowerFacet`, `IsLid`, `IsBowl`: the tangent hyperplane arrangement
  $\mathrm{Arr}(A)$ in $\mathbb{R}^d \times \mathbb{R}$, chambers, bowls, and lids (Section 3.2).
* `barycenter`, `barycenterWeight`, `powerDist`, `weightedVoronoiCell`: barycentric locations,
  weights, and Laguerre power cells used by Aurenhammer's lifting and Algorithm 1 (Sections 3–4).
* `IsConstrainedSphere`, `IsSmallestConstrainedSphere`, `paraboloidDrop`, `halfParaboloidDrop`,
  `sqRadiusFun`, `halfSqRadiusFun`, `IsRadiusUpperBound`, `circumsphereOfFinset`: constrained
  spheres, radius functions, and circumspheres for order-$k$ $\alpha$-shapes (Section 6).
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

/-! ### 1. Local Finiteness and General Position -/

section PointSets

variable {d : ℕ}

/-- A point set `A ⊆ ℝ^d` is *locally finite* when the family of singletons `{a}` (`a ∈ A`) is
locally finite in the Euclidean topology (equivalently, every closed ball meets `A` in a finite
set). -/
def IsLocallyFinite (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  LocallyFinite fun a : A ↦ ({a.1} : Set (EuclideanSpace ℝ (Fin d)))

/-- Local finiteness of `A ⊆ ℝ^d` holds iff every closed ball intersects `A` in a finite set. -/
theorem isLocallyFinite_iff_forall_closedBall_finite {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsLocallyFinite A ↔ ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      (A ∩ Metric.closedBall x r).Finite := by
  constructor
  · intro hA x r
    have hfin : {a : A | (({a.1} : Set _) ∩ Metric.closedBall x r).Nonempty}.Finite :=
      hA.finite_nonempty_inter_compact (isCompact_closedBall x r)
    have himg : (Subtype.val '' {a : A | (({a.1} : Set _) ∩ Metric.closedBall x r).Nonempty}) =
        A ∩ Metric.closedBall x r := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.inter_nonempty, Set.mem_singleton_iff,
        exists_eq_left, Set.mem_inter_iff]
      exact ⟨fun ⟨a, ha, hya⟩ ↦ hya ▸ ⟨a.2, ha⟩, fun ⟨hyA, hyB⟩ ↦ ⟨⟨y, hyA⟩, hyB, rfl⟩⟩
    rw [← himg]
    exact hfin.image Subtype.val
  · intro h x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    have hsub : {a : A | (({a.1} : Set _) ∩ Metric.ball x 1).Nonempty} ⊆
        Subtype.val ⁻¹' (A ∩ Metric.closedBall x 1) := by
      rintro ⟨a, haA⟩ ⟨y, rfl, hyB⟩
      exact ⟨haA, Metric.ball_subset_closedBall hyB⟩
    exact ((h x 1).preimage Subtype.val_injective.injOn).subset hsub

/-- Every finite set in `ℝ^d` is locally finite. -/
theorem IsLocallyFinite.of_finite {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Finite) :
    IsLocallyFinite A :=
  isLocallyFinite_iff_forall_closedBall_finite.mpr fun _ _ ↦ hA.subset Set.inter_subset_left

/-- Every `Finset` in `ℝ^d` is locally finite. -/
theorem isLocallyFinite_finset (A : Finset (EuclideanSpace ℝ (Fin d))) :
    IsLocallyFinite (A : Set (EuclideanSpace ℝ (Fin d))) :=
  IsLocallyFinite.of_finite A.finite_toSet

/-- Local finiteness is inherited by subsets. -/
theorem IsLocallyFinite.subset {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsLocallyFinite B) (hAB : A ⊆ B) : IsLocallyFinite A :=
  isLocallyFinite_iff_forall_closedBall_finite.mpr fun x r ↦
    (isLocallyFinite_iff_forall_closedBall_finite.mp hB x r).subset
      (Set.inter_subset_inter_left _ hAB)

/-- If `A ⊆ ℝ^d` is locally finite, every subset of `A` lying in a closed ball is finite. -/
theorem IsLocallyFinite.finite_of_subset_closedBall {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinite A) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (A ∩ Metric.closedBall x r).Finite :=
  isLocallyFinite_iff_forall_closedBall_finite.mp hA x r

/-- General position for `A ⊆ ℝ^d` (Section 2): every subset of cardinality at most `d + 1` is
affinely independent (no `j + 2` points in a `j`-flat for `j < d`), and no `d + 2` points lie on
a common sphere (`EuclideanSpace.InSphericalGeneralPosition`). -/
def InGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ B : Finset (EuclideanSpace ℝ (Fin d)),
      (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ A → B.card ≤ d + 1 →
        AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d))) ∧
    EuclideanSpace.InSphericalGeneralPosition A

/-- Characterization of `InGeneralPosition`. -/
theorem inGeneralPosition_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    InGeneralPosition A ↔
      (∀ B : Finset (EuclideanSpace ℝ (Fin d)),
          (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ A → B.card ≤ d + 1 →
            AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d))) ∧
        EuclideanSpace.InSphericalGeneralPosition A :=
  Iff.rfl

/-- Every subset of size at most `d + 1` of a set in general position is affinely independent. -/
theorem InGeneralPosition.affineIndependent {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : InGeneralPosition A) {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBA : (B : Set _) ⊆ A) (hcard : B.card ≤ d + 1) :
    AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) :=
  hA.1 B hBA hcard

/-- Spherical general position from `InGeneralPosition`. -/
theorem InGeneralPosition.spherical {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : InGeneralPosition A) : EuclideanSpace.InSphericalGeneralPosition A :=
  hA.2

/-- Affine general position from `InGeneralPosition`. -/
theorem InGeneralPosition.affine {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : InGeneralPosition A) : EuclideanSpace.InAffineGeneralPosition A :=
  (EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent A).mpr
    fun T hTA hcard ↦ hA.1 T hTA (le_of_eq hcard)

/-- Bridge to `PaperLib`'s `EuclideanSpace.InCrescentGeneralPosition`. -/
theorem InGeneralPosition.toCrescentGeneralPosition {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : InGeneralPosition A) : EuclideanSpace.InCrescentGeneralPosition A :=
  EuclideanSpace.inCrescentGeneralPosition_iff.mpr ⟨hA.affine, hA.spherical⟩

/-- For sets containing at least `d + 1` points, `InGeneralPosition` coincides with
`EuclideanSpace.InCrescentGeneralPosition`. -/
theorem inGeneralPosition_iff_inCrescentGeneralPosition {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAcard : (d + 1 : ℕ∞) ≤ A.encard) :
    InGeneralPosition A ↔ EuclideanSpace.InCrescentGeneralPosition A := by
  refine ⟨InGeneralPosition.toCrescentGeneralPosition, fun hC ↦ ?_⟩
  rw [EuclideanSpace.inCrescentGeneralPosition_iff] at hC
  refine ⟨fun B hBA hBcard ↦ ?_, hC.2⟩
  classical
  let Bs : Set (EuclideanSpace ℝ (Fin d)) := B
  have hex : ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set _) ⊆ A \ Bs ∧ S.card = d + 1 - B.card := by
    by_cases hfin : A.Finite
    · have hBAfin : B ⊆ hfin.toFinset := fun x hx ↦ hfin.mem_toFinset.mpr (hBA hx)
      have hAcard' : d + 1 ≤ hfin.toFinset.card := by
        rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        exact hAcard
      have hle : d + 1 - B.card ≤ (hfin.toFinset \ B).card := by
        rw [Finset.card_sdiff_of_subset hBAfin]
        omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
      refine ⟨S, fun x hx ↦ ?_, hScard⟩
      have hx' := Finset.mem_sdiff.mp (hSsub hx)
      exact ⟨hfin.mem_toFinset.mp hx'.1, hx'.2⟩
    · exact Set.Infinite.exists_subset_card_eq (Set.Infinite.sdiff hfin B.finite_toSet)
        (d + 1 - B.card)
  obtain ⟨S, hSA, hScard⟩ := hex
  have hdisj : Disjoint B S := by
    rw [Finset.disjoint_left]
    intro x hxB hxS
    exact (hSA hxS).2 hxB
  let T : Finset (EuclideanSpace ℝ (Fin d)) := B ∪ S
  have hTA : (T : Set _) ⊆ A := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    exact hx.elim (fun h ↦ hBA h) (fun h ↦ (hSA h).1)
  have hTcard : T.card = d + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hScard]
    omega
  have hTind : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent A).mp hC.1 T hTA hTcard
  let emb : B → T := fun x ↦ ⟨x.1, Finset.mem_union_left S x.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (fun z : T ↦ z.1) h)
  exact hTind.comp_embedding ⟨emb, hemb⟩

/-- General position is inherited by subsets. -/
theorem InGeneralPosition.subset {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : InGeneralPosition B) (hAB : A ⊆ B) : InGeneralPosition A :=
  ⟨fun T hTA hcard ↦ hB.1 T (hTA.trans hAB) hcard, hB.2.subset hAB⟩

end PointSets

/-! ### 2. Order-$k$ Voronoi Domains -/

section OrderVoronoi

variable {d : ℕ}

/-- The closed order-`k` Voronoi domain `dom(Q)` of `Q ⊆ A` (Section 2, `main.tex:314-316`):
points `x ∈ ℝ^d` whose closest points in `A` include `Q`. -/
def orderVoronoiDomain (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ q ∈ Q, ∀ a ∈ A, a ∉ Q → dist x q ≤ dist x a}

/-- The strict (open) order-`k` Voronoi domain of `Q ⊆ A`. -/
def openOrderVoronoiDomain (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ q ∈ Q, ∀ a ∈ A, a ∉ Q → dist x q < dist x a}

/-- The order-`k` Voronoi tessellation `Vor_k(A)` (Section 2, `main.tex:318-319`). -/
def orderVoronoiTessellation (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {D | ∃ Q : Finset (EuclideanSpace ℝ (Fin d)),
    (Q : Set _) ⊆ A ∧ Q.card = k ∧ D = orderVoronoiDomain A Q}

/-- Membership characterization for `orderVoronoiDomain`. -/
theorem mem_orderVoronoiDomain_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ orderVoronoiDomain A Q ↔ ∀ q ∈ Q, ∀ a ∈ A, a ∉ Q → dist x q ≤ dist x a :=
  Iff.rfl

/-- Membership characterization for `openOrderVoronoiDomain`. -/
theorem mem_openOrderVoronoiDomain_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openOrderVoronoiDomain A Q ↔ ∀ q ∈ Q, ∀ a ∈ A, a ∉ Q → dist x q < dist x a :=
  Iff.rfl

/-- The open order-`k` Voronoi domain is contained in the closed order-`k` Voronoi domain. -/
theorem openOrderVoronoiDomain_subset_orderVoronoiDomain (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    openOrderVoronoiDomain A Q ⊆ orderVoronoiDomain A Q :=
  fun _ hx q hq a ha haQ ↦ le_of_lt (hx q hq a ha haQ)

/-- Every closed order-`k` Voronoi domain is closed in `ℝ^d`. -/
theorem isClosed_orderVoronoiDomain (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    IsClosed (orderVoronoiDomain A Q) := by
  have heq : orderVoronoiDomain A Q =
      ⋂ q ∈ Q, ⋂ a ∈ A, ⋂ (_ : a ∉ Q), {x | dist x q ≤ dist x a} := by
    ext x
    simp only [mem_orderVoronoiDomain_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun q _ ↦ isClosed_biInter fun a _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Every closed order-`k` Voronoi domain is convex in `ℝ^d`. -/
theorem convex_orderVoronoiDomain (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (orderVoronoiDomain A Q) := by
  have hbis : ∀ q a : EuclideanSpace ℝ (Fin d),
      {x : EuclideanSpace ℝ (Fin d) | dist x q ≤ dist x a} =
        {x | ⟪x, (2 : ℝ) • (a - q)⟫ ≤ ‖a‖ ^ 2 - ‖q‖ ^ 2} := by
    intro q a
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_right]
    constructor <;> intro h <;> linarith
  have heq : orderVoronoiDomain A Q =
      ⋂ q ∈ Q, ⋂ a ∈ A, ⋂ (_ : a ∉ Q), {x | dist x q ≤ dist x a} := by
    ext x
    simp only [mem_orderVoronoiDomain_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine convex_iInter fun q ↦ convex_iInter fun _ ↦ convex_iInter fun a ↦
    convex_iInter fun _ ↦ convex_iInter fun _ ↦ ?_
  rw [hbis q a]
  exact convex_halfSpace_le (f := fun x ↦ ⟪x, (2 : ℝ) • (a - q)⟫)
    ⟨fun x y ↦ inner_add_left x y _, fun r x ↦ real_inner_smul_left x _ r⟩ _

end OrderVoronoi

/-! ### 3. Rhomboids, Rhomboid Tiling, and Order-$k$ Delaunay Mosaics -/

section Rhomboids

variable {d : ℕ}

/-- A Euclidean sphere `S` (with `0 ≤ S.radius`) *strictly realizes* the partition
`(aIn, aOn, A \ (aIn ∪ aOn))` of `A` (Section 2, `main.tex:345-350`). -/
def IsRealizingSphere (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 ≤ S.radius ∧
    ∀ a ∈ A, (dist a S.center < S.radius ↔ a ∈ aIn) ∧ (dist a S.center = S.radius ↔ a ∈ aOn)

/-- Existence of a Euclidean sphere strictly realizing `(aIn, aOn, A \ (aIn ∪ aOn))`. -/
def IsRealizedBySphere (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)), IsRealizingSphere A aIn aOn S

/-- Characterization of `IsRealizingSphere`. -/
theorem isRealizingSphere_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))} :
    IsRealizingSphere A aIn aOn S ↔
      0 ≤ S.radius ∧
        ∀ a ∈ A, (dist a S.center < S.radius ↔ a ∈ aIn) ∧
          (dist a S.center = S.radius ↔ a ∈ aOn) :=
  Iff.rfl

/-- Characterization of `IsRealizedBySphere`. -/
theorem isRealizedBySphere_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} :
    IsRealizedBySphere A aIn aOn ↔
      ∃ S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)), IsRealizingSphere A aIn aOn S :=
  Iff.rfl

/-- A point in `A \ (aIn ∪ aOn)` lies strictly outside any realizing sphere. -/
theorem IsRealizingSphere.dist_gt_of_not_mem {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hS : IsRealizingSphere A aIn aOn S) {a : EuclideanSpace ℝ (Fin d)}
    (haA : a ∈ A) (haIn : a ∉ aIn) (haOn : a ∉ aOn) :
    S.radius < dist a S.center := by
  have h := hS.2 a haA
  have hnotlt : ¬ dist a S.center < S.radius := fun hlt ↦ haIn (h.1.mp hlt)
  have hnoteq : dist a S.center ≠ S.radius := fun heq ↦ haOn (h.2.mp heq)
  exact lt_of_le_of_ne (le_of_not_gt hnotlt) hnoteq.symm

/-- A rhomboid `ρ ∈ Rho(A)` in the rhomboid tiling of `A ⊆ ℝ^d` (Section 2, `main.tex:345-372`),
represented by its finite interior set `aIn` and boundary set `aOn` together with sphere
realizability. The exterior set is `A \ (aIn ∪ aOn)`. -/
@[ext]
structure Rhomboid (A : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Points of `A` lying strictly inside a realizing sphere (`A_in(ρ)`). -/
  aIn : Finset (EuclideanSpace ℝ (Fin d))
  /-- Points of `A` lying on a realizing sphere (`A_on(ρ)`). -/
  aOn : Finset (EuclideanSpace ℝ (Fin d))
  /-- `aIn` is a subset of `A`. -/
  aIn_subset : (aIn : Set (EuclideanSpace ℝ (Fin d))) ⊆ A
  /-- `aOn` is a subset of `A`. -/
  aOn_subset : (aOn : Set (EuclideanSpace ℝ (Fin d))) ⊆ A
  /-- `aIn` and `aOn` are disjoint. -/
  disjoint_in_on : Disjoint aIn aOn
  /-- There exists a Euclidean sphere strictly realizing `(aIn, aOn)`. -/
  realized : IsRealizedBySphere A aIn aOn

/-- The exterior set `A_out(ρ) = A \ (A_in(ρ) ∪ A_on(ρ))` of a rhomboid `ρ`. -/
def Rhomboid.aOut {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  A \ ((ρ.aIn : Set _) ∪ (ρ.aOn : Set _))

/-- Membership characterization for `Rhomboid.aOut`. -/
theorem Rhomboid.mem_aOut_iff {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ ρ.aOut ↔ a ∈ A ∧ a ∉ ρ.aIn ∧ a ∉ ρ.aOn := by
  simp only [Rhomboid.aOut, Set.mem_sdiff, Set.mem_union, Finset.mem_coe, not_or]

/-- Combinatorial dimension `#A_on(ρ)` of a rhomboid `ρ` (`main.tex:1073`). -/
def Rhomboid.dim {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) : ℕ :=
  ρ.aOn.card

/-- Equation for `Rhomboid.dim`. -/
theorem Rhomboid.dim_eq {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    ρ.dim = ρ.aOn.card := by
  rfl

/-- The anchor vertex `A_in(ρ)` of a rhomboid `ρ` (`main.tex:369`). -/
def Rhomboid.anchor {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  ρ.aIn

/-- Equation for `Rhomboid.anchor`. -/
theorem Rhomboid.anchor_eq {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    ρ.anchor = ρ.aIn := by
  rfl

/-- The combinatorial vertex set `V(ρ) = { Q | A_in(ρ) ⊆ Q ⊆ A_in(ρ) ∪ A_on(ρ) }`
(Section 2, Equation (1), `main.tex:358`). -/
noncomputable def Rhomboid.vertices {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact ρ.aOn.powerset.image (ρ.aIn ∪ ·)

/-- Membership in `ρ.vertices` matches Equation (1): `A_in(ρ) ⊆ Q ⊆ A_in(ρ) ∪ A_on(ρ)`. -/
theorem Rhomboid.mem_vertices_iff {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    Q ∈ ρ.vertices ↔ ρ.aIn ⊆ Q ∧ Q ⊆ ρ.aIn ∪ ρ.aOn := by
  classical
  simp only [Rhomboid.vertices, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨Finset.subset_union_left, Finset.union_subset_union_right hR⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Q \ ρ.aIn, ?_, Finset.union_sdiff_of_subset h1⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases Finset.mem_union.mp (h2 hx.1) with hIn | hOn
    · exact absurd hIn hx.2
    · exact hOn

/-- Combinatorial face relation `ρ' ≤ ρ`: `ρ'` is a face of `ρ` iff
`A_in(ρ) ⊆ A_in(ρ')` and `A_in(ρ') ∪ A_on(ρ') ⊆ A_in(ρ) ∪ A_on(ρ)`. -/
def Rhomboid.IsFace {A : Set (EuclideanSpace ℝ (Fin d))} (ρ' ρ : Rhomboid A) : Prop :=
  ρ.aIn ⊆ ρ'.aIn ∧ ρ'.aIn ∪ ρ'.aOn ⊆ ρ.aIn ∪ ρ.aOn

/-- Characterization of `Rhomboid.IsFace`. -/
theorem Rhomboid.isFace_iff {A : Set (EuclideanSpace ℝ (Fin d))} {ρ' ρ : Rhomboid A} :
    ρ'.IsFace ρ ↔ ρ.aIn ⊆ ρ'.aIn ∧ ρ'.aIn ∪ ρ'.aOn ⊆ ρ.aIn ∪ ρ.aOn :=
  Iff.rfl

/-- `Rhomboid.IsFace` is reflexive. -/
theorem Rhomboid.IsFace.refl {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    ρ.IsFace ρ :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

/-- `Rhomboid.IsFace` is transitive. -/
theorem Rhomboid.IsFace.trans {A : Set (EuclideanSpace ℝ (Fin d))} {ρ₁ ρ₂ ρ₃ : Rhomboid A}
    (h12 : ρ₁.IsFace ρ₂) (h23 : ρ₂.IsFace ρ₃) : ρ₁.IsFace ρ₃ :=
  ⟨h23.1.trans h12.1, h12.2.trans h23.2⟩

/-- `Rhomboid.IsFace` is antisymmetric. -/
theorem Rhomboid.IsFace.antisymm {A : Set (EuclideanSpace ℝ (Fin d))} {ρ₁ ρ₂ : Rhomboid A}
    (h12 : ρ₁.IsFace ρ₂) (h21 : ρ₂.IsFace ρ₁) : ρ₁ = ρ₂ := by
  have haIn : ρ₁.aIn = ρ₂.aIn := Finset.Subset.antisymm h21.1 h12.1
  have hunion : ρ₁.aIn ∪ ρ₁.aOn = ρ₂.aIn ∪ ρ₂.aOn := Finset.Subset.antisymm h12.2 h21.2
  have haOn : ρ₁.aOn = ρ₂.aOn := by
    ext x
    have h1 : x ∈ ρ₁.aOn ↔ x ∈ ρ₁.aIn ∪ ρ₁.aOn ∧ x ∉ ρ₁.aIn := by
      rw [Finset.mem_union]
      exact ⟨fun hx ↦ ⟨Or.inr hx, fun hIn ↦ Finset.disjoint_left.mp ρ₁.disjoint_in_on hIn hx⟩,
        fun ⟨hU, hn⟩ ↦ hU.resolve_left hn⟩
    have h2 : x ∈ ρ₂.aOn ↔ x ∈ ρ₂.aIn ∪ ρ₂.aOn ∧ x ∉ ρ₂.aIn := by
      rw [Finset.mem_union]
      exact ⟨fun hx ↦ ⟨Or.inr hx, fun hIn ↦ Finset.disjoint_left.mp ρ₂.disjoint_in_on hIn hx⟩,
        fun ⟨hU, hn⟩ ↦ hU.resolve_left hn⟩
    rw [h1, h2, hunion, haIn]
  exact Rhomboid.ext haIn haOn

/-- `ρ'` is a face of `ρ` iff `A_in(ρ) ⊆ A_in(ρ')` and `A_out(ρ) ⊆ A_out(ρ')`. -/
theorem Rhomboid.isFace_iff_aIn_aOut {A : Set (EuclideanSpace ℝ (Fin d))} {ρ' ρ : Rhomboid A} :
    ρ'.IsFace ρ ↔ ρ.aIn ⊆ ρ'.aIn ∧ ρ.aOut ⊆ ρ'.aOut := by
  constructor
  · rintro ⟨hIn, hU⟩
    refine ⟨hIn, fun a ha ↦ ⟨ha.1, fun hmem ↦ ha.2 ?_⟩⟩
    have : a ∈ ρ'.aIn ∪ ρ'.aOn := by
      rw [Finset.mem_union]
      exact hmem
    have h2 := hU this
    rw [Finset.mem_union] at h2
    exact h2
  · rintro ⟨hIn, hOut⟩
    refine ⟨hIn, fun a ha ↦ ?_⟩
    have haA : a ∈ A := by
      rw [Finset.mem_union] at ha
      exact ha.elim (fun h ↦ ρ'.aIn_subset h) (fun h ↦ ρ'.aOn_subset h)
    by_contra hnot
    have haOut : a ∈ ρ.aOut := ⟨haA, fun hU ↦ hnot (Finset.mem_union.mpr hU)⟩
    have haOut' := hOut haOut
    exact haOut'.2 (Finset.mem_union.mp ha)

/-- `ρ'` is a face of `ρ` iff `V(ρ') ⊆ V(ρ)`. -/
theorem Rhomboid.isFace_iff_vertices_subset {A : Set (EuclideanSpace ℝ (Fin d))}
    {ρ' ρ : Rhomboid A} :
    ρ'.IsFace ρ ↔ ρ'.vertices ⊆ ρ.vertices := by
  constructor
  · rintro ⟨hIn, hU⟩ Q hQ
    rw [Rhomboid.mem_vertices_iff] at hQ ⊢
    exact ⟨hIn.trans hQ.1, hQ.2.trans hU⟩
  · intro hV
    have h1 : ρ'.aIn ∈ ρ.vertices :=
      hV (Rhomboid.mem_vertices_iff.mpr ⟨Finset.Subset.rfl, Finset.subset_union_left⟩)
    have h2 : ρ'.aIn ∪ ρ'.aOn ∈ ρ.vertices :=
      hV (Rhomboid.mem_vertices_iff.mpr ⟨Finset.subset_union_left, Finset.Subset.rfl⟩)
    exact ⟨(Rhomboid.mem_vertices_iff.mp h1).1, (Rhomboid.mem_vertices_iff.mp h2).2⟩

/-- Point embedding `y_a = (a, -1) ∈ ℝ^d × ℝ` for the rhomboid tiling (`main.tex:362`). -/
def rhomboidEmbedPt (a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (a, -1)

/-- First coordinate of `rhomboidEmbedPt a` is `a`. -/
@[simp]
theorem rhomboidEmbedPt_fst (a : EuclideanSpace ℝ (Fin d)) :
    (rhomboidEmbedPt a).1 = a := by
  rfl

/-- Second coordinate of `rhomboidEmbedPt a` is `-1`. -/
@[simp]
theorem rhomboidEmbedPt_snd (a : EuclideanSpace ℝ (Fin d)) :
    (rhomboidEmbedPt a).2 = -1 := by
  rfl

/-- Vertex embedding `y_Q = ∑_{q ∈ Q} y_q ∈ ℝ^d × ℝ` (`main.tex:364`). -/
def rhomboidEmbedVertex (Q : Finset (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) × ℝ :=
  ∑ q ∈ Q, rhomboidEmbedPt q

/-- Sum formula for `rhomboidEmbedVertex`. -/
theorem rhomboidEmbedVertex_eq_sum (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    rhomboidEmbedVertex Q = ∑ q ∈ Q, rhomboidEmbedPt q := by
  rfl

/-- Insertion law for `rhomboidEmbedVertex`. -/
theorem rhomboidEmbedVertex_insert [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {a : EuclideanSpace ℝ (Fin d)} {Q : Finset (EuclideanSpace ℝ (Fin d))} (ha : a ∉ Q) :
    rhomboidEmbedVertex (insert a Q) = rhomboidEmbedPt a + rhomboidEmbedVertex Q := by
  rw [rhomboidEmbedVertex_eq_sum, rhomboidEmbedVertex_eq_sum, Finset.sum_insert ha]

/-- Disjoint union law for `rhomboidEmbedVertex`. -/
theorem rhomboidEmbedVertex_union [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : Disjoint Q₁ Q₂) :
    rhomboidEmbedVertex (Q₁ ∪ Q₂) = rhomboidEmbedVertex Q₁ + rhomboidEmbedVertex Q₂ := by
  rw [rhomboidEmbedVertex_eq_sum, rhomboidEmbedVertex_eq_sum, rhomboidEmbedVertex_eq_sum,
    Finset.sum_union h]

/-- Difference law for `rhomboidEmbedVertex` on subsets. -/
theorem rhomboidEmbedVertex_sub_of_subset [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : Q₁ ⊆ Q₂) :
    rhomboidEmbedVertex Q₂ - rhomboidEmbedVertex Q₁ = ∑ a ∈ Q₂ \ Q₁, rhomboidEmbedPt a := by
  rw [rhomboidEmbedVertex_eq_sum, rhomboidEmbedVertex_eq_sum, ← Finset.sum_sdiff h,
    add_sub_cancel_right]

/-- First coordinate of `rhomboidEmbedVertex Q` is `∑ q ∈ Q, q`. -/
@[simp]
theorem rhomboidEmbedVertex_fst (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    (rhomboidEmbedVertex Q).1 = ∑ q ∈ Q, q := by
  simp [rhomboidEmbedVertex, rhomboidEmbedPt, Prod.fst_sum]

/-- Second (vertical) coordinate of `rhomboidEmbedVertex Q` is `-Q.card` (`main.tex:365`). -/
@[simp]
theorem rhomboidEmbedVertex_snd (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    (rhomboidEmbedVertex Q).2 = -(Q.card : ℝ) := by
  simp [rhomboidEmbedVertex, rhomboidEmbedPt, Prod.snd_sum]

/-- Geometric realization of a rhomboid `ρ` in `ℝ^d × ℝ` (`main.tex:367-368`). -/
noncomputable def Rhomboid.geom {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  convexHull ℝ (rhomboidEmbedVertex '' (ρ.vertices : Set (Finset (EuclideanSpace ℝ (Fin d)))))

/-- Characterization of `Rhomboid.geom` as a convex hull of embedded vertices. -/
theorem Rhomboid.geom_eq_convexHull {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    ρ.geom =
      convexHull ℝ
        (rhomboidEmbedVertex '' (ρ.vertices : Set (Finset (EuclideanSpace ℝ (Fin d))))) := by
  rfl

/-- Every geometric rhomboid `ρ.geom` is convex in `ℝ^d × ℝ`. -/
theorem Rhomboid.convex_geom {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) :
    Convex ℝ ρ.geom :=
  convex_convexHull ℝ _

/-- Horizontal hyperplane at depth `k` in `ℝ^d × ℝ`: `{(x, z) | z = -k}`. -/
def depthHyperplane (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | p.2 = -(k : ℝ)}

/-- Membership characterization for `depthHyperplane`. -/
theorem mem_depthHyperplane_iff {k : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ depthHyperplane d k ↔ p.2 = -(k : ℝ) :=
  Iff.rfl

/-- Combinatorial vertices of the depth-`k` slice of `ρ`: `{ Q ∈ V(ρ) | #Q = k }`. -/
noncomputable def Rhomboid.sliceVertices {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A)
    (k : ℕ) : Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact ρ.vertices.filter fun Q ↦ Q.card = k

/-- Membership in `ρ.sliceVertices k`. -/
theorem Rhomboid.mem_sliceVertices_iff {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A}
    {k : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    Q ∈ ρ.sliceVertices k ↔ ρ.aIn ⊆ Q ∧ Q ⊆ ρ.aIn ∪ ρ.aOn ∧ Q.card = k := by
  classical
  simp only [Rhomboid.sliceVertices, Finset.mem_filter, Rhomboid.mem_vertices_iff, and_assoc]

/-- Predicate that the depth-`k` slice of `ρ` is nonempty (`#A_in(ρ) ≤ k ≤ #A_in(ρ) + #A_on(ρ)`). -/
def Rhomboid.HasSlice {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) (k : ℕ) : Prop :=
  ρ.aIn.card ≤ k ∧ k ≤ ρ.aIn.card + ρ.aOn.card

/-- Characterization of `Rhomboid.HasSlice`. -/
theorem Rhomboid.hasSlice_iff {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A} {k : ℕ} :
    ρ.HasSlice k ↔ ρ.aIn.card ≤ k ∧ k ≤ ρ.aIn.card + ρ.aOn.card :=
  Iff.rfl

/-- Generation `g = k - #A_in(ρ)` of the depth-`k` slice of `ρ` (`main.tex:396, 494`). -/
def Rhomboid.generation {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) (k : ℕ) : ℕ :=
  k - ρ.aIn.card

/-- Equation for `Rhomboid.generation`. -/
theorem Rhomboid.generation_eq {A : Set (EuclideanSpace ℝ (Fin d))} (ρ : Rhomboid A) (k : ℕ) :
    ρ.generation k = k - ρ.aIn.card := by
  rfl

/-- A subset `Q ⊆ A` is a combinatorial vertex of `Del_k(A)` when `#Q = k` and `(Q, ∅)` is
strictly realized by a sphere (equivalently, `Q` is a depth-`k` `0`-rhomboid / chamber). -/
def IsOrderKVertex (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (Q : Set _) ⊆ A ∧ Q.card = k ∧ IsRealizedBySphere A Q ∅

/-- Characterization of `IsOrderKVertex`. -/
theorem isOrderKVertex_iff {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOrderKVertex A k Q ↔ (Q : Set _) ⊆ A ∧ Q.card = k ∧ IsRealizedBySphere A Q ∅ :=
  Iff.rfl

/-- A set of combinatorial vertices `V` is a cell of `Del_k(A)` when it is the depth-`k` slice
of some rhomboid `ρ ∈ Rho(A)`. -/
def IsOrderKCell (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (V : Finset (Finset (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ ρ : Rhomboid A, ρ.HasSlice k ∧ V = ρ.sliceVertices k

/-- Characterization of `IsOrderKCell`. -/
theorem isOrderKCell_iff {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))} :
    IsOrderKCell A k V ↔ ∃ ρ : Rhomboid A, ρ.HasSlice k ∧ V = ρ.sliceVertices k :=
  Iff.rfl

/-- A set of combinatorial vertices `V` is a generation-`g` `d`-cell of `Del_k(A)` when it is
the generation-`g` slice (`1 ≤ g ≤ d`) of a `(d + 1)`-dimensional rhomboid `ρ ∈ Rho(A)`. -/
def IsOrderKDCellOfGen (A : Set (EuclideanSpace ℝ (Fin d))) (k g : ℕ)
    (V : Finset (Finset (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ ρ : Rhomboid A, ρ.dim = d + 1 ∧ 1 ≤ g ∧ g ≤ d ∧ ρ.aIn.card + g = k ∧ V = ρ.sliceVertices k

/-- Characterization of `IsOrderKDCellOfGen`. -/
theorem isOrderKDCellOfGen_iff {A : Set (EuclideanSpace ℝ (Fin d))} {k g : ℕ}
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))} :
    IsOrderKDCellOfGen A k g V ↔
      ∃ ρ : Rhomboid A,
        ρ.dim = d + 1 ∧ 1 ≤ g ∧ g ≤ d ∧ ρ.aIn.card + g = k ∧ V = ρ.sliceVertices k :=
  Iff.rfl

/-- A `d`-cell of `Del_k(A)` is a generation-`g` `d`-cell for some `1 ≤ g ≤ d`. -/
def IsOrderKDCell (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (V : Finset (Finset (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ g : ℕ, IsOrderKDCellOfGen A k g V

/-- Characterization of `IsOrderKDCell`. -/
theorem isOrderKDCell_iff {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))} :
    IsOrderKDCell A k V ↔ ∃ g : ℕ, IsOrderKDCellOfGen A k g V :=
  Iff.rfl

/-- A first-generation `d`-cell of `Del_k(A)` (`g = 1`). -/
def IsFirstGenDCell (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (V : Finset (Finset (EuclideanSpace ℝ (Fin d)))) : Prop :=
  IsOrderKDCellOfGen A k 1 V

/-- Characterization of `IsFirstGenDCell`. -/
theorem isFirstGenDCell_iff {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {V : Finset (Finset (EuclideanSpace ℝ (Fin d)))} :
    IsFirstGenDCell A k V ↔ IsOrderKDCellOfGen A k 1 V :=
  Iff.rfl

end Rhomboids

/-! ### 4. Tangent Hyperplane Arrangement, Chambers, Bowls, and Lids -/

section Arrangement

variable {d : ℕ}

/-- Affine function `f_a(x) = 2 ⟨x, a⟩ - ‖a‖²` defining the tangent hyperplane to `z = ‖x‖²` at
`(a, ‖a‖²)` (Section 3.2, `main.tex:581-582`). -/
noncomputable def tangentAffine (a x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ⟪x, a⟫ - ‖a‖ ^ 2

/-- Formula for `tangentAffine`. -/
theorem tangentAffine_apply (a x : EuclideanSpace ℝ (Fin d)) :
    tangentAffine a x = 2 * ⟪x, a⟫ - ‖a‖ ^ 2 := by
  rfl

/-- Affine linearity of `tangentAffine` under convex/affine combinations. -/
theorem tangentAffine_add_smul (a x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    tangentAffine a (x + t • v) = tangentAffine a x + 2 * t * ⟪v, a⟫ := by
  rw [tangentAffine_apply, tangentAffine_apply, inner_add_left, real_inner_smul_left]
  ring

/-- Difference of `tangentAffine` at two points. -/
theorem tangentAffine_sub_tangentAffine (a b x : EuclideanSpace ℝ (Fin d)) :
    tangentAffine a x - tangentAffine b x = dist x b ^ 2 - dist x a ^ 2 := by
  rw [tangentAffine, tangentAffine, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real]
  ring

/-- Identity `f_a(x) = ‖x‖² - ‖x - a‖²` (`main.tex:582`). -/
theorem tangentAffine_eq_norm_sq_sub_dist_sq (a x : EuclideanSpace ℝ (Fin d)) :
    tangentAffine a x = ‖x‖ ^ 2 - dist x a ^ 2 := by
  rw [tangentAffine, dist_eq_norm, norm_sub_sq_real]
  ring

/-- `f_a(x) ≤ ‖x‖²` for all `a, x ∈ ℝ^d` (tangent hyperplane lies below the paraboloid). -/
theorem tangentAffine_le_norm_sq (a x : EuclideanSpace ℝ (Fin d)) :
    tangentAffine a x ≤ ‖x‖ ^ 2 := by
  rw [tangentAffine_eq_norm_sq_sub_dist_sq]
  linarith [sq_nonneg (dist x a)]

/-- Half-scaled affine function `f_a^{(1/2)}(x) = ⟨x, a⟩ - ‖a‖² / 2` tangent to `z = ‖x‖² / 2`
(Section 6 / `[EdOs18]` convention, `main.tex:1083, 1103`). -/
noncomputable def halfTangentAffine (a x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, a⟫ - ‖a‖ ^ 2 / 2

/-- Relation `halfTangentAffine a x = tangentAffine a x / 2`. -/
theorem halfTangentAffine_eq_div_two (a x : EuclideanSpace ℝ (Fin d)) :
    halfTangentAffine a x = tangentAffine a x / 2 := by
  rw [halfTangentAffine, tangentAffine]
  ring

/-- Closed cell of the tangent hyperplane arrangement `Arr(A)` for `(aIn, aOn)`
(Section 3.2, `main.tex:593-596`). -/
def arrCell (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | (∀ a ∈ aIn, p.2 ≤ tangentAffine a p.1) ∧
       (∀ a ∈ aOn, p.2 = tangentAffine a p.1) ∧
       (∀ a ∈ A, a ∉ aIn → a ∉ aOn → tangentAffine a p.1 ≤ p.2)}

/-- Relative-interior (strict) points of the arrangement cell for `(aIn, aOn)`. -/
def arrOpenCell (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | (∀ a ∈ aIn, p.2 < tangentAffine a p.1) ∧
       (∀ a ∈ aOn, p.2 = tangentAffine a p.1) ∧
       (∀ a ∈ A, a ∉ aIn → a ∉ aOn → tangentAffine a p.1 < p.2)}

/-- Closed cell of the half-scaled tangent hyperplane arrangement (`[EdOs18]` scaling). -/
def halfArrCell (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | (∀ a ∈ aIn, p.2 ≤ halfTangentAffine a p.1) ∧
       (∀ a ∈ aOn, p.2 = halfTangentAffine a p.1) ∧
       (∀ a ∈ A, a ∉ aIn → a ∉ aOn → halfTangentAffine a p.1 ≤ p.2)}

/-- Membership characterization for `arrCell`. -/
theorem mem_arrCell_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ arrCell A aIn aOn ↔
      (∀ a ∈ aIn, p.2 ≤ tangentAffine a p.1) ∧
      (∀ a ∈ aOn, p.2 = tangentAffine a p.1) ∧
      (∀ a ∈ A, a ∉ aIn → a ∉ aOn → tangentAffine a p.1 ≤ p.2) :=
  Iff.rfl

/-- Membership characterization for `arrOpenCell`. -/
theorem mem_arrOpenCell_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ arrOpenCell A aIn aOn ↔
      (∀ a ∈ aIn, p.2 < tangentAffine a p.1) ∧
      (∀ a ∈ aOn, p.2 = tangentAffine a p.1) ∧
      (∀ a ∈ A, a ∉ aIn → a ∉ aOn → tangentAffine a p.1 < p.2) :=
  Iff.rfl

/-- Membership characterization for `halfArrCell`. -/
theorem mem_halfArrCell_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ halfArrCell A aIn aOn ↔
      (∀ a ∈ aIn, p.2 ≤ halfTangentAffine a p.1) ∧
      (∀ a ∈ aOn, p.2 = halfTangentAffine a p.1) ∧
      (∀ a ∈ A, a ∉ aIn → a ∉ aOn → halfTangentAffine a p.1 ≤ p.2) :=
  Iff.rfl

/-- Strict arrangement cell points belong to the closed arrangement cell. -/
theorem arrOpenCell_subset_arrCell (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) :
    arrOpenCell A aIn aOn ⊆ arrCell A aIn aOn :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨fun a ha ↦ le_of_lt (h1 a ha), h2, fun a ha h1' h2' ↦
    le_of_lt (h3 a ha h1' h2')⟩

/-- Scaling isomorphism between `arrCell` and `halfArrCell`. -/
theorem mem_halfArrCell_iff_mem_arrCell {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {z : ℝ} :
    (x, z) ∈ halfArrCell A aIn aOn ↔ (x, 2 * z) ∈ arrCell A aIn aOn := by
  simp only [mem_halfArrCell_iff, mem_arrCell_iff, halfTangentAffine_eq_div_two]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩
  · intro a ha; linarith [h1 a ha]
  · intro a ha; linarith [h2 a ha]
  · intro a ha h1' h2'; linarith [h3 a ha h1' h2']
  · intro a ha; linarith [h1 a ha]
  · intro a ha; linarith [h2 a ha]
  · intro a ha h1' h2'; linarith [h3 a ha h1' h2']

/-- Every closed arrangement cell is closed in `ℝ^d × ℝ`. -/
theorem isClosed_arrCell (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) :
    IsClosed (arrCell A aIn aOn) := by
  have hcont : ∀ a : EuclideanSpace ℝ (Fin d),
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ tangentAffine a p.1) := fun a ↦ by
    unfold tangentAffine
    fun_prop
  have heq : arrCell A aIn aOn =
      (⋂ a ∈ aIn, {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 ≤ tangentAffine a p.1}) ∩
      (⋂ a ∈ aOn, {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 = tangentAffine a p.1}) ∩
      (⋂ a ∈ A, ⋂ (_ : a ∉ aIn), ⋂ (_ : a ∉ aOn),
        {p : EuclideanSpace ℝ (Fin d) × ℝ | tangentAffine a p.1 ≤ p.2}) := by
    ext p
    simp only [mem_arrCell_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((isClosed_biInter fun a _ ↦ isClosed_le continuous_snd (hcont a)).inter
    (isClosed_biInter fun a _ ↦ isClosed_eq continuous_snd (hcont a))).inter
    (isClosed_biInter fun a _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (hcont a) continuous_snd)

/-- Every closed arrangement cell is convex in `ℝ^d × ℝ`. -/
theorem convex_arrCell (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (arrCell A aIn aOn) := by
  have hlin : ∀ a : EuclideanSpace ℝ (Fin d),
      IsLinearMap ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 - 2 * ⟪p.1, a⟫) := fun a ↦
    ⟨fun p q ↦ by simp only [Prod.snd_add, Prod.fst_add, inner_add_left]; ring,
     fun r p ↦ by simp only [Prod.smul_snd, Prod.smul_fst, real_inner_smul_left, smul_eq_mul]; ring⟩
  have heq : arrCell A aIn aOn =
      (⋂ a ∈ aIn, {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 - 2 * ⟪p.1, a⟫ ≤ -‖a‖ ^ 2}) ∩
      (⋂ a ∈ aOn, {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 - 2 * ⟪p.1, a⟫ = -‖a‖ ^ 2}) ∩
      (⋂ a ∈ A, ⋂ (_ : a ∉ aIn), ⋂ (_ : a ∉ aOn),
        {p : EuclideanSpace ℝ (Fin d) × ℝ | -‖a‖ ^ 2 ≤ p.2 - 2 * ⟪p.1, a⟫}) := by
    ext p
    simp only [mem_arrCell_iff, tangentAffine, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩
    · intro a ha; linarith [h1 a ha]
    · intro a ha; linarith [h2 a ha]
    · intro a ha h1' h2'; linarith [h3 a ha h1' h2']
    · intro a ha; linarith [h1 a ha]
    · intro a ha; linarith [h2 a ha]
    · intro a ha h1' h2'; linarith [h3 a ha h1' h2']
  rw [heq]
  refine ((convex_iInter fun a ↦ convex_iInter fun _ ↦ convex_halfSpace_le (hlin a) _).inter
    (convex_iInter fun a ↦ convex_iInter fun _ ↦ convex_hyperplane (hlin a) _)).inter
    (convex_iInter fun a ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
      convex_halfSpace_ge (hlin a) _)

/-- A chamber of `Arr(A)` is a top-dimensional cell (`A_on = ∅`) with nonempty interior
(`main.tex:600-603`). Its depth is `Q.card`. -/
def IsChamber (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (Q : Set _) ⊆ A ∧ (arrOpenCell A Q ∅).Nonempty

/-- Characterization of `IsChamber`. -/
theorem isChamber_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsChamber A Q ↔ (Q : Set _) ⊆ A ∧ (arrOpenCell A Q ∅).Nonempty :=
  Iff.rfl

/-- Hyperplane `H_a` (`a ∈ Q`) contains an *upper facet* of chamber `Q` (`main.tex:612-616`). -/
def IsUpperFacet (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) : Prop :=
  have := Classical.decEq (EuclideanSpace ℝ (Fin d))
  a ∈ Q ∧ (arrOpenCell A (Q.erase a) {a}).Nonempty

/-- Characterization of `IsUpperFacet`. -/
theorem isUpperFacet_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] :
    IsUpperFacet A Q a ↔ a ∈ Q ∧ (arrOpenCell A (Q.erase a) {a}).Nonempty := by
  unfold IsUpperFacet
  congr!

/-- Hyperplane `H_b` (`b ∈ A \ Q`) contains a *lower facet* of chamber `Q`. -/
def IsLowerFacet (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d)) : Prop :=
  b ∈ A ∧ b ∉ Q ∧ (arrOpenCell A Q {b}).Nonempty

/-- Characterization of `IsLowerFacet`. -/
theorem isLowerFacet_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} {b : EuclideanSpace ℝ (Fin d)} :
    IsLowerFacet A Q b ↔ b ∈ A ∧ b ∉ Q ∧ (arrOpenCell A Q {b}).Nonempty :=
  Iff.rfl

/-- Hyperplane `H_a` is the *lid* of chamber `Q` iff `Q` is a chamber whose unique upper facet
lies on `H_a` (Section 3.2, `main.tex:612-616`). -/
def IsLid (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsChamber A Q ∧ IsUpperFacet A Q a ∧ ∀ q, IsUpperFacet A Q q → q = a

/-- Characterization of `IsLid`. -/
theorem isLid_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} :
    IsLid A Q a ↔ IsChamber A Q ∧ IsUpperFacet A Q a ∧ ∀ q, IsUpperFacet A Q q → q = a :=
  Iff.rfl

/-- Chamber `Q` is a *bowl* iff it has a lid (`main.tex:612-616`). -/
def IsBowl (A : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ a, IsLid A Q a

/-- Characterization of `IsBowl`. -/
theorem isBowl_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Finset (EuclideanSpace ℝ (Fin d))} :
    IsBowl A Q ↔ ∃ a, IsLid A Q a :=
  Iff.rfl

end Arrangement

/-! ### 5. Weighted Points and Power Distance (Aurenhammer Lifting & Algorithm 1) -/

section WeightedPoints

variable {d : ℕ}

/-- Barycenter `loc(Q) = (1 / #Q) ∑_{a ∈ Q} a` (`main.tex:453, 723`). -/
noncomputable def barycenter (Q : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ((Q.card : ℝ)⁻¹) • ∑ a ∈ Q, a

/-- Scaling the barycenter by `#Q` recovers the vertex sum `∑ a ∈ Q, a` (`main.tex:385`). -/
theorem card_smul_barycenter {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q.Nonempty) :
    (Q.card : ℝ) • barycenter Q = ∑ a ∈ Q, a := by
  have hne : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hQ).ne'
  rw [barycenter, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Weight `wt(Q) = ‖loc(Q)‖² - (1 / #Q) ∑_{a ∈ Q} ‖a‖²` (Algorithm 1, `main.tex:724`). -/
noncomputable def barycenterWeight (Q : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ‖barycenter Q‖ ^ 2 - ((Q.card : ℝ)⁻¹) * ∑ a ∈ Q, ‖a‖ ^ 2

/-- Laguerre power distance `dist(x, s)² - w` of `x` from weighted point `(s, w)`. -/
noncomputable def powerDist (s : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dist x s ^ 2 - w

/-- Formula for `powerDist`. -/
theorem powerDist_eq (s : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    powerDist s w x = dist x s ^ 2 - w := by
  rfl

/-- Aurenhammer's power-distance identity: for nonempty `Q`, the Laguerre power distance from
`x` to `(barycenter Q, barycenterWeight Q)` equals the average squared distance to `Q`. -/
theorem powerDist_barycenter_eq {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : Q.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    powerDist (barycenter Q) (barycenterWeight Q) x =
      ((Q.card : ℝ)⁻¹) * ∑ a ∈ Q, dist x a ^ 2 := by
  have hne : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hQ).ne'
  rw [powerDist_eq, barycenterWeight, dist_eq_norm, norm_sub_sq_real]
  have hinner : ⟪x, barycenter Q⟫ = ((Q.card : ℝ)⁻¹) * ∑ a ∈ Q, ⟪x, a⟫ := by
    rw [barycenter, real_inner_smul_right, inner_sum]
  rw [hinner]
  have hsum : ∑ a ∈ Q, dist x a ^ 2 =
      (Q.card : ℝ) * ‖x‖ ^ 2 - 2 * (∑ a ∈ Q, ⟪x, a⟫) + ∑ a ∈ Q, ‖a‖ ^ 2 := by
    have hterm : ∀ a : EuclideanSpace ℝ (Fin d),
        dist x a ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, a⟫ + ‖a‖ ^ 2 := fun a ↦ by
      rw [dist_eq_norm, norm_sub_sq_real]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hsum]
  field_simp [hne]
  ring

/-- Closed Laguerre / weighted Voronoi cell of index `i` for weighted points `(loc, wt)`. -/
def weightedVoronoiCell {ι : Type*} (loc : ι → EuclideanSpace ℝ (Fin d)) (wt : ι → ℝ)
    (i : ι) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, powerDist (loc i) (wt i) x ≤ powerDist (loc j) (wt j) x}

/-- Membership characterization for `weightedVoronoiCell`. -/
theorem mem_weightedVoronoiCell_iff {ι : Type*} {loc : ι → EuclideanSpace ℝ (Fin d)}
    {wt : ι → ℝ} {i : ι} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ weightedVoronoiCell loc wt i ↔
      ∀ j, powerDist (loc i) (wt i) x ≤ powerDist (loc j) (wt j) x :=
  Iff.rfl

end WeightedPoints

/-! ### 6. Order-$k$ Alpha Shapes, Constrained Spheres, and Circumspheres -/

section AlphaShapes

variable {d : ℕ}

/-- A sphere `S` (with `0 ≤ S.radius`) is *constrained* by `(aIn, aOn)` in `A` if it encloses
`aIn`, passes through `aOn`, and has no point of `A \ (aIn ∪ aOn)` strictly inside
(Section 6, `main.tex:1092-1093`). -/
def IsConstrainedSphere (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 ≤ S.radius ∧
    (∀ a ∈ aIn, dist a S.center ≤ S.radius) ∧
    (∀ a ∈ aOn, dist a S.center = S.radius) ∧
    (∀ a ∈ A, a ∉ aIn → a ∉ aOn → S.radius ≤ dist a S.center)

/-- Characterization of `IsConstrainedSphere`. -/
theorem isConstrainedSphere_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))} :
    IsConstrainedSphere A aIn aOn S ↔
      0 ≤ S.radius ∧
        (∀ a ∈ aIn, dist a S.center ≤ S.radius) ∧
        (∀ a ∈ aOn, dist a S.center = S.radius) ∧
        (∀ a ∈ A, a ∉ aIn → a ∉ aOn → S.radius ≤ dist a S.center) :=
  Iff.rfl

/-- `S` is a smallest sphere constrained by `(aIn, aOn)` in `A` (`S_min(ρ)`, `main.tex:1094`). -/
def IsSmallestConstrainedSphere (A : Set (EuclideanSpace ℝ (Fin d)))
    (aIn aOn : Finset (EuclideanSpace ℝ (Fin d)))
    (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsConstrainedSphere A aIn aOn S ∧
    ∀ S', IsConstrainedSphere A aIn aOn S' → S.radius ≤ S'.radius

/-- Characterization of `IsSmallestConstrainedSphere`. -/
theorem isSmallestConstrainedSphere_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {aIn aOn : Finset (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))} :
    IsSmallestConstrainedSphere A aIn aOn S ↔
      IsConstrainedSphere A aIn aOn S ∧
        ∀ S', IsConstrainedSphere A aIn aOn S' → S.radius ≤ S'.radius :=
  Iff.rfl

/-- Paraboloid `z = ‖x‖²` dropped vertically by `t` (matching Section 3's `tangentAffine`). -/
noncomputable def paraboloidDrop (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 - t

/-- Formula for `paraboloidDrop`. -/
theorem paraboloidDrop_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paraboloidDrop t x = ‖x‖ ^ 2 - t := by
  rfl

/-- Half-scaled dropped paraboloid `P_t(x) = (‖x‖² - t) / 2` (Section 6, `main.tex:1083`). -/
noncomputable def halfParaboloidDrop (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ ^ 2 - t) / 2

/-- Formula for `halfParaboloidDrop`. -/
theorem halfParaboloidDrop_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    halfParaboloidDrop t x = (‖x‖ ^ 2 - t) / 2 := by
  rfl

/-- Squared radius function `R²(ρ)` under Section 3's paraboloid normalization (`z = ‖x‖² - t`,
restricted to downward drops `0 ≤ t`, `main.tex:1088-1091`). -/
noncomputable def sqRadiusFun (A : Set (EuclideanSpace ℝ (Fin d))) (ρ : Rhomboid A) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ x : EuclideanSpace ℝ (Fin d),
    (x, paraboloidDrop t x) ∈ arrCell A ρ.aIn ρ.aOn}

/-- Equation for `sqRadiusFun`. -/
theorem sqRadiusFun_eq_sInf (A : Set (EuclideanSpace ℝ (Fin d))) (ρ : Rhomboid A) :
    sqRadiusFun A ρ =
      sInf {t : ℝ | 0 ≤ t ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        (x, paraboloidDrop t x) ∈ arrCell A ρ.aIn ρ.aOn} := by
  rfl

/-- Squared radius function under the half-scaled `[EdOs18]` / Section 6 normalization
(`z = (‖x‖² - t) / 2` intersecting `halfArrCell`, `main.tex:1083-1091`). -/
noncomputable def halfSqRadiusFun (A : Set (EuclideanSpace ℝ (Fin d))) (ρ : Rhomboid A) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ x : EuclideanSpace ℝ (Fin d),
    (x, halfParaboloidDrop t x) ∈ halfArrCell A ρ.aIn ρ.aOn}

/-- The two consistent normalizations of `R²(ρ)` coincide identically. -/
theorem halfSqRadiusFun_eq_sqRadiusFun (A : Set (EuclideanSpace ℝ (Fin d))) (ρ : Rhomboid A) :
    halfSqRadiusFun A ρ = sqRadiusFun A ρ := by
  unfold halfSqRadiusFun sqRadiusFun
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, mem_halfArrCell_iff_mem_arrCell, halfParaboloidDrop, paraboloidDrop]
  have hmul : ∀ x : EuclideanSpace ℝ (Fin d), 2 * ((‖x‖ ^ 2 - t) / 2) = ‖x‖ ^ 2 - t := fun _ ↦ by
    ring
  simp only [hmul]

/-- A rhomboid `ρ ∈ Rho(A)` is an *upper bound of a radius interval* when no strictly larger
rhomboid `ρ' ≥ ρ` in `Rho(A)` has the same squared radius (`main.tex:1127-1130, 1146`). -/
def IsRadiusUpperBound (A : Set (EuclideanSpace ℝ (Fin d))) (ρ : Rhomboid A) : Prop :=
  ∀ ρ' : Rhomboid A, ρ.IsFace ρ' → sqRadiusFun A ρ' = sqRadiusFun A ρ → ρ' = ρ

/-- Characterization of `IsRadiusUpperBound`. -/
theorem isRadiusUpperBound_iff {A : Set (EuclideanSpace ℝ (Fin d))} {ρ : Rhomboid A} :
    IsRadiusUpperBound A ρ ↔
      ∀ ρ' : Rhomboid A, ρ.IsFace ρ' → sqRadiusFun A ρ' = sqRadiusFun A ρ → ρ' = ρ :=
  Iff.rfl

/-- The unique circumsphere of a nonempty affinely independent finite set `B ⊆ ℝ^d` whose center
lies in `affineSpan ℝ B`, constructed via `AffineIndependent.existsUnique_dist_eq`. -/
noncomputable def circumsphereOfFinset (B : Finset (EuclideanSpace ℝ (Fin d)))
    (hBne : B.Nonempty)
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d))) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)) :=
  have : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  Classical.choose (AffineIndependent.existsUnique_dist_eq hBind)

/-- The center of `circumsphereOfFinset B` lies in `affineSpan ℝ B` and all points of `B` lie on
the sphere. -/
theorem circumsphereOfFinset_spec {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBne : B.Nonempty)
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d))) :
    (circumsphereOfFinset B hBne hBind).center ∈ affineSpan ℝ (B : Set _) ∧
      (B : Set _) ⊆ (circumsphereOfFinset B hBne hBind : Set (EuclideanSpace ℝ (Fin d))) := by
  have : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  have h := (Classical.choose_spec (AffineIndependent.existsUnique_dist_eq hBind)).1
  have hrange : Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) = (B : Set _) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  exact ⟨hrange ▸ h.1, hrange ▸ h.2⟩

/-- Uniqueness of `circumsphereOfFinset B`: any sphere passing through `B` with center in
`affineSpan ℝ B` equals `circumsphereOfFinset B`. -/
theorem eq_circumsphereOfFinset {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBne : B.Nonempty)
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    {S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (hcenter : S.center ∈ affineSpan ℝ (B : Set _))
    (hsub : (B : Set _) ⊆ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    S = circumsphereOfFinset B hBne hBind := by
  have : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  have hu := (Classical.choose_spec (AffineIndependent.existsUnique_dist_eq hBind)).2 S
  have hrange : Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) = (B : Set _) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  exact hu ⟨hrange.symm ▸ hcenter, hrange.symm ▸ hsub⟩

/-- The radius of `circumsphereOfFinset B` is nonnegative. -/
theorem circumsphereOfFinset_radius_nonneg {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBne : B.Nonempty)
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d))) :
    0 ≤ (circumsphereOfFinset B hBne hBind).radius := by
  obtain ⟨b, hb⟩ := hBne
  have hmem : b ∈ circumsphereOfFinset B ⟨b, hb⟩ hBind :=
    (circumsphereOfFinset_spec ⟨b, hb⟩ hBind).2 hb
  exact EuclideanGeometry.Sphere.radius_nonneg_of_mem hmem

/-- Every point of `B` is at distance `(circumsphereOfFinset B).radius` from its center. -/
theorem dist_circumsphereOfFinset {B : Finset (EuclideanSpace ℝ (Fin d))}
    (hBne : B.Nonempty)
    (hBind : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ B) :
    dist b (circumsphereOfFinset B hBne hBind).center =
      (circumsphereOfFinset B hBne hBind).radius :=
  EuclideanGeometry.mem_sphere.mp ((circumsphereOfFinset_spec hBne hBind).2 hb)

end AlphaShapes

end Papers.arxiv_2011_03617
