module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, Valia Guerra-Ones,
"Farthest sampling segmentation of triangulated surfaces",
arXiv:2012.00478 (v1), https://arxiv.org/abs/2012.00478v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.DiscreteConformal.Surface
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Triangulated Surfaces and Local Pairwise Face Distances (`arXiv:2012.00478v1`)

This module formalizes the geometric triangulated surface model and local pairwise face distances
used in Victoria Hernández-Mederos, Dimas Martínez-Morera, Jorge Estrada-Sarlabous, and Valia
Guerra-Ones, *"Farthest sampling segmentation of triangulated surfaces"* (`arXiv:2012.00478v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Geometrically embedded triangulated surfaces**: `TriangulatedSurface` on vertex index type `V`
   and face index type `F`, carrying injective face vertex triples, 3D Euclidean positions in
   `EuclideanSpace ℝ (Fin 3)`, unit face normals orthogonal to all face edges, face barycenters,
   face vertex finsets, and the derived shared-edge dual adjacency graph.
2. **Regular tetrahedron witness**: `tetrahedronSurface` on `Fin 4`, bridged directly to the
   canonical `DiscreteConformal.tetrahedronSurface` face set, with complete dual graph, distinct
   outward unit normals (pairwise inner product `-1 / 3`), and distinct barycenters.
3. **Local pairwise face distances**: angular distance (`angularFaceDist`), barycenter Euclidean
   distance (`barycenterFaceDist`), intrinsic two-triangle geodesic distance across a shared edge
   (`TriangulatedSurface.sharedEdgeGeodesicDist`), shape-diameter function distance (`sdfFaceDist`),
   and product distance (`productFaceDist`).

## Main declarations

* `Papers.arxiv_2012_00478.TriangulatedSurface`, `TriangulatedSurface.vertices`,
  `TriangulatedSurface.barycenter`, `TriangulatedSurface.sharesEdge`,
  `TriangulatedSurface.dualGraph`, `TriangulatedSurface.faceVertFinset`.
* `Papers.arxiv_2012_00478.tetrahedronSurface`,
  `tetrahedronSurface_faceVertFinset_image`, `tetrahedronSurface_dualGraph_eq_top`,
  `tetrahedronSurface_dualGraph_connected`, `tetrahedronSurface_inner_normal_ne`,
  `exists_ne_normal_and_barycenter_tetrahedronSurface`.
* `Papers.arxiv_2012_00478.angularFaceDist`, `barycenterFaceDist`,
  `TriangulatedSurface.sharedEdgeGeodesicDist`, `sdfFaceDist`, `productFaceDist`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00478v1`):
* Section 2.1 (lines 128–155): triangulated surfaces, face barycenters, shared-edge dual adjacency
  graph, angular distance, intrinsic two-triangle geodesic distance, barycenter distance, and
  shape-diameter function distance.
* Section 5.2 (lines 717–720): product distance $d_{ij} := d_{ij}^g d_{ij}^a$ between adjacent
  triangular faces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_00478

open scoped InnerProductSpace

section TriangulatedSurface

/-- A triangulated surface embedded in $\mathbb{R}^3$ with vertex index type `V` and face index
type `F`. Each triangular face has three pairwise distinct vertices, each vertex has a 3D
Euclidean position, and each face carries a unit normal orthogonal to every edge vector of that
face. -/
@[ext]
structure TriangulatedSurface (V F : Type*) where
  /-- The three vertex indices of each triangular face. -/
  faceVerts : F → Fin 3 → V
  /-- The three vertex indices of each triangular face are pairwise distinct. -/
  faceVerts_injective : ∀ i : F, Function.Injective (faceVerts i)
  /-- The 3D Euclidean position of each vertex. -/
  pos : V → EuclideanSpace ℝ (Fin 3)
  /-- The unit normal vector of each triangular face. -/
  normal : F → EuclideanSpace ℝ (Fin 3)
  /-- Every face normal has unit Euclidean norm. -/
  norm_normal : ∀ i : F, ‖normal i‖ = 1
  /-- Every face normal is orthogonal to every edge vector of that face. -/
  normal_orth : ∀ (i : F) (k l : Fin 3),
    ⟪normal i, pos (faceVerts i k) - pos (faceVerts i l)⟫_ℝ = 0

namespace TriangulatedSurface

variable {V F : Type*}

/-- The 3D Euclidean position of the `k`-th vertex of face `i` in `T`. -/
def vertices (T : TriangulatedSurface V F) (i : F) (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  T.pos (T.faceVerts i k)

/-- Definitional equation for `TriangulatedSurface.vertices`. -/
theorem vertices_def (T : TriangulatedSurface V F) :
    T.vertices = fun i k ↦ T.pos (T.faceVerts i k) := by
  rfl

/-- Evaluation of `TriangulatedSurface.vertices` at a face and corner index. -/
@[simp, grind =]
theorem vertices_apply (T : TriangulatedSurface V F) (i : F) (k : Fin 3) :
    T.vertices i k = T.pos (T.faceVerts i k) := by
  rfl

/-- The normal vector of face `i` is orthogonal to every difference of face vertex positions. -/
theorem normal_orth_vertices (T : TriangulatedSurface V F) (i : F) (k l : Fin 3) :
    ⟪T.normal i, T.vertices i k - T.vertices i l⟫_ℝ = 0 := by
  simpa [vertices_apply] using T.normal_orth i k l

/-- The Euclidean barycenter `(1 / 3) • ∑ k, T.vertices i k` of face `i` in `T`. -/
noncomputable def barycenter (T : TriangulatedSurface V F) (i : F) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • ∑ k : Fin 3, T.vertices i k

/-- Definitional equation for `TriangulatedSurface.barycenter`. -/
theorem barycenter_def (T : TriangulatedSurface V F) :
    T.barycenter = fun i ↦ (1 / 3 : ℝ) • ∑ k : Fin 3, T.vertices i k := by
  rfl

/-- Evaluation of `TriangulatedSurface.barycenter` at a face. -/
@[simp, grind =]
theorem barycenter_apply (T : TriangulatedSurface V F) (i : F) :
    T.barycenter i = (1 / 3 : ℝ) • ∑ k : Fin 3, T.vertices i k := by
  rfl

/-- Explicit three-vertex expansion of the barycenter of face `i`. -/
theorem barycenter_eq (T : TriangulatedSurface V F) (i : F) :
    T.barycenter i = (1 / 3 : ℝ) • (T.vertices i 0 + T.vertices i 1 + T.vertices i 2) := by
  rw [barycenter_apply, Fin.sum_univ_three]

/-- The displacement from any vertex of face `i` to its barycenter is orthogonal to `T.normal i`. -/
theorem normal_orth_barycenter_sub_vertex (T : TriangulatedSurface V F) (i : F) (l : Fin 3) :
    ⟪T.normal i, T.barycenter i - T.vertices i l⟫_ℝ = 0 := by
  have hsub : T.barycenter i - T.vertices i l =
      (1 / 3 : ℝ) • ∑ k : Fin 3, (T.vertices i k - T.vertices i l) := by
    rw [barycenter_eq, Fin.sum_univ_three]
    module
  rw [hsub, real_inner_smul_right, inner_sum]
  simp [T.normal_orth]

/-- Two distinct faces `i` and `j` share an edge when they share two distinct vertex indices. -/
def sharesEdge (T : TriangulatedSurface V F) (i j : F) : Prop :=
  i ≠ j ∧ ∃ a₁ a₂ b₁ b₂ : Fin 3,
    a₁ ≠ a₂ ∧ T.faceVerts i a₁ = T.faceVerts j b₁ ∧ T.faceVerts i a₂ = T.faceVerts j b₂

/-- Definitional equation for `TriangulatedSurface.sharesEdge`. -/
theorem sharesEdge_def (T : TriangulatedSurface V F) :
    T.sharesEdge = fun i j ↦ i ≠ j ∧ ∃ a₁ a₂ b₁ b₂ : Fin 3,
      a₁ ≠ a₂ ∧ T.faceVerts i a₁ = T.faceVerts j b₁ ∧ T.faceVerts i a₂ = T.faceVerts j b₂ := by
  rfl

/-- Characterization of `TriangulatedSurface.sharesEdge` on a pair of faces. -/
@[simp, grind =]
theorem sharesEdge_iff (T : TriangulatedSurface V F) (i j : F) :
    T.sharesEdge i j ↔ i ≠ j ∧ ∃ a₁ a₂ b₁ b₂ : Fin 3,
      a₁ ≠ a₂ ∧ T.faceVerts i a₁ = T.faceVerts j b₁ ∧ T.faceVerts i a₂ = T.faceVerts j b₂ := by
  rfl

/-- Edge-sharing between faces is symmetric. -/
theorem sharesEdge_symm (T : TriangulatedSurface V F) {i j : F} (h : T.sharesEdge i j) :
    T.sharesEdge j i := by
  rw [sharesEdge_iff] at h ⊢
  rcases h with ⟨hij, a₁, a₂, b₁, b₂, ha, h₁, h₂⟩
  refine ⟨hij.symm, b₁, b₂, a₁, a₂, ?_, h₁.symm, h₂.symm⟩
  intro hb
  exact ha (T.faceVerts_injective i (by rw [h₁, h₂, hb]))

/-- No face shares an edge with itself. -/
theorem sharesEdge_irrefl (T : TriangulatedSurface V F) (i : F) : ¬ T.sharesEdge i i := by
  rw [sharesEdge_iff]
  exact fun h ↦ h.1 rfl

/-- Equivalent vertex-existence characterization of shared-edge adjacency. -/
theorem sharesEdge_iff_exists_vertices (T : TriangulatedSurface V F) (i j : F) :
    T.sharesEdge i j ↔ i ≠ j ∧ ∃ u v : V, u ≠ v ∧
      (∃ a : Fin 3, T.faceVerts i a = u) ∧ (∃ a : Fin 3, T.faceVerts i a = v) ∧
      (∃ b : Fin 3, T.faceVerts j b = u) ∧ (∃ b : Fin 3, T.faceVerts j b = v) := by
  rw [sharesEdge_iff]
  constructor
  · rintro ⟨hij, a₁, a₂, b₁, b₂, ha, h₁, h₂⟩
    exact ⟨hij, T.faceVerts i a₁, T.faceVerts i a₂, fun h ↦ ha (T.faceVerts_injective i h),
      ⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨b₁, h₁.symm⟩, ⟨b₂, h₂.symm⟩⟩
  · rintro ⟨hij, u, v, huv, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
    refine ⟨hij, a₁, a₂, b₁, b₂, ?_, ha₁.trans hb₁.symm, ha₂.trans hb₂.symm⟩
    intro ha
    exact huv (ha₁.symm.trans (by rw [ha, ha₂]))

/-- The dual adjacency simple graph of `T`, connecting pairs of faces that share an edge. -/
def dualGraph (T : TriangulatedSurface V F) : SimpleGraph F where
  Adj := T.sharesEdge
  symm := ⟨fun _ _ h ↦ T.sharesEdge_symm h⟩
  loopless := ⟨T.sharesEdge_irrefl⟩

/-- Definitional equation for `TriangulatedSurface.dualGraph`. -/
theorem dualGraph_def (T : TriangulatedSurface V F) :
    T.dualGraph = ⟨T.sharesEdge, ⟨fun _ _ h ↦ T.sharesEdge_symm h⟩, ⟨T.sharesEdge_irrefl⟩⟩ := by
  rfl

/-- Two faces are adjacent in the dual graph if and only if they share an edge. -/
@[simp, grind =]
theorem dualGraph_adj_iff (T : TriangulatedSurface V F) (i j : F) :
    T.dualGraph.Adj i j ↔ T.sharesEdge i j := by
  rfl

/-- The finset of three vertex indices belonging to face `i` of `T`. -/
def faceVertFinset [DecidableEq V] (T : TriangulatedSurface V F) (i : F) : Finset V :=
  Finset.univ.image (T.faceVerts i)

/-- Definitional equation for `TriangulatedSurface.faceVertFinset`. -/
theorem faceVertFinset_def [DecidableEq V] (T : TriangulatedSurface V F) :
    T.faceVertFinset = fun i ↦ Finset.univ.image (T.faceVerts i) := by
  rfl

/-- Evaluation of `TriangulatedSurface.faceVertFinset` at a face. -/
@[simp, grind =]
theorem faceVertFinset_apply [DecidableEq V] (T : TriangulatedSurface V F) (i : F) :
    T.faceVertFinset i = Finset.univ.image (T.faceVerts i) := by
  rfl

/-- Membership characterization for `TriangulatedSurface.faceVertFinset`. -/
theorem mem_faceVertFinset_iff [DecidableEq V] (T : TriangulatedSurface V F) (i : F) (v : V) :
    v ∈ T.faceVertFinset i ↔ ∃ k : Fin 3, T.faceVerts i k = v := by
  simp [faceVertFinset_apply]

/-- Every triangular face has exactly `3` distinct vertices. -/
theorem card_faceVertFinset [DecidableEq V] (T : TriangulatedSurface V F) (i : F) :
    (T.faceVertFinset i).card = 3 := by
  rw [faceVertFinset_apply, Finset.card_image_of_injective _ (T.faceVerts_injective i),
    Finset.card_univ, Fintype.card_fin]

end TriangulatedSurface

end TriangulatedSurface

section TetrahedronSurface

private def tetraPos : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 1, 1]
  | 1 => !₂[1, -1, -1]
  | 2 => !₂[-1, 1, -1]
  | 3 => !₂[-1, -1, 1]

private def tetraFaceVerts : Fin 4 → Fin 3 → Fin 4
  | 0 => ![1, 2, 3]
  | 1 => ![0, 3, 2]
  | 2 => ![0, 1, 3]
  | 3 => ![0, 2, 1]

private def tetraRawNormal : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[-1, -1, -1]
  | 1 => !₂[-1, 1, 1]
  | 2 => !₂[1, -1, 1]
  | 3 => !₂[1, 1, -1]

private noncomputable def tetraNormal (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt 3) • tetraRawNormal i

private theorem tetraRawNormal_norm (i : Fin 4) : ‖tetraRawNormal i‖ = Real.sqrt 3 := by
  fin_cases i <;>
    simp [tetraRawNormal, EuclideanSpace.norm_eq, Fin.sum_univ_three] <;>
    norm_num

private theorem tetraNormal_norm (i : Fin 4) : ‖tetraNormal i‖ = 1 := by
  rw [tetraNormal, norm_smul, Real.norm_of_nonneg (by positivity), tetraRawNormal_norm]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]

private theorem tetraRawNormal_inner_pos (i : Fin 4) (k : Fin 3) :
    ⟪tetraRawNormal i, tetraPos (tetraFaceVerts i k)⟫_ℝ = 1 := by
  fin_cases i <;> fin_cases k <;>
    simp [tetraRawNormal, tetraPos, tetraFaceVerts, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]

private theorem tetraNormal_orth (i : Fin 4) (k l : Fin 3) :
    ⟪tetraNormal i, tetraPos (tetraFaceVerts i k) - tetraPos (tetraFaceVerts i l)⟫_ℝ = 0 := by
  rw [tetraNormal, real_inner_smul_left, inner_sub_right,
    tetraRawNormal_inner_pos i k, tetraRawNormal_inner_pos i l, sub_self, mul_zero]

private theorem tetraFaceVerts_injective (i : Fin 4) :
    Function.Injective (tetraFaceVerts i) := by
  intro a b h
  revert i a b h
  decide

private theorem tetraRawNormal_inner_ne {i j : Fin 4} (h : i ≠ j) :
    ⟪tetraRawNormal i, tetraRawNormal j⟫_ℝ = -1 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [tetraRawNormal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]

/-- A concrete non-degenerate regular tetrahedron embedded in $\mathbb{R}^3$ on `Fin 4`, with
vertices `(±1, ±1, ±1)` of even sign parity, four triangular faces, and outward unit normals. -/
noncomputable def tetrahedronSurface : TriangulatedSurface (Fin 4) (Fin 4) where
  faceVerts := tetraFaceVerts
  faceVerts_injective := tetraFaceVerts_injective
  pos := tetraPos
  normal := tetraNormal
  norm_normal := tetraNormal_norm
  normal_orth := tetraNormal_orth

/-- Explicit vertex positions of `tetrahedronSurface`. -/
theorem tetrahedronSurface_pos_apply :
    tetrahedronSurface.pos 0 = (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∧
    tetrahedronSurface.pos 1 = (!₂[1, -1, -1] : EuclideanSpace ℝ (Fin 3)) ∧
    tetrahedronSurface.pos 2 = (!₂[-1, 1, -1] : EuclideanSpace ℝ (Fin 3)) ∧
    tetrahedronSurface.pos 3 = (!₂[-1, -1, 1] : EuclideanSpace ℝ (Fin 3)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit face vertex triples of `tetrahedronSurface`. -/
theorem tetrahedronSurface_faceVerts_apply :
    tetrahedronSurface.faceVerts 0 = ![1, 2, 3] ∧
    tetrahedronSurface.faceVerts 1 = ![0, 3, 2] ∧
    tetrahedronSurface.faceVerts 2 = ![0, 1, 3] ∧
    tetrahedronSurface.faceVerts 3 = ![0, 2, 1] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit outward unit normals of `tetrahedronSurface`. -/
theorem tetrahedronSurface_normal_apply :
    tetrahedronSurface.normal 0 =
      (1 / Real.sqrt 3) • (!₂[-1, -1, -1] : EuclideanSpace ℝ (Fin 3)) ∧
    tetrahedronSurface.normal 1 =
      (1 / Real.sqrt 3) • (!₂[-1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∧
    tetrahedronSurface.normal 2 =
      (1 / Real.sqrt 3) • (!₂[1, -1, 1] : EuclideanSpace ℝ (Fin 3)) ∧
    tetrahedronSurface.normal 3 =
      (1 / Real.sqrt 3) • (!₂[1, 1, -1] : EuclideanSpace ℝ (Fin 3)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact formula for the barycenter of each face of `tetrahedronSurface`. -/
theorem tetrahedronSurface_barycenter_eq_smul_normal (i : Fin 4) :
    tetrahedronSurface.barycenter i = (1 / Real.sqrt 3) • tetrahedronSurface.normal i := by
  rw [TriangulatedSurface.barycenter_eq]
  change (1 / 3 : ℝ) •
      (tetraPos (tetraFaceVerts i 0) + tetraPos (tetraFaceVerts i 1) +
        tetraPos (tetraFaceVerts i 2)) =
    (1 / Real.sqrt 3) • ((1 / Real.sqrt 3) • tetraRawNormal i)
  rw [smul_smul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  fin_cases i <;>
    ext k <;> fin_cases k <;>
    simp [tetraPos, tetraFaceVerts, tetraRawNormal]

/-- The face vertex finsets of `tetrahedronSurface` coincide identically with the canonical
`DiscreteConformal.tetrahedronSurface.faces`. -/
theorem tetrahedronSurface_faceVertFinset_image :
    Finset.univ.image tetrahedronSurface.faceVertFinset =
      DiscreteConformal.tetrahedronSurface.faces := by
  change Finset.univ.image (fun i : Fin 4 ↦ Finset.univ.image (tetraFaceVerts i)) =
    DiscreteConformal.tetrahedronFaces
  decide

/-- Every pair of distinct faces of `tetrahedronSurface` shares an edge, so its derived dual
graph is the complete graph `⊤` on `Fin 4`. -/
theorem tetrahedronSurface_dualGraph_eq_top : tetrahedronSurface.dualGraph = ⊤ := by
  ext i j
  rw [TriangulatedSurface.dualGraph_adj_iff, TriangulatedSurface.sharesEdge_iff,
    SimpleGraph.top_adj]
  constructor
  · exact fun h ↦ h.1
  · intro hij
    refine ⟨hij, ?_⟩
    change ∃ a₁ a₂ b₁ b₂ : Fin 3,
      a₁ ≠ a₂ ∧ tetraFaceVerts i a₁ = tetraFaceVerts j b₁ ∧
        tetraFaceVerts i a₂ = tetraFaceVerts j b₂
    revert i j hij
    decide

/-- The derived dual graph of `tetrahedronSurface` is connected. -/
theorem tetrahedronSurface_dualGraph_connected : tetrahedronSurface.dualGraph.Connected := by
  rw [tetrahedronSurface_dualGraph_eq_top]
  exact SimpleGraph.connected_top

/-- Any two distinct faces of `tetrahedronSurface` have unit normals with inner product `-1 / 3`. -/
theorem tetrahedronSurface_inner_normal_ne {i j : Fin 4} (h : i ≠ j) :
    ⟪tetrahedronSurface.normal i, tetrahedronSurface.normal j⟫_ℝ = -1 / 3 := by
  change ⟪(1 / Real.sqrt 3) • tetraRawNormal i, (1 / Real.sqrt 3) • tetraRawNormal j⟫_ℝ = -1 / 3
  rw [real_inner_smul_left, real_inner_smul_right, tetraRawNormal_inner_ne h]
  have hsq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

/-- Distinct faces of `tetrahedronSurface` have distinct unit normals. -/
theorem tetrahedronSurface_normal_ne_of_ne {i j : Fin 4} (h : i ≠ j) :
    tetrahedronSurface.normal i ≠ tetrahedronSurface.normal j := by
  intro heq
  have h1 : ⟪tetrahedronSurface.normal i, tetrahedronSurface.normal j⟫_ℝ = 1 := by
    rw [heq, real_inner_self_eq_norm_sq, tetrahedronSurface.norm_normal j, one_pow]
  linarith [tetrahedronSurface_inner_normal_ne h]

/-- Distinct faces of `tetrahedronSurface` have distinct barycenters. -/
theorem tetrahedronSurface_barycenter_ne_of_ne {i j : Fin 4} (h : i ≠ j) :
    tetrahedronSurface.barycenter i ≠ tetrahedronSurface.barycenter j := by
  intro heq
  rw [tetrahedronSurface_barycenter_eq_smul_normal i,
    tetrahedronSurface_barycenter_eq_smul_normal j] at heq
  exact tetrahedronSurface_normal_ne_of_ne h (smul_right_injective _ (by positivity) heq)

/-- Non-degeneracy witness: `tetrahedronSurface` has adjacent faces with distinct normals and
distinct barycenters. -/
theorem exists_ne_normal_and_barycenter_tetrahedronSurface :
    ∃ i j : Fin 4, tetrahedronSurface.dualGraph.Adj i j ∧
      tetrahedronSurface.normal i ≠ tetrahedronSurface.normal j ∧
      tetrahedronSurface.barycenter i ≠ tetrahedronSurface.barycenter j := by
  refine ⟨0, 1, ?_, tetrahedronSurface_normal_ne_of_ne (by decide),
    tetrahedronSurface_barycenter_ne_of_ne (by decide)⟩
  rw [tetrahedronSurface_dualGraph_eq_top, SimpleGraph.top_adj]
  decide

end TetrahedronSurface

section LocalFaceDistances

variable {V F : Type*}

/-- The angular distance `η * (1 - ⟪n i, n j⟫_ℝ)` between two faces with normal vectors `n i`
and `n j` and concavity weight `η`. -/
noncomputable def angularFaceDist (η : ℝ) (n : F → EuclideanSpace ℝ (Fin 3)) (i j : F) : ℝ :=
  η * (1 - ⟪n i, n j⟫_ℝ)

/-- Definitional equation for `angularFaceDist`. -/
theorem angularFaceDist_def (η : ℝ) (n : F → EuclideanSpace ℝ (Fin 3)) :
    angularFaceDist η n = fun i j ↦ η * (1 - ⟪n i, n j⟫_ℝ) := by
  rfl

/-- Evaluation of `angularFaceDist` on a pair of faces. -/
theorem angularFaceDist_apply (η : ℝ) (n : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    angularFaceDist η n i j = η * (1 - ⟪n i, n j⟫_ℝ) := by
  rfl

/-- The angular distance from a unit-normal face to itself is `0`. -/
@[simp, grind =]
theorem angularFaceDist_self (η : ℝ) (n : F → EuclideanSpace ℝ (Fin 3)) (i : F)
    (hn : ‖n i‖ = 1) : angularFaceDist η n i i = 0 := by
  rw [angularFaceDist_apply, real_inner_self_eq_norm_sq, hn, one_pow, sub_self, mul_zero]

/-- The angular distance is symmetric in the two faces. -/
theorem angularFaceDist_comm (η : ℝ) (n : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    angularFaceDist η n i j = angularFaceDist η n j i := by
  rw [angularFaceDist_apply, angularFaceDist_apply, real_inner_comm]

/-- For nonnegative weight `η` and unit normals, the angular distance is nonnegative. -/
theorem angularFaceDist_nonneg {η : ℝ} (hη : 0 ≤ η) {n : F → EuclideanSpace ℝ (Fin 3)}
    (hn : ∀ k, ‖n k‖ = 1) (i j : F) : 0 ≤ angularFaceDist η n i j := by
  rw [angularFaceDist_apply]
  have hcs : ⟪n i, n j⟫_ℝ ≤ 1 := by
    calc ⟪n i, n j⟫_ℝ ≤ ‖n i‖ * ‖n j‖ := real_inner_le_norm (n i) (n j)
      _ = 1 := by rw [hn i, hn j, mul_one]
  exact mul_nonneg hη (sub_nonneg.mpr hcs)

/-- For nonnegative weight `η` and unit normals, the angular distance is at most `2 * η`. -/
theorem angularFaceDist_le_two_mul {η : ℝ} (hη : 0 ≤ η) {n : F → EuclideanSpace ℝ (Fin 3)}
    (hn : ∀ k, ‖n k‖ = 1) (i j : F) : angularFaceDist η n i j ≤ 2 * η := by
  rw [angularFaceDist_apply]
  have habs : |⟪n i, n j⟫_ℝ| ≤ 1 := by
    calc |⟪n i, n j⟫_ℝ| ≤ ‖n i‖ * ‖n j‖ := abs_real_inner_le_norm (n i) (n j)
      _ = 1 := by rw [hn i, hn j, mul_one]
  have hsub : 1 - ⟪n i, n j⟫_ℝ ≤ 2 := by linarith [(abs_le.mp habs).1]
  calc η * (1 - ⟪n i, n j⟫_ℝ) ≤ η * 2 := mul_le_mul_of_nonneg_left hsub hη
    _ = 2 * η := mul_comm η 2

/-- For positive weight `η` and distinct unit normals, the angular distance is strictly
positive. -/
theorem angularFaceDist_pos_of_ne {η : ℝ} (hη : 0 < η) {n : F → EuclideanSpace ℝ (Fin 3)}
    (hn : ∀ k, ‖n k‖ = 1) {i j : F} (hne : n i ≠ n j) : 0 < angularFaceDist η n i j := by
  rw [angularFaceDist_apply]
  have hnorm_pos : 0 < ‖n i - n j‖ ^ 2 := by
    have h0 : 0 < ‖n i - n j‖ := norm_sub_pos_iff.mpr hne
    positivity
  have hexp : ‖n i - n j‖ ^ 2 = 2 * (1 - ⟪n i, n j⟫_ℝ) := by
    rw [norm_sub_sq_real, hn i, hn j]
    ring
  exact mul_pos hη (by linarith)

/-- The Euclidean distance `dist (b i) (b j)` between the barycenters of two faces. -/
noncomputable def barycenterFaceDist (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) : ℝ :=
  dist (b i) (b j)

/-- Definitional equation for `barycenterFaceDist`. -/
theorem barycenterFaceDist_def (b : F → EuclideanSpace ℝ (Fin 3)) :
    barycenterFaceDist b = fun i j ↦ dist (b i) (b j) := by
  rfl

/-- Evaluation of `barycenterFaceDist` on a pair of faces. -/
theorem barycenterFaceDist_apply (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    barycenterFaceDist b i j = dist (b i) (b j) := by
  rfl

/-- The barycenter distance from a face to itself is `0`. -/
@[simp, grind =]
theorem barycenterFaceDist_self (b : F → EuclideanSpace ℝ (Fin 3)) (i : F) :
    barycenterFaceDist b i i = 0 := by
  rw [barycenterFaceDist_apply, dist_self]

/-- The barycenter distance is symmetric. -/
theorem barycenterFaceDist_comm (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    barycenterFaceDist b i j = barycenterFaceDist b j i := by
  rw [barycenterFaceDist_apply, barycenterFaceDist_apply, dist_comm]

/-- The barycenter distance is nonnegative. -/
theorem barycenterFaceDist_nonneg (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    0 ≤ barycenterFaceDist b i j := by
  rw [barycenterFaceDist_apply]
  exact dist_nonneg

/-- The barycenter distance satisfies the triangle inequality. -/
theorem barycenterFaceDist_triangle (b : F → EuclideanSpace ℝ (Fin 3)) (i k j : F) :
    barycenterFaceDist b i j ≤ barycenterFaceDist b i k + barycenterFaceDist b k j := by
  rw [barycenterFaceDist_apply, barycenterFaceDist_apply, barycenterFaceDist_apply]
  exact dist_triangle (b i) (b k) (b j)

/-- Distinct barycenters have strictly positive barycenter distance. -/
theorem barycenterFaceDist_pos_of_ne {b : F → EuclideanSpace ℝ (Fin 3)} {i j : F}
    (hne : b i ≠ b j) : 0 < barycenterFaceDist b i j := by
  rw [barycenterFaceDist_apply]
  exact dist_pos.mpr hne

/-- The intrinsic two-triangle geodesic distance between faces `i` and `j` of `T`, defined as the
infimum of two-segment path lengths `dist (T.barycenter i) p + dist p (T.barycenter j)` over
points `p` on a shared edge segment between distinct faces `i ≠ j` (taking value `0` on the
diagonal `i = j`). -/
noncomputable def TriangulatedSurface.sharedEdgeGeodesicDist
    (T : TriangulatedSurface V F) (i j : F) : ℝ :=
  sInf {r : ℝ | i ≠ j ∧ ∃ u v : V, u ≠ v ∧
    (∃ a : Fin 3, T.faceVerts i a = u) ∧ (∃ a : Fin 3, T.faceVerts i a = v) ∧
    (∃ b : Fin 3, T.faceVerts j b = u) ∧ (∃ b : Fin 3, T.faceVerts j b = v) ∧
    ∃ p ∈ segment ℝ (T.pos u) (T.pos v),
      r = dist (T.barycenter i) p + dist p (T.barycenter j)}

/-- Definitional equation for `TriangulatedSurface.sharedEdgeGeodesicDist`. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_def (T : TriangulatedSurface V F) :
    T.sharedEdgeGeodesicDist = fun i j ↦
      sInf {r : ℝ | i ≠ j ∧ ∃ u v : V, u ≠ v ∧
        (∃ a : Fin 3, T.faceVerts i a = u) ∧ (∃ a : Fin 3, T.faceVerts i a = v) ∧
        (∃ b : Fin 3, T.faceVerts j b = u) ∧ (∃ b : Fin 3, T.faceVerts j b = v) ∧
        ∃ p ∈ segment ℝ (T.pos u) (T.pos v),
          r = dist (T.barycenter i) p + dist p (T.barycenter j)} := by
  rfl

/-- Evaluation of `TriangulatedSurface.sharedEdgeGeodesicDist` on a pair of faces. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_apply (T : TriangulatedSurface V F)
    (i j : F) :
    T.sharedEdgeGeodesicDist i j =
      sInf {r : ℝ | i ≠ j ∧ ∃ u v : V, u ≠ v ∧
        (∃ a : Fin 3, T.faceVerts i a = u) ∧ (∃ a : Fin 3, T.faceVerts i a = v) ∧
        (∃ b : Fin 3, T.faceVerts j b = u) ∧ (∃ b : Fin 3, T.faceVerts j b = v) ∧
        ∃ p ∈ segment ℝ (T.pos u) (T.pos v),
          r = dist (T.barycenter i) p + dist p (T.barycenter j)} := by
  rfl

/-- Evaluation of `TriangulatedSurface.sharedEdgeGeodesicDist` on distinct faces. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_of_ne (T : TriangulatedSurface V F)
    {i j : F} (hij : i ≠ j) :
    T.sharedEdgeGeodesicDist i j =
      sInf {r : ℝ | ∃ u v : V, u ≠ v ∧
        (∃ a : Fin 3, T.faceVerts i a = u) ∧ (∃ a : Fin 3, T.faceVerts i a = v) ∧
        (∃ b : Fin 3, T.faceVerts j b = u) ∧ (∃ b : Fin 3, T.faceVerts j b = v) ∧
        ∃ p ∈ segment ℝ (T.pos u) (T.pos v),
          r = dist (T.barycenter i) p + dist p (T.barycenter j)} := by
  rw [T.sharedEdgeGeodesicDist_apply]
  simp [hij]

/-- The intrinsic two-triangle geodesic distance from a face to itself is `0`. -/
@[simp, grind =]
theorem TriangulatedSurface.sharedEdgeGeodesicDist_self (T : TriangulatedSurface V F) (i : F) :
    T.sharedEdgeGeodesicDist i i = 0 := by
  rw [T.sharedEdgeGeodesicDist_apply]
  simp

/-- The intrinsic two-triangle geodesic distance is symmetric in the two faces. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_comm (T : TriangulatedSurface V F) (i j : F) :
    T.sharedEdgeGeodesicDist i j = T.sharedEdgeGeodesicDist j i := by
  rw [T.sharedEdgeGeodesicDist_apply, T.sharedEdgeGeodesicDist_apply]
  congr 1
  ext r
  constructor <;>
    · rintro ⟨hij, u, v, huv, ha₁, ha₂, hb₁, hb₂, p, hp, hr⟩
      refine ⟨hij.symm, u, v, huv, hb₁, hb₂, ha₁, ha₂, p, hp, ?_⟩
      rw [hr, add_comm, dist_comm (T.barycenter _), dist_comm p]

/-- The intrinsic two-triangle geodesic distance is always nonnegative. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_nonneg (T : TriangulatedSurface V F)
    (i j : F) : 0 ≤ T.sharedEdgeGeodesicDist i j := by
  rw [T.sharedEdgeGeodesicDist_apply]
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, _, _, p, _, rfl⟩
  exact add_nonneg dist_nonneg dist_nonneg

/-- Any point `p` on a shared edge segment between distinct faces `i` and `j` gives an upper bound
on `T.sharedEdgeGeodesicDist i j`. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_le_of_mem_segment
    (T : TriangulatedSurface V F) {i j : F} (hij : i ≠ j) {u v : V} (huv : u ≠ v)
    (hiu : ∃ a : Fin 3, T.faceVerts i a = u) (hiv : ∃ a : Fin 3, T.faceVerts i a = v)
    (hju : ∃ b : Fin 3, T.faceVerts j b = u) (hjv : ∃ b : Fin 3, T.faceVerts j b = v)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ segment ℝ (T.pos u) (T.pos v)) :
    T.sharedEdgeGeodesicDist i j ≤ dist (T.barycenter i) p + dist p (T.barycenter j) := by
  rw [T.sharedEdgeGeodesicDist_of_ne hij]
  refine csInf_le ⟨0, ?_⟩ ⟨u, v, huv, hiu, hiv, hju, hjv, p, hp, rfl⟩
  rintro r ⟨_, _, _, _, _, _, _, q, _, rfl⟩
  exact add_nonneg dist_nonneg dist_nonneg

/-- For adjacent faces in the dual graph, the straight-line Euclidean distance between barycenters
is bounded above by the intrinsic two-triangle geodesic distance across a shared edge. -/
theorem TriangulatedSurface.barycenterFaceDist_le_sharedEdgeGeodesicDist
    (T : TriangulatedSurface V F) {i j : F} (hadj : T.dualGraph.Adj i j) :
    dist (T.barycenter i) (T.barycenter j) ≤ T.sharedEdgeGeodesicDist i j := by
  rw [TriangulatedSurface.dualGraph_adj_iff,
    TriangulatedSurface.sharesEdge_iff_exists_vertices] at hadj
  rcases hadj with ⟨hij, u, v, huv, hiu, hiv, hju, hjv⟩
  rw [T.sharedEdgeGeodesicDist_of_ne hij]
  have hne : {r : ℝ | ∃ u v : V, u ≠ v ∧
      (∃ a : Fin 3, T.faceVerts i a = u) ∧ (∃ a : Fin 3, T.faceVerts i a = v) ∧
      (∃ b : Fin 3, T.faceVerts j b = u) ∧ (∃ b : Fin 3, T.faceVerts j b = v) ∧
      ∃ p ∈ segment ℝ (T.pos u) (T.pos v),
        r = dist (T.barycenter i) p + dist p (T.barycenter j)}.Nonempty :=
    ⟨dist (T.barycenter i) (T.pos u) + dist (T.pos u) (T.barycenter j),
      u, v, huv, hiu, hiv, hju, hjv, T.pos u, left_mem_segment ℝ _ _, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨_, _, _, _, _, _, _, p, _, rfl⟩
  exact dist_triangle (T.barycenter i) p (T.barycenter j)

/-- Adjacent faces with distinct barycenters have strictly positive intrinsic two-triangle geodesic
distance. -/
theorem TriangulatedSurface.sharedEdgeGeodesicDist_pos_of_barycenter_ne
    (T : TriangulatedSurface V F) {i j : F} (hadj : T.dualGraph.Adj i j)
    (hb : T.barycenter i ≠ T.barycenter j) :
    0 < T.sharedEdgeGeodesicDist i j :=
  lt_of_lt_of_le (dist_pos.mpr hb) (T.barycenterFaceDist_le_sharedEdgeGeodesicDist hadj)

/-- The shape-diameter function (SDF) distance `|sdf (b i) - sdf (b j)|` between two faces
evaluated at their barycenters `b i` and `b j`. -/
def sdfFaceDist (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) : ℝ :=
  |sdf (b i) - sdf (b j)|

/-- Definitional equation for `sdfFaceDist`. -/
theorem sdfFaceDist_def (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) :
    sdfFaceDist sdf b = fun i j ↦ |sdf (b i) - sdf (b j)| := by
  rfl

/-- Evaluation of `sdfFaceDist` on a pair of faces. -/
theorem sdfFaceDist_apply (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    sdfFaceDist sdf b i j = |sdf (b i) - sdf (b j)| := by
  rfl

/-- The SDF distance from a face to itself is `0`. -/
@[simp, grind =]
theorem sdfFaceDist_self (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) (i : F) :
    sdfFaceDist sdf b i i = 0 := by
  rw [sdfFaceDist_apply, sub_self, abs_zero]

/-- The SDF distance is symmetric. -/
theorem sdfFaceDist_comm (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    sdfFaceDist sdf b i j = sdfFaceDist sdf b j i := by
  rw [sdfFaceDist_apply, sdfFaceDist_apply, abs_sub_comm]

/-- The SDF distance is nonnegative. -/
theorem sdfFaceDist_nonneg (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) (i j : F) :
    0 ≤ sdfFaceDist sdf b i j := by
  rw [sdfFaceDist_apply]
  exact abs_nonneg _

/-- The SDF distance satisfies the triangle inequality. -/
theorem sdfFaceDist_triangle (sdf : EuclideanSpace ℝ (Fin 3) → ℝ)
    (b : F → EuclideanSpace ℝ (Fin 3)) (i k j : F) :
    sdfFaceDist sdf b i j ≤ sdfFaceDist sdf b i k + sdfFaceDist sdf b k j := by
  rw [sdfFaceDist_apply, sdfFaceDist_apply, sdfFaceDist_apply]
  exact abs_sub_le (sdf (b i)) (sdf (b k)) (sdf (b j))

/-- The product distance `dg i j * da i j` combining a geodesic face distance `dg` and an angular
face distance `da`. -/
def productFaceDist (dg da : F → F → ℝ) (i j : F) : ℝ :=
  dg i j * da i j

/-- Definitional equation for `productFaceDist`. -/
theorem productFaceDist_def (dg da : F → F → ℝ) :
    productFaceDist dg da = fun i j ↦ dg i j * da i j := by
  rfl

/-- Evaluation of `productFaceDist` on a pair of faces. -/
theorem productFaceDist_apply (dg da : F → F → ℝ) (i j : F) :
    productFaceDist dg da i j = dg i j * da i j := by
  rfl

/-- The product of two symmetric local face distances is symmetric. -/
theorem productFaceDist_comm {dg da : F → F → ℝ} {i j : F}
    (hdg : dg i j = dg j i) (hda : da i j = da j i) :
    productFaceDist dg da i j = productFaceDist dg da j i := by
  rw [productFaceDist_apply, productFaceDist_apply, hdg, hda]

/-- The product of two nonnegative local face distances is nonnegative. -/
theorem productFaceDist_nonneg {dg da : F → F → ℝ} {i j : F}
    (hdg : 0 ≤ dg i j) (hda : 0 ≤ da i j) :
    0 ≤ productFaceDist dg da i j := by
  rw [productFaceDist_apply]
  exact mul_nonneg hdg hda

/-- The product distance vanishes on the diagonal when the left factor vanishes on the diagonal. -/
theorem productFaceDist_self_of_left {dg da : F → F → ℝ} {i : F} (h : dg i i = 0) :
    productFaceDist dg da i i = 0 := by
  rw [productFaceDist_apply, h, zero_mul]

/-- The product distance vanishes on the diagonal when the right factor vanishes on the diagonal. -/
theorem productFaceDist_self_of_right {dg da : F → F → ℝ} {i : F} (h : da i i = 0) :
    productFaceDist dg da i i = 0 := by
  rw [productFaceDist_apply, h, mul_zero]

/-- The product of two strictly positive local face distances is strictly positive. -/
theorem productFaceDist_pos {dg da : F → F → ℝ} {i j : F}
    (hdg : 0 < dg i j) (hda : 0 < da i j) :
    0 < productFaceDist dg da i j := by
  rw [productFaceDist_apply]
  exact mul_pos hdg hda

end LocalFaceDistances

end Papers.arxiv_2012_00478
