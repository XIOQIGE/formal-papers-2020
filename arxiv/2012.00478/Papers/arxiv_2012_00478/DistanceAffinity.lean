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

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Papers.arxiv_2012_00478.Defs

/-!
# Dual-Graph Shortest-Path Metric and Gaussian Affinity Matrices (`arXiv:2012.00478v1`)

This module formalizes the weighted dual-graph shortest-path distance matrix and Gaussian kernel
affinity matrices from Victoria Hernández-Mederos, Dimas Martínez-Morera, Jorge
Estrada-Sarlabous, and Valia Guerra-Ones, *"Farthest sampling segmentation of triangulated
surfaces"* (`arXiv:2012.00478v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Regularized dual-graph edge weights and shortest-path distance matrix**:
   `regDualWeight` enforces positive edge weights (replacing nonpositive local distances by
   $\varepsilon > 0$), `dualDistMatrix` builds the all-pairs shortest-path distance matrix
   $D = (d_{ij})$ via `SimpleGraph.weightedDist`, satisfies all metric axioms, and attains every
   entry by a shortest simple path on finite connected dual graphs
   (`exists_shortest_path_dualDistMatrix`).
2. **Gaussian kernel affinity matrix**:
   empirical mean-distance scale `meanDistSigma` ($\sigma = \frac{1}{n^2}\sum_{i,j} d_{ij}$),
   `gaussianAffinityMatrix` ($w_{ij} = \exp(-d_{ij} / (2\sigma^2))$), and `fullAffinityMatrix`,
   establishing positivity, unit diagonal, upper bound $1$, and symmetry.
3. **Degree and normalized affinity matrices**:
   `affinityDegree`, `affinityDegreeMatrix` ($M$), `affinityInvSqrtDegreeMatrix` ($M^{-1/2}$),
   row-stochastic nonsymmetric normalized affinity `nonsymmNormAffinity` ($M^{-1}W$), symmetric
   normalized affinity `symmNormAffinity` ($Q = M^{-1/2}WM^{-1/2}$), and their similarity identity
   $M^{-1/2} Q M^{1/2} = M^{-1}W$.
4. **Concrete regular tetrahedron pipeline**:
   exact evaluation `tetrahedronSurface_angular_dualDistMatrix_eq` ($D_{ij} = 4/3$ for $i \ne j$)
   and full end-to-end distance-affinity pipelines on `tetrahedronSurface` for both the angular
   distance and the intrinsic two-triangle geodesic distance `sharedEdgeGeodesicDist`.

## Main declarations

* `Papers.arxiv_2012_00478.regDualWeight`, `dualDistMatrix`,
  `dualDistMatrix_self`, `dualDistMatrix_nonneg`, `dualDistMatrix_symm`,
  `dualDistMatrix_eq_zero_iff`, `dualDistMatrix_pos_of_ne`, `dualDistMatrix_triangle`,
  `exists_shortest_path_dualDistMatrix`.
* `Papers.arxiv_2012_00478.meanDistSigma`, `gaussianAffinityMatrix`, `fullAffinityMatrix`.
* `Papers.arxiv_2012_00478.affinityDegree`, `affinityDegreeMatrix`,
  `affinityInvSqrtDegreeMatrix`, `nonsymmNormAffinity`, `nonsymmNormAffinity_eq_inv_mul`,
  `symmNormAffinity`, `affinityInvSqrtDegreeMatrix_mul_symmNormAffinity_mul_sqrt`.
* `Papers.arxiv_2012_00478.tetrahedronSurface_angular_dualDistMatrix_eq`,
  `tetrahedronSurface_distance_affinity_pipeline`,
  `tetrahedronSurface_geodesic_distance_affinity_pipeline`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00478v1`):
* Section 2.1 (lines 150–155): $\varepsilon$-regularized weighted dual graph $G_d$, shortest-path
  distance matrix $D = (d_{ij})$, and its metric axioms.
* Section 2.2 (, Eq. `(\ref{afinidad})`, lines 156–176): Gaussian kernel
  affinity matrix $W$, empirical scale $\sigma$, degree matrix $M$, nonsymmetric normalized
  affinity $M^{-1}W$, and symmetric normalized affinity $Q = M^{-1/2}WM^{-1/2}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_00478

open Matrix SimpleGraph

section DualGraphMetric

variable {F : Type*}

/-- The $\varepsilon$-regularized edge weight for the dual graph: equal to `d₀ i j` when
`0 < d₀ i j` and equal to `ε` otherwise. -/
noncomputable def regDualWeight (d₀ : F → F → ℝ) (ε : ℝ) (i j : F) : ℝ :=
  if 0 < d₀ i j then d₀ i j else ε

/-- Definitional equation for `regDualWeight`. -/
theorem regDualWeight_def (d₀ : F → F → ℝ) (ε : ℝ) :
    regDualWeight d₀ ε = fun i j ↦ if 0 < d₀ i j then d₀ i j else ε := by
  rfl

/-- Evaluation of `regDualWeight` on a pair of faces. -/
theorem regDualWeight_apply (d₀ : F → F → ℝ) (ε : ℝ) (i j : F) :
    regDualWeight d₀ ε i j = if 0 < d₀ i j then d₀ i j else ε := by
  rfl

/-- When the local distance is strictly positive, `regDualWeight` preserves it. -/
@[simp, grind =]
theorem regDualWeight_of_pos {d₀ : F → F → ℝ} {ε : ℝ} {i j : F} (h : 0 < d₀ i j) :
    regDualWeight d₀ ε i j = d₀ i j := by
  rw [regDualWeight_apply]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- When the local distance is nonpositive, `regDualWeight` falls back to `ε`. -/
@[simp, grind =]
theorem regDualWeight_of_nonpos {d₀ : F → F → ℝ} {ε : ℝ} {i j : F} (h : d₀ i j ≤ 0) :
    regDualWeight d₀ ε i j = ε := by
  rw [regDualWeight_apply]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)

/-- For `0 < ε`, the regularized dual edge weight is strictly positive everywhere. -/
theorem regDualWeight_pos {d₀ : F → F → ℝ} {ε : ℝ} (hε : 0 < ε) (i j : F) :
    0 < regDualWeight d₀ ε i j := by
  rw [regDualWeight_apply]
  split_ifs with h
  · exact h
  · exact hε

/-- Symmetry of `regDualWeight` inherited from symmetry of the local face distance `d₀`. -/
theorem regDualWeight_symm {d₀ : F → F → ℝ} (hd₀ : ∀ i j, d₀ i j = d₀ j i) (ε : ℝ) (i j : F) :
    regDualWeight d₀ ε i j = regDualWeight d₀ ε j i := by
  rw [regDualWeight_apply, regDualWeight_apply, hd₀ i j]

/-- For symmetric `d₀` and `0 < ε`, `regDualWeight d₀ ε` is a positive edge weight on any simple
graph `G`. -/
theorem isPosEdgeWeight_regDualWeight (G : SimpleGraph F) {d₀ : F → F → ℝ}
    (hd₀ : ∀ i j, d₀ i j = d₀ j i) {ε : ℝ} (hε : 0 < ε) :
    G.IsPosEdgeWeight (regDualWeight d₀ ε) := by
  rw [SimpleGraph.isPosEdgeWeight_iff]
  exact ⟨fun i j _ ↦ regDualWeight_pos hε i j, regDualWeight_symm hd₀ ε⟩

/-- The all-pairs shortest-path distance matrix $D = (d_{ij})$ of a weighted dual graph `(G, w)`,
defined via `SimpleGraph.weightedDist`. -/
noncomputable def dualDistMatrix (G : SimpleGraph F) (w : F → F → ℝ) : Matrix F F ℝ :=
  Matrix.of fun i j ↦ G.weightedDist w i j

/-- Definitional equation for `dualDistMatrix`. -/
theorem dualDistMatrix_def (G : SimpleGraph F) (w : F → F → ℝ) :
    dualDistMatrix G w = Matrix.of fun i j ↦ G.weightedDist w i j := by
  rfl

/-- Entrywise evaluation of `dualDistMatrix`. -/
@[simp, grind =]
theorem dualDistMatrix_apply (G : SimpleGraph F) (w : F → F → ℝ) (i j : F) :
    dualDistMatrix G w i j = G.weightedDist w i j := by
  rfl

/-- Zero diagonal of `dualDistMatrix` under nonnegative edge weights. -/
theorem dualDistMatrix_self {G : SimpleGraph F} {w : F → F → ℝ}
    (hw : ∀ ⦃x y : F⦄, G.Adj x y → 0 ≤ w x y) (i : F) :
    dualDistMatrix G w i i = 0 := by
  rw [dualDistMatrix_apply]
  exact SimpleGraph.weightedDist_self hw i

/-- Nonnegativity of `dualDistMatrix` under nonnegative edge weights. -/
theorem dualDistMatrix_nonneg {G : SimpleGraph F} {w : F → F → ℝ}
    (hw : ∀ ⦃x y : F⦄, G.Adj x y → 0 ≤ w x y) (i j : F) :
    0 ≤ dualDistMatrix G w i j := by
  rw [dualDistMatrix_apply]
  exact SimpleGraph.weightedDist_nonneg hw i j

/-- Symmetry of `dualDistMatrix` under symmetric edge weights. -/
theorem dualDistMatrix_symm {G : SimpleGraph F} {w : F → F → ℝ}
    (hw : ∀ x y : F, w x y = w y x) (i j : F) :
    dualDistMatrix G w i j = dualDistMatrix G w j i := by
  rw [dualDistMatrix_apply, dualDistMatrix_apply]
  exact SimpleGraph.weightedDist_symm hw i j

/-- Matrix symmetry of `dualDistMatrix` under symmetric edge weights. -/
theorem isSymm_dualDistMatrix {G : SimpleGraph F} {w : F → F → ℝ}
    (hw : ∀ x y : F, w x y = w y x) : (dualDistMatrix G w).IsSymm := by
  ext i j
  exact dualDistMatrix_symm hw j i

/-- Positive definiteness (identity of indiscernibles) of `dualDistMatrix` on a locally finite
connected dual graph with strictly positive edge weights. -/
theorem dualDistMatrix_eq_zero_iff {G : SimpleGraph F} [G.LocallyFinite] (hG : G.Connected)
    {w : F → F → ℝ} (hw : ∀ ⦃x y : F⦄, G.Adj x y → 0 < w x y) {i j : F} :
    dualDistMatrix G w i j = 0 ↔ i = j := by
  rw [dualDistMatrix_apply]
  exact SimpleGraph.weightedDist_eq_zero_iff hG hw

/-- Distinct faces have strictly positive dual-graph distance on a locally finite connected dual
graph with strictly positive edge weights. -/
theorem dualDistMatrix_pos_of_ne {G : SimpleGraph F} [G.LocallyFinite] (hG : G.Connected)
    {w : F → F → ℝ} (hw : ∀ ⦃x y : F⦄, G.Adj x y → 0 < w x y) {i j : F} (hij : i ≠ j) :
    0 < dualDistMatrix G w i j := by
  rw [dualDistMatrix_apply]
  exact SimpleGraph.weightedDist_pos_of_ne hG hw hij

/-- Triangle inequality for `dualDistMatrix` on a connected dual graph with nonnegative edge
weights. -/
theorem dualDistMatrix_triangle {G : SimpleGraph F} (hG : G.Connected) {w : F → F → ℝ}
    (hw : ∀ ⦃x y : F⦄, G.Adj x y → 0 ≤ w x y) (i k j : F) :
    dualDistMatrix G w i j ≤ dualDistMatrix G w i k + dualDistMatrix G w k j := by
  rw [dualDistMatrix_apply, dualDistMatrix_apply, dualDistMatrix_apply]
  exact SimpleGraph.weightedDist_triangle hG hw i k j

/-- On a finite connected dual graph with positive symmetric edge weights, every entry of
`dualDistMatrix` is attained as the weight of a shortest simple path. -/
theorem exists_shortest_path_dualDistMatrix [Finite F] {G : SimpleGraph F} [G.LocallyFinite]
    (hG : G.Connected) {w : F → F → ℝ} (hw : G.IsPosEdgeWeight w) (i j : F) :
    ∃ p : G.Walk i j, p.IsPath ∧ p.weight w = dualDistMatrix G w i j := by
  have hcomp : CompleteSpace (G.WeightedMetric w hG hw) :=
    (SimpleGraph.completeSpace_weightedMetric_iff_forall_closedBall_finite hG hw).mpr
      fun _ _ ↦ Set.toFinite _
  simpa [dualDistMatrix_apply] using
    SimpleGraph.exists_isPath_weight_eq_weightedDist_of_complete hG hw hcomp i j

/-- On a complete graph with constant positive edge weight `c`, the shortest-path distance matrix
evaluates to `0` on the diagonal and `c` off the diagonal. -/
theorem dualDistMatrix_eq_const_of_top [DecidableEq F] {G : SimpleGraph F} (hG : G = ⊤)
    {w : F → F → ℝ} {c : ℝ} (hc : 0 < c) (hw : ∀ i j, i ≠ j → w i j = c) (i j : F) :
    dualDistMatrix G w i j = if i = j then 0 else c := by
  have hnonneg : ∀ ⦃x y : F⦄, G.Adj x y → 0 ≤ w x y := by
    intro x y hxy
    rw [hw x y hxy.ne]
    exact hc.le
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact dualDistMatrix_self hnonneg i
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hadj : G.Adj i j := by
      rw [hG, SimpleGraph.top_adj]
      exact hij
    apply le_antisymm
    · rw [dualDistMatrix_apply, ← hw i j hij]
      exact SimpleGraph.weightedDist_adj_le hnonneg hadj
    · rw [dualDistMatrix_apply, SimpleGraph.weightedDist_def]
      have hne : {r : ℝ | ∃ p : G.Walk i j, p.weight w = r}.Nonempty :=
        ⟨w i j, SimpleGraph.Walk.cons hadj .nil, by simp [SimpleGraph.Walk.weight_cons,
          SimpleGraph.Walk.weight_nil]⟩
      refine le_csInf hne ?_
      rintro r ⟨p, rfl⟩
      cases p with
      | nil => exact absurd rfl hij
      | cons h q =>
        rw [SimpleGraph.Walk.weight_cons, hw _ _ h.ne]
        linarith [SimpleGraph.Walk.weight_nonneg hnonneg q]

end DualGraphMetric

section GaussianAffinity

variable {F : Type*}

/-- The empirical mean-distance scale parameter $\sigma = \frac{1}{|F|^2} \sum_{i,j} D_{ij}$. -/
noncomputable def meanDistSigma [Fintype F] (D : Matrix F F ℝ) : ℝ :=
  (∑ i : F, ∑ j : F, D i j) / (Fintype.card F : ℝ) ^ 2

/-- Definitional equation for `meanDistSigma`. -/
theorem meanDistSigma_def [Fintype F] (D : Matrix F F ℝ) :
    meanDistSigma D = (∑ i : F, ∑ j : F, D i j) / (Fintype.card F : ℝ) ^ 2 := by
  rfl

/-- For a matrix with nonnegative entries, `meanDistSigma D` is nonnegative. -/
theorem meanDistSigma_nonneg [Fintype F] {D : Matrix F F ℝ} (hD : ∀ i j, 0 ≤ D i j) :
    0 ≤ meanDistSigma D := by
  rw [meanDistSigma_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hD i j) (sq_nonneg _)

/-- For a nonnegative distance matrix with at least one strictly positive entry, `meanDistSigma D`
is strictly positive. -/
theorem meanDistSigma_pos [Fintype F] {D : Matrix F F ℝ} (hD : ∀ i j, 0 ≤ D i j)
    {i₀ j₀ : F} (hpos : 0 < D i₀ j₀) : 0 < meanDistSigma D := by
  rw [meanDistSigma_def]
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hinner : D i₀ j₀ ≤ ∑ j : F, D i₀ j :=
    Finset.single_le_sum (fun j _ ↦ hD i₀ j) (Finset.mem_univ j₀)
  have houter : ∑ j : F, D i₀ j ≤ ∑ i : F, ∑ j : F, D i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hD i j) (Finset.mem_univ i₀)
  exact div_pos (lt_of_lt_of_le hpos (le_trans hinner houter)) (sq_pos_of_pos hcard)

/-- The Gaussian kernel affinity matrix with entries $w_{ij} = \exp(-D_{ij} / (2\sigma^2))$. -/
noncomputable def gaussianAffinityMatrix (D : Matrix F F ℝ) (σ : ℝ) : Matrix F F ℝ :=
  Matrix.of fun i j ↦ Real.exp (-D i j / (2 * σ ^ 2))

/-- Definitional equation for `gaussianAffinityMatrix`. -/
theorem gaussianAffinityMatrix_def (D : Matrix F F ℝ) (σ : ℝ) :
    gaussianAffinityMatrix D σ = Matrix.of fun i j ↦ Real.exp (-D i j / (2 * σ ^ 2)) := by
  rfl

/-- Entrywise evaluation of `gaussianAffinityMatrix`. -/
@[simp, grind =]
theorem gaussianAffinityMatrix_apply (D : Matrix F F ℝ) (σ : ℝ) (i j : F) :
    gaussianAffinityMatrix D σ i j = Real.exp (-D i j / (2 * σ ^ 2)) := by
  rfl

/-- Every entry of `gaussianAffinityMatrix` is strictly positive. -/
theorem gaussianAffinityMatrix_pos (D : Matrix F F ℝ) (σ : ℝ) (i j : F) :
    0 < gaussianAffinityMatrix D σ i j := by
  rw [gaussianAffinityMatrix_apply]
  exact Real.exp_pos _

/-- Every entry of `gaussianAffinityMatrix` at a nonnegative distance is at most `1`. -/
theorem gaussianAffinityMatrix_le_one {D : Matrix F F ℝ} (σ : ℝ) {i j : F} (hD : 0 ≤ D i j) :
    gaussianAffinityMatrix D σ i j ≤ 1 := by
  rw [gaussianAffinityMatrix_apply]
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (by positivity)

/-- At a zero diagonal distance entry, the Gaussian kernel affinity equals `1`. -/
theorem gaussianAffinityMatrix_self_of_diag_zero {D : Matrix F F ℝ} (σ : ℝ) {i : F}
    (hii : D i i = 0) : gaussianAffinityMatrix D σ i i = 1 := by
  rw [gaussianAffinityMatrix_apply, hii]
  simp

/-- Symmetry of `gaussianAffinityMatrix` inherited from symmetry of `D`. -/
theorem isSymm_gaussianAffinityMatrix {D : Matrix F F ℝ} (σ : ℝ) (hD : D.IsSymm) :
    (gaussianAffinityMatrix D σ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gaussianAffinityMatrix_apply, gaussianAffinityMatrix_apply,
    hD.apply i j]

/-- The full Gaussian affinity matrix $W$ evaluated at the empirical scale `meanDistSigma D`. -/
noncomputable def fullAffinityMatrix [Fintype F] (D : Matrix F F ℝ) : Matrix F F ℝ :=
  gaussianAffinityMatrix D (meanDistSigma D)

/-- Definitional equation for `fullAffinityMatrix`. -/
theorem fullAffinityMatrix_def [Fintype F] (D : Matrix F F ℝ) :
    fullAffinityMatrix D = gaussianAffinityMatrix D (meanDistSigma D) := by
  rfl

/-- Entrywise evaluation of `fullAffinityMatrix`. -/
@[simp, grind =]
theorem fullAffinityMatrix_apply [Fintype F] (D : Matrix F F ℝ) (i j : F) :
    fullAffinityMatrix D i j = Real.exp (-D i j / (2 * meanDistSigma D ^ 2)) := by
  rfl

/-- Every entry of `fullAffinityMatrix` is strictly positive. -/
theorem fullAffinityMatrix_pos [Fintype F] (D : Matrix F F ℝ) (i j : F) :
    0 < fullAffinityMatrix D i j :=
  gaussianAffinityMatrix_pos D (meanDistSigma D) i j

/-- Every entry of `fullAffinityMatrix` at a nonnegative distance is at most `1`. -/
theorem fullAffinityMatrix_le_one [Fintype F] {D : Matrix F F ℝ} {i j : F} (hD : 0 ≤ D i j) :
    fullAffinityMatrix D i j ≤ 1 :=
  gaussianAffinityMatrix_le_one (meanDistSigma D) hD

/-- At a zero diagonal distance entry, `fullAffinityMatrix` equals `1`. -/
theorem fullAffinityMatrix_self_of_diag_zero [Fintype F] {D : Matrix F F ℝ} {i : F}
    (hii : D i i = 0) : fullAffinityMatrix D i i = 1 :=
  gaussianAffinityMatrix_self_of_diag_zero (meanDistSigma D) hii

/-- Symmetry of `fullAffinityMatrix` inherited from symmetry of `D`. -/
theorem isSymm_fullAffinityMatrix [Fintype F] {D : Matrix F F ℝ} (hD : D.IsSymm) :
    (fullAffinityMatrix D).IsSymm :=
  isSymm_gaussianAffinityMatrix (meanDistSigma D) hD

end GaussianAffinity

section NormalizedAffinity

variable {F : Type*}

/-- The affinity degree $m_{ii} = \sum_j W_{ij}$ of face `i`. -/
def affinityDegree [Fintype F] (W : Matrix F F ℝ) (i : F) : ℝ :=
  ∑ j : F, W i j

/-- Definitional equation for `affinityDegree`. -/
theorem affinityDegree_def [Fintype F] (W : Matrix F F ℝ) :
    affinityDegree W = fun i ↦ ∑ j : F, W i j := by
  rfl

/-- Evaluation of `affinityDegree` at a face. -/
@[simp, grind =]
theorem affinityDegree_apply [Fintype F] (W : Matrix F F ℝ) (i : F) :
    affinityDegree W i = ∑ j : F, W i j := by
  rfl

/-- Every row degree of an entrywise positive affinity matrix on a nonempty face set is strictly
positive. -/
theorem affinityDegree_pos [Fintype F] [Nonempty F] {W : Matrix F F ℝ}
    (hW : ∀ i j, 0 < W i j) (i : F) : 0 < affinityDegree W i := by
  rw [affinityDegree_apply]
  exact Finset.sum_pos (fun j _ ↦ hW i j) Finset.univ_nonempty

/-- A nonnegative affinity matrix with unit diagonal has every row degree at least `1`. -/
theorem one_le_affinityDegree_of_diag_one [Fintype F] {W : Matrix F F ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {i : F} (hdiag : W i i = 1) : 1 ≤ affinityDegree W i := by
  rw [affinityDegree_apply, ← hdiag]
  exact Finset.single_le_sum (fun j _ ↦ hW i j) (Finset.mem_univ i)

/-- The diagonal degree matrix $M = \mathrm{diag}(m_{ii})$ associated with an affinity matrix
`W`. -/
def affinityDegreeMatrix [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) : Matrix F F ℝ :=
  Matrix.diagonal (affinityDegree W)

/-- Definitional equation for `affinityDegreeMatrix`. -/
theorem affinityDegreeMatrix_def [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) :
    affinityDegreeMatrix W = Matrix.diagonal (affinityDegree W) := by
  rfl

/-- Entrywise evaluation of `affinityDegreeMatrix`. -/
@[simp, grind =]
theorem affinityDegreeMatrix_apply [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) (i j : F) :
    affinityDegreeMatrix W i j = if i = j then affinityDegree W i else 0 := by
  rw [affinityDegreeMatrix_def, Matrix.diagonal_apply]

/-- The diagonal inverse-square-root degree matrix $M^{-1/2} = \mathrm{diag}(m_{ii}^{-1/2})$. -/
noncomputable def affinityInvSqrtDegreeMatrix [Fintype F] [DecidableEq F]
    (W : Matrix F F ℝ) : Matrix F F ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (affinityDegree W i))⁻¹

/-- Definitional equation for `affinityInvSqrtDegreeMatrix`. -/
theorem affinityInvSqrtDegreeMatrix_def [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) :
    affinityInvSqrtDegreeMatrix W = Matrix.diagonal fun i ↦ (Real.sqrt (affinityDegree W i))⁻¹ := by
  rfl

/-- Entrywise evaluation of `affinityInvSqrtDegreeMatrix`. -/
@[simp, grind =]
theorem affinityInvSqrtDegreeMatrix_apply [Fintype F] [DecidableEq F]
    (W : Matrix F F ℝ) (i j : F) :
    affinityInvSqrtDegreeMatrix W i j =
      if i = j then (Real.sqrt (affinityDegree W i))⁻¹ else 0 := by
  rw [affinityInvSqrtDegreeMatrix_def, Matrix.diagonal_apply]

/-- Squaring `affinityInvSqrtDegreeMatrix W` yields $M^{-1}$ when all row degrees are positive. -/
theorem affinityInvSqrtDegreeMatrix_sq [Fintype F] [DecidableEq F] {W : Matrix F F ℝ}
    (hpos : ∀ i, 0 < affinityDegree W i) :
    affinityInvSqrtDegreeMatrix W * affinityInvSqrtDegreeMatrix W =
      Matrix.diagonal fun i ↦ (affinityDegree W i)⁻¹ := by
  rw [affinityInvSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← mul_inv, Real.mul_self_sqrt (hpos i).le]

/-- The nonsymmetric normalized affinity matrix $M^{-1} W$. -/
noncomputable def nonsymmNormAffinity [Fintype F] [DecidableEq F]
    (W : Matrix F F ℝ) : Matrix F F ℝ :=
  Matrix.diagonal (fun i ↦ (affinityDegree W i)⁻¹) * W

/-- Definitional equation for `nonsymmNormAffinity`. -/
theorem nonsymmNormAffinity_def [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) :
    nonsymmNormAffinity W = Matrix.diagonal (fun i ↦ (affinityDegree W i)⁻¹) * W := by
  rfl

/-- Entrywise evaluation of `nonsymmNormAffinity`. -/
@[simp, grind =]
theorem nonsymmNormAffinity_apply [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) (i j : F) :
    nonsymmNormAffinity W i j = (affinityDegree W i)⁻¹ * W i j := by
  rw [nonsymmNormAffinity_def, Matrix.diagonal_mul]

/-- Matrix inverse-multiplication identity `(affinityDegreeMatrix W)⁻¹ * W =
nonsymmNormAffinity W` whenever all row degrees are nonzero (so `affinityDegreeMatrix W` is
invertible). -/
theorem nonsymmNormAffinity_eq_inv_mul [Fintype F] [DecidableEq F] {W : Matrix F F ℝ}
    (hdeg : ∀ i, affinityDegree W i ≠ 0) :
    (affinityDegreeMatrix W)⁻¹ * W = nonsymmNormAffinity W := by
  rw [affinityDegreeMatrix_def, Matrix.inv_diagonal, nonsymmNormAffinity_def]
  let u : (F → ℝ)ˣ :=
    ⟨affinityDegree W, fun i ↦ (affinityDegree W i)⁻¹,
      funext fun i ↦ mul_inv_cancel₀ (hdeg i), funext fun i ↦ inv_mul_cancel₀ (hdeg i)⟩
  have hinv : Ring.inverse (affinityDegree W) = fun i ↦ (affinityDegree W i)⁻¹ :=
    Ring.inverse_unit u
  rw [hinv]

/-- Every row of `nonsymmNormAffinity W` sums to `1` whenever the corresponding row degree is
nonzero. -/
theorem sum_nonsymmNormAffinity_row [Fintype F] [DecidableEq F] {W : Matrix F F ℝ} {i : F}
    (hpos : affinityDegree W i ≠ 0) :
    ∑ j : F, nonsymmNormAffinity W i j = 1 := by
  simp_rw [nonsymmNormAffinity_apply, ← Finset.mul_sum, ← affinityDegree_apply]
  exact inv_mul_cancel₀ hpos

/-- The symmetric normalized affinity matrix $Q = M^{-1/2} W M^{-1/2}$. -/
noncomputable def symmNormAffinity [Fintype F] [DecidableEq F]
    (W : Matrix F F ℝ) : Matrix F F ℝ :=
  affinityInvSqrtDegreeMatrix W * W * affinityInvSqrtDegreeMatrix W

/-- Definitional equation for `symmNormAffinity`. -/
theorem symmNormAffinity_def [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) :
    symmNormAffinity W = affinityInvSqrtDegreeMatrix W * W * affinityInvSqrtDegreeMatrix W := by
  rfl

/-- Entrywise evaluation of `symmNormAffinity`. -/
@[simp, grind =]
theorem symmNormAffinity_apply [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) (i j : F) :
    symmNormAffinity W i j =
      (Real.sqrt (affinityDegree W i))⁻¹ * W i j * (Real.sqrt (affinityDegree W j))⁻¹ := by
  rw [symmNormAffinity_def, affinityInvSqrtDegreeMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- Symmetry of `symmNormAffinity W` inherited from symmetry of `W`. -/
theorem isSymm_symmNormAffinity [Fintype F] [DecidableEq F] {W : Matrix F F ℝ} (hW : W.IsSymm) :
    (symmNormAffinity W).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, symmNormAffinity_apply, symmNormAffinity_apply, hW.apply i j]
  ring

/-- Similarity identity $M^{-1/2} Q M^{1/2} = M^{-1} W$ relating the symmetric and nonsymmetric
normalized affinity matrices whenever every row degree is strictly positive. -/
theorem affinityInvSqrtDegreeMatrix_mul_symmNormAffinity_mul_sqrt
    [Fintype F] [DecidableEq F] (W : Matrix F F ℝ) (hpos : ∀ i, 0 < affinityDegree W i) :
    affinityInvSqrtDegreeMatrix W * symmNormAffinity W *
        Matrix.diagonal (fun i ↦ Real.sqrt (affinityDegree W i)) =
      nonsymmNormAffinity W := by
  ext i j
  rw [affinityInvSqrtDegreeMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    symmNormAffinity_apply, nonsymmNormAffinity_apply]
  have hi : Real.sqrt (affinityDegree W i) * Real.sqrt (affinityDegree W i) =
      affinityDegree W i := Real.mul_self_sqrt (hpos i).le
  have hj : Real.sqrt (affinityDegree W j) ≠ 0 := (Real.sqrt_pos.mpr (hpos j)).ne'
  calc
    (Real.sqrt (affinityDegree W i))⁻¹ *
        ((Real.sqrt (affinityDegree W i))⁻¹ * W i j * (Real.sqrt (affinityDegree W j))⁻¹) *
        Real.sqrt (affinityDegree W j)
      = ((Real.sqrt (affinityDegree W i))⁻¹ * (Real.sqrt (affinityDegree W i))⁻¹) * W i j *
          ((Real.sqrt (affinityDegree W j))⁻¹ * Real.sqrt (affinityDegree W j)) := by ring
    _ = (affinityDegree W i)⁻¹ * W i j := by
        rw [← mul_inv, hi, inv_mul_cancel₀ hj, mul_one]

end NormalizedAffinity

section TetrahedronPipeline

/-- On `tetrahedronSurface` with angular local distance ($\eta = 1$, $\varepsilon = 1/10$), the
dual-graph shortest-path distance matrix equals `0` on the diagonal and `4 / 3` off the
diagonal. -/
theorem tetrahedronSurface_angular_dualDistMatrix_eq (i j : Fin 4) :
    dualDistMatrix tetrahedronSurface.dualGraph
      (regDualWeight (angularFaceDist 1 tetrahedronSurface.normal) (1 / 10)) i j =
      if i = j then 0 else 4 / 3 := by
  refine dualDistMatrix_eq_const_of_top tetrahedronSurface_dualGraph_eq_top
    (by norm_num : (0 : ℝ) < 4 / 3) (fun a b hab ↦ ?_) i j
  have hang : angularFaceDist 1 tetrahedronSurface.normal a b = 4 / 3 := by
    rw [angularFaceDist_apply, tetrahedronSurface_inner_normal_ne hab]
    norm_num
  rw [regDualWeight_of_pos (by linarith : 0 < angularFaceDist 1 tetrahedronSurface.normal a b),
    hang]

/-- General distance-and-affinity pipeline theorem: on any finite connected dual graph with at
least two distinct faces, symmetric local face distance `d₀`, and positive regularization `ε`, the
regularized shortest-path distance matrix satisfies all metric axioms with shortest-path
attainment, has strictly positive mean distance scale `meanDistSigma`, and induces a symmetric
positive Gaussian affinity matrix with unit diagonal, row-stochastic `nonsymmNormAffinity`, and
symmetric `symmNormAffinity`. -/
theorem dualDistMatrix_affinity_pipeline {F : Type*} [Fintype F] [DecidableEq F]
    {G : SimpleGraph F} [G.LocallyFinite] (hG : G.Connected) {i₀ j₀ : F} (hne : i₀ ≠ j₀)
    {d₀ : F → F → ℝ} (hd₀ : ∀ i j, d₀ i j = d₀ j i) {ε : ℝ} (hε : 0 < ε) :
    let w := regDualWeight d₀ ε
    let D := dualDistMatrix G w
    let W := fullAffinityMatrix D
    ((∀ i, D i i = 0) ∧ (∀ i j, 0 ≤ D i j) ∧ (∀ i j, D i j = D j i) ∧
      (∀ i j, D i j = 0 ↔ i = j) ∧ (∀ i k j, D i j ≤ D i k + D k j)) ∧
    (∀ i j, ∃ p : G.Walk i j, p.IsPath ∧ p.weight w = D i j) ∧
    0 < meanDistSigma D ∧ W.IsSymm ∧ (∀ i, W i i = 1) ∧
    (∀ i j, 0 < W i j ∧ W i j ≤ 1) ∧
    (∀ i, ∑ j : F, nonsymmNormAffinity W i j = 1) ∧ (symmNormAffinity W).IsSymm := by
  have hw : G.IsPosEdgeWeight (regDualWeight d₀ ε) := isPosEdgeWeight_regDualWeight G hd₀ hε
  have hw_pos : ∀ ⦃x y : F⦄, G.Adj x y → 0 < regDualWeight d₀ ε x y :=
    fun _ _ _ ↦ regDualWeight_pos hε _ _
  have hw_nonneg : ∀ ⦃x y : F⦄, G.Adj x y → 0 ≤ regDualWeight d₀ ε x y :=
    fun _ _ h ↦ (hw_pos h).le
  have hD_nonneg : ∀ i j, 0 ≤ dualDistMatrix G (regDualWeight d₀ ε) i j :=
    fun i j ↦ dualDistMatrix_nonneg hw_nonneg i j
  have hD_symm : (dualDistMatrix G (regDualWeight d₀ ε)).IsSymm :=
    isSymm_dualDistMatrix (regDualWeight_symm hd₀ ε)
  have hD_pos : 0 < dualDistMatrix G (regDualWeight d₀ ε) i₀ j₀ :=
    dualDistMatrix_pos_of_ne hG hw_pos hne
  have hW_pos : ∀ i j, 0 < fullAffinityMatrix (dualDistMatrix G (regDualWeight d₀ ε)) i j :=
    fun i j ↦ fullAffinityMatrix_pos _ i j
  have : Nonempty F := ⟨i₀⟩
  refine ⟨⟨fun i ↦ dualDistMatrix_self hw_nonneg i, hD_nonneg,
      fun i j ↦ dualDistMatrix_symm (regDualWeight_symm hd₀ ε) i j,
      fun i j ↦ dualDistMatrix_eq_zero_iff hG hw_pos,
      fun i k j ↦ dualDistMatrix_triangle hG hw_nonneg i k j⟩,
    fun i j ↦ exists_shortest_path_dualDistMatrix hG hw i j,
    meanDistSigma_pos hD_nonneg hD_pos,
    isSymm_fullAffinityMatrix hD_symm,
    fun i ↦ fullAffinityMatrix_self_of_diag_zero (dualDistMatrix_self hw_nonneg i),
    fun i j ↦ ⟨hW_pos i j, fullAffinityMatrix_le_one (hD_nonneg i j)⟩,
    fun i ↦ sum_nonsymmNormAffinity_row (affinityDegree_pos hW_pos i).ne',
    isSymm_symmNormAffinity (isSymm_fullAffinityMatrix hD_symm)⟩

/-- End-to-end non-vacuity verification of the distance, shortest-path, Gaussian affinity, and
normalized affinity pipeline on `tetrahedronSurface` using the angular face distance. -/
theorem tetrahedronSurface_distance_affinity_pipeline :
    let w := regDualWeight (angularFaceDist 1 tetrahedronSurface.normal) (1 / 10)
    let D := dualDistMatrix tetrahedronSurface.dualGraph w
    let W := fullAffinityMatrix D
    ((∀ i, D i i = 0) ∧ (∀ i j, 0 ≤ D i j) ∧ (∀ i j, D i j = D j i) ∧
      (∀ i j, D i j = 0 ↔ i = j) ∧ (∀ i k j, D i j ≤ D i k + D k j)) ∧
    (∀ i j, ∃ p : tetrahedronSurface.dualGraph.Walk i j, p.IsPath ∧ p.weight w = D i j) ∧
    0 < meanDistSigma D ∧ W.IsSymm ∧ (∀ i, W i i = 1) ∧
    (∀ i j, 0 < W i j ∧ W i j ≤ 1) ∧
    (∀ i, ∑ j : Fin 4, nonsymmNormAffinity W i j = 1) ∧ (symmNormAffinity W).IsSymm := by
  have : tetrahedronSurface.dualGraph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  exact dualDistMatrix_affinity_pipeline tetrahedronSurface_dualGraph_connected
    (by decide : (0 : Fin 4) ≠ 1) (angularFaceDist_comm 1 tetrahedronSurface.normal) (by norm_num)

/-- End-to-end non-vacuity verification of the distance, shortest-path, Gaussian affinity, and
normalized affinity pipeline on `tetrahedronSurface` using the intrinsic two-triangle geodesic
distance `TriangulatedSurface.sharedEdgeGeodesicDist` (which is strictly positive on every dual
edge of `tetrahedronSurface`). -/
theorem tetrahedronSurface_geodesic_distance_affinity_pipeline :
    let w := regDualWeight tetrahedronSurface.sharedEdgeGeodesicDist (1 / 10)
    let D := dualDistMatrix tetrahedronSurface.dualGraph w
    let W := fullAffinityMatrix D
    (∀ i j, tetrahedronSurface.dualGraph.Adj i j →
      w i j = tetrahedronSurface.sharedEdgeGeodesicDist i j) ∧
    ((∀ i, D i i = 0) ∧ (∀ i j, 0 ≤ D i j) ∧ (∀ i j, D i j = D j i) ∧
      (∀ i j, D i j = 0 ↔ i = j) ∧ (∀ i k j, D i j ≤ D i k + D k j)) ∧
    (∀ i j, ∃ p : tetrahedronSurface.dualGraph.Walk i j, p.IsPath ∧ p.weight w = D i j) ∧
    0 < meanDistSigma D ∧ W.IsSymm ∧ (∀ i, W i i = 1) ∧
    (∀ i j, 0 < W i j ∧ W i j ≤ 1) ∧
    (∀ i, ∑ j : Fin 4, nonsymmNormAffinity W i j = 1) ∧ (symmNormAffinity W).IsSymm := by
  have : tetrahedronSurface.dualGraph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  refine ⟨fun i j hadj ↦ regDualWeight_of_pos
      (tetrahedronSurface.sharedEdgeGeodesicDist_pos_of_barycenter_ne hadj
        (tetrahedronSurface_barycenter_ne_of_ne hadj.ne)),
    dualDistMatrix_affinity_pipeline tetrahedronSurface_dualGraph_connected
      (by decide : (0 : Fin 4) ≠ 1) tetrahedronSurface.sharedEdgeGeodesicDist_comm (by norm_num)⟩

end TetrahedronPipeline

end Papers.arxiv_2012_00478
