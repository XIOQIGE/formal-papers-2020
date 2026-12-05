module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Elser nuclei sum
   revisited", arXiv:2009.11527 (v9), https://arxiv.org/abs/2009.11527v9, DOI:
   https://doi.org/10.46298/dmtcs.7012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Antimatroid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Papers.arxiv_2009_11527.Defs
public import Papers.arxiv_2009_11527.ShadeMaps
public import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Antimatroids and Inclusion-Reversing Shade Maps (`arXiv:2009.11527v9`)

This module formalizes Subsection 4.3 ("Antimatroids and inclusion-reversing shade maps") of
Darij Grinberg, *The Elser nuclei sum revisited* (`arXiv:2009.11527v9`), bridging the canonical
antimatroidal quasi-closure framework in `PaperLib.Combinatorics.GraphConvexity.Antimatroid`
with inclusion-reversing shade maps under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_11527.IsConvexGeometry`,
  `Papers.arxiv_2009_11527.isConvexGeometry_downsetClosure`,
  `Papers.arxiv_2009_11527.isConvexGeometry_orderIntervalClosure`,
  `Papers.arxiv_2009_11527.affineConvexClosure`,
  `Papers.arxiv_2009_11527.isConvexGeometry_affineConvexClosure`: convex geometries and poset /
  affine-space examples.
- `Papers.arxiv_2009_11527.BlocksEdgePath`,
  `Papers.arxiv_2009_11527.lineSearchPathClosure`,
  `Papers.arxiv_2009_11527.BlocksEdgeWalk`,
  `Papers.arxiv_2009_11527.lineSearchWalkClosure`,
  `Papers.arxiv_2009_11527.not_isClosureOp_lineSearchPathClosure_bouquet`: path-blocking and
  walk-blocking line-search antimatroids on multigraphs, their equivalence on loopless graphs, and
  the connected 1-vertex bouquet loop counterexample.
- `Papers.arxiv_2009_11527.antimatroidalQuasiClosureEquivConvexGeometry`,
  `Papers.arxiv_2009_11527.antimatroidShade`,
  `Papers.arxiv_2009_11527.isInclusionReversing_antimatroidShade`,
  `Papers.arxiv_2009_11527.isShadeMap_antimatroidShade`: ghost-element reduction, the
  inclusion-reversing shade map induced by an antimatroidal quasi-closure operator, and links to
  poset, affine, and line-search edge shades.
- `Papers.arxiv_2009_11527.antimatroidClosureOfShade`,
  `Papers.arxiv_2009_11527.antimatroidClosureOfShade_antimatroidShade`,
  `Papers.arxiv_2009_11527.isQuasiClosureOp_antimatroidClosureOfShade`,
  `Papers.arxiv_2009_11527.isAntimatroidal_antimatroidClosureOfShade`,
  `Papers.arxiv_2009_11527.antimatroidShade_antimatroidClosureOfShade`,
  `Papers.arxiv_2009_11527.incRevShadeEquivAntimatroid`,
  `Papers.arxiv_2009_11527.incPresShadeEquivAntimatroid`: inverse reconstruction maps and the
  cryptomorphic bijection between inclusion-reversing shade maps and antimatroidal quasi-closure
  operators on finite sets.

## Source correspondence

- `elsersum-journal.tex` (`def.antimat`, `exa.antimat.low`,
  `exa.antimat.interval`, `exa.antimat.convex`): `IsConvexGeometry`,
  `isConvexGeometry_downsetClosure`, `isConvexGeometry_orderIntervalClosure`,
  `affineConvexClosure`, `isConvexGeometry_affineConvexClosure`.
- `elsersum-journal.tex` (`exa.antimat.linesearch`):
  `BlocksEdgePath`, `lineSearchPathClosure`, `BlocksEdgeWalk`, `lineSearchWalkClosure`,
  `isQuasiClosureOp_lineSearchPathClosure`, `isAntimatroidal_lineSearchPathClosure`,
  `isQuasiClosureOp_lineSearchWalkClosure`, `isAntimatroidal_lineSearchWalkClosure`,
  `lineSearchPathClosure_eq_lineSearchWalkClosure`, `isClosureOp_lineSearchWalkClosure`,
  `isClosureOp_lineSearchPathClosure`, `not_isClosureOp_lineSearchPathClosure_bouquet`.
- `elsersum-journal.tex` (`prop.antimat.cl-vs-qcl`):
  `quasiClosureEquivClosureCompl_eq`, `antimatroidalQuasiClosureEquivClosureCompl_coe_eq`,
  `antimatroidalQuasiClosureEquivConvexGeometry`.
- `elsersum-journal.tex` (`thm.antimat.Shade`,
  `lem.antimat.clos-add`, `lem.antimat.nicer`): `antimatroidShade`,
  `quasiClosureOp_insert_eq_self_of_mem`, `antimatroidal_mem_of_mem_insert_of_mem_insert`,
  `isInclusionReversing_antimatroidShade`, `isShadeMap_antimatroidShade`,
  `antimatroidShade_downsetClosure`, `antimatroidShade_affineConvexClosure`,
  `antimatroidShade_lineSearchWalkClosure`, `antimatroidShade_lineSearchPathClosure`.
- `elsersum-journal.tex` (`prop.antimat.recover-tau`,
  `prop.antimat.tau-from-Shade`, `lem.Shade.FuG`, `prop.antimat.recover-Shade`,
  `thm.antimat.Shade.inc-rev-class`): `antimatroidClosureOfShade`,
  `antimatroidClosureOfShade_antimatroidShade`, `shade_union_eq_of_finite_disjoint`,
  `isQuasiClosureOp_antimatroidClosureOfShade`,
  `isAntimatroidal_antimatroidClosureOfShade`, `antimatroidShade_antimatroidClosureOfShade`,
  `incRevShadeEquivAntimatroid`, `incPresShadeEquivAntimatroid`.

## Formalization notes

In `elsersum-journal.tex` (`exa.antimat.linesearch` and the
remark following `thm.antimat.Shade`), the paper allows multigraphs with self-loops while stating
that path-blocking defines a grounded closure operator whenever `Γ` is connected and corresponds
via `dualShade` to `edgeShade`. On a connected multigraph with a self-loop such as the 1-vertex
bouquet `Graph.bouquet () {()}`, no vertex-simple path (`Graph.Walk.IsPath`) traverses a loop, so
`lineSearchPathClosure Γ () ∅ = Set.univ ≠ ∅` and
`antimatroidShade (lineSearchPathClosure Γ ()) ∅ ≠ dualShade (edgeShadeSub Γ ()) ∅`. Both
statements hold verbatim for walk-blocking (`lineSearchWalkClosure`, assuming `v ∈ V(Γ)` for
groundedness) and for `lineSearchPathClosure` when `Γ.Loopless` (with `v ∈ V(Γ)` for groundedness).
-/

public section

namespace Papers.arxiv_2009_11527

open scoped Graph

/-! ### Convex geometries and poset / affine antimatroids -/

section DefinitionsAndExamples

/-- A closure operator `τ : Set E → Set E` defines a *convex geometry* on `E` if it is both a
grounded closure operator (`Set.IsClosureOp τ`, i.e., extensive, monotone, idempotent, and
`τ ∅ = ∅`) and antimatroidal (`Set.IsAntimatroidal τ`). -/
def IsConvexGeometry {E : Type*} (τ : Set E → Set E) : Prop :=
  Set.IsClosureOp τ ∧ Set.IsAntimatroidal τ

theorem isConvexGeometry_def {E : Type*} (τ : Set E → Set E) :
    IsConvexGeometry τ ↔ Set.IsClosureOp τ ∧ Set.IsAntimatroidal τ := Iff.rfl

theorem isConvexGeometry_iff {E : Type*} {τ : Set E → Set E} :
    IsConvexGeometry τ ↔ Set.IsClosureOp τ ∧ Set.IsAntimatroidal τ := Iff.rfl

/-- Projection from `IsConvexGeometry` to `Set.IsClosureOp`. -/
theorem IsConvexGeometry.isClosureOp {E : Type*} {τ : Set E → Set E}
    (hτ : IsConvexGeometry τ) : Set.IsClosureOp τ := hτ.1

/-- Projection from `IsConvexGeometry` to `Set.IsQuasiClosureOp`. -/
theorem IsConvexGeometry.isQuasiClosureOp {E : Type*} {τ : Set E → Set E}
    (hτ : IsConvexGeometry τ) : Set.IsQuasiClosureOp τ := hτ.1.isQuasiClosureOp

/-- Projection from `IsConvexGeometry` to `Set.IsAntimatroidal`. -/
theorem IsConvexGeometry.isAntimatroidal {E : Type*} {τ : Set E → Set E}
    (hτ : IsConvexGeometry τ) : Set.IsAntimatroidal τ := hτ.2

/-- Groundedness of a convex geometry: `τ ∅ = ∅`. -/
theorem IsConvexGeometry.empty {E : Type*} {τ : Set E → Set E}
    (hτ : IsConvexGeometry τ) : τ ∅ = ∅ := hτ.1.empty

/-- On a finite ground type `E`, a grounded closure operator `τ` forms a convex geometry iff
its closed sets form a Minkowski–Krein–Milman convex geometry (`Set.IsConvexGeometryFamily`). -/
theorem isConvexGeometry_iff_isConvexGeometryFamily_closedSets {E : Type*} [Finite E]
    {τ : Set E → Set E} (hτ : Set.IsClosureOp τ) :
    IsConvexGeometry τ ↔ Set.IsConvexGeometryFamily (Set.closedSets τ) :=
  ⟨fun h ↦ hτ.isAntimatroidal_iff_isConvexGeometryFamily_closedSets.mp h.2,
    fun h ↦ ⟨hτ, hτ.isAntimatroidal_iff_isConvexGeometryFamily_closedSets.mpr h⟩⟩

/-- **Example 4.13 (`exa.antimat.low`)**: the poset downset closure `Set.downsetClosure` is an
antimatroidal closure operator (convex geometry) on every partial order `E`. -/
theorem isConvexGeometry_downsetClosure {E : Type*} [PartialOrder E] :
    IsConvexGeometry (Set.downsetClosure : Set E → Set E) :=
  ⟨Set.isClosureOp_downsetClosure, Set.isAntimatroidal_downsetClosure⟩

/-- **Example 4.14 (`exa.antimat.interval`)**: the poset order-interval closure
`Set.orderIntervalClosure` is an antimatroidal closure operator (convex geometry) on every
partial order `E`. -/
theorem isConvexGeometry_orderIntervalClosure {E : Type*} [PartialOrder E] :
    IsConvexGeometry (Set.orderIntervalClosure : Set E → Set E) :=
  ⟨Set.isClosureOp_orderIntervalClosure, Set.isAntimatroidal_orderIntervalClosure⟩

/-- The affine convex-combination closure operator on a finite point configuration `E : Set A` in
a real affine space `A`, mapping `F : Set ↥E` to all `e : ↥E` in the convex hull of `F`. -/
def affineConvexClosure {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (E : Set A) [Finite E] (F : Set ↥E) : Set ↥E :=
  {e : ↥E | AffineSpace.IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.1}

theorem affineConvexClosure_def {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (E : Set A) [Finite E] :
    affineConvexClosure E = fun F : Set ↥E ↦
      {e : ↥E | AffineSpace.IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.1} := by
  rfl

@[simp, grind =] theorem mem_affineConvexClosure_iff {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] {E : Set A} [Finite E] {F : Set ↥E} {e : ↥E} :
    e ∈ affineConvexClosure E F ↔
      AffineSpace.IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.1 := Iff.rfl

/-- **Example 4.15 (`exa.antimat.convex`)**: on any finite subset `E : Set A` of a real affine
space `A`, `affineConvexClosure E` is an antimatroidal closure operator (convex geometry). -/
theorem isConvexGeometry_affineConvexClosure {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Set A) [Finite E] : IsConvexGeometry (affineConvexClosure E) := by
  rw [isConvexGeometry_iff, affineConvexClosure_def]
  exact ⟨AffineSpace.isClosureOp_convexCombination_toFinset_subtype,
    AffineSpace.isAntimatroidal_convexCombination_toFinset_subtype⟩

/-- `Finset` specialization of Example 4.15: `affineConvexClosure (E : Set A)` is a convex
geometry. -/
theorem isConvexGeometry_affineConvexClosure_finset {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Finset A) : IsConvexGeometry (affineConvexClosure (E : Set A)) :=
  isConvexGeometry_affineConvexClosure (E : Set A)

end DefinitionsAndExamples

/-! ### Line-search antimatroids on multigraphs and bouquet loop counterexample -/

section LineSearchAntimatroid

variable {V E : Type*}

/-- Relative to root vertex `v`, `F : Set E(Γ)` *path-blocks* `e : E(Γ)` if every vertex-simple
path `p` of `Γ` containing both `v` and `e.1` contains at least one edge of `F`. -/
def BlocksEdgePath (Γ : Graph V E) (v : V) (F : Set E(Γ)) (e : E(Γ)) : Prop :=
  ∀ ⦃x y : V⦄ (p : Γ.Walk x y), p.IsPath → v ∈ p.support → e.1 ∈ p.edges →
    ∃ f ∈ F, f.1 ∈ p.edges

theorem blocksEdgePath_def (Γ : Graph V E) (v : V) (F : Set E(Γ)) (e : E(Γ)) :
    BlocksEdgePath Γ v F e ↔ ∀ ⦃x y : V⦄ (p : Γ.Walk x y), p.IsPath →
      v ∈ p.support → e.1 ∈ p.edges → ∃ f ∈ F, f.1 ∈ p.edges := Iff.rfl

theorem blocksEdgePath_iff {Γ : Graph V E} {v : V} {F : Set E(Γ)} {e : E(Γ)} :
    BlocksEdgePath Γ v F e ↔ ∀ ⦃x y : V⦄ (p : Γ.Walk x y), p.IsPath →
      v ∈ p.support → e.1 ∈ p.edges → ∃ f ∈ F, f.1 ∈ p.edges := Iff.rfl

/-- Path-blocking line-search operator on `Set E(Γ)` rooted at `v`. -/
def lineSearchPathClosure (Γ : Graph V E) (v : V) (F : Set E(Γ)) : Set E(Γ) :=
  {e : E(Γ) | BlocksEdgePath Γ v F e}

theorem lineSearchPathClosure_def (Γ : Graph V E) (v : V) :
    lineSearchPathClosure Γ v = fun F ↦ {e : E(Γ) | BlocksEdgePath Γ v F e} := by rfl

@[simp, grind =] theorem mem_lineSearchPathClosure_iff {Γ : Graph V E} {v : V}
    {F : Set E(Γ)} {e : E(Γ)} :
    e ∈ lineSearchPathClosure Γ v F ↔ BlocksEdgePath Γ v F e := Iff.rfl

/-- Relative to root vertex `v`, `F : Set E(Γ)` *walk-blocks* `e : E(Γ)` if every walk `p` of
`Γ` containing both `v` and `e.1` contains at least one edge of `F`. -/
def BlocksEdgeWalk (Γ : Graph V E) (v : V) (F : Set E(Γ)) (e : E(Γ)) : Prop :=
  ∀ ⦃x y : V⦄ (p : Γ.Walk x y), v ∈ p.support → e.1 ∈ p.edges → ∃ f ∈ F, f.1 ∈ p.edges

theorem blocksEdgeWalk_def (Γ : Graph V E) (v : V) (F : Set E(Γ)) (e : E(Γ)) :
    BlocksEdgeWalk Γ v F e ↔
      ∀ ⦃x y : V⦄ (p : Γ.Walk x y), v ∈ p.support → e.1 ∈ p.edges → ∃ f ∈ F, f.1 ∈ p.edges :=
  Iff.rfl

theorem blocksEdgeWalk_iff {Γ : Graph V E} {v : V} {F : Set E(Γ)} {e : E(Γ)} :
    BlocksEdgeWalk Γ v F e ↔
      ∀ ⦃x y : V⦄ (p : Γ.Walk x y), v ∈ p.support → e.1 ∈ p.edges → ∃ f ∈ F, f.1 ∈ p.edges :=
  Iff.rfl

/-- Walk-blocking line-search operator on `Set E(Γ)` rooted at `v`. -/
def lineSearchWalkClosure (Γ : Graph V E) (v : V) (F : Set E(Γ)) : Set E(Γ) :=
  {e : E(Γ) | BlocksEdgeWalk Γ v F e}

theorem lineSearchWalkClosure_def (Γ : Graph V E) (v : V) :
    lineSearchWalkClosure Γ v = fun F ↦ {e : E(Γ) | BlocksEdgeWalk Γ v F e} := by rfl

@[simp, grind =] theorem mem_lineSearchWalkClosure_iff {Γ : Graph V E} {v : V}
    {F : Set E(Γ)} {e : E(Γ)} :
    e ∈ lineSearchWalkClosure Γ v F ↔ BlocksEdgeWalk Γ v F e := Iff.rfl

/-- Splitting a walk containing `v` and `e₀` yields a subwalk starting at `v` that traverses
`e₀` once at its final step and avoids `e₀` on the prefix. -/
private lemma exists_walk_append_isLink_notMem_edges {Γ : Graph V E} {v : V} {e₀ : E} :
    ∀ n : ℕ, ∀ {a b : V} (p : Γ.Walk a b), p.length = n → v ∈ p.support → e₀ ∈ p.edges →
      ∃ (w u : V) (_ : Γ.IsLink e₀ w u) (q : Γ.Walk v w),
        q.edges ⊆ p.edges ∧ e₀ ∉ q.edges := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hv he
    rcases Graph.Walk.mem_edges_iff_exists_append.mp he with ⟨u₁, u₂, hlink, q, r, rfl⟩
    have hv_split : v ∈ q.support ∨ v ∈ r.support := by
      simpa [Graph.Walk.support_append, Graph.Walk.support_cons] using hv
    rcases hv_split with hvq | hvr
    · have hq₁_sub : (q.dropUntil v hvq).edges ⊆ (q.append (.cons e₀ hlink r)).edges := by
        intro e' he'
        rw [Graph.Walk.edges_append]
        exact List.mem_append_left _ (q.edges_dropUntil_subset_edges hvq he')
      by_cases heq₁ : e₀ ∈ (q.dropUntil v hvq).edges
      · have hlen_q₁ : (q.dropUntil v hvq).length < n := by
          have hle := q.length_dropUntil_le_length hvq
          rw [← hlen, Graph.Walk.length_append, Graph.Walk.length_cons]
          omega
        obtain ⟨w, u, hlink', q', hsub', hnot'⟩ :=
          ih _ hlen_q₁ (q.dropUntil v hvq) rfl (q.dropUntil v hvq).start_mem_support heq₁
        exact ⟨w, u, hlink', q', List.Subset.trans hsub' hq₁_sub, hnot'⟩
      · exact ⟨u₁, u₂, hlink, q.dropUntil v hvq, hq₁_sub, heq₁⟩
    · have hr₁_sub : ((r.takeUntil v hvr).reverse).edges ⊆
          (q.append (.cons e₀ hlink r)).edges := by
        intro e' he'
        rw [Graph.Walk.edges_reverse, List.mem_reverse] at he'
        rw [Graph.Walk.edges_append, Graph.Walk.edges_cons]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (r.edges_takeUntil_subset_edges hvr he'))
      by_cases her₁ : e₀ ∈ (r.takeUntil v hvr).reverse.edges
      · have hlen_r₁ : (r.takeUntil v hvr).reverse.length < n := by
          have hle := r.length_takeUntil_le_length hvr
          rw [Graph.Walk.length_reverse]
          rw [← hlen, Graph.Walk.length_append, Graph.Walk.length_cons]
          omega
        obtain ⟨w, u, hlink', q', hsub', hnot'⟩ :=
          ih _ hlen_r₁ (r.takeUntil v hvr).reverse rfl
            (r.takeUntil v hvr).reverse.start_mem_support her₁
        exact ⟨w, u, hlink', q', List.Subset.trans hsub' hr₁_sub, hnot'⟩
      · exact ⟨u₂, u₁, hlink.symm, (r.takeUntil v hvr).reverse, hr₁_sub, her₁⟩

/-- For any multigraph `Γ` and root `v`, `lineSearchPathClosure Γ v` is a quasi-closure
operator on `Set E(Γ)`. -/
theorem isQuasiClosureOp_lineSearchPathClosure (Γ : Graph V E) (v : V) :
    Set.IsQuasiClosureOp (lineSearchPathClosure Γ v) := by
  rw [Set.isQuasiClosureOp_iff]
  refine ⟨fun F e he _ _ _ _ _ he_p ↦ ⟨e, he, he_p⟩,
    fun A B hAB e he x y p hp hv hep ↦ ?_,
    fun F ↦ Set.Subset.antisymm (fun e he x y p hp hv hep ↦ ?_)
      (fun e he _ _ _ _ _ he_p ↦ ⟨e, he, he_p⟩)⟩
  · obtain ⟨f, hfA, hfp⟩ := (mem_lineSearchPathClosure_iff.mp he) p hp hv hep
    exact ⟨f, hAB hfA, hfp⟩
  · obtain ⟨g, hg, hgp⟩ := (mem_lineSearchPathClosure_iff.mp he) p hp hv hep
    exact (mem_lineSearchPathClosure_iff.mp hg) p hp hv hgp

/-- For any multigraph `Γ` and root `v`, `lineSearchPathClosure Γ v` is antimatroidal on
`Set E(Γ)`. -/
theorem isAntimatroidal_lineSearchPathClosure (Γ : Graph V E) (v : V) :
    Set.IsAntimatroidal (lineSearchPathClosure Γ v) := by
  rw [Set.isAntimatroidal_iff]
  intro X y z hy _ hne hzins hyins
  rw [mem_lineSearchPathClosure_iff, blocksEdgePath_iff] at hy
  push Not at hy
  rcases hy with ⟨a, b, p, hp, hv, hyp, hnoX⟩
  obtain ⟨f, hfins, hfp⟩ := (mem_lineSearchPathClosure_iff.mp hyins) p hp hv hyp
  have hzp : z.1 ∈ p.edges := by
    rcases hfins with rfl | hfX
    · exact hfp
    · exact (hnoX f hfX hfp).elim
  rcases Graph.Walk.mem_edges_iff_exists_append.mp hyp with ⟨u₁, u₂, hlink, q, r, rfl⟩
  have hnodup_sup : (q.support ++ r.support).Nodup := by
    simpa [Graph.Walk.support_append, Graph.Walk.support_cons] using hp.support_nodup
  have hq_nodup : q.support.Nodup := (List.nodup_append.mp hnodup_sup).1
  have hr_nodup : r.support.Nodup := (List.nodup_append.mp hnodup_sup).2.1
  have hdisj_sup : ∀ w ∈ q.support, w ∉ r.support := fun w hwq hwr ↦
    (List.nodup_append.mp hnodup_sup).2.2 w hwq w hwr rfl
  have hnodup_edges : (q.edges ++ y.1 :: r.edges).Nodup := by
    simpa [Graph.Walk.edges_append, Graph.Walk.edges_cons] using
      (Graph.Walk.isTrail_def _).mp hp.isTrail
  have hy_not_q : y.1 ∉ q.edges := fun hyq ↦
    (List.nodup_append.mp hnodup_edges).2.2 y.1 hyq y.1 List.mem_cons_self rfl
  have hy_not_r : y.1 ∉ r.edges :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup_edges).2.1).1
  have hz_split : z.1 ∈ q.edges ∨ z.1 ∈ r.edges := by
    rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, List.mem_append, List.mem_cons] at hzp
    rcases hzp with hzq | hzy | hzr
    · exact Or.inl hzq
    · exact (hne (Subtype.ext hzy.symm)).elim
    · exact Or.inr hzr
  have hv_split : v ∈ q.support ∨ v ∈ r.support := by
    simpa [Graph.Walk.support_append, Graph.Walk.support_cons] using hv
  rcases hv_split with hvq | hvr
  · rcases hz_split with hzq | hzr
    · obtain ⟨f, hf, hfq⟩ := (mem_lineSearchPathClosure_iff.mp hzins) q
        ((Graph.Walk.isPath_def _).mpr hq_nodup) hvq hzq
      rcases hf with rfl | hfX
      · exact hy_not_q hfq
      · exact hnoX f hfX (by rw [Graph.Walk.edges_append]; exact List.mem_append_left _ hfq)
    · let p' : Γ.Walk a u₂ := q.append hlink.toWalk
      have hp'_path : p'.IsPath := by
        rw [Graph.Walk.isPath_def]
        have hu₂_not_q : u₂ ∉ q.support := fun hu₂ ↦ hdisj_sup u₂ hu₂ r.start_mem_support
        have hsup' : p'.support = q.support ++ [u₂] := by
          simp [p', Graph.Walk.support_append, Graph.IsLink.support_toWalk]
        rw [hsup']
        refine List.nodup_append.mpr ⟨hq_nodup, List.nodup_singleton u₂, fun x hx w hw ↦ ?_⟩
        simp only [List.mem_singleton] at hw
        rintro rfl
        exact hu₂_not_q (hw ▸ hx)
      have hvp' : v ∈ p'.support := by
        simp [p', Graph.Walk.support_append, Graph.IsLink.support_toWalk, hvq]
      have hyp' : y.1 ∈ p'.edges := by
        simp [p', Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
      have hzp' : z.1 ∉ p'.edges := by
        simp only [p', Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
          List.mem_singleton]
        rintro (hzq | hzy)
        · exact (List.nodup_append.mp hnodup_edges).2.2 z.1 hzq z.1
            (List.mem_cons_of_mem _ hzr) rfl
        · exact hne (Subtype.ext hzy.symm)
      obtain ⟨f, hf, hfp'⟩ := (mem_lineSearchPathClosure_iff.mp hyins) p' hp'_path hvp' hyp'
      rcases hf with rfl | hfX
      · exact hzp' hfp'
      · simp only [p', Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
          List.mem_singleton] at hfp'
        rcases hfp' with hfq | hfe
        · exact hnoX f hfX (by rw [Graph.Walk.edges_append]; exact List.mem_append_left _ hfq)
        · exact hnoX f hfX (by rw [Graph.Walk.edges_append, Graph.Walk.edges_cons]; simp [hfe])
  · rcases hz_split with hzq | hzr
    · let p'' : Γ.Walk u₁ b := Graph.Walk.cons y.1 hlink r
      have hp''_path : p''.IsPath := by
        rw [Graph.Walk.isPath_cons]
        exact ⟨(Graph.Walk.isPath_def _).mpr hr_nodup,
          fun hu₁ ↦ hdisj_sup u₁ q.end_mem_support hu₁⟩
      have hvp'' : v ∈ p''.support := by simp [p'', Graph.Walk.support_cons, hvr]
      have hyp'' : y.1 ∈ p''.edges := by simp [p'', Graph.Walk.edges_cons]
      have hzp'' : z.1 ∉ p''.edges := by
        simp only [p'', Graph.Walk.edges_cons, List.mem_cons]
        rintro (hzy | hzr)
        · exact hne (Subtype.ext hzy.symm)
        · exact (List.nodup_append.mp hnodup_edges).2.2 z.1 hzq z.1
            (List.mem_cons_of_mem _ hzr) rfl
      obtain ⟨f, hf, hfp''⟩ := (mem_lineSearchPathClosure_iff.mp hyins) p'' hp''_path hvp'' hyp''
      rcases hf with rfl | hfX
      · exact hzp'' hfp''
      · exact hnoX f hfX (by rw [Graph.Walk.edges_append]; exact List.mem_append_right _ hfp'')
    · obtain ⟨f, hf, hfr⟩ := (mem_lineSearchPathClosure_iff.mp hzins) r
        ((Graph.Walk.isPath_def _).mpr hr_nodup) hvr hzr
      rcases hf with rfl | hfX
      · exact hy_not_r hfr
      · exact hnoX f hfX
          (by rw [Graph.Walk.edges_append, Graph.Walk.edges_cons]; simp [hfr])

/-- For any multigraph `Γ` and root `v`, `lineSearchWalkClosure Γ v` is a quasi-closure
operator on `Set E(Γ)`. -/
theorem isQuasiClosureOp_lineSearchWalkClosure (Γ : Graph V E) (v : V) :
    Set.IsQuasiClosureOp (lineSearchWalkClosure Γ v) := by
  rw [Set.isQuasiClosureOp_iff]
  refine ⟨fun F e he _ _ _ _ he_p ↦ ⟨e, he, he_p⟩,
    fun A B hAB e he x y p hv hep ↦ ?_,
    fun F ↦ Set.Subset.antisymm (fun e he x y p hv hep ↦ ?_)
      (fun e he _ _ _ _ he_p ↦ ⟨e, he, he_p⟩)⟩
  · obtain ⟨f, hfA, hfp⟩ := (mem_lineSearchWalkClosure_iff.mp he) p hv hep
    exact ⟨f, hAB hfA, hfp⟩
  · obtain ⟨g, hg, hgp⟩ := (mem_lineSearchWalkClosure_iff.mp he) p hv hep
    exact (mem_lineSearchWalkClosure_iff.mp hg) p hv hgp

/-- For any multigraph `Γ` and root `v`, `lineSearchWalkClosure Γ v` is antimatroidal on
`Set E(Γ)`. -/
theorem isAntimatroidal_lineSearchWalkClosure (Γ : Graph V E) (v : V) :
    Set.IsAntimatroidal (lineSearchWalkClosure Γ v) := by
  rw [Set.isAntimatroidal_iff]
  intro X y z hy _ hne hzins hyins
  rw [mem_lineSearchWalkClosure_iff, blocksEdgeWalk_iff] at hy
  push Not at hy
  rcases hy with ⟨a, b, p, hv, hyp, hnoX⟩
  obtain ⟨w, u, hlink, q, hq_sub, hy_not_q⟩ :=
    exists_walk_append_isLink_notMem_edges p.length p rfl hv hyp
  let p₁ : Γ.Walk v u := q.append hlink.toWalk
  have hvp₁ : v ∈ p₁.support := p₁.start_mem_support
  have hyp₁ : y.1 ∈ p₁.edges := by simp [p₁, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
  obtain ⟨f, hf, hfp₁⟩ := (mem_lineSearchWalkClosure_iff.mp hyins) p₁ hvp₁ hyp₁
  have hzq : z.1 ∈ q.edges := by
    rcases hf with rfl | hfX
    · simp only [p₁, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
        List.mem_singleton] at hfp₁
      exact hfp₁.resolve_right fun hzy ↦ hne (Subtype.ext hzy.symm)
    · simp only [p₁, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
        List.mem_singleton] at hfp₁
      rcases hfp₁ with hfq | hfy
      · exact (hnoX f hfX (hq_sub hfq)).elim
      · exact (hnoX f hfX (hfy ▸ hyp)).elim
  obtain ⟨g, hg, hgq⟩ := (mem_lineSearchWalkClosure_iff.mp hzins) q q.start_mem_support hzq
  rcases hg with rfl | hgX
  · exact hy_not_q hgq
  · exact hnoX g hgX (hq_sub hgq)

/-- On any loopless graph `Γ`, path-blocking and walk-blocking coincide. -/
theorem lineSearchPathClosure_eq_lineSearchWalkClosure (Γ : Graph V E) [Γ.Loopless] (v : V) :
    lineSearchPathClosure Γ v = lineSearchWalkClosure Γ v := by
  classical
  ext F e
  simp only [mem_lineSearchPathClosure_iff, mem_lineSearchWalkClosure_iff, blocksEdgePath_iff,
    blocksEdgeWalk_iff]
  refine ⟨fun h x y p hv hep ↦ ?_, fun h x y p _ hv hep ↦ h p hv hep⟩
  obtain ⟨w, u, hlink, q, hq_sub, _⟩ :=
    exists_walk_append_isLink_notMem_edges p.length p rfl hv hep
  have hne : w ≠ u := fun hEq ↦ Γ.not_isLoopAt e.1 w (hEq ▸ hlink)
  have hq₂_path : q.bypass.IsPath := q.bypass_isPath
  have hq₂_sub : q.bypass.edges ⊆ p.edges :=
    fun e' he' ↦ hq_sub (q.edges_bypass_subset_edges he')
  by_cases hu : u ∈ q.bypass.support
  · have hw_not_q₃ : w ∉ (q.bypass.takeUntil u hu).support := by
      have hw_tail : w ∈ (q.bypass.dropUntil u hu).support.tail := by
        have hmem := (q.bypass.dropUntil u hu).mem_support_iff.mp
          (q.bypass.dropUntil u hu).end_mem_support
        exact hmem.resolve_left hne
      have hsup : q.bypass.support =
          (q.bypass.takeUntil u hu).support ++ (q.bypass.dropUntil u hu).support.tail :=
        (congrArg Graph.Walk.support (q.bypass.takeUntil_append_dropUntil hu).symm).trans
          (Graph.Walk.support_append (q.bypass.takeUntil u hu) (q.bypass.dropUntil u hu))
      have hnodup := hq₂_path.support_nodup
      rw [hsup] at hnodup
      exact fun hw ↦ (List.nodup_append.mp hnodup).2.2 w hw w hw_tail rfl
    let r : Γ.Walk w v := Graph.Walk.cons e.1 hlink (q.bypass.takeUntil u hu).reverse
    have hr_path : r.IsPath := by
      rw [Graph.Walk.isPath_cons, Graph.Walk.isPath_reverse, Graph.Walk.support_reverse,
        List.mem_reverse]
      exact ⟨hq₂_path.takeUntil hu, hw_not_q₃⟩
    have hvr : v ∈ r.support := r.end_mem_support
    have her : e.1 ∈ r.edges := by simp [r, Graph.Walk.edges_cons]
    obtain ⟨f, hfF, hfr⟩ := h r hr_path hvr her
    refine ⟨f, hfF, ?_⟩
    simp only [r, Graph.Walk.edges_cons, Graph.Walk.edges_reverse, List.mem_cons,
      List.mem_reverse] at hfr
    rcases hfr with hfe | hfq₃
    · exact hfe ▸ hep
    · exact hq₂_sub (q.bypass.edges_takeUntil_subset_edges hu hfq₃)
  · let r : Γ.Walk u v := Graph.Walk.cons e.1 hlink.symm q.bypass.reverse
    have hr_path : r.IsPath := by
      rw [Graph.Walk.isPath_cons, Graph.Walk.isPath_reverse, Graph.Walk.support_reverse,
        List.mem_reverse]
      exact ⟨hq₂_path, hu⟩
    have hvr : v ∈ r.support := r.end_mem_support
    have her : e.1 ∈ r.edges := by simp [r, Graph.Walk.edges_cons]
    obtain ⟨f, hfF, hfr⟩ := h r hr_path hvr her
    refine ⟨f, hfF, ?_⟩
    simp only [r, Graph.Walk.edges_cons, Graph.Walk.edges_reverse, List.mem_cons,
      List.mem_reverse] at hfr
    rcases hfr with hfe | hfq₂
    · exact hfe ▸ hep
    · exact hq₂_sub hfq₂

/-- **Example 4.16 (`exa.antimat.linesearch`, walk version)**: when `Γ` is connected and
`v ∈ V(Γ)` (even with self-loops), `lineSearchWalkClosure Γ v` is a grounded closure operator
on `Set E(Γ)`. -/
theorem isClosureOp_lineSearchWalkClosure {Γ : Graph V E} (hconn : Γ.Connected) {v : V}
    (hv : v ∈ V(Γ)) : Set.IsClosureOp (lineSearchWalkClosure Γ v) := by
  rw [Set.isClosureOp_iff]
  refine ⟨isQuasiClosureOp_lineSearchWalkClosure Γ v, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e he
  obtain ⟨u, w, hlink⟩ := Γ.exists_isLink_of_mem_edgeSet e.2
  refine (hconn.reachable hv hlink.left_mem).elim fun q ↦ ?_
  let p : Γ.Walk v w := q.append hlink.toWalk
  have hvp : v ∈ p.support := p.start_mem_support
  have hep : e.1 ∈ p.edges := by simp [p, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
  obtain ⟨f, hf, _⟩ := (mem_lineSearchWalkClosure_iff.mp he) p hvp hep
  exact hf

/-- **Example 4.16 (`exa.antimat.linesearch`, walk convex-geometry version)**: when `Γ` is
connected and `v ∈ V(Γ)`, `lineSearchWalkClosure Γ v` is a convex geometry on `Set E(Γ)`. -/
theorem isConvexGeometry_lineSearchWalkClosure {Γ : Graph V E} (hconn : Γ.Connected) {v : V}
    (hv : v ∈ V(Γ)) : IsConvexGeometry (lineSearchWalkClosure Γ v) :=
  ⟨isClosureOp_lineSearchWalkClosure hconn hv, isAntimatroidal_lineSearchWalkClosure Γ v⟩

/-- **Example 4.16 (`exa.antimat.linesearch`, loopless path version)**: when `Γ` is connected,
loopless, and `v ∈ V(Γ)`, `lineSearchPathClosure Γ v` is a grounded closure operator and convex
geometry on `Set E(Γ)`. -/
theorem isClosureOp_lineSearchPathClosure {Γ : Graph V E} (hconn : Γ.Connected) [Γ.Loopless]
    {v : V} (hv : v ∈ V(Γ)) : Set.IsClosureOp (lineSearchPathClosure Γ v) := by
  rw [lineSearchPathClosure_eq_lineSearchWalkClosure]
  exact isClosureOp_lineSearchWalkClosure hconn hv

/-- Convex-geometry form of Example 4.16 for connected loopless graphs. -/
theorem isConvexGeometry_lineSearchPathClosure {Γ : Graph V E} (hconn : Γ.Connected) [Γ.Loopless]
    {v : V} (hv : v ∈ V(Γ)) : IsConvexGeometry (lineSearchPathClosure Γ v) :=
  ⟨isClosureOp_lineSearchPathClosure hconn hv, isAntimatroidal_lineSearchPathClosure Γ v⟩

/-- The 1-vertex, 1-loop bouquet `Graph.bouquet () ({()} : Set Unit)` is connected. -/
theorem connected_bouquet_unit : (Graph.bouquet () ({()} : Set Unit)).Connected :=
  Graph.connected_of_vertexSet_eq_singleton (Graph.vertexSet_bouquet () ({()} : Set Unit))

/-- On the connected 1-vertex bouquet `Graph.bouquet () {()}`, no vertex-simple path traverses
the self-loop `()`, so `lineSearchPathClosure Γ () ∅ = Set.univ`. -/
theorem lineSearchPathClosure_bouquet_empty :
    lineSearchPathClosure (Graph.bouquet () ({()} : Set Unit)) () ∅ = Set.univ := by
  ext e
  simp only [mem_lineSearchPathClosure_iff, blocksEdgePath_iff, Set.mem_univ, iff_true]
  intro x y p hp _ hep
  have hloop : (Graph.bouquet () ({()} : Set Unit)).IsLoopAt e.1 () :=
    (Graph.bouquet_isLoopAt () ({()} : Set Unit)).mpr ⟨e.2, rfl⟩
  exact (hp.not_isLoopAt_of_mem_edges hep () hloop).elim

/-- On the connected 1-vertex bouquet `Graph.bouquet () {()}`, the walk-blocking operator still
satisfies `lineSearchWalkClosure Γ () ∅ = ∅` and defines a grounded closure operator. -/
theorem lineSearchWalkClosure_bouquet_empty :
    lineSearchWalkClosure (Graph.bouquet () ({()} : Set Unit)) () ∅ = ∅ :=
  (isClosureOp_lineSearchWalkClosure connected_bouquet_unit (by simp)).empty

/-- Walk-blocking defines a grounded closure operator on the connected 1-vertex bouquet. -/
theorem isClosureOp_lineSearchWalkClosure_bouquet :
    Set.IsClosureOp (lineSearchWalkClosure (Graph.bouquet () ({()} : Set Unit)) ()) :=
  isClosureOp_lineSearchWalkClosure connected_bouquet_unit (by simp)

/-- On the connected 1-vertex bouquet `Graph.bouquet () {()}`,
`lineSearchPathClosure Γ () ∅ ≠ ∅`. -/
theorem not_lineSearchPathClosure_empty_bouquet :
    lineSearchPathClosure (Graph.bouquet () ({()} : Set Unit)) () ∅ ≠ ∅ := by
  intro hemp
  rw [lineSearchPathClosure_bouquet_empty] at hemp
  have hmem : (⟨(), Set.mem_singleton ()⟩ :
      E(Graph.bouquet () ({()} : Set Unit))) ∈ (∅ : Set _) := by
    rw [← hemp]; exact Set.mem_univ _
  exact hmem

/-- **Bouquet loop counterexample**: on the connected 1-vertex bouquet
`Γ = Graph.bouquet () {()}`, `lineSearchPathClosure Γ ()` is NOT a grounded closure operator
(`lineSearchPathClosure Γ () ∅ = Set.univ ≠ ∅`), demonstrating why self-loops distinguish
path-blocking from walk-blocking in Example 4.16. -/
theorem not_isClosureOp_lineSearchPathClosure_bouquet :
    ¬ Set.IsClosureOp (lineSearchPathClosure (Graph.bouquet () ({()} : Set Unit)) ()) :=
  fun hcl ↦ not_lineSearchPathClosure_empty_bouquet hcl.empty

end LineSearchAntimatroid

/-! ### Closure vs. quasi-closure operators (Proposition 4.17) -/

section ClosureVsQuasiClosure

variable {E : Type*}

/-- **Proposition 4.17(a) (`prop.antimat.cl-vs-qcl`)**: explicit formula for the ghost-element
bijection `Set.quasiClosureEquivClosureCompl` from quasi-closure operators `τ` with `τ ∅ = L` to
grounded closure operators on `↥(Lᶜ)`. -/
theorem quasiClosureEquivClosureCompl_eq (L : Set E)
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ τ ∅ = L}) (F : Set ↥(Lᶜ)) :
    (Set.quasiClosureEquivClosureCompl L τ).1 F = Subtype.val ⁻¹' (τ.1 (Subtype.val '' F) \ L) :=
  Set.quasiClosureEquivClosureCompl_apply L τ F

/-- **Proposition 4.17(b) (`prop.antimat.cl-vs-qcl`)**: the antimatroidal ghost-element
bijection `Set.antimatroidalQuasiClosureEquivClosureCompl L` is the restriction of
`Set.quasiClosureEquivClosureCompl L`. -/
theorem antimatroidalQuasiClosureEquivClosureCompl_coe_eq (L : Set E)
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ ∧ τ ∅ = L}) :
    (Set.antimatroidalQuasiClosureEquivClosureCompl L τ).1 =
      (Set.quasiClosureEquivClosureCompl L ⟨τ.1, τ.2.1, τ.2.2.2⟩).1 := by
  ext F x
  rw [Set.antimatroidalQuasiClosureEquivClosureCompl_apply,
    Set.quasiClosureEquivClosureCompl_apply]

/-- Convex-geometry phrasing of Proposition 4.17(b): antimatroidal quasi-closure operators on
`E` with `τ ∅ = L` are in bijection with convex geometries on `↥(Lᶜ)`. -/
def antimatroidalQuasiClosureEquivConvexGeometry (L : Set E) :
    {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ ∧ τ ∅ = L} ≃
      {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ) // IsConvexGeometry σ} where
  toFun τ :=
    let σ := Set.antimatroidalQuasiClosureEquivClosureCompl L τ
    ⟨σ.1, isConvexGeometry_iff.mpr σ.2⟩
  invFun σ :=
    (Set.antimatroidalQuasiClosureEquivClosureCompl L).symm
      ⟨σ.1, (isConvexGeometry_iff.mp σ.2).1, (isConvexGeometry_iff.mp σ.2).2⟩
  left_inv τ := by
    ext A x
    simp
  right_inv σ := by
    ext F y
    simp

theorem antimatroidalQuasiClosureEquivConvexGeometry_val_def (L : Set E)
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ ∧ τ ∅ = L}) :
    (antimatroidalQuasiClosureEquivConvexGeometry L τ).1 =
      fun F ↦ Subtype.val ⁻¹' (τ.1 (Subtype.val '' F) \ L) := by
  funext F
  simp [antimatroidalQuasiClosureEquivConvexGeometry]

@[simp, grind =] theorem antimatroidalQuasiClosureEquivConvexGeometry_apply (L : Set E)
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ ∧ τ ∅ = L})
    (F : Set ↥(Lᶜ)) :
    (antimatroidalQuasiClosureEquivConvexGeometry L τ).1 F =
      Subtype.val ⁻¹' (τ.1 (Subtype.val '' F) \ L) := by
  simp [antimatroidalQuasiClosureEquivConvexGeometry]

@[simp, grind =] theorem antimatroidalQuasiClosureEquivConvexGeometry_symm_apply (L : Set E)
    (σ : {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ) // IsConvexGeometry σ}) (A : Set E) :
    ((antimatroidalQuasiClosureEquivConvexGeometry L).symm σ).1 A =
      (Subtype.val '' σ.1 (Subtype.val ⁻¹' A)) ∪ L := by
  simp [antimatroidalQuasiClosureEquivConvexGeometry]

end ClosureVsQuasiClosure

/-! ### Antimatroid shades and Theorem 4.18 -/

section AntimatroidShade

variable {E : Type*}

/-- The shade map associated to a closure-like operator `τ : Set E → Set E`, defined by
`antimatroidShade τ F = {e : E | e ∉ τ (F \ {e})}`. -/
def antimatroidShade (τ : Set E → Set E) (F : Set E) : Set E :=
  {e : E | e ∉ τ (F \ {e})}

theorem antimatroidShade_def (τ : Set E → Set E) :
    antimatroidShade τ = fun F ↦ {e : E | e ∉ τ (F \ {e})} := by rfl

theorem antimatroidShade_apply (τ : Set E → Set E) (F : Set E) :
    antimatroidShade τ F = {e : E | e ∉ τ (F \ {e})} := by rfl

@[simp, grind =] theorem mem_antimatroidShade_iff {τ : Set E → Set E} {F : Set E} {e : E} :
    e ∈ antimatroidShade τ F ↔ e ∉ τ (F \ {e}) := Iff.rfl

/-- **Lemma 4.19 (`lem.antimat.clos-add`)**: if `τ` is a quasi-closure operator and `z ∈ τ X`,
then `τ (insert z X) = τ X`. -/
theorem quasiClosureOp_insert_eq_self_of_mem {τ : Set E → Set E} (hτ : Set.IsQuasiClosureOp τ)
    {X : Set E} {z : E} (hz : z ∈ τ X) : τ (insert z X) = τ X :=
  hτ.insert_eq_self_of_mem hz

/-- Union-singleton form of Lemma 4.19: `τ (X ∪ {z}) = τ X` when `z ∈ τ X`. -/
theorem quasiClosureOp_union_singleton_eq_self_of_mem {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) {X : Set E} {z : E} (hz : z ∈ τ X) : τ (X ∪ {z}) = τ X := by
  rw [Set.union_singleton]; exact hτ.insert_eq_self_of_mem hz

/-- **Lemma 4.20 (`lem.antimat.nicer`)**: if `τ` is an antimatroidal quasi-closure operator and
`y ≠ z` satisfy `z ∈ τ (insert y X)` and `y ∈ τ (insert z X)`, then `y ∈ τ X`. -/
theorem antimatroidal_mem_of_mem_insert_of_mem_insert {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) (ha : Set.IsAntimatroidal τ) {X : Set E} {y z : E}
    (hne : y ≠ z) (hz : z ∈ τ (insert y X)) (hy : y ∈ τ (insert z X)) : y ∈ τ X :=
  hτ.mem_of_mem_insert_of_mem_insert ha hne hz hy

/-- Union-singleton form of Lemma 4.20. -/
theorem antimatroidal_mem_of_mem_union_singleton {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) (ha : Set.IsAntimatroidal τ) {X : Set E} {y z : E}
    (hne : y ≠ z) (hz : z ∈ τ (X ∪ {y})) (hy : y ∈ τ (X ∪ {z})) : y ∈ τ X := by
  rw [Set.union_singleton] at hz hy
  exact hτ.mem_of_mem_insert_of_mem_insert ha hne hz hy

/-- **Theorem 4.18 (`thm.antimat.Shade`, Statement 0)**: for any quasi-closure operator `τ`,
`antimatroidShade τ` is inclusion-reversing. -/
theorem isInclusionReversing_antimatroidShade {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) : IsInclusionReversing (antimatroidShade τ) := by
  rw [isInclusionReversing_def]
  intro A B hAB u huB huA
  exact (mem_antimatroidShade_iff.mp huB) (hτ.mono (Set.sdiff_subset_sdiff_left hAB) huA)

/-- **Theorem 4.18 (`thm.antimat.Shade`)**: for any antimatroidal quasi-closure operator `τ`,
`antimatroidShade τ` is an inclusion-reversing shade map. -/
theorem isShadeMap_antimatroidShade {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) (ha : Set.IsAntimatroidal τ) :
    IsShadeMap (antimatroidShade τ) := by
  have hrev := (isInclusionReversing_def _).mp (isInclusionReversing_antimatroidShade hτ)
  have hsdiff : ∀ F : Set E, ∀ u ∉ antimatroidShade τ F,
      antimatroidShade τ (F \ {u}) = antimatroidShade τ F := by
    intro F u hu
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (hrev Set.sdiff_subset)
    by_contra hvF
    have hu_mem : u ∈ τ (F \ {u}) := by simpa using hu
    have hv_mem : v ∈ τ (F \ {v}) := by simpa using hvF
    have hv_not : v ∉ τ ((F \ {u}) \ {v}) := mem_antimatroidShade_iff.mp hv
    let X : Set E := (F \ {u}) \ {v}
    have hsub1 : F \ {u} ⊆ insert v X := by
      intro x hx
      by_cases hxv : x = v
      · exact Set.mem_insert_iff.mpr (Or.inl hxv)
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨hx, hxv⟩)
    have hu_ins : u ∈ τ (insert v X) := hτ.mono hsub1 hu_mem
    have hsub2 : F \ {v} ⊆ insert u X := by
      intro x ⟨hxF, hxv⟩
      by_cases hxu : x = u
      · exact Set.mem_insert_iff.mpr (Or.inl hxu)
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨⟨hxF, hxu⟩, hxv⟩)
    have hv_ins : v ∈ τ (insert u X) := hτ.mono hsub2 hv_mem
    by_cases hvu : v = u
    · subst hvu
      have hXeq : (F \ {v}) \ {v} = F \ {v} := by ext x; simp
      rw [hXeq] at hv_not
      exact hv_not hv_mem
    · exact hv_not (antimatroidal_mem_of_mem_insert_of_mem_insert hτ ha hvu hu_ins hv_ins)
  rw [isShadeMap_iff]
  refine ⟨fun F u hu ↦ ?_, hsdiff⟩
  by_cases huF : u ∈ F
  · rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr huF)]
  · have hu_union : u ∉ antimatroidShade τ (F ∪ {u}) := fun h ↦
      hu (hrev Set.subset_union_left h)
    have hsub : (F ∪ {u}) \ {u} = F := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hxu⟩ ↦ hx.resolve_right hxu, fun hxF ↦ ⟨Or.inl hxF, fun h ↦ huF (h ▸ hxF)⟩⟩
    have hEq := hsdiff (F ∪ {u}) u hu_union
    rw [hsub] at hEq
    exact hEq.symm

/-- Link to Example 4.9 (`exa.shade.low`): in any partial order `E`, `antimatroidShade` of
`Set.downsetClosure` coincides with `posetLowerShade`. -/
theorem antimatroidShade_downsetClosure {E : Type*} [PartialOrder E] :
    antimatroidShade (Set.downsetClosure : Set E → Set E) = posetLowerShade := by
  ext F e
  rw [antimatroidShade_apply, posetLowerShade_eq_antimatroid_shade]

/-- Link to Example 4.10 (`exa.shade.convex`): on any finite point configuration `E : Set A` in
a real affine space `A`, `antimatroidShade (affineConvexClosure E)` equals
`affineConvexShade E`. -/
theorem antimatroidShade_affineConvexClosure {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Set A) [Finite E] :
    antimatroidShade (affineConvexClosure E) = affineConvexShade E := by
  ext F e
  rw [mem_antimatroidShade_iff, mem_affineConvexClosure_iff,
    affineConvexShade_eq_antimatroid_shade]
  rfl

/-- **Line-search shade correspondence**: for ANY multigraph `Γ` and root `v`, the antimatroid
shade of `lineSearchWalkClosure Γ v` equals the dual `dualShade (edgeShadeSub Γ v)` of the
multigraph infection shade from Definition 2.6. -/
theorem antimatroidShade_lineSearchWalkClosure {V : Type*} (Γ : Graph V E) (v : V) :
    antimatroidShade (lineSearchWalkClosure Γ v) = dualShade (edgeShadeSub Γ v) := by
  ext F e
  rw [mem_antimatroidShade_iff, mem_lineSearchWalkClosure_iff, blocksEdgeWalk_iff,
    dualShade_apply, mem_edgeShadeSub_iff, edgeInfects_iff]
  push Not
  constructor
  · rintro ⟨a, b, p, hv, hep, hno⟩
    obtain ⟨w, u, hlink, q, hq_sub, he_not_q⟩ :=
      exists_walk_append_isLink_notMem_edges p.length p rfl hv hep
    have hq_edges : ∀ e' ∈ q.edges, e' ∈ Subtype.val '' Fᶜ := by
      intro e' he'
      have he'Γ : e' ∈ E(Γ) := q.edges_subset_edgeSet he'
      refine ⟨⟨e', he'Γ⟩, ?_, rfl⟩
      intro hfF
      by_cases hfe : (⟨e', he'Γ⟩ : E(Γ)) = e
      · exact he_not_q ((congrArg Subtype.val hfe) ▸ he')
      · exact hno ⟨e', he'Γ⟩ ⟨hfF, hfe⟩ (hq_sub he')
    obtain ⟨q', hq'⟩ := exists_isEdgePath_iff_exists_walk.mpr ⟨q, hq_edges⟩
    exact ⟨w, hlink.inc_left, q', hq'⟩
  · rintro ⟨w, hinc, p, hp⟩
    refine ⟨v, hinc.other, p.append hinc.isLink_other.toWalk,
      (p.append hinc.isLink_other.toWalk).start_mem_support, ?_, ?_⟩
    · simp [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk]
    · rintro f ⟨hfF, hfe⟩ hfp
      simp only [Graph.Walk.edges_append, Graph.IsLink.edges_toWalk, List.mem_append,
        List.mem_singleton] at hfp
      rcases hfp with hfp | hfe'
      · obtain ⟨g, hgFc, hgEq⟩ := (isEdgePath_iff.mp hp).2 f.1 hfp
        exact hgFc ((Subtype.ext hgEq) ▸ hfF)
      · exact hfe (Subtype.ext hfe')

/-- On any loopless graph `Γ`, `antimatroidShade (lineSearchPathClosure Γ v)` equals
`dualShade (edgeShadeSub Γ v)`. -/
theorem antimatroidShade_lineSearchPathClosure {V : Type*} (Γ : Graph V E) [Γ.Loopless]
    (v : V) :
    antimatroidShade (lineSearchPathClosure Γ v) = dualShade (edgeShadeSub Γ v) := by
  rw [lineSearchPathClosure_eq_lineSearchWalkClosure]
  exact antimatroidShade_lineSearchWalkClosure Γ v

/-- On the connected 1-vertex bouquet `Graph.bouquet () {()}`, path-blocking disagrees with
`dualShade (edgeShadeSub Γ ())` already at `F = ∅`. -/
theorem antimatroidShade_lineSearchPathClosure_bouquet_ne :
    antimatroidShade (lineSearchPathClosure (Graph.bouquet () ({()} : Set Unit)) ()) ∅ ≠
      dualShade (edgeShadeSub (Graph.bouquet () ({()} : Set Unit)) ()) ∅ := by
  intro hEq
  let e : E(Graph.bouquet () ({()} : Set Unit)) := ⟨(), Set.mem_singleton ()⟩
  have hmem_rhs : e ∈ dualShade (edgeShadeSub (Graph.bouquet () ({()} : Set Unit)) ()) ∅ := by
    rw [dualShade_apply, mem_edgeShadeSub_iff]
    exact edgeInfects_of_inc_root ((Graph.bouquet_inc () ({()} : Set Unit)).mpr ⟨e.2, rfl⟩)
  rw [← hEq, mem_antimatroidShade_iff, Set.empty_sdiff,
    lineSearchPathClosure_bouquet_empty] at hmem_rhs
  exact hmem_rhs (Set.mem_univ e)

/-- Deriving Lemma 2.9 (`isShadeMap_edgeShadeSub`) directly from Theorem 4.18
(`thm.antimat.Shade`) and Proposition 4.7 (`prop.Shade.dual`) via `lineSearchWalkClosure`. -/
theorem isShadeMap_edgeShadeSub_of_antimatroidShade {V : Type*} (Γ : Graph V E) (v : V) :
    IsShadeMap (edgeShadeSub Γ v) := by
  rw [dualShade_isShadeMap_iff, ← antimatroidShade_lineSearchWalkClosure Γ v]
  exact isShadeMap_antimatroidShade (isQuasiClosureOp_lineSearchWalkClosure Γ v)
    (isAntimatroidal_lineSearchWalkClosure Γ v)

end AntimatroidShade

/-! ### Inverse reconstruction and classification (Propositions 4.21–4.24, Theorem 4.25) -/

section ReconstructionAndClassification

variable {E : Type*}

/-- Reconstruction map recovering an operator `Set E → Set E` from a shade map
`Shade : Set E → Set E`, given by `antimatroidClosureOfShade Shade F = F ∪ (Set.univ \ Shade F)`. -/
def antimatroidClosureOfShade (Shade : Set E → Set E) (F : Set E) : Set E :=
  F ∪ (Set.univ \ Shade F)

theorem antimatroidClosureOfShade_def (Shade : Set E → Set E) :
    antimatroidClosureOfShade Shade = fun F ↦ F ∪ (Set.univ \ Shade F) := by rfl

theorem antimatroidClosureOfShade_apply (Shade : Set E → Set E) (F : Set E) :
    antimatroidClosureOfShade Shade F = F ∪ (Set.univ \ Shade F) := by rfl

@[simp, grind =] theorem mem_antimatroidClosureOfShade_iff {Shade : Set E → Set E}
    {F : Set E} {e : E} :
    e ∈ antimatroidClosureOfShade Shade F ↔ e ∈ F ∨ e ∉ Shade F := by
  rw [antimatroidClosureOfShade_apply]
  simp

/-- **Proposition 4.21 (`prop.antimat.recover-tau`)**: any quasi-closure operator `τ` on `E` is
recovered from `antimatroidShade τ` by `antimatroidClosureOfShade`. -/
theorem antimatroidClosureOfShade_antimatroidShade {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) (F : Set E) :
    antimatroidClosureOfShade (antimatroidShade τ) F = τ F := by
  ext e
  rw [mem_antimatroidClosureOfShade_iff, mem_antimatroidShade_iff, not_not]
  refine ⟨fun h ↦ h.elim (fun heF ↦ hτ.subset F heF) (fun he ↦ hτ.mono Set.sdiff_subset he),
    fun heτ ↦ ?_⟩
  by_cases heF : e ∈ F
  · exact Or.inl heF
  · have hdiff : F \ {e} = F := Set.sdiff_singleton_eq_self heF
    exact Or.inr (by rwa [hdiff])

/-- Function-level form of Proposition 4.21. -/
theorem antimatroidClosureOfShade_antimatroidShade_eq {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) :
    antimatroidClosureOfShade (antimatroidShade τ) = τ :=
  funext (antimatroidClosureOfShade_antimatroidShade hτ)

/-- **Lemma 4.23 (`lem.Shade.FuG`)**: exposing `IsShadeMap.union_eq_of_finite_disjoint` from
`Defs.lean`. -/
theorem shade_union_eq_of_finite_disjoint {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    {A B : Set E} (hB : B.Finite) (hdisj : B ∩ Shade A = ∅) : Shade (A ∪ B) = Shade A :=
  hS.union_eq_of_finite_disjoint hB hdisj

/-- Extensivity of `antimatroidClosureOfShade Shade` holds unconditionally. -/
theorem subset_antimatroidClosureOfShade (Shade : Set E → Set E) (F : Set E) :
    F ⊆ antimatroidClosureOfShade Shade F := fun _ h ↦
  mem_antimatroidClosureOfShade_iff.mpr (Or.inl h)

/-- Monotonicity of `antimatroidClosureOfShade Shade` whenever `Shade` is inclusion-reversing. -/
theorem monotone_antimatroidClosureOfShade {Shade : Set E → Set E}
    (hrev : IsInclusionReversing Shade) : Monotone (antimatroidClosureOfShade Shade) := by
  intro A B hAB e he
  rw [mem_antimatroidClosureOfShade_iff] at he ⊢
  exact he.imp (fun hA ↦ hAB hA) fun hnA hB ↦ hnA ((isInclusionReversing_def Shade).mp hrev hAB hB)

/-- Idempotence of `antimatroidClosureOfShade Shade` at `F` whenever `Shade` is a shade map and
`(Set.univ \ Shade F)` is finite (Lemma 4.23). -/
theorem antimatroidClosureOfShade_idem_of_finite_compl {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) {F : Set E} (hfin : (Set.univ \ Shade F).Finite) :
    antimatroidClosureOfShade Shade (antimatroidClosureOfShade Shade F) =
      antimatroidClosureOfShade Shade F := by
  have hdisj : (Set.univ \ Shade F) ∩ Shade F = ∅ := by ext x; simp
  have hShade : Shade (antimatroidClosureOfShade Shade F) = Shade F := by
    rw [antimatroidClosureOfShade_apply]
    exact shade_union_eq_of_finite_disjoint hS hfin hdisj
  rw [antimatroidClosureOfShade_apply (Shade := Shade) (antimatroidClosureOfShade Shade F),
    hShade, antimatroidClosureOfShade_apply, Set.union_assoc, Set.union_self]

/-- **Proposition 4.22 (`prop.antimat.tau-from-Shade`, antimatroidal part)**: for any shade map
`Shade` on any type `E`, `antimatroidClosureOfShade Shade` is antimatroidal. -/
theorem isAntimatroidal_antimatroidClosureOfShade {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) : Set.IsAntimatroidal (antimatroidClosureOfShade Shade) := by
  rw [Set.isAntimatroidal_iff]
  intro X y z hy hz hne hzins hyins
  rw [mem_antimatroidClosureOfShade_iff, not_or, not_not] at hy hz
  rcases hy with ⟨hyX, hyS⟩
  rcases hz with ⟨hzX, hzS⟩
  rw [mem_antimatroidClosureOfShade_iff] at hzins hyins
  have hz_ins : z ∉ Shade (insert y X) := by
    refine hzins.resolve_left ?_
    rintro (rfl | hzX')
    · exact hne rfl
    · exact hzX hzX'
  have hy_ins : y ∉ Shade (insert z X) := by
    refine hyins.resolve_left ?_
    rintro (rfl | hyX')
    · exact hne rfl
    · exact hyX hyX'
  have h1 : Shade (insert z (insert y X)) = Shade (insert y X) := hS.insert hz_ins
  have h2 : Shade (insert y (insert z X)) = Shade (insert z X) := hS.insert hy_ins
  have hEq : Shade (insert y X) = Shade (insert z X) := by
    rw [← h1, ← h2, Set.insert_comm]
  have hz_not : z ∉ Shade (insert z X) := hEq ▸ hz_ins
  have hdiff : (insert z X) \ {z} = X := Set.insert_sdiff_self_of_notMem hzX
  have hSdiff : Shade X = Shade (insert z X) := by
    simpa [hdiff] using hS.sdiff_singleton hz_not
  exact hz_not (hSdiff ▸ hzS)

/-- **Proposition 4.22 (`prop.antimat.tau-from-Shade`)**: on a finite type `E`, if `Shade` is an
inclusion-reversing shade map, then `antimatroidClosureOfShade Shade` is a quasi-closure
operator on `Set E`. -/
theorem isQuasiClosureOp_antimatroidClosureOfShade [Finite E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hrev : IsInclusionReversing Shade) :
    Set.IsQuasiClosureOp (antimatroidClosureOfShade Shade) :=
  Set.isQuasiClosureOp_iff.mpr ⟨subset_antimatroidClosureOfShade Shade,
    monotone_antimatroidClosureOfShade hrev,
    fun F ↦ antimatroidClosureOfShade_idem_of_finite_compl hS (Set.toFinite (Set.univ \ Shade F))⟩

/-- **Proposition 4.24 (`prop.antimat.recover-Shade`)**: for any set `E` and any
inclusion-reversing shade map `Shade`, `antimatroidShade (antimatroidClosureOfShade Shade) F`
recovers `Shade F`. -/
theorem antimatroidShade_antimatroidClosureOfShade {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hrev : IsInclusionReversing Shade) (F : Set E) :
    antimatroidShade (antimatroidClosureOfShade Shade) F = Shade F := by
  ext e
  rw [mem_antimatroidShade_iff, mem_antimatroidClosureOfShade_iff]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false, false_or, not_not]
  refine ⟨fun he_diff ↦ ?_, fun heF ↦ (isInclusionReversing_def Shade).mp hrev Set.sdiff_subset heF⟩
  by_contra he_not
  exact he_not ((hS.sdiff_singleton he_not) ▸ he_diff)

/-- Function-level form of Proposition 4.24. -/
theorem antimatroidShade_antimatroidClosureOfShade_eq {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (hrev : IsInclusionReversing Shade) :
    antimatroidShade (antimatroidClosureOfShade Shade) = Shade :=
  funext (antimatroidShade_antimatroidClosureOfShade hS hrev)

/-- **Theorem 4.25 (`thm.antimat.Shade.inc-rev-class`)**: on a finite ground type `E`,
`antimatroidClosureOfShade` and `antimatroidShade` form a canonical bijection between
inclusion-reversing shade maps on `E` and antimatroidal quasi-closure operators on `Set E`. -/
def incRevShadeEquivAntimatroid (E : Type*) [Finite E] :
    {S : Set E → Set E // IsShadeMap S ∧ IsInclusionReversing S} ≃
      {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ} where
  toFun S := ⟨antimatroidClosureOfShade S.1,
    isQuasiClosureOp_antimatroidClosureOfShade S.2.1 S.2.2,
    isAntimatroidal_antimatroidClosureOfShade S.2.1⟩
  invFun τ := ⟨antimatroidShade τ.1,
    isShadeMap_antimatroidShade τ.2.1 τ.2.2,
    isInclusionReversing_antimatroidShade τ.2.1⟩
  left_inv S := Subtype.ext (antimatroidShade_antimatroidClosureOfShade_eq S.2.1 S.2.2)
  right_inv τ := Subtype.ext (antimatroidClosureOfShade_antimatroidShade_eq τ.2.1)

theorem incRevShadeEquivAntimatroid_val_def (E : Type*) [Finite E]
    (S : {S : Set E → Set E // IsShadeMap S ∧ IsInclusionReversing S}) :
    (incRevShadeEquivAntimatroid E S).1 = antimatroidClosureOfShade S.1 := by rfl

theorem incRevShadeEquivAntimatroid_symm_val_def (E : Type*) [Finite E]
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ}) :
    ((incRevShadeEquivAntimatroid E).symm τ).1 = antimatroidShade τ.1 := by rfl

@[simp, grind =] theorem incRevShadeEquivAntimatroid_apply (E : Type*) [Finite E]
    (S : {S : Set E → Set E // IsShadeMap S ∧ IsInclusionReversing S}) (F : Set E) :
    (incRevShadeEquivAntimatroid E S).1 F = antimatroidClosureOfShade S.1 F := by rfl

@[simp, grind =] theorem incRevShadeEquivAntimatroid_symm_apply (E : Type*) [Finite E]
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ}) (F : Set E) :
    ((incRevShadeEquivAntimatroid E).symm τ).1 F = antimatroidShade τ.1 F := by rfl

/-- Composing `dualInclusionShadeEquiv` (Proposition 4.7) with `incRevShadeEquivAntimatroid`
(Theorem 4.25) gives a canonical bijection between inclusion-preserving shade maps and
antimatroidal quasi-closure operators on any finite type `E`. -/
def incPresShadeEquivAntimatroid (E : Type*) [Finite E] :
    {S : Set E → Set E // IsShadeMap S ∧ IsInclusionPreserving S} ≃
      {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ} :=
  (dualInclusionShadeEquiv E).trans (incRevShadeEquivAntimatroid E)

theorem incPresShadeEquivAntimatroid_def (E : Type*) [Finite E] :
    incPresShadeEquivAntimatroid E =
      (dualInclusionShadeEquiv E).trans (incRevShadeEquivAntimatroid E) := by rfl

@[simp, grind =] theorem incPresShadeEquivAntimatroid_apply (E : Type*) [Finite E]
    (S : {S : Set E → Set E // IsShadeMap S ∧ IsInclusionPreserving S}) (F : Set E) :
    (incPresShadeEquivAntimatroid E S).1 F =
      antimatroidClosureOfShade (dualShade S.1) F := by
  rw [incPresShadeEquivAntimatroid_def, Equiv.trans_apply, incRevShadeEquivAntimatroid_apply,
    coe_dualInclusionShadeEquiv_apply]

@[simp, grind =] theorem incPresShadeEquivAntimatroid_symm_apply (E : Type*) [Finite E]
    (τ : {τ : Set E → Set E // Set.IsQuasiClosureOp τ ∧ Set.IsAntimatroidal τ}) (F : Set E) :
    ((incPresShadeEquivAntimatroid E).symm τ).1 F =
      dualShade (antimatroidShade τ.1) F := by
  rw [incPresShadeEquivAntimatroid_def, Equiv.symm_trans_apply,
    coe_dualInclusionShadeEquiv_symm_apply, incRevShadeEquivAntimatroid_symm_val_def]

end ReconstructionAndClassification

end Papers.arxiv_2009_11527
