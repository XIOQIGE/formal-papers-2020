module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adiel Statman, Liat Rozenberg, Dan Feldman,
   "Faster Projective Clustering Approximation of Big Data", arXiv:2011.13476,
   https://arxiv.org/abs/2011.13476. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Projective Clustering Approximation (`arXiv:2011.13476`)

This module formalizes the foundational definitions of Statman, Rozenberg, and Feldman,
*"Faster Projective Clustering Approximation of Big Data"* (`arXiv:2011.13476`), using canonical
Mathlib carriers (`EuclideanSpace ℝ (Fin d)` and `Submodule ℝ (EuclideanSpace ℝ (Fin d))`).

## Main definitions

- `Papers.arxiv_2011_13476.pointSetDist`, `cost`, `opt`: point-to-set dissimilarity, weighted
  clustering cost, and discrete `k`-clustering optimum (Definitions `\ref{subspa0}` and
  `\ref{def:costopt}`, `main.tex:313-336`).
- `Papers.arxiv_2011_13476.IsPartitionOver`, `IsOptimalPartition`: Voronoi partitions and
  optimal `k`-partitions (Definition `\ref{def:costopt}`, `main.tex:328-336`).
- `Papers.arxiv_2011_13476.subspaceFamily`: the family `𝕊(j)` of `j`-dimensional linear
  subspaces of `ℝ^d` (Definition `\ref{subspa}`, `main.tex:338-340`).
- `Papers.arxiv_2011_13476.sqDist`, `sqDistToSubspace`, `sqDistToSubspaces`, `cost0`, `opt0`:
  squared Euclidean distance to points and subspaces, projective clustering cost, and optimal
  `(k, j)`-projective clustering cost (Definition `\ref{subspa1}`, `main.tex:342-355`).
- `Papers.arxiv_2011_13476.unitVec`, `lineDist`, `lineThrough`, `lineDistToSubspace`,
  `lineDistToSubspaces`, `costLine`, `optLine`: spherical antipodal line dissimilarity, line
  costs, and optimal `k`-line clustering cost (Definition `\ref{k-lines metric}`,
  `main.tex:358-371`).
- `Papers.arxiv_2011_13476.IsRhoDistance`, `IsRhoPhiPsiMetric`, `IsLogLogLipschitz`:
  `ρ`-distance functions, `(ρ, φ, ψ)`-metrics, and `r`-Log-Log Lipschitz functions
  (Definitions `\ref{rodis}` and `\ref{def:met}`, Lemma `\ref{leolem}`, `main.tex:535-565`).
- `Papers.arxiv_2011_13476.IsSubspaceCoreset`, `IsSingleSubspaceCoreset`: `(ε, 𝕊(j))`-coresets
  for `k`-subspace and single-subspace projective clustering (Definition `\ref{coreset}`,
  `main.tex:669-672`).
-/

public section

namespace Papers.arxiv_2011_13476

/-- Shorthand for `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### General dissimilarity, `cost`, `opt`, and partitions (Definitions 1 & 2) -/

/-- Minimum dissimilarity from a point `p` to a finite set `X`, returning `1` when `X = ∅`
(Definitions `\ref{subspa0}` and `\ref{def:costopt}`, `main.tex:313-318`). -/
noncomputable def pointSetDist {α : Type*} (f : α → α → ℝ) (p : α) (X : Finset α) : ℝ :=
  if h : X.Nonempty then X.inf' h (fun x ↦ f p x) else 1

/-- Weighted clustering cost `cost(G, w, X) = ∑_{p ∈ G} w(p) f(p, X)`
(Definition `\ref{def:costopt}`, `main.tex:319-322`). -/
noncomputable def cost {α : Type*} (f : α → α → ℝ) (G : Finset α) (w : α → ℝ)
    (X : Finset α) : ℝ :=
  ∑ p ∈ G, w p * pointSetDist f p X

/-- Optimal discrete `k`-clustering cost `opt(G, w, k) = min_{X* ⊆ G, |X*| = k} cost(G, w, X*)`
(Definition `\ref{def:costopt}`, `main.tex:323-326`). -/
noncomputable def opt {α : Type*} (f : α → α → ℝ) (G : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ X : Finset α, X ⊆ G ∧ X.card = k ∧ c = cost f G w X }

/-- Optimal `k`-clustering cost allowing centers from an ambient space `α` (possibly outside `G`),
used when comparing `Clustering++` against continuous/external center sets such as lines in
`𝕊(1)`. -/
noncomputable def optAmbient {α : Type*} (f : α → α → ℝ) (G : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ X : Finset α, X.Nonempty ∧ X.card ≤ k ∧ c = cost f G w X }

/-- A partition `P₁, ..., Pₖ` of `P` over centers `x₁, ..., xₖ` assigns each point `p ∈ Pᵢ` to a
center `xᵢ` attaining the minimum dissimilarity `f(p, X)`
(Definition `\ref{def:costopt}`, `main.tex:328-329`). -/
def IsPartitionOver {α : Type*} {k : ℕ} (f : α → α → ℝ) (P : Finset α)
    (parts : Fin k → Finset α) (centers : Fin k → α) : Prop :=
  (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
  (∀ p, p ∈ P ↔ ∃ i, p ∈ parts i) ∧
  (∀ i, ∀ p ∈ parts i, ∀ j, f p (centers i) ≤ f p (centers j))

/-- A partition `parts` of `P` into `k` clusters is optimal if there exists `X* ⊆ P` with
`|X*| = k` achieving `∑ i, cost(parts i, w, X*) = opt(P, w, k)`
(Definition `\ref{def:costopt}`, `main.tex:331-335`). -/
def IsOptimalPartition {α : Type*} {k : ℕ} (f : α → α → ℝ) (P : Finset α) (w : α → ℝ)
    (parts : Fin k → Finset α) : Prop :=
  (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
  (∀ p, p ∈ P ↔ ∃ i, p ∈ parts i) ∧
  ∃ X : Finset α, X ⊆ P ∧ X.card = k ∧
    (∑ i : Fin k, cost f (parts i) w X) = opt f P w k

/-! ### Basic semantic API for `pointSetDist`, `cost`, `opt`, and `optAmbient` -/

theorem pointSetDist_empty {α : Type*} (f : α → α → ℝ) (p : α) :
    pointSetDist f p ∅ = 1 := by
  simp [pointSetDist]

theorem pointSetDist_nonempty {α : Type*} (f : α → α → ℝ) (p : α) {X : Finset α}
    (hX : X.Nonempty) : pointSetDist f p X = X.inf' hX (fun x ↦ f p x) := by
  simp [pointSetDist, hX]

theorem pointSetDist_singleton {α : Type*} (f : α → α → ℝ) (p x : α) :
    pointSetDist f p {x} = f p x := by
  simp [pointSetDist]

theorem pointSetDist_le {α : Type*} (f : α → α → ℝ) (p : α) {X : Finset α} {x : α}
    (hx : x ∈ X) : pointSetDist f p X ≤ f p x := by
  have hne : X.Nonempty := ⟨x, hx⟩
  rw [pointSetDist_nonempty f p hne]
  exact Finset.inf'_le _ hx

theorem le_pointSetDist {α : Type*} (f : α → α → ℝ) (p : α) {X : Finset α}
    (hX : X.Nonempty) {c : ℝ} (hc : ∀ x ∈ X, c ≤ f p x) : c ≤ pointSetDist f p X := by
  rw [pointSetDist_nonempty f p hX]
  exact Finset.le_inf' hX _ hc

theorem exists_mem_pointSetDist_eq {α : Type*} (f : α → α → ℝ) (p : α) {X : Finset α}
    (hX : X.Nonempty) : ∃ x ∈ X, f p x = pointSetDist f p X := by
  rw [pointSetDist_nonempty f p hX]
  obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hX (fun x ↦ f p x)
  exact ⟨x, hx, hmin.symm⟩

theorem pointSetDist_nonneg {α : Type*} {f : α → α → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    (p : α) (X : Finset α) : 0 ≤ pointSetDist f p X := by
  by_cases hX : X.Nonempty
  · exact le_pointSetDist f p hX (fun x _ ↦ hf p x)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, pointSetDist_empty]
    norm_num

theorem pointSetDist_anti {α : Type*} (f : α → α → ℝ) (p : α) {X Y : Finset α}
    (hX : X.Nonempty) (hXY : X ⊆ Y) : pointSetDist f p Y ≤ pointSetDist f p X := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_pointSetDist_eq f p hX
  rw [← hfx]
  exact pointSetDist_le f p (hXY hx)

theorem pointSetDist_insert {α : Type*} [DecidableEq α] (f : α → α → ℝ) (p y : α)
    {X : Finset α} (hX : X.Nonempty) :
    pointSetDist f p (insert y X) = min (f p y) (pointSetDist f p X) := by
  have hne : (insert y X).Nonempty := Finset.insert_nonempty y X
  rw [pointSetDist_nonempty f p hne, pointSetDist_nonempty f p hX]
  exact Finset.inf'_insert hX (fun x ↦ f p x)

theorem cost_eq_sum {α : Type*} (f : α → α → ℝ) (G : Finset α) (w : α → ℝ) (X : Finset α) :
    cost f G w X = ∑ p ∈ G, w p * pointSetDist f p X := by rfl

theorem cost_empty {α : Type*} (f : α → α → ℝ) (w : α → ℝ) (X : Finset α) :
    cost f ∅ w X = 0 := by
  simp [cost]

theorem cost_nonneg {α : Type*} {f : α → α → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    {G : Finset α} {w : α → ℝ} (hw : ∀ p ∈ G, 0 ≤ w p) (X : Finset α) :
    0 ≤ cost f G w X := by
  exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (pointSetDist_nonneg hf p X)

theorem cost_anti {α : Type*} (f : α → α → ℝ) {G : Finset α} {w : α → ℝ}
    (hw : ∀ p ∈ G, 0 ≤ w p) {X Y : Finset α} (hX : X.Nonempty) (hXY : X ⊆ Y) :
    cost f G w Y ≤ cost f G w X := by
  exact Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_left (pointSetDist_anti f p hX hXY) (hw p hp)

theorem cost_union_disjoint {α : Type*} [DecidableEq α] (f : α → α → ℝ)
    {A B : Finset α} (hAB : Disjoint A B) (w : α → ℝ) (X : Finset α) :
    cost f (A ∪ B) w X = cost f A w X + cost f B w X := by
  simp [cost, Finset.sum_union hAB]

theorem cost_biUnion_disjoint {α ι : Type*} [DecidableEq α] (f : α → α → ℝ)
    {s : Finset ι} {parts : ι → Finset α}
    (hdisj : (s : Set ι).PairwiseDisjoint parts) (w : α → ℝ) (X : Finset α) :
    cost f (s.biUnion parts) w X = ∑ i ∈ s, cost f (parts i) w X := by
  simp [cost, Finset.sum_biUnion hdisj]

theorem optAmbient_le_cost {α : Type*} {f : α → α → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    {G : Finset α} {w : α → ℝ} (hw : ∀ p ∈ G, 0 ≤ w p) {k : ℕ}
    {X : Finset α} (hX : X.Nonempty) (hcard : X.card ≤ k) :
    optAmbient f G w k ≤ cost f G w X := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Y, -, -, rfl⟩
    exact cost_nonneg hf hw Y
  · exact ⟨X, hX, hcard, rfl⟩

theorem optAmbient_le_opt {α : Type*} {f : α → α → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    {G : Finset α} {w : α → ℝ} (hw : ∀ p ∈ G, 0 ≤ w p) {k : ℕ} (hk : 1 ≤ k)
    (hkG : k ≤ G.card) : optAmbient f G w k ≤ opt f G w k := by
  obtain ⟨X, hXG, hXcard⟩ := Finset.exists_subset_card_eq hkG
  have hne : { c : ℝ | ∃ Y : Finset α, Y ⊆ G ∧ Y.card = k ∧ c = cost f G w Y }.Nonempty :=
    ⟨cost f G w X, X, hXG, hXcard, rfl⟩
  apply le_csInf hne
  rintro c ⟨Y, -, hYcard, rfl⟩
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  exact optAmbient_le_cost hf hw hYne hYcard.le

theorem opt_le_cost {α : Type*} {f : α → α → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    {G : Finset α} {w : α → ℝ} (hw : ∀ p ∈ G, 0 ≤ w p) {k : ℕ}
    {X : Finset α} (hXG : X ⊆ G) (hcard : X.card = k) :
    opt f G w k ≤ cost f G w X := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Y, -, -, rfl⟩
    exact cost_nonneg hf hw Y
  · exact ⟨X, hXG, hcard, rfl⟩

theorem le_opt {α : Type*} {f : α → α → ℝ} {G : Finset α} {w : α → ℝ} {k : ℕ} {c : ℝ}
    (hne : ∃ X : Finset α, X ⊆ G ∧ X.card = k)
    (h : ∀ X : Finset α, X ⊆ G → X.card = k → c ≤ cost f G w X) :
    c ≤ opt f G w k := by
  obtain ⟨X0, h1, h2⟩ := hne
  rw [opt]
  refine le_csInf ⟨cost f G w X0, X0, h1, h2, rfl⟩ ?_
  rintro _ ⟨X, hXG, hXcard, rfl⟩
  exact h X hXG hXcard

theorem le_optAmbient {α : Type*} {f : α → α → ℝ} {G : Finset α} {w : α → ℝ} {k : ℕ} {c : ℝ}
    (hne : ∃ X : Finset α, X.Nonempty ∧ X.card ≤ k)
    (h : ∀ X : Finset α, X.Nonempty → X.card ≤ k → c ≤ cost f G w X) :
    c ≤ optAmbient f G w k := by
  obtain ⟨X0, h1, h2⟩ := hne
  rw [optAmbient]
  refine le_csInf ⟨cost f G w X0, X0, h1, h2, rfl⟩ ?_
  rintro _ ⟨X, hXne, hXcard, rfl⟩
  exact h X hXne hXcard

theorem exists_lt_of_optAmbient_lt {α : Type*} {f : α → α → ℝ} {G : Finset α} {w : α → ℝ}
    {k : ℕ} {t : ℝ} (hne : ∃ X : Finset α, X.Nonempty ∧ X.card ≤ k)
    (hlt : optAmbient f G w k < t) :
    ∃ X : Finset α, X.Nonempty ∧ X.card ≤ k ∧ cost f G w X < t := by
  obtain ⟨X0, h1, h2⟩ := hne
  have hset : { c : ℝ | ∃ X : Finset α, X.Nonempty ∧ X.card ≤ k ∧ c = cost f G w X }.Nonempty :=
    ⟨cost f G w X0, X0, h1, h2, rfl⟩
  rw [optAmbient] at hlt
  obtain ⟨c, ⟨X, hXne, hXcard, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hset hlt
  exact ⟨X, hXne, hXcard, hc⟩

/-! ### Subspace families, squared Euclidean distances, and `f_ℓ` (Definitions 3, 4 & 5) -/

/-- The collection `𝕊(j)` of all `j`-dimensional linear subspaces of `ℝ^d`
(Definition `\ref{subspa}`, `main.tex:338-340`). -/
def subspaceFamily (d j : ℕ) : Set (Submodule ℝ (Euc d)) :=
  { U : Submodule ℝ (Euc d) | Module.finrank ℝ U = j }

/-- Squared Euclidean distance `f₀(p, q) = ‖p - q‖²`
(Definition `\ref{subspa1}`, `main.tex:345`). -/
noncomputable def sqDist {d : ℕ} (p q : Euc d) : ℝ :=
  ‖p - q‖ ^ 2

/-- Squared Euclidean distance from a point `p ∈ ℝ^d` to a linear subspace `U ⊆ ℝ^d`, computed via
the canonical orthogonal projection `U.starProjection`. -/
noncomputable def sqDistToSubspace {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) : ℝ :=
  ‖p - U.starProjection p‖ ^ 2

/-- Squared Euclidean distance `f₀(p, S)` from `p` to a finite set `S` of linear subspaces,
returning `1` when `S = ∅` (Definitions `\ref{subspa0}`, `\ref{def:costopt}`, `\ref{subspa1}`). -/
noncomputable def sqDistToSubspaces {d : ℕ} (p : Euc d)
    (S : Finset (Submodule ℝ (Euc d))) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun U ↦ sqDistToSubspace p U) else 1

/-- Weighted projective clustering cost `cost₀(P, w, S) = ∑_{p ∈ P} w(p) f₀(p, S)`
(Definition `\ref{subspa1}`, `main.tex:349`). -/
noncomputable def cost0 {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (S : Finset (Submodule ℝ (Euc d))) : ℝ :=
  ∑ p ∈ P, w p * sqDistToSubspaces p S

/-- Optimal projective clustering cost `opt₀(P, w, k, j)` over nonempty collections of at most `k`
linear `j`-dimensional subspaces of `ℝ^d` (Definition `\ref{subspa1}`, `main.tex:353`).
Using `S.Nonempty ∧ S.card ≤ k` avoids empty-infimum degeneracy when `j = d` and coincides
with `S.card = k` whenever `1 ≤ j < d`. -/
noncomputable def opt0 {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ) (k j : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ S : Finset (Submodule ℝ (Euc d)),
    S.Nonempty ∧ S.card ≤ k ∧ (∀ U ∈ S, U ∈ subspaceFamily d j) ∧ c = cost0 P w S }

/-- Unit-sphere normalization `p̂ = p / ‖p‖` (totalized to `0` at `p = 0`;
Definition `\ref{k-lines metric}`, `main.tex:359`). -/
noncomputable def unitVec {d : ℕ} (p : Euc d) : Euc d :=
  ‖p‖⁻¹ • p

/-- Antipodal spherical squared distance `f_ℓ(p, q) = min {‖p̂ - q̂‖², ‖p̂ + q̂‖²}`
(Definition `\ref{k-lines metric}`, `main.tex:361`). -/
noncomputable def lineDist {d : ℕ} (p q : Euc d) : ℝ :=
  min (‖unitVec p - unitVec q‖ ^ 2) (‖unitVec p + unitVec q‖ ^ 2)

/-- The linear span `ℓ(q) = ℝ ∙ q`, which is the unique 1-dimensional subspace passing through
the origin and `q` when `q ≠ 0` (proof of Lemma `\ref{2app}`, `main.tex:409`). -/
def lineThrough {d : ℕ} (q : Euc d) : Submodule ℝ (Euc d) :=
  Submodule.span ℝ {q}

/-- Line dissimilarity `f_ℓ(p, U)` from `p` to a subspace `U`, defined as the infimum of
`f_ℓ(p, q)` over all nonzero vectors `q ∈ U` (Definition `\ref{k-lines metric}` and
Lemma `\ref{2app}`, `main.tex:358-404`). -/
noncomputable def lineDistToSubspace {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) : ℝ :=
  sInf { t : ℝ | ∃ q ∈ U, q ≠ 0 ∧ t = lineDist p q }

/-- Minimum line dissimilarity `f_ℓ(p, S)` from `p` to a finite set `S` of subspaces, returning
`1` when `S = ∅`. -/
noncomputable def lineDistToSubspaces {d : ℕ} (p : Euc d)
    (S : Finset (Submodule ℝ (Euc d))) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun U ↦ lineDistToSubspace p U) else 1

/-- Weighted line-clustering cost `cost_ℓ(P, w, S) = ∑_{p ∈ P} w(p) ‖p‖² f_ℓ(p, S)`
(Definition `\ref{k-lines metric}`, `main.tex:365`, using `f_ℓ` as in Lemma `\ref{2app}`(ii)). -/
noncomputable def costLine {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (S : Finset (Submodule ℝ (Euc d))) : ℝ :=
  ∑ p ∈ P, w p * ‖p‖ ^ 2 * lineDistToSubspaces p S

/-- Optimal `k`-line clustering cost `opt_ℓ(P, w, k)` over nonempty collections of at most `k`
1-dimensional linear subspaces of `ℝ^d` (Definition `\ref{k-lines metric}`, `main.tex:369`). -/
noncomputable def optLine {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ) (k : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ S : Finset (Submodule ℝ (Euc d)),
    S.Nonempty ∧ S.card ≤ k ∧ (∀ U ∈ S, U ∈ subspaceFamily d 1) ∧ c = costLine P w S }

/-- Norm-squared lifted weight `w_ℓ(p) = w(p) ‖p‖²` used to reduce `cost_ℓ` to `cost` under
`lineDist`. -/
noncomputable def lineWeight {d : ℕ} (w : Euc d → ℝ) (p : Euc d) : ℝ :=
  w p * ‖p‖ ^ 2

/-! ### `ρ`-distance, `(ρ, φ, ψ)`-metric, Log-Log Lipschitz, and Coreset definitions -/

/-- A symmetric nonnegative function `f : α → α → ℝ` is a `ρ`-distance if `ρ > 0` and
`f(q, p') ≤ ρ (f(q, p) + f(p, p'))` for all `q, p, p' ∈ α`
(Definition `\ref{rodis}`, `main.tex:535-540`). -/
structure IsRhoDistance {α : Type*} (ρ : ℝ) (f : α → α → ℝ) : Prop where
  rho_pos : 0 < ρ
  nonneg : ∀ p q, 0 ≤ f p q
  symm : ∀ p q, f p q = f q p
  triangle : ∀ q p p', f q p' ≤ ρ * (f q p + f p p')

/-- A `(ρ, φ, ψ)`-metric is a `ρ`-distance satisfying
`f(x, z) - f(y, z) ≤ φ f(x, y) + ψ f(x, z)` for all `x, y, z`
(Definition `\ref{def:met}`, `main.tex:542-548`; allows `ψ = 0` for the `r ≤ 1` case of
Lemma `\ref{leolem}`). -/
structure IsRhoPhiPsiMetric {α : Type*} (ρ φ ψ : ℝ) (f : α → α → ℝ) : Prop
    extends IsRhoDistance ρ f where
  phi_pos : 0 < φ
  psi_nonneg : 0 ≤ ψ
  approx_triangle : ∀ x y z, f x z - f y z ≤ φ * f x y + ψ * f x z

/-- A nonnegative non-decreasing function `g : ℝ → ℝ` on `[0, ∞)` is `r`-Log-Log Lipschitz if
`r > 0` and `g(Δ x) ≤ Δ^r g(x)` for all `x > 0` and `Δ > 1`
(Lemma `\ref{leolem}`, `main.tex:554-557`). -/
structure IsLogLogLipschitz (r : ℝ) (g : ℝ → ℝ) : Prop where
  r_pos : 0 < r
  nonneg : ∀ x, 0 ≤ x → 0 ≤ g x
  mono : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → g x ≤ g y
  scale : ∀ ⦃x Δ⦄, 0 < x → 1 < Δ → g (Δ * x) ≤ Δ ^ r * g x

/-- A weighted finite set `(C, u)` is an `(ε, 𝕊(j))`-coreset for `k`-clustering of `(P, w)` if
`|cost₀(P, w, S) - cost₀(C, u, S)| ≤ ε · cost₀(P, w, S)` for every nonempty set `S` of at most
`k` linear `j`-dimensional subspaces (Definition `\ref{coreset}`, `main.tex:669-672`, with the
`|S| = k` cardinality scope from Theorem `\ref{mainth}`, `main.tex:701, 707`). -/
def IsSubspaceCoreset {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (C : Finset (Euc d)) (u : Euc d → ℝ) (k j : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Submodule ℝ (Euc d)),
    (∀ U ∈ S, U ∈ subspaceFamily d j) → S.card = k →
    |cost0 P w S - cost0 C u S| ≤ ε * cost0 P w S

theorem isSubspaceCoreset_iff {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    {C : Finset (Euc d)} {u : Euc d → ℝ} {k j : ℕ} {ε : ℝ} :
    IsSubspaceCoreset P w C u k j ε ↔
      ∀ S : Finset (Submodule ℝ (Euc d)),
        (∀ U ∈ S, U ∈ subspaceFamily d j) → S.card = k →
        |cost0 P w S - cost0 C u S| ≤ ε * cost0 P w S :=
  Iff.rfl

/-- Single `k`-subspace (`k`-SVD) `(ε, 𝕊(k))`-coreset: approximates `cost₀(P, w, {U})` within
multiplicative factor `1 ± ε` for every `k`-dimensional linear subspace `U ∈ 𝕊(k)`
(Section 1, `main.tex:253-254`; Lemma `\ref{cnw2}`, `main.tex:833-835`). -/
def IsSingleSubspaceCoreset {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (C : Finset (Euc d)) (u : Euc d → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℝ (Euc d), U ∈ subspaceFamily d k →
    |cost0 P w {U} - cost0 C u {U}| ≤ ε * cost0 P w {U}

theorem isSingleSubspaceCoreset_iff {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    {C : Finset (Euc d)} {u : Euc d → ℝ} {k : ℕ} {ε : ℝ} :
    IsSingleSubspaceCoreset P w C u k ε ↔
      ∀ U : Submodule ℝ (Euc d), U ∈ subspaceFamily d k →
        |cost0 P w {U} - cost0 C u {U}| ≤ ε * cost0 P w {U} :=
  Iff.rfl

/-! ### Semantic API for Euclidean/subspace distances and homogeneity -/

theorem sqDist_nonneg {d : ℕ} (p q : Euc d) : 0 ≤ sqDist p q :=
  sq_nonneg _

theorem sqDist_symm {d : ℕ} (p q : Euc d) : sqDist p q = sqDist q p := by
  simp only [sqDist, norm_sub_rev]

theorem sqDist_self {d : ℕ} (p : Euc d) : sqDist p p = 0 := by
  simp [sqDist]

theorem sqDist_eq_norm_sub_sq {d : ℕ} (p q : Euc d) : sqDist p q = ‖p - q‖ ^ 2 := by rfl

theorem sqDistToSubspace_nonneg {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) :
    0 ≤ sqDistToSubspace p U :=
  sq_nonneg _

theorem sqDistToSubspace_eq_norm_sub_sq {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) :
    sqDistToSubspace p U = ‖p - U.starProjection p‖ ^ 2 := by rfl

theorem sqDistToSubspace_le_sqDist {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d))
    {q : Euc d} (hq : q ∈ U) : sqDistToSubspace p U ≤ sqDist p q := by
  have hmem : U.starProjection p - q ∈ U := U.sub_mem (U.starProjection_apply_mem p) hq
  have hortho : inner ℝ (p - U.starProjection p) (U.starProjection p - q) = 0 :=
    U.starProjection_inner_eq_zero p _ hmem
  have hsplit : p - q = (p - U.starProjection p) + (U.starProjection p - q) := by abel
  have hsq : ‖p - q‖ ^ 2 = ‖p - U.starProjection p‖ ^ 2 + ‖U.starProjection p - q‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hortho, mul_zero, add_zero]
  rw [sqDistToSubspace, sqDist, hsq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sqDistToSubspace_eq_sqDist_starProjection {d : ℕ} (p : Euc d)
    (U : Submodule ℝ (Euc d)) : sqDistToSubspace p U = sqDist p (U.starProjection p) := by rfl

theorem sqDistToSubspace_smul {d : ℕ} (c : ℝ) (p : Euc d) (U : Submodule ℝ (Euc d)) :
    sqDistToSubspace (c • p) U = c ^ 2 * sqDistToSubspace p U := by
  simp only [sqDistToSubspace, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]

theorem sqDistToSubspace_zero {d : ℕ} (U : Submodule ℝ (Euc d)) :
    sqDistToSubspace 0 U = 0 := by
  simp [sqDistToSubspace]

theorem sqDistToSubspace_of_mem {d : ℕ} {p : Euc d} {U : Submodule ℝ (Euc d)} (hp : p ∈ U) :
    sqDistToSubspace p U = 0 := by
  have hproj : U.starProjection p = p := by
    rw [Submodule.starProjection_eq_self_iff.mpr hp]
  simp [sqDistToSubspace, hproj]

theorem sqDistToSubspace_pythagoras {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) :
    sqDistToSubspace p U + ‖U.starProjection p‖ ^ 2 = ‖p‖ ^ 2 := by
  have hortho : inner ℝ (p - U.starProjection p) (U.starProjection p) = 0 :=
    U.starProjection_inner_eq_zero p (U.starProjection p) (U.starProjection_apply_mem p)
  have hsum : (p - U.starProjection p) + U.starProjection p = p := sub_add_cancel p _
  have hsq := norm_add_sq_real (p - U.starProjection p) (U.starProjection p)
  rw [hsum, hortho, mul_zero, add_zero] at hsq
  simpa [sqDistToSubspace] using hsq.symm

theorem sqDistToSubspaces_nonempty {d : ℕ} (p : Euc d)
    {S : Finset (Submodule ℝ (Euc d))} (hS : S.Nonempty) :
    sqDistToSubspaces p S = S.inf' hS (fun U ↦ sqDistToSubspace p U) := by
  simp [sqDistToSubspaces, hS]

theorem sqDistToSubspaces_singleton {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) :
    sqDistToSubspaces p {U} = sqDistToSubspace p U := by
  simp [sqDistToSubspaces]

theorem sqDistToSubspaces_le {d : ℕ} (p : Euc d) {S : Finset (Submodule ℝ (Euc d))}
    {U : Submodule ℝ (Euc d)} (hU : U ∈ S) :
    sqDistToSubspaces p S ≤ sqDistToSubspace p U := by
  have hne : S.Nonempty := ⟨U, hU⟩
  rw [sqDistToSubspaces_nonempty p hne]
  exact Finset.inf'_le _ hU

theorem sqDistToSubspaces_nonneg {d : ℕ} (p : Euc d) (S : Finset (Submodule ℝ (Euc d))) :
    0 ≤ sqDistToSubspaces p S := by
  by_cases hS : S.Nonempty
  · rw [sqDistToSubspaces_nonempty p hS]
    exact Finset.le_inf' hS _ fun U _ ↦ sqDistToSubspace_nonneg p U
  · simp [sqDistToSubspaces, hS]

theorem sqDistToSubspaces_smul {d : ℕ} (c : ℝ) (p : Euc d)
    {S : Finset (Submodule ℝ (Euc d))} (hS : S.Nonempty) :
    sqDistToSubspaces (c • p) S = c ^ 2 * sqDistToSubspaces p S := by
  rw [sqDistToSubspaces_nonempty (c • p) hS, sqDistToSubspaces_nonempty p hS]
  apply le_antisymm
  · obtain ⟨U, hU, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun U ↦ sqDistToSubspace p U)
    calc S.inf' hS (fun U ↦ sqDistToSubspace (c • p) U)
        ≤ sqDistToSubspace (c • p) U := Finset.inf'_le _ hU
      _ = c ^ 2 * sqDistToSubspace p U := sqDistToSubspace_smul c p U
      _ = c ^ 2 * S.inf' hS (fun U ↦ sqDistToSubspace p U) := by rw [← hmin]
  · refine Finset.le_inf' hS _ fun U hU ↦ ?_
    rw [sqDistToSubspace_smul]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hU) (sq_nonneg c)

theorem cost0_eq_sum {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (S : Finset (Submodule ℝ (Euc d))) :
    cost0 P w S = ∑ p ∈ P, w p * sqDistToSubspaces p S := by rfl

theorem cost0_nonneg {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (S : Finset (Submodule ℝ (Euc d))) : 0 ≤ cost0 P w S :=
  Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p hp) (sqDistToSubspaces_nonneg p S)

theorem opt0_le_cost0 {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {k j : ℕ} {S : Finset (Submodule ℝ (Euc d))}
    (hSne : S.Nonempty) (hScard : S.card ≤ k) (hSfam : ∀ U ∈ S, U ∈ subspaceFamily d j) :
    opt0 P w k j ≤ cost0 P w S := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨T, -, -, -, rfl⟩
    exact cost0_nonneg hw T
  · exact ⟨S, hSne, hScard, hSfam, rfl⟩

theorem le_opt0 {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ} {k j : ℕ} {c : ℝ}
    (hne : ∃ S : Finset (Submodule ℝ (Euc d)),
      S.Nonempty ∧ S.card ≤ k ∧ ∀ U ∈ S, U ∈ subspaceFamily d j)
    (h : ∀ S : Finset (Submodule ℝ (Euc d)),
      S.Nonempty → S.card ≤ k → (∀ U ∈ S, U ∈ subspaceFamily d j) → c ≤ cost0 P w S) :
    c ≤ opt0 P w k j := by
  obtain ⟨S0, h1, h2, h3⟩ := hne
  rw [opt0]
  refine le_csInf ⟨cost0 P w S0, S0, h1, h2, h3, rfl⟩ ?_
  rintro _ ⟨S, hSne, hScard, hSfam, rfl⟩
  exact h S hSne hScard hSfam

theorem norm_smul_unitVec {d : ℕ} {p : Euc d} (hp : p ≠ 0) :
    ‖p‖ • unitVec p = p := by
  simp only [unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

theorem unitVec_eq_inv_norm_smul {d : ℕ} (p : Euc d) :
    unitVec p = ‖p‖⁻¹ • p := by rfl

theorem lineDist_eq_min {d : ℕ} (p q : Euc d) :
    lineDist p q = min (‖unitVec p - unitVec q‖ ^ 2) (‖unitVec p + unitVec q‖ ^ 2) := by rfl

theorem norm_unitVec {d : ℕ} {p : Euc d} (hp : p ≠ 0) : ‖unitVec p‖ = 1 := by
  rw [unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

theorem unitVec_zero {d : ℕ} : unitVec (0 : Euc d) = 0 := by
  simp [unitVec]

theorem unitVec_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (p : Euc d) :
    unitVec (c • p) = unitVec p := by
  simp only [unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  rw [mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem unitVec_smul_neg {d : ℕ} {c : ℝ} (hc : c < 0) (p : Euc d) :
    unitVec (c • p) = -unitVec p := by
  have hpos : 0 < -c := neg_pos.mpr hc
  have h1 : c • p = (-c) • (-p) := by rw [smul_neg, neg_smul, neg_neg]
  rw [h1, unitVec_smul_pos hpos (-p)]
  simp [unitVec, norm_neg, smul_neg]

theorem lineDist_nonneg {d : ℕ} (p q : Euc d) : 0 ≤ lineDist p q :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem lineDist_symm {d : ℕ} (p q : Euc d) : lineDist p q = lineDist q p := by
  simp only [lineDist, norm_sub_rev, add_comm]

theorem lineDist_self {d : ℕ} (p : Euc d) : lineDist p p = 0 := by
  apply le_antisymm
  · exact (min_le_left _ _).trans (by simp)
  · exact lineDist_nonneg p p

theorem lineDist_smul_right {d : ℕ} {c : ℝ} (hc : c ≠ 0) (p q : Euc d) :
    lineDist p (c • q) = lineDist p q := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · simp only [lineDist, unitVec_smul_neg hneg, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
  · simp only [lineDist, unitVec_smul_pos hpos]

theorem lineDist_smul_left {d : ℕ} {c : ℝ} (hc : c ≠ 0) (p q : Euc d) :
    lineDist (c • p) q = lineDist p q := by
  rw [lineDist_symm, lineDist_smul_right hc, lineDist_symm]

theorem lineDist_eq_two_mul_one_sub_abs_inner {d : ℕ} {p q : Euc d}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    lineDist p q = 2 * (1 - |inner ℝ (unitVec p) (unitVec q)|) := by
  have hnp : ‖unitVec p‖ = 1 := norm_unitVec hp
  have hnq : ‖unitVec q‖ = 1 := norm_unitVec hq
  have hsub : ‖unitVec p - unitVec q‖ ^ 2 = 2 - 2 * inner ℝ (unitVec p) (unitVec q) := by
    rw [norm_sub_sq_real, hnp, hnq]
    ring
  have hadd : ‖unitVec p + unitVec q‖ ^ 2 = 2 + 2 * inner ℝ (unitVec p) (unitVec q) := by
    rw [norm_add_sq_real, hnp, hnq]
    ring
  rw [lineDist, hsub, hadd]
  rcases le_total 0 (inner ℝ (unitVec p) (unitVec q)) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]
    ring

theorem mem_subspaceFamily_iff {d j : ℕ} {U : Submodule ℝ (Euc d)} :
    U ∈ subspaceFamily d j ↔ Module.finrank ℝ U = j := Iff.rfl

theorem lineThrough_mem_subspaceFamily {d : ℕ} {q : Euc d} (hq : q ≠ 0) :
    lineThrough q ∈ subspaceFamily d 1 := by
  rw [mem_subspaceFamily_iff, lineThrough]
  exact finrank_span_singleton hq

theorem finrank_lineThrough {d : ℕ} {q : Euc d} (hq : q ≠ 0) :
    Module.finrank ℝ (lineThrough q) = 1 :=
  finrank_span_singleton hq

theorem lineThrough_le_iff {d : ℕ} {q : Euc d} {U : Submodule ℝ (Euc d)} :
    lineThrough q ≤ U ↔ q ∈ U :=
  Submodule.span_singleton_le_iff_mem q U

theorem mem_lineThrough_self {d : ℕ} (q : Euc d) : q ∈ lineThrough q :=
  Submodule.subset_span (Set.mem_singleton q)

theorem lineThrough_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (q : Euc d) :
    lineThrough (c • q) = lineThrough q :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) q

theorem starProjection_lineThrough {d : ℕ} (v w : Euc d) :
    (lineThrough v).starProjection w = (inner ℝ v w / ‖v‖ ^ 2) • v := by
  rw [lineThrough]
  simpa using Submodule.starProjection_singleton (𝕜 := ℝ) (v := v) w

theorem lineDistToSubspace_lineThrough {d : ℕ} (p : Euc d) {q : Euc d} (hq : q ≠ 0) :
    lineDistToSubspace p (lineThrough q) = lineDist p q := by
  have hset : { t : ℝ | ∃ v ∈ lineThrough q, v ≠ 0 ∧ t = lineDist p v } = {lineDist p q} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, hv0, rfl⟩
      rw [lineThrough, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      have hc : c ≠ 0 := by
        intro hc0
        apply hv0
        simp [hc0]
      exact lineDist_smul_right hc p q
    · rintro rfl
      exact ⟨q, Submodule.subset_span (Set.mem_singleton q), hq, rfl⟩
  rw [lineDistToSubspace, hset, csInf_singleton]

theorem lineDistToSubspace_le_of_mem {d : ℕ} (p : Euc d) {U : Submodule ℝ (Euc d)}
    {q : Euc d} (hqU : q ∈ U) (hq0 : q ≠ 0) :
    lineDistToSubspace p U ≤ lineDist p q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro t ⟨v, -, -, rfl⟩
    exact lineDist_nonneg p v
  · exact ⟨q, hqU, hq0, rfl⟩

theorem le_lineDistToSubspace {d : ℕ} (p : Euc d) {U : Submodule ℝ (Euc d)}
    (hU : ∃ q ∈ U, q ≠ 0) {c : ℝ} (hc : ∀ q ∈ U, q ≠ 0 → c ≤ lineDist p q) :
    c ≤ lineDistToSubspace p U := by
  obtain ⟨q0, hq0U, hq0⟩ := hU
  rw [lineDistToSubspace]
  refine le_csInf ⟨lineDist p q0, q0, hq0U, hq0, rfl⟩ ?_
  rintro t ⟨q, hqU, hq, rfl⟩
  exact hc q hqU hq

theorem lineDistToSubspace_nonneg {d : ℕ} (p : Euc d) (U : Submodule ℝ (Euc d)) :
    0 ≤ lineDistToSubspace p U := by
  by_cases hne : { t : ℝ | ∃ q ∈ U, q ≠ 0 ∧ t = lineDist p q }.Nonempty
  · apply le_csInf hne
    rintro t ⟨q, -, -, rfl⟩
    exact lineDist_nonneg p q
  · rw [lineDistToSubspace, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem lineDistToSubspaces_nonempty {d : ℕ} (p : Euc d)
    {S : Finset (Submodule ℝ (Euc d))} (hS : S.Nonempty) :
    lineDistToSubspaces p S = S.inf' hS (fun U ↦ lineDistToSubspace p U) := by
  simp [lineDistToSubspaces, hS]

theorem lineDistToSubspaces_nonneg {d : ℕ} (p : Euc d) (S : Finset (Submodule ℝ (Euc d))) :
    0 ≤ lineDistToSubspaces p S := by
  by_cases hS : S.Nonempty
  · rw [lineDistToSubspaces_nonempty p hS]
    exact Finset.le_inf' hS _ fun U _ ↦ lineDistToSubspace_nonneg p U
  · simp [lineDistToSubspaces, hS]

theorem costLine_eq_sum {d : ℕ} (P : Finset (Euc d)) (w : Euc d → ℝ)
    (S : Finset (Submodule ℝ (Euc d))) :
    costLine P w S = ∑ p ∈ P, w p * ‖p‖ ^ 2 * lineDistToSubspaces p S := by rfl

theorem costLine_nonneg {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (S : Finset (Submodule ℝ (Euc d))) : 0 ≤ costLine P w S :=
  Finset.sum_nonneg fun p hp ↦
    mul_nonneg (mul_nonneg (hw p hp) (sq_nonneg _)) (lineDistToSubspaces_nonneg p S)

theorem optLine_le_costLine {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {k : ℕ} {S : Finset (Submodule ℝ (Euc d))}
    (hSne : S.Nonempty) (hScard : S.card ≤ k) (hSfam : ∀ U ∈ S, U ∈ subspaceFamily d 1) :
    optLine P w k ≤ costLine P w S := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨T, -, -, -, rfl⟩
    exact costLine_nonneg hw T
  · exact ⟨S, hSne, hScard, hSfam, rfl⟩

theorem le_optLine {d : ℕ} {P : Finset (Euc d)} {w : Euc d → ℝ} {k : ℕ} {c : ℝ}
    (hne : ∃ S : Finset (Submodule ℝ (Euc d)),
      S.Nonempty ∧ S.card ≤ k ∧ ∀ U ∈ S, U ∈ subspaceFamily d 1)
    (h : ∀ S : Finset (Submodule ℝ (Euc d)),
      S.Nonempty → S.card ≤ k → (∀ U ∈ S, U ∈ subspaceFamily d 1) → c ≤ costLine P w S) :
    c ≤ optLine P w k := by
  obtain ⟨S0, h1, h2, h3⟩ := hne
  rw [optLine]
  refine le_csInf ⟨costLine P w S0, S0, h1, h2, h3, rfl⟩ ?_
  rintro _ ⟨S, hSne, hScard, hSfam, rfl⟩
  exact h S hSne hScard hSfam

theorem lineWeight_nonneg {d : ℕ} {w : Euc d → ℝ} {p : Euc d} (hw : 0 ≤ w p) :
    0 ≤ lineWeight w p :=
  mul_nonneg hw (sq_nonneg _)

/-- Relating `costLine` over lines through nonzero centers `Y` to `cost lineDist` under
`lineWeight w`. -/
theorem costLine_image_lineThrough_eq_cost {d : ℕ} [DecidableEq (Submodule ℝ (Euc d))]
    (P : Finset (Euc d)) (w : Euc d → ℝ) {Y : Finset (Euc d)}
    (hY : ∀ q ∈ Y, q ≠ 0) :
    costLine P w (Y.image lineThrough) = cost lineDist P (lineWeight w) Y := by
  simp only [costLine, cost, lineWeight]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  by_cases hne : Y.Nonempty
  · have himg : (Y.image lineThrough).Nonempty := hne.image lineThrough
    rw [lineDistToSubspaces_nonempty p himg, pointSetDist_nonempty lineDist p hne]
    rw [Finset.inf'_image]
    refine Finset.inf'_congr hne rfl fun q hq ↦ ?_
    exact lineDistToSubspace_lineThrough p (hY q hq)
  · have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hY0, lineDistToSubspaces, pointSetDist]

end Papers.arxiv_2011_13476
