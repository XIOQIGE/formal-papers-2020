module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Distributed Domination on Graphs with Bounded Expansion

Core graph-theoretic definitions and foundational API for the formalization of
Simeon Kublenz, Sebastian Siebertz, and Alexandre Vigny, *Constant round distributed domination on
graph classes with bounded expansion* (`arXiv:2012.02701`), Section 2 (`main.tex:311-478`),
Section 3 (`main.tex:482-595`), Section 4 (`main.tex:597-812`), and Section 5 (`main.tex:816-865`).

## Main definitions

- **Neighborhoods, covers, and domination number**: `closedNeighborSet`, `setClosedNeighborSet`,
  `setOpenNeighborSet`, `ballSet`, `IsCover`, `dominationNumber` ($\gamma(G)$), reusing
  `SimpleGraph.IsDominatingSet` from `CslibFrontier`.
- **Shallow minors, grad, and bounded expansion**: `IsShallowMinorModel`, `IsShallowMinor`
  ($H \preceq_r G$), `grad` ($\nabla_r(G)$), `HasBoundedExpansion`, reusing
  `SimpleGraph.IsMinorModel` and `SimpleGraph.IsMinor` from `PaperLib`.
- **Neighborhood-domination bad sets**: `badDomAllSet` ($D_1$) and `badDomFromSet` ($\hat{D}$).
- **Covers and pseudo-covers**: `IsAlphaStrong`, `IsPseudoCover`, `pseudoCoverSet`,
  `pseudoCoverElemSet`, `pseudoCoversAt` ($\mathcal{T}(v)$),
  `pseudoCoverElemsAt` ($\mathcal{P}(v)$), `pseudoCoverImage`, `iterPseudoCover`
  ($\mathcal{P}^{(i)}$), and `iterPseudoCoverLe` ($\mathcal{P}^{(\le i)}$).
- **Dominating sequences and Phase 2 / 3 sets**: `IsDomSequence` (pairwise distinct),
  `IsDomSequenceRaw` (literal definition without distinctness), `IsDomSequenceEq` (exact
  intersection variant), `IsMaxDomSequence`, `phase2Set` ($D_2$), and `phase3Set` ($D_3$).

## Main results

- `isShallowMinor_zero_iff_isContained`: $0$-shallow minors coincide with subgraphs
  ($H \sqsubseteq G$).
- `isShallowMinorModel_one_iff`: star characterization of $1$-shallow minor models.
- `grad_nonneg`, `edgeSet_ncard_div_le_grad`, `edgeSet_ncard_le_grad_mul`, `grad_le_iff`,
  `exists_shallowMinor_eq_grad`, `grad_mono`, `grad_eq_zero_iff_eq_bot`,
  `half_le_grad_of_ne_bot`: complete API for $\nabla_r(G)$.
- `degeneracy_le_two_mul_grad_zero`: $\mathrm{degeneracy}(G) \le 2\nabla_0(G)$.
- `not_isContained_completeBipartite_of_grad_zero_lt`:
  $\nabla_0(G) < t / 2 \implies K_{t,t} \not\sqsubseteq G$.
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

section NeighborhoodsAndDomination

variable {V : Type*}

/-- The closed neighborhood $N[v] = \{v\} \cup N(v)$ of a vertex `v` in `G`. -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Membership in the closed neighborhood `closedNeighborSet G v`. -/
@[simp]
theorem mem_closedNeighborSet {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborSet G v ↔ w = v ∨ G.Adj v w :=
  Iff.rfl

/-- Every vertex belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSet G v :=
  Or.inl rfl

/-- The open neighborhood is a subset of the closed neighborhood. -/
theorem neighborSet_subset_closedNeighborSet (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ closedNeighborSet G v :=
  Set.subset_insert v (G.neighborSet v)

/-- The closed neighborhood is symmetric in `v` and `w`. -/
theorem mem_closedNeighborSet_comm {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborSet G v ↔ v ∈ closedNeighborSet G w := by
  simp only [mem_closedNeighborSet, eq_comm, G.adj_comm]

/-- The closed neighborhood $N[A] = \bigcup_{v \in A} N[v]$ of a vertex set `A`. -/
def setClosedNeighborSet (G : SimpleGraph V) (A : Set V) : Set V :=
  ⋃ v ∈ A, closedNeighborSet G v

/-- Membership in `setClosedNeighborSet G A`. -/
theorem mem_setClosedNeighborSet_iff {G : SimpleGraph V} {A : Set V} {w : V} :
    w ∈ setClosedNeighborSet G A ↔ w ∈ A ∨ ∃ v ∈ A, G.Adj v w := by
  simp only [setClosedNeighborSet, Set.mem_iUnion, mem_closedNeighborSet, exists_prop]
  constructor
  · rintro ⟨v, hv, rfl | hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨v, hv, hadj⟩
  · rintro (hw | ⟨v, hv, hadj⟩)
    · exact ⟨w, hw, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr hadj⟩

/-- `A ⊆ N[A]`. -/
theorem subset_setClosedNeighborSet (G : SimpleGraph V) (A : Set V) :
    A ⊆ setClosedNeighborSet G A :=
  fun _ hv ↦ mem_setClosedNeighborSet_iff.mpr (Or.inl hv)

/-- Monotonicity of `setClosedNeighborSet`. -/
theorem setClosedNeighborSet_mono {G : SimpleGraph V} {A B : Set V} (h : A ⊆ B) :
    setClosedNeighborSet G A ⊆ setClosedNeighborSet G B :=
  Set.biUnion_subset_biUnion_left h

/-- `setClosedNeighborSet` of the empty set is empty. -/
@[simp]
theorem setClosedNeighborSet_empty (G : SimpleGraph V) :
    setClosedNeighborSet G ∅ = ∅ := by
  simp [setClosedNeighborSet]

/-- `setClosedNeighborSet` of a union is the union of closed neighborhoods. -/
theorem setClosedNeighborSet_union (G : SimpleGraph V) (A B : Set V) :
    setClosedNeighborSet G (A ∪ B) = setClosedNeighborSet G A ∪ setClosedNeighborSet G B := by
  ext w
  simp only [setClosedNeighborSet, Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi | hi, hw⟩
    · exact Or.inl ⟨i, hi, hw⟩
    · exact Or.inr ⟨i, hi, hw⟩
  · rintro (⟨i, hi, hw⟩ | ⟨i, hi, hw⟩)
    · exact ⟨i, Or.inl hi, hw⟩
    · exact ⟨i, Or.inr hi, hw⟩

/-- The open neighborhood $N(A) = \bigcup_{v \in A} N(v)$ of a vertex set `A`. -/
def setOpenNeighborSet (G : SimpleGraph V) (A : Set V) : Set V :=
  ⋃ v ∈ A, G.neighborSet v

/-- Membership in `setOpenNeighborSet G A`. -/
theorem mem_setOpenNeighborSet_iff {G : SimpleGraph V} {A : Set V} {w : V} :
    w ∈ setOpenNeighborSet G A ↔ ∃ v ∈ A, G.Adj v w := by
  simp only [setOpenNeighborSet, Set.mem_iUnion, mem_neighborSet, exists_prop]

/-- Open set-neighborhood is a subset of closed set-neighborhood. -/
theorem setOpenNeighborSet_subset_setClosedNeighborSet (G : SimpleGraph V) (A : Set V) :
    setOpenNeighborSet G A ⊆ setClosedNeighborSet G A :=
  fun _ hw ↦ mem_setClosedNeighborSet_iff.mpr (Or.inr (mem_setOpenNeighborSet_iff.mp hw))

/-- The closed distance-`r` neighborhood $N_r[v] = \{w \in V \mid \mathrm{edist}(v, w) \le r\}$. -/
def ballSet (G : SimpleGraph V) (r : ℕ) (v : V) : Set V :=
  {w : V | G.edist v w ≤ r}

/-- Membership in `ballSet G r v`. -/
@[simp]
theorem mem_ballSet {G : SimpleGraph V} {r : ℕ} {v w : V} :
    w ∈ ballSet G r v ↔ G.edist v w ≤ r :=
  Iff.rfl

/-- `ballSet G 0 v = {v}`. -/
@[simp]
theorem ballSet_zero (G : SimpleGraph V) (v : V) : ballSet G 0 v = {v} := by
  ext w
  rw [mem_ballSet, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
    Set.mem_singleton_iff, eq_comm]

/-- `ballSet G 1 v = closedNeighborSet G v`. -/
theorem ballSet_one (G : SimpleGraph V) (v : V) : ballSet G 1 v = closedNeighborSet G v := by
  ext w
  simp only [mem_ballSet, mem_closedNeighborSet, Nat.cast_one]
  constructor
  · intro h
    by_cases hvw : v = w
    · exact Or.inl hvw.symm
    · right
      have h1 : G.edist v w = 1 := by
        cases hed : G.edist v w with
        | top => simp [hed] at h
        | coe n =>
          cases n with
          | zero => exact absurd (SimpleGraph.edist_eq_zero_iff.mp hed) hvw
          | succ m =>
            cases m with
            | zero => rfl
            | succ k =>
              rw [hed] at h
              exact absurd (Nat.cast_le.mp h) (by omega)
      exact SimpleGraph.edist_eq_one_iff_adj.mp h1
  · rintro (rfl | hadj)
    · simp
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]

/-- A set `Z` covers (or dominates) a vertex set `W` in `G` if $W \subseteq N[Z]$. -/
def IsCover (G : SimpleGraph V) (Z W : Set V) : Prop :=
  W ⊆ setClosedNeighborSet G Z

/-- Characterization of `IsCover G Z W`. -/
theorem isCover_iff {G : SimpleGraph V} {Z W : Set V} :
    IsCover G Z W ↔ ∀ w ∈ W, w ∈ Z ∨ ∃ z ∈ Z, G.Adj z w := by
  constructor
  · intro h w hw
    exact mem_setClosedNeighborSet_iff.mp (h hw)
  · intro h w hw
    exact mem_setClosedNeighborSet_iff.mpr (h w hw)

/-- `IsCover` is monotone in the covering set and antitone in the covered set. -/
theorem IsCover.mono {G : SimpleGraph V} {Z₁ Z₂ W₁ W₂ : Set V}
    (h : IsCover G Z₁ W₂) (hZ : Z₁ ⊆ Z₂) (hW : W₁ ⊆ W₂) : IsCover G Z₂ W₁ :=
  hW.trans (h.trans (setClosedNeighborSet_mono hZ))

/-- A set `D` is a dominating set iff $N[D] = V(G)$ (equivalently `IsCover G D Set.univ`). -/
theorem isDominatingSet_iff_setClosedNeighborSet_eq_univ {G : SimpleGraph V} {D : Set V} :
    G.IsDominatingSet D ↔ setClosedNeighborSet G D = Set.univ := by
  rw [SimpleGraph.isDominatingSet_iff, Set.eq_univ_iff_forall]
  constructor <;> intro h v
  · rw [mem_setClosedNeighborSet_iff]
    rcases h v with hv | ⟨s, hs, hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨s, hs, hadj.symm⟩
  · rcases mem_setClosedNeighborSet_iff.mp (h v) with hv | ⟨s, hs, hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨s, hs, hadj.symm⟩

/-- Every dominating set covers every subset `W` of `V`. -/
theorem isCover_of_isDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) (W : Set V) : IsCover G D W := by
  intro w _
  rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ.mp hD]
  trivial

/-- The domination number $\gamma(G)$ of a simple graph `G`: the minimum cardinality of a finite
dominating set of `G` (taking `0` if no finite dominating set exists). -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Set V, D.Finite ∧ G.IsDominatingSet D ∧ D.ncard = k}

/-- Every finite graph admits a minimum dominating set achieving `dominationNumber G`. -/
theorem exists_min_isDominatingSet [Finite V] (G : SimpleGraph V) :
    ∃ D : Set V, G.IsDominatingSet D ∧ D.ncard = dominationNumber G := by
  have hne : {k : ℕ | ∃ D : Set V, D.Finite ∧ G.IsDominatingSet D ∧ D.ncard = k}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, Set.toFinite _, G.isDominatingSet_univ, rfl⟩
  obtain ⟨D, _, hD, hcard⟩ := Nat.sInf_mem hne
  exact ⟨D, hD, hcard⟩

/-- The domination number is at most the cardinality of any dominating set. -/
theorem dominationNumber_le_ncard [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsDominatingSet D) : dominationNumber G ≤ D.ncard :=
  Nat.sInf_le ⟨D, Set.toFinite D, hD, rfl⟩

/-- `dominationNumber G ≤ Nat.card V`. -/
theorem dominationNumber_le_card [Finite V] (G : SimpleGraph V) :
    dominationNumber G ≤ Nat.card V := by
  simpa [Set.ncard_univ] using dominationNumber_le_ncard G.isDominatingSet_univ

/-- On a nonempty finite graph, `0 < dominationNumber G`. -/
theorem dominationNumber_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < dominationNumber G := by
  obtain ⟨D, hD, hcard⟩ := exists_min_isDominatingSet G
  rw [← hcard]
  exact (Set.ncard_pos (Set.toFinite D)).mpr hD.nonempty

/-- `dominationNumber G = 0` iff `V` is empty. -/
theorem dominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    dominationNumber G = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have hpos := dominationNumber_pos G
    omega
  · intro he
    have h0 : dominationNumber G ≤ (∅ : Set V).ncard := by
      apply dominationNumber_le_ncard
      rw [SimpleGraph.isDominatingSet_iff]
      intro v
      exact he.elim v
    simpa using h0

end NeighborhoodsAndDomination

section ShallowMinorsAndGrad

variable {W V : Type*}

/-- A family `B : W → Set V` is an `r`-shallow minor model of `H` in `G` if it is a minor model
(`SimpleGraph.IsMinorModel H G B`) and every branch set `B u` induces a subgraph of radius at most
`r` (there exists a center `c ∈ B u` with `(G.induce (B u)).edist c x ≤ r` for all `x ∈ B u`). -/
def IsShallowMinorModel (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  SimpleGraph.IsMinorModel H G B ∧
    ∀ u : W, ∃ c : B u, ∀ x : B u, (G.induce (B u)).edist c x ≤ r

/-- Characterization of `IsShallowMinorModel`. -/
theorem isShallowMinorModel_iff {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} :
    IsShallowMinorModel r H G B ↔
      SimpleGraph.IsMinorModel H G B ∧
        ∀ u : W, ∃ c : B u, ∀ x : B u, (G.induce (B u)).edist c x ≤ r :=
  Iff.rfl

/-- An `r`-shallow minor model is in particular a minor model. -/
theorem IsShallowMinorModel.isMinorModel {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (h : IsShallowMinorModel r H G B) : SimpleGraph.IsMinorModel H G B :=
  h.1

/-- Monotonicity of `IsShallowMinorModel` in the depth `r`. -/
theorem IsShallowMinorModel.mono {r₁ r₂ : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (h : IsShallowMinorModel r₁ H G B) (hr : r₁ ≤ r₂) :
    IsShallowMinorModel r₂ H G B := by
  refine ⟨h.1, fun u ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.2 u
  exact ⟨c, fun x ↦ (hc x).trans (by exact_mod_cast hr)⟩

/-- `H` is an `r`-shallow minor of `G` ($H \preceq_r G$) if there exists an `r`-shallow minor model
of `H` in `G`. -/
def IsShallowMinor (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsShallowMinorModel r H G B

/-- Characterization of `IsShallowMinor`. -/
theorem isShallowMinor_iff {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V} :
    IsShallowMinor r H G ↔ ∃ B : W → Set V, IsShallowMinorModel r H G B :=
  Iff.rfl

/-- Every `r`-shallow minor is a minor. -/
theorem IsShallowMinor.isMinor {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsShallowMinor r H G) : SimpleGraph.IsMinor H G :=
  let ⟨B, hB⟩ := h; ⟨B, hB.1⟩

/-- Monotonicity of `IsShallowMinor` in the depth `r`. -/
theorem IsShallowMinor.mono {r₁ r₂ : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsShallowMinor r₁ H G) (hr : r₁ ≤ r₂) : IsShallowMinor r₂ H G :=
  let ⟨B, hB⟩ := h; ⟨B, hB.mono hr⟩

/-- Graph isomorphism invariance of `IsShallowMinor` on the left. -/
theorem isShallowMinor_congr_left {U : Type*} {r : ℕ} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} (e : H₁ ≃g H₂) :
    IsShallowMinor r H₁ G ↔ IsShallowMinor r H₂ G := by
  constructor
  · rintro ⟨B, hB, hrad⟩
    refine ⟨B ∘ e.symm, ⟨fun u ↦ hB.nonempty (e.symm u), fun u ↦ hB.connected (e.symm u),
      fun u v hne ↦ hB.disjoint (e.symm.injective.ne hne), fun u v hadj ↦ ?_⟩,
      fun u ↦ hrad (e.symm u)⟩
    exact hB.exists_adj (e.symm.map_rel_iff.mpr hadj)
  · rintro ⟨B, hB, hrad⟩
    refine ⟨B ∘ e, ⟨fun u ↦ hB.nonempty (e u), fun u ↦ hB.connected (e u),
      fun u v hne ↦ hB.disjoint (e.injective.ne hne), fun u v hadj ↦ ?_⟩,
      fun u ↦ hrad (e u)⟩
    exact hB.exists_adj (e.map_rel_iff.mpr hadj)

/-- Every injective graph homomorphism exhibits a `0`-shallow minor. -/
theorem IsShallowMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsShallowMinor 0 H G := by
  refine ⟨fun u ↦ {f u}, ⟨fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_,
    fun u v hne ↦ Set.disjoint_singleton.mpr (hf.ne hne),
    fun u v huv ↦ ⟨f u, rfl, f v, rfl, hadj huv⟩⟩, fun u ↦ ?_⟩
  · rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, rfl⟩⟩⟩
  · refine ⟨⟨f u, rfl⟩, fun x ↦ ?_⟩
    have hx : x = ⟨f u, rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp x.2)
    simp [hx]

/-- `0`-shallow minors coincide with subgraphs (`H ⊑ G`, `main.tex:335`). -/
theorem isShallowMinor_zero_iff_isContained {H : SimpleGraph W} {G : SimpleGraph V} :
    IsShallowMinor 0 H G ↔ H ⊑ G := by
  constructor
  · rintro ⟨B, hB, hrad⟩
    have hsing : ∀ u : W, ∃ c : V, B u = {c} := by
      intro u
      obtain ⟨c, hc⟩ := hrad u
      refine ⟨c.1, Set.eq_singleton_iff_unique_mem.mpr ⟨c.2, fun x hx ↦ ?_⟩⟩
      have h0 : (G.induce (B u)).edist c ⟨x, hx⟩ = 0 :=
        le_antisymm (by simpa using hc ⟨x, hx⟩) bot_le
      exact (congrArg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp h0)).symm
    choose f hf using hsing
    have hinj : Function.Injective f := by
      intro u v huv
      by_contra hne
      have hdisj := hB.disjoint hne
      rw [hf u, hf v, huv] at hdisj
      exact Set.disjoint_singleton.mp hdisj rfl
    have hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v) := by
      intro u v huv
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      rw [hf u, Set.mem_singleton_iff] at hx
      rw [hf v, Set.mem_singleton_iff] at hy
      subst hx; subst hy
      exact hxy
    exact ⟨⟨⟨f, fun {u v} h ↦ hadj h⟩, hinj⟩⟩
  · rintro ⟨f⟩
    exact IsShallowMinor.of_injective_of_adj f.injective (fun _ _ h ↦ f.toHom.map_rel h)

/-- Star characterization of `1`-shallow minor models: each branch set `B u` has a center
`c u ∈ B u` such that `B u ⊆ closedNeighborSet G (c u)`. -/
theorem isShallowMinorModel_one_iff {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} :
    IsShallowMinorModel 1 H G B ↔
      (∀ u : W, ∃ c ∈ B u, B u ⊆ closedNeighborSet G c) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y := by
  constructor
  · rintro ⟨hB, hrad⟩
    refine ⟨fun u ↦ ?_, hB.2.2.1, hB.2.2.2⟩
    obtain ⟨c, hc⟩ := hrad u
    refine ⟨c.1, c.2, fun x hx ↦ ?_⟩
    have h1 : (G.induce (B u)).edist c ⟨x, hx⟩ ≤ 1 := by simpa using hc ⟨x, hx⟩
    have hmem : (⟨x, hx⟩ : B u) ∈ ballSet (G.induce (B u)) 1 c := h1
    rw [ballSet_one] at hmem
    rcases mem_closedNeighborSet.mp hmem with heq | hadj
    · exact Or.inl (congrArg Subtype.val heq)
    · exact Or.inr hadj
  · rintro ⟨hstar, hdisj, hadj⟩
    have hne : ∀ u, (B u).Nonempty := fun u ↦ let ⟨c, hc, _⟩ := hstar u; ⟨c, hc⟩
    have hrad : ∀ u : W, ∃ c : B u, ∀ x : B u, (G.induce (B u)).edist c x ≤ (1 : ℕ) := by
      intro u
      obtain ⟨c, hc, hsub⟩ := hstar u
      refine ⟨⟨c, hc⟩, fun x ↦ ?_⟩
      rcases mem_closedNeighborSet.mp (hsub x.2) with heq | hcx
      · have hxc : x = ⟨c, hc⟩ := Subtype.ext heq
        simp [hxc]
      · have h1 : (G.induce (B u)).Adj ⟨c, hc⟩ x := hcx
        rw [Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj.mpr h1]
    have hconn : ∀ u, (G.induce (B u)).Connected := by
      intro u
      obtain ⟨c, hc⟩ := hrad u
      rw [SimpleGraph.connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨c⟩⟩
      have hx : (G.induce (B u)).Reachable c x :=
        SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) (hc x))
      have hy : (G.induce (B u)).Reachable c y :=
        SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) (hc y))
      exact hx.symm.trans hy
    exact ⟨⟨hne, hconn, hdisj, hadj⟩, hrad⟩

/-- The cardinality of a finite `r`-shallow minor is at most `Nat.card V`. -/
theorem IsShallowMinor.card_le [Finite W] [Finite V] {r : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsShallowMinor r H G) : Nat.card W ≤ Nat.card V := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype V := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using h.isMinor.card_le

/-- The set of edge-density ratios `|E(H)| / |V(H)|` of finite nonempty `r`-shallow minors of `G`
on canonical vertex types `Fin n` (`1 ≤ n ≤ Nat.card V`). -/
private def gradRatioSet (G : SimpleGraph V) (r : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    0 < n ∧ n ≤ Nat.card V ∧ IsShallowMinor r H G ∧
      x = (H.edgeSet.ncard : ℝ) / (n : ℝ)}

private theorem gradRatioSet_finite (G : SimpleGraph V) (r : ℕ) :
    (gradRatioSet G r).Finite := by
  classical
  have hsub : gradRatioSet G r ⊆
      (⋃ n ∈ Finset.Icc 1 (Nat.card V),
        ⋃ e ∈ Finset.range (n * n + 1), {(e : ℝ) / (n : ℝ)}) := by
    rintro x ⟨n, H, hn0, hnle, _, rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, Set.mem_singleton_iff]
    refine ⟨n, ⟨hn0, hnle⟩, H.edgeSet.ncard, ?_, rfl⟩
    have hcard : H.edgeSet.ncard ≤ n * n := by
      have : DecidableRel H.Adj := Classical.decRel H.Adj
      have h1 : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
      rw [h1]
      have h2 : 2 * H.edgeFinset.card = ∑ v : Fin n, H.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
      have h3 : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, n :=
        Finset.sum_le_sum fun v _ ↦ by
          simpa using H.degree_lt_card_verts v |>.le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
      omega
    omega
  exact ((Finset.Icc 1 (Nat.card V)).finite_toSet.biUnion fun n _ ↦
    (Finset.range (n * n + 1)).finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset hsub

private theorem zero_mem_gradRatioSet [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    (0 : ℝ) ∈ gradRatioSet G r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨1, ⊥, Nat.one_pos, Nat.card_pos, ?_, by simp⟩
  have h0 : IsShallowMinor 0 (⊥ : SimpleGraph (Fin 1)) G :=
    IsShallowMinor.of_injective_of_adj (f := fun _ ↦ v₀)
      (fun a b _ ↦ Subsingleton.elim a b) (fun _ _ h ↦ h.elim)
  exact h0.mono (Nat.zero_le r)

/-- The greatest reduced average density (grad) $\nabla_r(G) = \max_{H \preceq_r G} |E(H)|/|V(H)|$
at depth `r` (`main.tex:337`). Equals `0` when `V` is empty. -/
noncomputable def grad (G : SimpleGraph V) (r : ℕ) : ℝ :=
  let s := (gradRatioSet_finite G r).toFinset
  if h : s.Nonempty then s.max' h else 0

/-- $\nabla_r(G) \ge 0$ for every graph `G` and depth `r`. -/
theorem grad_nonneg (G : SimpleGraph V) (r : ℕ) : 0 ≤ grad G r := by
  unfold grad
  dsimp only
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    rw [Set.Finite.mem_toFinset] at hmem
    rcases hmem with ⟨n, H, _, _, _, heq⟩
    rw [heq]
    positivity
  · exact le_rfl

/-- Every finite nonempty `r`-shallow minor `H` of `G` satisfies
$|E(H)| / |V(H)| \le \nabla_r(G)$. -/
theorem edgeSet_ncard_div_le_grad [Finite W] [Nonempty W] [Finite V] {r : ℕ}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsShallowMinor r H G) :
    (H.edgeSet.ncard : ℝ) / (Nat.card W : ℝ) ≤ grad G r := by
  let n := Nat.card W
  let e : Fin n ≃ W := (Finite.equivFin W).symm
  let H' : SimpleGraph (Fin n) := H.comap e
  have hiso : H' ≃g H :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hmin : IsShallowMinor r H' G := (isShallowMinor_congr_left hiso).mpr h
  have hn0 : 0 < n := Nat.card_pos
  have hnle : n ≤ Nat.card V := h.card_le
  have hedge : H'.edgeSet.ncard = H.edgeSet.ncard := by
    have heq : H.edgeSet = (Sym2.map e) '' H'.edgeSet := by
      ext s
      induction s using Sym2.ind with
      | _ a b =>
        constructor
        · intro hab
          refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
          change H.Adj (e (e.symm a)) (e (e.symm b))
          simpa using hab
        · rintro ⟨t, ht, hteq⟩
          induction t using Sym2.ind with
          | _ x y =>
            have hxy : H.Adj (e x) (e y) := ht
            rw [← hteq]
            exact hxy
    rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  rw [← hedge]
  have hmem : (H'.edgeSet.ncard : ℝ) / (n : ℝ) ∈ (gradRatioSet_finite G r).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨n, H', hn0, hnle, hmin, rfl⟩
  have hne : (gradRatioSet_finite G r).toFinset.Nonempty := ⟨_, hmem⟩
  unfold grad
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _ hmem

/-- Every finite `r`-shallow minor `H` of `G` satisfies $|E(H)| \le \nabla_r(G) \cdot |V(H)|$. -/
theorem edgeSet_ncard_le_grad_mul [Finite W] [Finite V] {r : ℕ}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsShallowMinor r H G) :
    (H.edgeSet.ncard : ℝ) ≤ grad G r * (Nat.card W : ℝ) := by
  by_cases hW : Nonempty W
  · have hpos : (0 : ℝ) < (Nat.card W : ℝ) := by exact_mod_cast (Nat.card_pos (α := W))
    exact (div_le_iff₀ hpos).mp (edgeSet_ncard_div_le_grad h)
  · rw [not_nonempty_iff] at hW
    have hemp : H.edgeSet = ∅ := by
      ext s
      induction s using Sym2.ind with
      | _ a _ => exact hW.elim a
    have hcard0 : Nat.card W = 0 := Nat.card_eq_zero.mpr (Or.inl hW)
    rw [hemp, Set.ncard_empty, hcard0]
    simp

/-- Upper-bound characterization of `grad G r`. -/
theorem grad_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    grad G r ≤ c ↔
      ∀ (n : ℕ) (H : SimpleGraph (Fin n)), 0 < n → IsShallowMinor r H G →
        (H.edgeSet.ncard : ℝ) ≤ c * (n : ℝ) := by
  constructor
  · intro hle n H _ hmin
    have h1 := edgeSet_ncard_le_grad_mul hmin
    rw [Nat.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
  · intro hall
    unfold grad
    dsimp only
    split_ifs with hne
    · rw [Finset.max'_le_iff]
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rcases hx with ⟨n, H, hn0, _, hmin, rfl⟩
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
      exact (div_le_iff₀ hpos).mpr (hall n H hn0 hmin)
    · exact hc

/-- On a nonempty finite graph, `grad G r` is attained by some nonempty `r`-shallow minor. -/
theorem exists_shallowMinor_eq_grad [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      0 < n ∧ n ≤ Nat.card V ∧ IsShallowMinor r H G ∧
        (H.edgeSet.ncard : ℝ) / (n : ℝ) = grad G r := by
  have hmem0 : (0 : ℝ) ∈ (gradRatioSet_finite G r).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (zero_mem_gradRatioSet G r)
  have hne : (gradRatioSet_finite G r).toFinset.Nonempty := ⟨0, hmem0⟩
  have hmax := Finset.max'_mem _ hne
  rw [Set.Finite.mem_toFinset] at hmax
  rcases hmax with ⟨n, H, hn0, hnle, hmin, heq⟩
  refine ⟨n, H, hn0, hnle, hmin, ?_⟩
  unfold grad
  simp only [hne, ↓reduceDIte]
  exact heq.symm

/-- `grad G r` is monotone in the depth `r`. -/
theorem grad_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    grad G r₁ ≤ grad G r₂ := by
  rw [grad_le_iff (grad_nonneg G r₂)]
  intro n H _ hmin
  simpa [Nat.card_fin] using edgeSet_ncard_le_grad_mul (hmin.mono hr)

/-- Any graph with at least one edge has $\nabla_r(G) \ge 1/2$ for every `r`. -/
theorem half_le_grad_of_ne_bot [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) (r : ℕ) :
    (1 / 2 : ℝ) ≤ grad G r := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra h
    push Not at h
    apply hG
    ext u v
    simp [h u v]
  obtain ⟨u, v, huv⟩ := hex
  have hne : u ≠ v := huv.ne
  let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [f] using hab) hne
    · have hvu : v = u := by simpa [f] using hab
      exact absurd hvu.symm hne
    · rfl
  have hadj : ∀ ⦃a b : Fin 2⦄, (⊤ : SimpleGraph (Fin 2)).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simpa [f] using huv
    · simpa [f] using huv.symm
    · exact absurd rfl hab
  have hmin : IsShallowMinor r (⊤ : SimpleGraph (Fin 2)) G :=
    (IsShallowMinor.of_injective_of_adj hf hadj).mono (Nat.zero_le r)
  have hle := edgeSet_ncard_div_le_grad hmin
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    have hset : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s((0 : Fin 2), 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b <;> simp
    rw [hset, Set.ncard_singleton]
  rw [hedge, Nat.card_fin] at hle
  norm_num at hle ⊢
  exact hle

/-- $\nabla_r(G) = 0$ if and only if `G = ⊥`. -/
theorem grad_eq_zero_iff_eq_bot [Finite V] (G : SimpleGraph V) (r : ℕ) :
    grad G r = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    by_contra hne
    have h := half_le_grad_of_ne_bot hne r
    linarith
  · rintro rfl
    apply le_antisymm _ (grad_nonneg ⊥ r)
    rw [grad_le_iff le_rfl]
    intro n H _ hmin
    have hbot : H = ⊥ := by
      rcases hmin.isMinor with ⟨B, hB⟩
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      obtain ⟨x, _, y, _, hxy⟩ := hB.exists_adj huv
      exact hxy
    simp [hbot]

/-- A class of graphs has *bounded expansion* (`main.tex:343-344`) if there is a function
`f : ℕ → ℕ` such that $\nabla_r(G) \le f(r)$ for every finite graph `G` in the class and all `r`. -/
def HasBoundedExpansion.{u} (𝒞 : ∀ ⦃V : Type u⦄ [Finite V], SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V) (r : ℕ),
    𝒞 G → grad G r ≤ f r

/-- Characterization of `HasBoundedExpansion`. -/
theorem hasBoundedExpansion_iff.{u} {𝒞 : ∀ ⦃V : Type u⦄ [Finite V], SimpleGraph V → Prop} :
    HasBoundedExpansion.{u} 𝒞 ↔
      ∃ f : ℕ → ℕ, ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V) (r : ℕ),
        𝒞 G → grad G r ≤ f r :=
  Iff.rfl

/-- $2\nabla_0(G)$ bounds the degeneracy of `G` (`main.tex:339-340`). -/
theorem degeneracy_le_two_mul_grad_zero [Finite V] (G : SimpleGraph V) :
    (G.degeneracy : ℝ) ≤ 2 * grad G 0 := by
  classical
  have hdeg : G.IsSubgraphDegenerate (Nat.floor (2 * grad G 0)) := by
    rw [SimpleGraph.isSubgraphDegenerate_iff]
    intro S hSfin hSne
    have : Fintype S := hSfin.fintype
    have : Nonempty S := hSne.to_subtype
    let H := G.induce S
    have hmin : IsShallowMinor 0 H G :=
      IsShallowMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h)
    have hedge : (H.edgeSet.ncard : ℝ) ≤ grad G 0 * (Nat.card S : ℝ) :=
      edgeSet_ncard_le_grad_mul hmin
    have hsum_eq : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges H
    have hcard_edge : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
    have hsum_real : (∑ v : S, (H.degree v : ℝ)) ≤ (2 * grad G 0) * (Fintype.card S : ℝ) := by
      have h1 : (∑ v : S, (H.degree v : ℝ)) = (2 : ℝ) * (H.edgeSet.ncard : ℝ) := by
        rw [← hcard_edge, ← Nat.cast_sum, hsum_eq, Nat.cast_mul, Nat.cast_ofNat]
      rw [h1]
      rw [Nat.card_eq_fintype_card] at hedge
      linarith
    by_contra hall
    push Not at hall
    have hgt : ∀ v : S, (Nat.floor (2 * grad G 0) + 1 : ℕ) ≤ H.degree v := by
      intro v
      have hv := hall v.1 v.2
      have hdeg_eq : H.degree v = ({w ∈ S | G.Adj v.1 w} : Set V).ncard := by
        have h1 : H.degree v = (H.neighborSet v).ncard := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card']
          simp
        rw [h1]
        have himg : ({w ∈ S | G.Adj v.1 w} : Set V) = Subtype.val '' H.neighborSet v := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_image, mem_neighborSet, Subtype.exists]
          constructor
          · rintro ⟨hwS, hadj⟩
            exact ⟨w, hwS, hadj, rfl⟩
          · rintro ⟨w', hw'S, hadj, rfl⟩
            exact ⟨hw'S, hadj⟩
        rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      omega
    have hsum_lb : ((Nat.floor (2 * grad G 0) + 1 : ℕ) : ℝ) * (Fintype.card S : ℝ) ≤
        ∑ v : S, (H.degree v : ℝ) := by
      have h1 : ∑ _v : S, ((Nat.floor (2 * grad G 0) + 1 : ℕ) : ℝ) ≤
          ∑ v : S, (H.degree v : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hgt v
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at h1
      exact h1
    have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    have hlt_floor : 2 * grad G 0 < ((Nat.floor (2 * grad G 0) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (2 * grad G 0)
    have hstrict : (2 * grad G 0) * (Fintype.card S : ℝ) <
        ((Nat.floor (2 * grad G 0) + 1 : ℕ) : ℝ) * (Fintype.card S : ℝ) :=
      mul_lt_mul_of_pos_right hlt_floor hcard_pos
    linarith
  have hle : G.degeneracy ≤ Nat.floor (2 * grad G 0) := hdeg.degeneracy_le
  have hcast : (G.degeneracy : ℝ) ≤ (Nat.floor (2 * grad G 0) : ℝ) := by exact_mod_cast hle
  exact hcast.trans (Nat.floor_le (by linarith [grad_nonneg G 0]))

/-- If $\nabla_0(G) < t / 2$, then `G` excludes $K_{t,t}$ as a subgraph (`main.tex:350-351`). -/
theorem not_isContained_completeBipartite_of_grad_zero_lt [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht : grad G 0 < (t : ℝ) / 2) :
    ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  intro hsub
  have ht0 : 0 < t := by
    by_contra h0
    have ht' : t = 0 := by omega
    rw [ht'] at ht
    linarith [grad_nonneg G 0]
  have hmin : IsShallowMinor 0 (completeBipartiteGraph (Fin t) (Fin t)) G :=
    isShallowMinor_zero_iff_isContained.mpr hsub
  have hedge_le : ((completeBipartiteGraph (Fin t) (Fin t)).edgeSet.ncard : ℝ) ≤
      grad G 0 * (Nat.card (Fin t ⊕ Fin t) : ℝ) :=
    edgeSet_ncard_le_grad_mul hmin
  have hedge_eq : (completeBipartiteGraph (Fin t) (Fin t)).edgeSet.ncard = t * t := by
    classical
    have hb := SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin t) (Fin t)
    have hcard_edge : (completeBipartiteGraph (Fin t) (Fin t)).edgeSet.ncard =
        (completeBipartiteGraph (Fin t) (Fin t)).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    rw [hcard_edge]
    have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
      (G := completeBipartiteGraph (Fin t) (Fin t))
      (s := (Finset.univ.image Sum.inl : Finset (Fin t ⊕ Fin t)))
      (t := (Finset.univ.image Sum.inr : Finset (Fin t ⊕ Fin t)))
      (by
        simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hb)
    rw [← hsum]
    have hdeg : ∀ x ∈ (Finset.univ.image Sum.inl : Finset (Fin t ⊕ Fin t)),
        (completeBipartiteGraph (Fin t) (Fin t)).degree x = t := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (completeBipartiteGraph (Fin t) (Fin t)).neighborFinset (Sum.inl a) =
          Finset.univ.image Sum.inr := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        cases y <;> simp [completeBipartiteGraph]
      rw [hnf, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin, smul_eq_mul]
  have hcard_sum : Nat.card (Fin t ⊕ Fin t) = 2 * t := by
    simp [Nat.card_eq_fintype_card, two_mul]
  rw [hedge_eq, hcard_sum] at hedge_le
  push_cast at hedge_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  nlinarith

/-- Consequently, every finite graph `G` excludes $K_{t,t}$ for
$t = \lfloor 2\nabla_0(G) \rfloor + 1$ (`main.tex:408`). -/
theorem not_isContained_completeBipartite_floor_two_grad_add_one [Finite V] (G : SimpleGraph V) :
    ¬ completeBipartiteGraph (Fin (Nat.floor (2 * grad G 0) + 1))
        (Fin (Nat.floor (2 * grad G 0) + 1)) ⊑ G := by
  apply not_isContained_completeBipartite_of_grad_zero_lt
  push_cast
  have hlt : 2 * grad G 0 < (Nat.floor (2 * grad G 0) : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

end ShallowMinorsAndGrad

section BadNeighborhoodSets

variable {V : Type*}

/-- Phase-1 bad vertex set $D_1$ (`main.tex:369-371, 399`): the set of vertices `v` whose open
neighborhood `N(v)` cannot be covered by at most `c` vertices different from `v`. -/
def badDomAllSet (G : SimpleGraph V) (c : ℝ) : Set V :=
  {v : V | ¬ ∃ Z : Set V, Z.Finite ∧ v ∉ Z ∧ (Z.ncard : ℝ) ≤ c ∧ IsCover G Z (G.neighborSet v)}

/-- Membership in `badDomAllSet G c`. -/
theorem mem_badDomAllSet_iff {G : SimpleGraph V} {c : ℝ} {v : V} :
    v ∈ badDomAllSet G c ↔
      ¬ ∃ Z : Set V, Z.Finite ∧ v ∉ Z ∧ (Z.ncard : ℝ) ≤ c ∧ IsCover G Z (G.neighborSet v) :=
  Iff.rfl

/-- The set $\hat{D}$ (`main.tex:428-438`): vertices `v` whose open neighborhood `N(v)` cannot be
covered by at most `c` vertices from `D \ {v}`. -/
def badDomFromSet (G : SimpleGraph V) (D : Set V) (c : ℝ) : Set V :=
  {v : V | ¬ ∃ Z : Set V, Z.Finite ∧ Z ⊆ D ∧ v ∉ Z ∧ (Z.ncard : ℝ) ≤ c ∧
    IsCover G Z (G.neighborSet v)}

/-- Membership in `badDomFromSet G D c`. -/
theorem mem_badDomFromSet_iff {G : SimpleGraph V} {D : Set V} {c : ℝ} {v : V} :
    v ∈ badDomFromSet G D c ↔
      ¬ ∃ Z : Set V, Z.Finite ∧ Z ⊆ D ∧ v ∉ Z ∧ (Z.ncard : ℝ) ≤ c ∧
        IsCover G Z (G.neighborSet v) :=
  Iff.rfl

/-- `badDomAllSet G c ⊆ badDomFromSet G D c`. -/
theorem badDomAllSet_subset_badDomFromSet (G : SimpleGraph V) (D : Set V) (c : ℝ) :
    badDomAllSet G c ⊆ badDomFromSet G D c := by
  intro v hv ⟨Z, hfin, _, hnot, hcard, hcov⟩
  exact hv ⟨Z, hfin, hnot, hcard, hcov⟩

/-- The augmented dominating set $D' = D \cup \hat{D}$ (`main.tex:439`). -/
def augDomSet (G : SimpleGraph V) (D : Set V) (c : ℝ) : Set V :=
  D ∪ badDomFromSet G D c

/-- Membership in `augDomSet G D c`. -/
theorem mem_augDomSet_iff {G : SimpleGraph V} {D : Set V} {c : ℝ} {v : V} :
    v ∈ augDomSet G D c ↔ v ∈ D ∨ v ∈ badDomFromSet G D c :=
  Iff.rfl

/-- `D ⊆ augDomSet G D c`. -/
theorem subset_augDomSet (G : SimpleGraph V) (D : Set V) (c : ℝ) :
    D ⊆ augDomSet G D c :=
  Set.subset_union_left

/-- `badDomFromSet G D c ⊆ augDomSet G D c`. -/
theorem badDomFromSet_subset_augDomSet (G : SimpleGraph V) (D : Set V) (c : ℝ) :
    badDomFromSet G D c ⊆ augDomSet G D c :=
  Set.subset_union_right

end BadNeighborhoodSets

section PseudoCoversAndDomSequences

variable {V : Type*}

/-- Standard pseudo-cover threshold $\ell(k) = 4k^3 + 1$ (`main.tex:495`). -/
def paramEll (k : ℕ) : ℕ := 4 * k ^ 3 + 1

/-- Formula for `paramEll`. -/
theorem paramEll_eq (k : ℕ) : paramEll k = 4 * k ^ 3 + 1 := by
  rw [paramEll]

/-- `1 ≤ paramEll k` for every `k`. -/
theorem one_le_paramEll (k : ℕ) : 1 ≤ paramEll k := by
  rw [paramEll_eq]; omega

/-- Standard pseudo-cover remainder bound $q(k) = 4k^4$ (`main.tex:495`). -/
def paramQ (k : ℕ) : ℕ := 4 * k ^ 4

/-- Formula for `paramQ`. -/
theorem paramQ_eq (k : ℕ) : paramQ k = 4 * k ^ 4 := by
  rw [paramQ]

/-- Standard dominating-sequence threshold $k^{t-i}(2t - i + (t - i)q(k))$ (`main.tex:673`) for
1-based position `i`. -/
def domSeqBound (k t i : ℕ) : ℕ :=
  k ^ (t - i) * (2 * t - i + (t - i) * paramQ k)

/-- Formula for `domSeqBound`. -/
theorem domSeqBound_eq (k t i : ℕ) :
    domSeqBound k t i = k ^ (t - i) * (2 * t - i + (t - i) * paramQ k) := by
  rw [domSeqBound]

/-- A vertex `z` is $\alpha$-strong for `W` if $|N[z] \cap W| \ge \alpha |W|$
(`main.tex:498-501`). -/
def IsAlphaStrong (G : SimpleGraph V) (α : ℝ) (W : Set V) (z : V) : Prop :=
  α * (W.ncard : ℝ) ≤ ((closedNeighborSet G z ∩ W).ncard : ℝ)

/-- Characterization of `IsAlphaStrong`. -/
theorem isAlphaStrong_iff {G : SimpleGraph V} {α : ℝ} {W : Set V} {z : V} :
    IsAlphaStrong G α W z ↔ α * (W.ncard : ℝ) ≤ ((closedNeighborSet G z ∩ W).ncard : ℝ) :=
  Iff.rfl

/-- The uncovered remainder $W \setminus \bigcup_{v \in L} N[v]$ after removing the closed
neighborhoods of a list of vertices `L`. -/
def uncoveredAfter (G : SimpleGraph V) (W : Set V) (L : List V) : Set V :=
  W \ setClosedNeighborSet G {v | v ∈ L}

/-- Membership in `uncoveredAfter G W L`. -/
theorem mem_uncoveredAfter_iff {G : SimpleGraph V} {W : Set V} {L : List V} {x : V} :
    x ∈ uncoveredAfter G W L ↔ x ∈ W ∧ x ∉ setClosedNeighborSet G {v | v ∈ L} :=
  Iff.rfl

/-- `uncoveredAfter G W L ⊆ W`. -/
theorem uncoveredAfter_subset (G : SimpleGraph V) (W : Set V) (L : List V) :
    uncoveredAfter G W L ⊆ W :=
  Set.sdiff_subset

/-- `uncoveredAfter G W [] = W`. -/
@[simp]
theorem uncoveredAfter_nil (G : SimpleGraph V) (W : Set V) :
    uncoveredAfter G W [] = W := by
  simp [uncoveredAfter]

/-- `uncoveredAfter` of `L₁ ++ L₂`. -/
theorem uncoveredAfter_append (G : SimpleGraph V) (W : Set V) (L₁ L₂ : List V) :
    uncoveredAfter G W (L₁ ++ L₂) = uncoveredAfter G (uncoveredAfter G W L₁) L₂ := by
  ext x
  simp only [uncoveredAfter, Set.mem_sdiff, mem_setClosedNeighborSet_iff, Set.mem_ofPred_eq,
    List.mem_append]
  constructor
  · rintro ⟨hxW, hnot⟩
    refine ⟨⟨hxW, ?_⟩, ?_⟩
    · rintro (h | ⟨v, hv, hadj⟩)
      · exact hnot (Or.inl (Or.inl h))
      · exact hnot (Or.inr ⟨v, Or.inl hv, hadj⟩)
    · rintro (h | ⟨v, hv, hadj⟩)
      · exact hnot (Or.inl (Or.inr h))
      · exact hnot (Or.inr ⟨v, Or.inr hv, hadj⟩)
  · rintro ⟨⟨hxW, hnot1⟩, hnot2⟩
    refine ⟨hxW, ?_⟩
    rintro ((h1 | h2) | ⟨v, hv1 | hv2, hadj⟩)
    · exact hnot1 (Or.inl h1)
    · exact hnot2 (Or.inl h2)
    · exact hnot1 (Or.inr ⟨v, hv1, hadj⟩)
    · exact hnot2 (Or.inr ⟨v, hv2, hadj⟩)

/-- A sequence `L : List V` is a *pseudo-cover* (with parameters `α, ℓ, q, k`) of `W`
(`main.tex:503-514`) if:
1. $|W \setminus \bigcup_{v \in L} N[v]| \le q$,
2. for every position `i < L.length`, `L[i]` is `α`-strong for `W \ ⋃_{j < i} N[L[j]]`,
3. for every position `i < L.length`,
   $|N[L[i]] \cap (W \setminus \bigcup_{j < i} N[L[j]])| \ge \ell$,
4. `L.length ≤ k`. -/
def IsPseudoCover (G : SimpleGraph V) (α : ℝ) (ℓ q k : ℕ) (W : Set V) (L : List V) : Prop :=
  (uncoveredAfter G W L).ncard ≤ q ∧
  L.length ≤ k ∧
  ∀ (i : ℕ) (hi : i < L.length),
    let Wprev := uncoveredAfter G W (L.take i)
    IsAlphaStrong G α Wprev (L[i]'hi) ∧
      ℓ ≤ (closedNeighborSet G (L[i]'hi) ∩ Wprev).ncard

/-- Any pseudo-cover with `1 ≤ ℓ` has pairwise distinct entries. -/
theorem IsPseudoCover.nodup {G : SimpleGraph V} {α : ℝ} {ℓ q k : ℕ} {W : Set V} {L : List V}
    (h : IsPseudoCover G α ℓ q k W L) (hℓ : 1 ≤ ℓ) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hij' : L[i.1] = L[j.1] := hij
  by_contra hne
  have haux : ∀ (a b : Fin L.length), a.1 < b.1 → L[a.1] = L[b.1] → False := by
    intro a b hlt hab
    have hstep := (h.2.2 b.1 b.2).2
    have hmem_take : L[b.1]'b.2 ∈ L.take b.1 := by
      rw [← hab]
      have hlt_take : a.1 < (L.take b.1).length := by
        rw [List.length_take]
        omega
      have hget : (L.take b.1)[a.1]'hlt_take = L[a.1]'a.2 := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hlt_take
    have hemp : closedNeighborSet G (L[b.1]'b.2) ∩ uncoveredAfter G W (L.take b.1) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, uncoveredAfter, Set.mem_sdiff, Set.mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro hx _
      exact Set.mem_biUnion hmem_take hx
    rw [hemp, Set.ncard_empty] at hstep
    omega
  have hval_ne : i.1 ≠ j.1 := fun hEq ↦ hne (Fin.ext hEq)
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact haux i j hlt hij'
  · exact haux j i hgt hij'.symm

/-- Characterization of `IsPseudoCover`. -/
theorem isPseudoCover_iff {G : SimpleGraph V} {α : ℝ} {ℓ q k : ℕ} {W : Set V} {L : List V} :
    IsPseudoCover G α ℓ q k W L ↔
      (uncoveredAfter G W L).ncard ≤ q ∧
      L.length ≤ k ∧
      ∀ (i : ℕ) (hi : i < L.length),
        let Wprev := uncoveredAfter G W (L.take i)
        IsAlphaStrong G α Wprev (L[i]'hi) ∧
          ℓ ≤ (closedNeighborSet G (L[i]'hi) ∩ Wprev).ncard :=
  Iff.rfl

/-- The set of all pseudo-covers of `W` with parameters `(α, ℓ, q, k)`. -/
def pseudoCoverSet (G : SimpleGraph V) (α : ℝ) (ℓ q k : ℕ) (W : Set V) : Set (List V) :=
  {L : List V | IsPseudoCover G α ℓ q k W L}

/-- Membership in `pseudoCoverSet`. -/
theorem mem_pseudoCoverSet_iff {G : SimpleGraph V} {α : ℝ} {ℓ q k : ℕ} {W : Set V} {L : List V} :
    L ∈ pseudoCoverSet G α ℓ q k W ↔ IsPseudoCover G α ℓ q k W L :=
  Iff.rfl

/-- The set of all vertices appearing in some pseudo-cover of `W`. -/
def pseudoCoverElemSet (G : SimpleGraph V) (α : ℝ) (ℓ q k : ℕ) (W : Set V) : Set V :=
  {u : V | ∃ L ∈ pseudoCoverSet G α ℓ q k W, u ∈ L}

/-- Membership in `pseudoCoverElemSet`. -/
theorem mem_pseudoCoverElemSet_iff {G : SimpleGraph V} {α : ℝ} {ℓ q k : ℕ} {W : Set V} {u : V} :
    u ∈ pseudoCoverElemSet G α ℓ q k W ↔ ∃ L ∈ pseudoCoverSet G α ℓ q k W, u ∈ L :=
  Iff.rfl

/-- The set $\mathcal{T}(v)$ of all pseudo-covers of $N(v)$ with the standard parameters
$\alpha = 1/k$, $\ell = 4k^3 + 1$, $q = 4k^4$, $k$ (`main.tex:587-589`). -/
noncomputable def pseudoCoversAt (G : SimpleGraph V) (k : ℕ) (v : V) : Set (List V) :=
  pseudoCoverSet G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v)

/-- Membership in `pseudoCoversAt`. -/
theorem mem_pseudoCoversAt_iff {G : SimpleGraph V} {k : ℕ} {v : V} {L : List V} :
    L ∈ pseudoCoversAt G k v ↔
      IsPseudoCover G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v) L :=
  Iff.rfl

/-- The set $\mathcal{P}(v)$ of all vertices appearing in a pseudo-cover of $N(v)$ when
$|N(v)| > \ell(k)$, and $\emptyset$ when $|N(v)| \le \ell(k)$ (`main.tex:588-589, 768-769`). -/
noncomputable def pseudoCoverElemsAt (G : SimpleGraph V) (k : ℕ) (v : V) : Set V :=
  if paramEll k < (G.neighborSet v).ncard then
    pseudoCoverElemSet G ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (G.neighborSet v)
  else
    ∅

/-- Membership in `pseudoCoverElemsAt`. -/
theorem mem_pseudoCoverElemsAt_iff {G : SimpleGraph V} {k : ℕ} {v u : V} :
    u ∈ pseudoCoverElemsAt G k v ↔
      paramEll k < (G.neighborSet v).ncard ∧ ∃ L ∈ pseudoCoversAt G k v, u ∈ L := by
  unfold pseudoCoverElemsAt
  split_ifs with h
  · simp only [h, true_and, mem_pseudoCoverElemSet_iff, mem_pseudoCoversAt_iff,
      mem_pseudoCoverSet_iff]
  · simp only [Set.mem_empty_iff_false, h, false_and]

/-- `pseudoCoverElemsAt G k v = ∅` when $|N(v)| \le \ell(k)$. -/
theorem pseudoCoverElemsAt_eq_empty_of_le {G : SimpleGraph V} {k : ℕ} {v : V}
    (h : (G.neighborSet v).ncard ≤ paramEll k) : pseudoCoverElemsAt G k v = ∅ := by
  ext u
  rw [mem_pseudoCoverElemsAt_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]
  intro hlt
  omega

/-- For a vertex set `W`, $\mathcal{P}(W) = \bigcup_{v \in W} \mathcal{P}(v)$ (`main.tex:767`). -/
noncomputable def pseudoCoverImage (G : SimpleGraph V) (k : ℕ) (W : Set V) : Set V :=
  ⋃ v ∈ W, pseudoCoverElemsAt G k v

/-- Membership in `pseudoCoverImage`. -/
theorem mem_pseudoCoverImage_iff {G : SimpleGraph V} {k : ℕ} {W : Set V} {u : V} :
    u ∈ pseudoCoverImage G k W ↔ ∃ v ∈ W, u ∈ pseudoCoverElemsAt G k v := by
  simp only [pseudoCoverImage, Set.mem_iUnion, exists_prop]

/-- Iterated operator $\mathcal{P}^{(i)}(W)$ (`main.tex:771-773`), with $\mathcal{P}^{(0)}(W) = W$
and $\mathcal{P}^{(i+1)}(W) = \mathcal{P}(\mathcal{P}^{(i)}(W))$. -/
noncomputable def iterPseudoCover (G : SimpleGraph V) (k : ℕ) : ℕ → Set V → Set V
  | 0, W => W
  | i + 1, W => pseudoCoverImage G k (iterPseudoCover G k i W)

/-- `iterPseudoCover G k 0 W = W`. -/
@[simp]
theorem iterPseudoCover_zero (G : SimpleGraph V) (k : ℕ) (W : Set V) :
    iterPseudoCover G k 0 W = W := by
  rw [iterPseudoCover]

/-- `iterPseudoCover G k (i + 1) W = pseudoCoverImage G k (iterPseudoCover G k i W)`. -/
@[simp]
theorem iterPseudoCover_succ (G : SimpleGraph V) (k i : ℕ) (W : Set V) :
    iterPseudoCover G k (i + 1) W = pseudoCoverImage G k (iterPseudoCover G k i W) := by
  rw [iterPseudoCover]

/-- `iterPseudoCover G k 1 W = pseudoCoverImage G k W`. -/
theorem iterPseudoCover_one (G : SimpleGraph V) (k : ℕ) (W : Set V) :
    iterPseudoCover G k 1 W = pseudoCoverImage G k W := by
  simp

/-- Cumulative operator $\mathcal{P}^{(\le i)}(W) = \bigcup_{1 \le j \le i} \mathcal{P}^{(j)}(W)$
(`main.tex:774-775`). -/
noncomputable def iterPseudoCoverLe (G : SimpleGraph V) (k i : ℕ) (W : Set V) : Set V :=
  ⋃ j ∈ Set.Icc 1 i, iterPseudoCover G k j W

/-- Membership in `iterPseudoCoverLe`. -/
theorem mem_iterPseudoCoverLe_iff {G : SimpleGraph V} {k i : ℕ} {W : Set V} {u : V} :
    u ∈ iterPseudoCoverLe G k i W ↔ ∃ j ∈ Set.Icc 1 i, u ∈ iterPseudoCover G k j W := by
  simp only [iterPseudoCoverLe, Set.mem_iUnion, exists_prop]

/-- A *k-dominating-sequence* of `v` (`main.tex:667-678`, with pairwise distinctness `L.Nodup`
matching `main.tex:621` and `main.tex:692`): a nonempty pairwise-distinct list `L` starting at `v`
with a nested family of witness sets `B 0, ..., B (L.length - 1)` satisfying
`B 0 ⊆ N(L[0])`, `B (i+1) ⊆ N(L[i+1]) ∩ B i`, `|B i| ≥ domSeqBound k t (i + 1)`, and
`L[i+1] ∈ P(L[i])`. -/
def IsDomSequence (G : SimpleGraph V) (k t : ℕ) (v : V) (L : List V) : Prop :=
  L.Nodup ∧
  ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
  (∀ (i : ℕ) (hi : i + 1 < L.length),
    L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))) ∧
  ∃ B : Fin L.length → Set V,
    B ⟨0, h0⟩ ⊆ G.neighborSet v ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length),
      B ⟨i + 1, hi⟩ ⊆ G.neighborSet (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
    (∀ i : Fin L.length, domSeqBound k t (i.1 + 1) ≤ (B i).ncard)

/-- Literal variant of `def:dom-sequence` omitting `L.Nodup`, used to witness why pairwise
distinctness is required for `lem:max-dom-sequence`. -/
def IsDomSequenceRaw (G : SimpleGraph V) (k t : ℕ) (v : V) (L : List V) : Prop :=
  ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
  (∀ (i : ℕ) (hi : i + 1 < L.length),
    L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))) ∧
  ∃ B : Fin L.length → Set V,
    B ⟨0, h0⟩ ⊆ G.neighborSet v ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length),
      B ⟨i + 1, hi⟩ ⊆ G.neighborSet (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
    (∀ i : Fin L.length, domSeqBound k t (i.1 + 1) ≤ (B i).ncard)

/-- Deterministic-intersection variant of `def:dom-sequence` where $B_1 = N(v_1)$ and
$B_i = N(v_i) \cap B_{i-1}$ hold with equality (so $B_i = \bigcap_{j \le i} N(v_j)$). -/
def IsDomSequenceEq (G : SimpleGraph V) (k t : ℕ) (v : V) (L : List V) : Prop :=
  L.Nodup ∧
  ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
  (∀ (i : ℕ) (hi : i + 1 < L.length),
    L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))) ∧
  ∀ i : Fin L.length,
    domSeqBound k t (i.1 + 1) ≤ (⋂ j : Fin (i.1 + 1), G.neighborSet (L[j.1]'(by omega))).ncard

/-- `IsDomSequence` and `IsDomSequenceEq` are equivalent: taking the full intersection
$B_i = \bigcap_{j \le i} N(v_j)$ maximizes each $|B_i|$. -/
theorem isDomSequence_iff_isDomSequenceEq [Finite V] {G : SimpleGraph V} {k t : ℕ}
    {v : V} {L : List V} :
    IsDomSequence G k t v L ↔ IsDomSequenceEq G k t v L := by
  constructor
  · rintro ⟨hnodup, h0, hv, hP, B, hB0, hBstep, hBcard⟩
    refine ⟨hnodup, h0, hv, hP, fun i ↦ ?_⟩
    have hsub : B i ⊆ ⋂ j : Fin (i.1 + 1), G.neighborSet (L[j.1]'(by omega)) := by
      have hind : ∀ (m : ℕ) (hm : m < L.length),
          B ⟨m, hm⟩ ⊆ ⋂ j : Fin (m + 1), G.neighborSet (L[j.1]'(by omega)) := by
        intro m
        induction m with
        | zero =>
          intro hm x hx
          simp only [Set.mem_iInter]
          intro j
          have hj0 : j.1 = 0 := by omega
          simpa [hj0, hv] using hB0 hx
        | succ m ih =>
          intro hm x hx
          have hstep := hBstep m hm hx
          simp only [Set.mem_iInter]
          intro j
          by_cases hjm : j.1 = m + 1
          · simpa [hjm] using hstep.1
          · have hlt : j.1 < m + 1 := by omega
            have := ih (Nat.lt_of_succ_lt hm) hstep.2
            simp only [Set.mem_iInter] at this
            exact this ⟨j.1, hlt⟩
      exact hind i.1 i.2
    exact (hBcard i).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  · rintro ⟨hnodup, h0, hv, hP, hcard⟩
    refine ⟨hnodup, h0, hv, hP,
      fun i ↦ ⋂ j : Fin (i.1 + 1), G.neighborSet (L[j.1]'(by omega)), ?_, ?_, hcard⟩
    · intro x hx
      simp only [Set.mem_iInter] at hx
      simpa [hv] using hx ⟨0, Nat.zero_lt_one⟩
    · intro i hi x hx
      simp only [Set.mem_iInter] at hx
      refine ⟨?_, ?_⟩
      · exact hx ⟨i + 1, Nat.lt_succ_self _⟩
      · simp only [Set.mem_iInter]
        intro j
        exact hx ⟨j.1, Nat.lt_succ_of_lt j.2⟩

/-- Characterization of `IsDomSequence`. -/
theorem isDomSequence_iff {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V} :
    IsDomSequence G k t v L ↔
      L.Nodup ∧
      ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))) ∧
      ∃ B : Fin L.length → Set V,
        B ⟨0, h0⟩ ⊆ G.neighborSet v ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length),
          B ⟨i + 1, hi⟩ ⊆ G.neighborSet (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ i : Fin L.length, domSeqBound k t (i.1 + 1) ≤ (B i).ncard) :=
  Iff.rfl

/-- Characterization of `IsDomSequenceRaw`. -/
theorem isDomSequenceRaw_iff {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V} :
    IsDomSequenceRaw G k t v L ↔
      ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))) ∧
      ∃ B : Fin L.length → Set V,
        B ⟨0, h0⟩ ⊆ G.neighborSet v ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length),
          B ⟨i + 1, hi⟩ ⊆ G.neighborSet (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ i : Fin L.length, domSeqBound k t (i.1 + 1) ≤ (B i).ncard) :=
  Iff.rfl

/-- Characterization of `IsDomSequenceEq`. -/
theorem isDomSequenceEq_iff {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V} :
    IsDomSequenceEq G k t v L ↔
      L.Nodup ∧
      ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))) ∧
      ∀ i : Fin L.length,
        domSeqBound k t (i.1 + 1) ≤
          (⋂ j : Fin (i.1 + 1), G.neighborSet (L[j.1]'(by omega))).ncard :=
  Iff.rfl

/-- A $k$-dominating-sequence `L` of `v` is *maximal* (`main.tex:676-677`) if no vertex `u`
extends `L` to a $k$-dominating-sequence `L ++ [u]`. -/
def IsMaxDomSequence (G : SimpleGraph V) (k t : ℕ) (v : V) (L : List V) : Prop :=
  IsDomSequence G k t v L ∧ ∀ u : V, ¬ IsDomSequence G k t v (L ++ [u])

/-- Characterization of `IsMaxDomSequence`. -/
theorem isMaxDomSequence_iff {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V} :
    IsMaxDomSequence G k t v L ↔
      IsDomSequence G k t v L ∧ ∀ u : V, ¬ IsDomSequence G k t v (L ++ [u]) :=
  Iff.rfl

/-- Every $k$-dominating-sequence has positive length. -/
theorem IsDomSequence.length_pos {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V}
    (h : IsDomSequence G k t v L) : 0 < L.length :=
  h.2.1

/-- Every maximal $k$-dominating-sequence has positive length. -/
theorem IsMaxDomSequence.length_pos {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V}
    (h : IsMaxDomSequence G k t v L) : 0 < L.length :=
  h.1.length_pos

/-- The Phase-2 set $D_2$ (`main.tex:783-785`): all vertices `u` appearing as the last element of
some maximal $k$-dominating-sequence of some vertex `v`. -/
def phase2Set (G : SimpleGraph V) (k t : ℕ) : Set V :=
  {u : V | ∃ (v : V) (L : List V) (h : IsMaxDomSequence G k t v L),
    L.getLast (List.ne_nil_of_length_pos h.length_pos) = u}

/-- Membership in `phase2Set`. -/
theorem mem_phase2Set_iff {G : SimpleGraph V} {k t : ℕ} {u : V} :
    u ∈ phase2Set G k t ↔
      ∃ (v : V) (L : List V) (h : IsMaxDomSequence G k t v L),
        L.getLast (List.ne_nil_of_length_pos h.length_pos) = u :=
  Iff.rfl

/-- The Phase-3 set $D_3 = \{v \in V(G) \mid v \notin N[D_2]\}$ (`main.tex:830`, closed-neighborhood
version ensuring $D_2 \cup D_3$ dominates `G`). -/
def phase3Set (G : SimpleGraph V) (D₂ : Set V) : Set V :=
  {v : V | v ∉ setClosedNeighborSet G D₂}

/-- Membership in `phase3Set`. -/
theorem mem_phase3Set_iff {G : SimpleGraph V} {D₂ : Set V} {v : V} :
    v ∈ phase3Set G D₂ ↔ v ∉ setClosedNeighborSet G D₂ :=
  Iff.rfl

/-- The literal open-neighborhood version $\{v \in V(G) \mid v \notin N(D_2)\}$ written at
`main.tex:830`. -/
def phase3OpenSet (G : SimpleGraph V) (D₂ : Set V) : Set V :=
  {v : V | v ∉ setOpenNeighborSet G D₂}

/-- Membership in `phase3OpenSet`. -/
theorem mem_phase3OpenSet_iff {G : SimpleGraph V} {D₂ : Set V} {v : V} :
    v ∈ phase3OpenSet G D₂ ↔ v ∉ setOpenNeighborSet G D₂ :=
  Iff.rfl

/-- `phase3Set G D₂ ⊆ phase3OpenSet G D₂`. -/
theorem phase3Set_subset_phase3OpenSet (G : SimpleGraph V) (D₂ : Set V) :
    phase3Set G D₂ ⊆ phase3OpenSet G D₂ :=
  fun _ hv hmem ↦ hv (setOpenNeighborSet_subset_setClosedNeighborSet G D₂ hmem)

/-- `D₂ ∪ phase3Set G D₂` is always a dominating set of `G`. -/
theorem isDominatingSet_union_phase3Set (G : SimpleGraph V) (D₂ : Set V) :
    G.IsDominatingSet (D₂ ∪ phase3Set G D₂) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro v
  by_cases hv : v ∈ setClosedNeighborSet G D₂
  · rcases mem_setClosedNeighborSet_iff.mp hv with h1 | ⟨d, hd, hadj⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inr ⟨d, Or.inl hd, hadj.symm⟩
  · exact Or.inl (Or.inr hv)

end PseudoCoversAndDomSequences

end Papers.arxiv_2012_02701
