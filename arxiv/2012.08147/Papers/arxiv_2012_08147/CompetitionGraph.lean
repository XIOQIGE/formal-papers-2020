module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ji-Hwan Jung, Suh-Ryung Kim, Hyesun Yoon,
"On competition indices and periods of multipartite tournaments", arXiv:2012.08147 (v1),
https://arxiv.org/abs/2012.08147v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing

import PaperLib.Combinatorics.Digraph.WalkCounting

/-!
# Competition Graphs, Step Competition Graphs, Competition Indices, and Competition Periods

This module develops the foundational competition-graph theory for `arXiv:2012.08147v1`
(Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun Yoon, *On competition indices and periods of
multipartite tournaments*):

1. **Prey, predators, $m$-step prey, $D^m$, $C(D)$, and $C^m(D)$**:
   `IsPrey`, `IsPredator`, `IsStepPrey` (via `TauCeti.ArrowWalk D.AdjHom` of prescribed length),
   step digraphs `stepDigraph` ($D^m$), competition graphs `competitionGraph` ($C(D)$), and
   $m$-step competition graphs `stepCompetitionGraph` ($C^m(D)$), together with walk-splitting
   identities and Cho–Kim–Nam's identity $C^m(D) = C(D^m)$.
2. **Clique-plus-isolated simple graphs (`cliqueOn`)**:
   the simple graph `cliqueOn S` whose edges join distinct vertices inside $S$ while leaving
   $V \setminus S$ isolated, identified with `((⊤ : SimpleGraph V).induce S).spanningCoe` and
   characterized when empty or nontrivial via `Set.Subsingleton` and `Set.ncard`.
3. **Boolean matrix row graphs $\mathcal{R}(A)$**:
   Greenberg–Lundgren–Maybee's row graph `rowGraph A` over `BoolSemifield`, the entrywise walk
   equivalence `(D.adjMatrix BoolSemifield ^ m) u w ≠ 0 ↔ IsStepPrey D m u w`, and the identities
   $C(D) = \mathcal{R}(A)$ and $C^m(D) = \mathcal{R}(A^m)$.
4. **Competition index $\mathrm{cindex}(D)$ and competition period $\mathrm{cperiod}(D)$**:
   eventual periodicity `exists_stepCompetitionGraph_periodic` on `[Finite V]` without extra
   decidability assumptions, `cindex`, `cperiod`, divisibility and upper-bound criteria for
   arbitrary eventual periods, eventual-constancy specializations, and `Digraph.Iso` invariance.
5. **Empty-graph propagation and sinkless monotonicity**:
   Eoh–Kim–Yoon's propagation of $C^M(D) = \bot$ to all $m \ge M$ (yielding $\mathrm{cperiod}(D)
   = 1$), monotonicity $C^M(D) \le C^m(D)$ on sinkless digraphs (`prop:adjacent`), and Cho–Kim's
   sinkless period-one theorem $\mathrm{cperiod}(D) = 1$.

## Main declarations

- `Papers.arxiv_2012_08147.IsPrey`, `Papers.arxiv_2012_08147.IsPredator`,
  `Papers.arxiv_2012_08147.IsStepPrey`,
  `Papers.arxiv_2012_08147.isStepPrey_add_iff`
- `Papers.arxiv_2012_08147.stepDigraph`, `Papers.arxiv_2012_08147.competitionGraph`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_competitionGraph_stepDigraph`
- `Papers.arxiv_2012_08147.cliqueOn`, `Papers.arxiv_2012_08147.cliqueOn_eq_bot_iff`,
  `Papers.arxiv_2012_08147.cliqueOn_ne_bot_iff_ncard`,
  `Papers.arxiv_2012_08147.cliqueOn_eq_spanningCoe_induce`
- `Papers.arxiv_2012_08147.rowGraph`,
  `Papers.arxiv_2012_08147.adjMatrix_boolSemifield_pow_apply_ne_zero_iff`,
  `Papers.arxiv_2012_08147.competitionGraph_eq_rowGraph_adjMatrix`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_rowGraph_adjMatrix_pow`
- `Papers.arxiv_2012_08147.exists_stepCompetitionGraph_periodic`,
  `Papers.arxiv_2012_08147.cindex`,
  `Papers.arxiv_2012_08147.cperiod`, `Papers.arxiv_2012_08147.stepCompetitionGraph_cindex_eq`,
  `Papers.arxiv_2012_08147.cperiod_dvd_of_stepCompetitionGraph_cindex_eq`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_cindex_eq_iff_cperiod_dvd`,
  `Papers.arxiv_2012_08147.cperiod_eq_iff_stepCompetitionGraph_cindex_eq`,
  `Papers.arxiv_2012_08147.cperiod_dvd_of_eventually_periodic`,
  `Papers.arxiv_2012_08147.cperiod_le_of_eventually_periodic`,
  `Papers.arxiv_2012_08147.cperiod_eq_one_of_eventually_const`,
  `Papers.arxiv_2012_08147.cindex_le_of_eventually_const`,
  `Papers.arxiv_2012_08147.cindex_eq_of_eventually_const`,
  `Papers.arxiv_2012_08147.Iso.stepCompetitionGraphIso`,
  `Papers.arxiv_2012_08147.Iso.cindex_eq`,
  `Papers.arxiv_2012_08147.Iso.cperiod_eq`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_bot_of_ge`,
  `Papers.arxiv_2012_08147.cperiod_eq_one_of_stepCompetitionGraph_eq_bot`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_mono_of_forall_not_isSink`,
  `Papers.arxiv_2012_08147.cperiod_eq_one_of_forall_not_isSink`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`):
  - Section 1, lines 130–141: `IsPrey`, `IsPredator`, `IsStepPrey`, `stepDigraph`,
    `competitionGraph`, `stepCompetitionGraph`, `stepCompetitionGraph_one`,
    `stepCompetitionGraph_eq_competitionGraph_stepDigraph`.
  - Section 1, lines 143–151: `rowGraph`, `adjMatrix_boolSemifield_pow_apply_ne_zero_iff`,
    `competitionGraph_eq_rowGraph_adjMatrix`, `stepCompetitionGraph_eq_rowGraph_adjMatrix_pow`.
  - Section 1, lines 152–155: `exists_stepCompetitionGraph_periodic`, `cindex`, `cperiod`,
    `stepCompetitionGraph_cindex_eq`, `cperiod_dvd_of_stepCompetitionGraph_cindex_eq`,
    `stepCompetitionGraph_cindex_eq_iff_cperiod_dvd`,
    `cperiod_eq_iff_stepCompetitionGraph_cindex_eq`, `cperiod_dvd_of_eventually_periodic`,
    `cperiod_le_of_eventually_periodic`, `cperiod_eq_one_of_eventually_const`,
    `cindex_le_of_eventually_const`, `cindex_eq_of_eventually_const`.
  - Sections 2 and 5, lines 237, 368–371, 1041–1042: `cliqueOn`, `cliqueOn_eq_bot_iff`,
    `cliqueOn_ne_bot_iff_ncard`, `cliqueOn_eq_spanningCoe_induce`.
  - Section 3, lines 435–436: `stepCompetitionGraph_eq_bot_of_ge`,
    `cperiod_eq_one_of_stepCompetitionGraph_eq_bot`.
  - Sections 3 and 4, lines 433, 885, 888–901:
    `stepCompetitionGraph_mono_of_forall_not_isSink`, `cperiod_eq_one_of_forall_not_isSink`.

## Source discrepancy

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2012_08147

/-! ### Prey, Predators, $m$-Step Prey, Step Digraphs, and Step Competition Graphs -/

section CompetitionGraphs

variable {V : Type*}

/-- Vertex `v` is a prey of vertex `u` in a digraph `D` if `(u, v)` is a directed arc of `D`. -/
def IsPrey (D : Digraph V) (u v : V) : Prop :=
  D.Adj u v

/-- Definitional unfolding of `IsPrey`. -/
lemma isPrey_def (D : Digraph V) (u v : V) : IsPrey D u v = D.Adj u v :=
  rfl

/-- `IsPrey D u v` holds if and only if `D.Adj u v`. -/
@[simp, grind =]
theorem isPrey_iff {D : Digraph V} {u v : V} : IsPrey D u v ↔ D.Adj u v :=
  .rfl

/-- Vertex `v` is a predator of vertex `u` in a digraph `D` if `(v, u)` is a directed arc of `D`. -/
def IsPredator (D : Digraph V) (u v : V) : Prop :=
  D.Adj v u

/-- Definitional unfolding of `IsPredator`. -/
lemma isPredator_def (D : Digraph V) (u v : V) : IsPredator D u v = D.Adj v u :=
  rfl

/-- `IsPredator D u v` holds if and only if `D.Adj v u`. -/
@[simp, grind =]
theorem isPredator_iff {D : Digraph V} {u v : V} : IsPredator D u v ↔ D.Adj v u :=
  .rfl

/-- `v` is a predator of `u` in `D` if and only if `u` is a prey of `v` in `D`. -/
theorem isPredator_iff_isPrey {D : Digraph V} {u v : V} :
    IsPredator D u v ↔ IsPrey D v u :=
  .rfl

/-- Vertex `y` is an `m`-step prey of vertex `x` in a digraph `D` if there exists a directed walk
from `x` to `y` in `D` of length `m`. -/
def IsStepPrey (D : Digraph V) (m : ℕ) (x y : V) : Prop :=
  ∃ p : TauCeti.ArrowWalk D.AdjHom x y, p.length = m

/-- Definitional unfolding of `IsStepPrey`. -/
lemma isStepPrey_def (D : Digraph V) (m : ℕ) (x y : V) :
    IsStepPrey D m x y = ∃ p : TauCeti.ArrowWalk D.AdjHom x y, p.length = m :=
  rfl

/-- Characterization of `IsStepPrey` by existence of a length-`m` directed walk. -/
@[grind =]
theorem isStepPrey_iff {D : Digraph V} {m : ℕ} {x y : V} :
    IsStepPrey D m x y ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom x y, p.length = m :=
  .rfl

/-- A vertex `y` is a `0`-step prey of `x` if and only if `x = y`. -/
@[simp]
theorem isStepPrey_zero_iff {D : Digraph V} {x y : V} :
    IsStepPrey D 0 x y ↔ x = y :=
  ⟨fun ⟨p, hp⟩ ↦ @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ x y p hp,
    fun h ↦ h ▸ ⟨TauCeti.ArrowWalk.nil x, rfl⟩⟩

/-- Splitting a directed walk on the right into an `m`-step prefix and a single final arc. -/
theorem isStepPrey_succ_right_iff {D : Digraph V} {m : ℕ} {x y : V} :
    IsStepPrey D (m + 1) x y ↔ ∃ z : V, IsStepPrey D m x z ∧ D.Adj z y := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact absurd hp (Nat.succ_ne_zero m).symm
    | @cons z _ q e =>
      have hlen : (TauCeti.ArrowWalk.length (Q := D.AdjHom) q) + 1 = m + 1 := hp
      exact ⟨z, ⟨q, Nat.succ.inj hlen⟩, e.down⟩
  · rintro ⟨z, ⟨q, hq⟩, hzy⟩
    exact ⟨q.cons ⟨hzy⟩, congrArg (· + 1) hq⟩

/-- A vertex `y` is a `1`-step prey of `x` if and only if `(x, y)` is an arc of `D`. -/
@[simp]
theorem isStepPrey_one_iff {D : Digraph V} {x y : V} :
    IsStepPrey D 1 x y ↔ D.Adj x y := by
  rw [isStepPrey_succ_right_iff]
  simp

/-- A vertex `y` is an `(a + b)`-step prey of `x` if and only if there is an intermediate vertex
`z` that is an `a`-step prey of `x` and has `y` as a `b`-step prey. -/
theorem isStepPrey_add_iff {D : Digraph V} {a b : ℕ} {x y : V} :
    IsStepPrey D (a + b) x y ↔ ∃ z : V, IsStepPrey D a x z ∧ IsStepPrey D b z y := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, isStepPrey_succ_right_iff]
    constructor
    · rintro ⟨w, hxw, hwy⟩
      obtain ⟨z, hxz, hzw⟩ := ih.mp hxw
      exact ⟨z, hxz, isStepPrey_succ_right_iff.mpr ⟨w, hzw, hwy⟩⟩
    · rintro ⟨z, hxz, hzy⟩
      obtain ⟨w, hzw, hwy⟩ := isStepPrey_succ_right_iff.mp hzy
      exact ⟨w, ih.mpr ⟨z, hxz, hzw⟩, hwy⟩

/-- Splitting a directed walk on the left into an initial arc from `x` and an `m`-step suffix. -/
theorem isStepPrey_succ_iff {D : Digraph V} {m : ℕ} {x y : V} :
    IsStepPrey D (m + 1) x y ↔ ∃ z : V, D.Adj x z ∧ IsStepPrey D m z y := by
  rw [Nat.add_comm m 1, isStepPrey_add_iff]
  simp

/-- The `m`-step digraph $D^m$ of `D`, with an arc `(u, v)` precisely when `v` is an `m`-step prey
of `u` in `D`. -/
def stepDigraph (D : Digraph V) (m : ℕ) : Digraph V where
  Adj u v := IsStepPrey D m u v

/-- Definitional unfolding of `stepDigraph`. -/
lemma stepDigraph_def (D : Digraph V) (m : ℕ) :
    stepDigraph D m = ⟨fun u v ↦ IsStepPrey D m u v⟩ :=
  rfl

/-- Adjacency in `stepDigraph D m` is `IsStepPrey D m`. -/
@[simp, grind =]
theorem stepDigraph_adj (D : Digraph V) (m : ℕ) (u v : V) :
    (stepDigraph D m).Adj u v ↔ IsStepPrey D m u v :=
  .rfl

/-- The `1`-step digraph $D^1$ equals `D`. -/
@[simp]
theorem stepDigraph_one (D : Digraph V) : stepDigraph D 1 = D := by
  ext u v
  simp

/-- Adjacency in $D^{a + b}$ factors through an intermediate vertex in $D^a$ and $D^b$. -/
theorem stepDigraph_add_adj (D : Digraph V) (a b : ℕ) (u v : V) :
    (stepDigraph D (a + b)).Adj u v ↔
      ∃ z : V, (stepDigraph D a).Adj u z ∧ (stepDigraph D b).Adj z v :=
  isStepPrey_add_iff

/-- The competition graph $C(D)$ of a digraph `D`: two distinct vertices are adjacent if and only
if they have a common prey in `D`. -/
def competitionGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : V, D.Adj u w ∧ D.Adj v w
  symm.symm _ _ h := ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `competitionGraph`. -/
lemma competitionGraph_def (D : Digraph V) :
    competitionGraph D =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : V, D.Adj u w ∧ D.Adj v w
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization for `competitionGraph D`. -/
@[simp, grind =]
theorem competitionGraph_adj (D : Digraph V) (u v : V) :
    (competitionGraph D).Adj u v ↔ u ≠ v ∧ ∃ w : V, D.Adj u w ∧ D.Adj v w :=
  .rfl

/-- The `m`-step competition graph $C^m(D)$ of a digraph `D`: two distinct vertices are adjacent
if and only if they have an `m`-step common prey in `D`. -/
def stepCompetitionGraph (D : Digraph V) (m : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : V, IsStepPrey D m u w ∧ IsStepPrey D m v w
  symm.symm _ _ h := ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `stepCompetitionGraph`. -/
lemma stepCompetitionGraph_def (D : Digraph V) (m : ℕ) :
    stepCompetitionGraph D m =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : V, IsStepPrey D m u w ∧ IsStepPrey D m v w
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization for `stepCompetitionGraph D m`. -/
@[simp, grind =]
theorem stepCompetitionGraph_adj (D : Digraph V) (m : ℕ) (u v : V) :
    (stepCompetitionGraph D m).Adj u v ↔
      u ≠ v ∧ ∃ w : V, IsStepPrey D m u w ∧ IsStepPrey D m v w :=
  .rfl

/-- At `m = 0`, distinct vertices cannot share a `0`-step prey, so `stepCompetitionGraph D 0` is
the empty graph `⊥`. -/
@[simp]
theorem stepCompetitionGraph_zero (D : Digraph V) : stepCompetitionGraph D 0 = ⊥ := by
  ext u v
  simp only [stepCompetitionGraph_adj, isStepPrey_zero_iff, SimpleGraph.bot_adj, iff_false,
    not_and, not_exists]
  rintro hne w rfl hvw
  exact hne hvw.symm

/-- At `m = 1`, the `1`-step competition graph $C^1(D)$ coincides with the competition graph
$C(D)$. -/
@[simp]
theorem stepCompetitionGraph_one (D : Digraph V) :
    stepCompetitionGraph D 1 = competitionGraph D := by
  ext u v
  simp

/-- Cho–Kim–Nam's identity: the `m`-step competition graph $C^m(D)$ equals the competition graph
$C(D^m)$ of the `m`-step digraph $D^m$. -/
theorem stepCompetitionGraph_eq_competitionGraph_stepDigraph (D : Digraph V) (m : ℕ) :
    stepCompetitionGraph D m = competitionGraph (stepDigraph D m) :=
  rfl

end CompetitionGraphs

/-! ### Clique-Union-Isolated Graphs (`cliqueOn`) -/

section CliqueOn

variable {V : Type*}

/-- The simple graph on `V` that forms a clique on `S : Set V` and leaves every vertex in
`V \ S` isolated. -/
def cliqueOn (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `cliqueOn`. -/
lemma cliqueOn_def (S : Set V) :
    cliqueOn S =
      { Adj := fun u v ↦ u ≠ v ∧ u ∈ S ∧ v ∈ S
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization for `cliqueOn S`. -/
@[simp, grind =]
theorem cliqueOn_adj (S : Set V) (u v : V) :
    (cliqueOn S).Adj u v ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S :=
  .rfl

/-- The clique graph on the empty set is the empty simple graph `⊥`. -/
@[simp]
theorem cliqueOn_empty : cliqueOn (∅ : Set V) = ⊥ := by
  ext u v
  simp

/-- The clique graph on `Set.univ` is the complete simple graph `⊤`. -/
@[simp]
theorem cliqueOn_univ : cliqueOn (Set.univ : Set V) = ⊤ := by
  ext u v
  simp

/-- `cliqueOn S` is the empty graph `⊥` if and only if `S` has at most one element
(`S.Subsingleton`). -/
theorem cliqueOn_eq_bot_iff {S : Set V} : cliqueOn S = ⊥ ↔ S.Subsingleton := by
  constructor
  · intro h u hu v hv
    by_contra hne
    have hadj : (cliqueOn S).Adj u v := ⟨hne, hu, hv⟩
    rw [h] at hadj
    exact hadj
  · intro hS
    ext u v
    simp only [cliqueOn_adj, SimpleGraph.bot_adj, iff_false, not_and]
    exact fun hne hu hv ↦ hne (hS hu hv)

/-- On a finite vertex type, `cliqueOn S` has at least one edge if and only if `2 ≤ S.ncard`. -/
theorem cliqueOn_ne_bot_iff_ncard [Finite V] {S : Set V} :
    cliqueOn S ≠ ⊥ ↔ 2 ≤ S.ncard := by
  rw [ne_eq, cliqueOn_eq_bot_iff, Set.not_subsingleton_iff,
    ← Set.one_lt_ncard_iff_nontrivial (s := S)]
  omega

/-- `cliqueOn S` agrees with inducing the complete graph `⊤` on `S` and extending by isolated
vertices via `SimpleGraph.spanningCoe`. -/
theorem cliqueOn_eq_spanningCoe_induce (S : Set V) :
    cliqueOn S = ((⊤ : SimpleGraph V).induce S).spanningCoe := by
  ext u v
  simp only [cliqueOn_adj, SimpleGraph.map_adj, Function.Embedding.coe_subtype,
    SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq]
  exact ⟨fun ⟨hne, hu, hv⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩, hne, rfl, rfl⟩,
    fun ⟨⟨_, hu⟩, ⟨_, hv⟩, hne, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hne, h1 ▸ hu, h2 ▸ hv⟩⟩

end CliqueOn

/-! ### Boolean Matrix Row Graphs $\mathcal{R}(A)$ -/

section RowGraph

/-- Greenberg–Lundgren–Maybee's row graph $\mathcal{R}(A)$ of a Boolean matrix
`A : Matrix V W BoolSemifield`: two distinct row indices are adjacent if and only if there is a
column in which both rows have nonzero entries. -/
def rowGraph {V W : Type*} (A : Matrix V W BoolSemifield) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : W, A u w ≠ 0 ∧ A v w ≠ 0
  symm.symm _ _ h := ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `rowGraph`. -/
lemma rowGraph_def {V W : Type*} (A : Matrix V W BoolSemifield) :
    rowGraph A =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : W, A u w ≠ 0 ∧ A v w ≠ 0
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization for `rowGraph A`. -/
@[simp, grind =]
theorem rowGraph_adj {V W : Type*} (A : Matrix V W BoolSemifield) (u v : V) :
    (rowGraph A).Adj u v ↔ u ≠ v ∧ ∃ w : W, A u w ≠ 0 ∧ A v w ≠ 0 :=
  .rfl

/-- The competition graph $C(D)$ of any digraph equals the row graph of its Boolean adjacency
matrix. -/
theorem competitionGraph_eq_rowGraph_adjMatrix {V : Type*} (D : Digraph V) :
    competitionGraph D = rowGraph (D.adjMatrix BoolSemifield) := by
  classical
  ext u v
  simp only [competitionGraph_adj, rowGraph_adj, Digraph.adjMatrix_apply]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  by_cases hu : D.Adj u w <;> by_cases hv : D.Adj v w <;> simp [hu, hv]

section FiniteMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entry `(u, w)` of the `m`-th Boolean power `D.adjMatrix BoolSemifield ^ m` is nonzero if and
only if `w` is an `m`-step prey of `u` in `D`. -/
theorem adjMatrix_boolSemifield_pow_apply_ne_zero_iff (D : Digraph V) (m : ℕ) (u w : V) :
    (D.adjMatrix BoolSemifield ^ m) u w ≠ 0 ↔ IsStepPrey D m u w := by
  classical
  induction m generalizing w with
  | zero =>
    rw [pow_zero, Matrix.one_apply, isStepPrey_zero_iff]
    split_ifs with huw <;> simp [huw]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, ne_eq, Finset.sum_eq_zero_iff_of_isZeroSumFree,
      isStepPrey_succ_right_iff]
    push Not
    refine exists_congr fun z ↦ ?_
    simp only [Finset.mem_univ, true_and, mul_ne_zero_iff, ih z, Digraph.adjMatrix_apply]
    by_cases hzw : D.Adj z w <;> simp [hzw]

/-- The `m`-step competition graph $C^m(D)$ of a finite digraph equals the row graph of the `m`-th
Boolean power of its adjacency matrix. -/
theorem stepCompetitionGraph_eq_rowGraph_adjMatrix_pow (D : Digraph V) (m : ℕ) :
    stepCompetitionGraph D m = rowGraph (D.adjMatrix BoolSemifield ^ m) := by
  ext u v
  simp only [stepCompetitionGraph_adj, rowGraph_adj,
    adjMatrix_boolSemifield_pow_apply_ne_zero_iff]

end FiniteMatrix

end RowGraph

/-! ### Competition Index $\mathrm{cindex}(D)$ and Competition Period $\mathrm{cperiod}(D)$ -/

section IndexAndPeriod

variable {V W : Type*}

private lemma stepDigraph_add_eq_of_eq {D : Digraph V} {q r : ℕ}
    (hqr : stepDigraph D q = stepDigraph D (q + r)) (i : ℕ) :
    stepDigraph D (q + i) = stepDigraph D (q + r + i) := by
  ext u v
  rw [stepDigraph_add_adj, stepDigraph_add_adj, hqr]

/-- On any finite vertex type, the sequence of step competition graphs `(stepCompetitionGraph D m)`
is eventually periodic: there exist `q ≥ 1` and `r ≥ 1` such that
`stepCompetitionGraph D (q + i) = stepCompetitionGraph D (q + r + i)` for all `i : ℕ`. -/
theorem exists_stepCompetitionGraph_periodic [Finite V] (D : Digraph V) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ i : ℕ, stepCompetitionGraph D (q + i) = stepCompetitionGraph D (q + r + i) := by
  have : Finite (Digraph V) := Finite.of_injective Digraph.Adj fun _ _ ↦ Digraph.ext
  obtain ⟨a, b, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ stepDigraph D (n + 1))
  wlog hab : a < b generalizing a b
  · exact this b a hne.symm heq.symm (hne.lt_or_gt.resolve_left hab)
  refine ⟨a + 1, Nat.succ_le_succ (Nat.zero_le a), b - a, Nat.sub_pos_of_lt hab, fun i ↦ ?_⟩
  have hqr : stepDigraph D (a + 1) = stepDigraph D (a + 1 + (b - a)) := by
    have hba : a + 1 + (b - a) = b + 1 := by omega
    rw [hba]
    exact heq
  simp only [stepCompetitionGraph_eq_competitionGraph_stepDigraph]
  rw [stepDigraph_add_eq_of_eq hqr i]

/-- The competition index $\mathrm{cindex}(D)$ of a finite digraph `D`: the smallest positive
integer `q` for which there exists `r ≥ 1` with `stepCompetitionGraph D (q + i) =
stepCompetitionGraph D (q + r + i)` for all `i : ℕ`. -/
noncomputable def cindex [Finite V] (D : Digraph V) : ℕ := by
  classical exact Nat.find (exists_stepCompetitionGraph_periodic D)

/-- Definitional unfolding of `cindex`. -/
lemma cindex_def [Finite V] (D : Digraph V) :
    cindex D = by classical exact Nat.find (exists_stepCompetitionGraph_periodic D) :=
  rfl

/-- Defining specification of `cindex D`: `1 ≤ cindex D` and there exists a positive period `r`
starting at `cindex D`. -/
theorem cindex_spec [Finite V] (D : Digraph V) :
    1 ≤ cindex D ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ i : ℕ, stepCompetitionGraph D (cindex D + i) =
        stepCompetitionGraph D (cindex D + r + i) := by
  classical exact Nat.find_spec (exists_stepCompetitionGraph_periodic D)

/-- The competition index of any finite digraph is at least `1`. -/
theorem one_le_cindex [Finite V] (D : Digraph V) : 1 ≤ cindex D :=
  (cindex_spec D).1

/-- Any positive preperiod `q ≥ 1` witnessing eventual periodicity bounds `cindex D` from above. -/
theorem cindex_le_of_periodic [Finite V] {D : Digraph V} {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hper : ∀ i : ℕ, stepCompetitionGraph D (q + i) = stepCompetitionGraph D (q + r + i)) :
    cindex D ≤ q := by
  classical exact Nat.find_min' (exists_stepCompetitionGraph_periodic D) ⟨hq, r, hr, hper⟩

/-- Minimality characterization of `cindex D = q`. -/
theorem cindex_eq_iff [Finite V] {D : Digraph V} {q : ℕ} :
    cindex D = q ↔
      (1 ≤ q ∧ ∃ r : ℕ, 1 ≤ r ∧
        ∀ i : ℕ, stepCompetitionGraph D (q + i) = stepCompetitionGraph D (q + r + i)) ∧
      ∀ q' < q, 1 ≤ q' → ∀ r : ℕ, 1 ≤ r →
        ¬ ∀ i : ℕ, stepCompetitionGraph D (q' + i) = stepCompetitionGraph D (q' + r + i) := by
  classical
  rw [cindex_def, Nat.find_eq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun q' ↦ forall_congr' fun _ ↦ ?_
  simp only [not_and, not_exists]

/-- The competition period $\mathrm{cperiod}(D)$ of a finite digraph `D`: the smallest positive
integer `p` such that `stepCompetitionGraph D (cindex D + i) =
stepCompetitionGraph D (cindex D + p + i)` for all `i : ℕ`. -/
noncomputable def cperiod [Finite V] (D : Digraph V) : ℕ := by
  classical exact Nat.find (cindex_spec D).2

/-- Definitional unfolding of `cperiod`. -/
lemma cperiod_def [Finite V] (D : Digraph V) :
    cperiod D = by classical exact Nat.find (cindex_spec D).2 :=
  rfl

/-- Defining specification of `cperiod D`: `1 ≤ cperiod D` and `cperiod D` is a period of
`stepCompetitionGraph D` starting from `cindex D`. -/
theorem cperiod_spec [Finite V] (D : Digraph V) :
    1 ≤ cperiod D ∧
      ∀ i : ℕ, stepCompetitionGraph D (cindex D + i) =
        stepCompetitionGraph D (cindex D + cperiod D + i) := by
  classical exact Nat.find_spec (cindex_spec D).2

/-- The competition period of any finite digraph is at least `1`. -/
theorem one_le_cperiod [Finite V] (D : Digraph V) : 1 ≤ cperiod D :=
  (cperiod_spec D).1

/-- At `i = 0`, `stepCompetitionGraph D (cindex D) =
stepCompetitionGraph D (cindex D + cperiod D)`. -/
theorem stepCompetitionGraph_cindex_eq [Finite V] (D : Digraph V) :
    stepCompetitionGraph D (cindex D) = stepCompetitionGraph D (cindex D + cperiod D) := by
  simpa using (cperiod_spec D).2 0

/-- Minimality characterization of `cperiod D = p`. -/
theorem cperiod_eq_iff [Finite V] {D : Digraph V} {p : ℕ} :
    cperiod D = p ↔
      (1 ≤ p ∧ ∀ i : ℕ, stepCompetitionGraph D (cindex D + i) =
        stepCompetitionGraph D (cindex D + p + i)) ∧
      ∀ p' < p, 1 ≤ p' →
        ¬ ∀ i : ℕ, stepCompetitionGraph D (cindex D + i) =
          stepCompetitionGraph D (cindex D + p' + i) := by
  classical
  rw [cperiod_def, Nat.find_eq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun p' ↦ forall_congr' fun _ ↦ ?_
  simp only [not_and]

private lemma stepCompetitionGraph_cindex_add_mul_cperiod [Finite V] (D : Digraph V)
    (i k : ℕ) :
    stepCompetitionGraph D (cindex D + i) =
      stepCompetitionGraph D (cindex D + i + k * cperiod D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (cperiod_spec D).2 (i + k * cperiod D)
    have hidx1 : cindex D + i + k * cperiod D = cindex D + (i + k * cperiod D) := by ring
    have hidx2 : cindex D + cperiod D + (i + k * cperiod D) =
        cindex D + i + (k + 1) * cperiod D := by ring
    rw [ih, hidx1, hstep, hidx2]

/-- If `stepCompetitionGraph D` is periodic with positive period `r ≥ 1` from any threshold
`M : ℕ` onward, then `cperiod D` divides `r`. -/
theorem cperiod_dvd_of_eventually_periodic [Finite V] {D : Digraph V} {M r : ℕ} (hr : 1 ≤ r)
    (hper : ∀ i : ℕ, stepCompetitionGraph D (M + i) = stepCompetitionGraph D (M + r + i)) :
    cperiod D ∣ r := by
  classical
  obtain ⟨r₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  set q := cindex D
  set p := cperiod D
  have hp : 1 ≤ p := one_le_cperiod D
  have hqr : ∀ i : ℕ,
      stepCompetitionGraph D (q + i) = stepCompetitionGraph D (q + (r₀ + 1) + i) := by
    intro i
    let s : ℕ := q + i + M * p - M
    have hge : M ≤ q + i + M * p := by nlinarith
    have hshift1 : q + i + M * p = M + s := by omega
    have hshift2 : M + (r₀ + 1) + s = q + (r₀ + 1 + i) + M * p := by omega
    have hqi : q + (r₀ + 1) + i = q + (r₀ + 1 + i) := by omega
    calc
      stepCompetitionGraph D (q + i)
          = stepCompetitionGraph D (q + i + M * p) :=
            stepCompetitionGraph_cindex_add_mul_cperiod D i M
      _ = stepCompetitionGraph D (M + s) := by rw [hshift1]
      _ = stepCompetitionGraph D (M + (r₀ + 1) + s) := hper s
      _ = stepCompetitionGraph D (q + (r₀ + 1 + i) + M * p) := by rw [hshift2]
      _ = stepCompetitionGraph D (q + (r₀ + 1 + i)) :=
            (stepCompetitionGraph_cindex_add_mul_cperiod D (r₀ + 1 + i) M).symm
      _ = stepCompetitionGraph D (q + (r₀ + 1) + i) := by rw [hqi]
  have hmod : ∀ i : ℕ,
      stepCompetitionGraph D (q + i) = stepCompetitionGraph D (q + (r₀ + 1) % p + i) := by
    intro i
    have hdiv : r₀ + 1 = (r₀ + 1) % p + ((r₀ + 1) / p) * p := by
      have hd := Nat.mod_add_div (r₀ + 1) p
      linarith [mul_comm p ((r₀ + 1) / p)]
    have hidx : q + (r₀ + 1) + i = q + ((r₀ + 1) % p + i) + ((r₀ + 1) / p) * p := by
      calc
        q + (r₀ + 1) + i = q + ((r₀ + 1) % p + ((r₀ + 1) / p) * p) + i := by rw [← hdiv]
        _ = q + ((r₀ + 1) % p + i) + ((r₀ + 1) / p) * p := by ring
    calc
      stepCompetitionGraph D (q + i)
          = stepCompetitionGraph D (q + (r₀ + 1) + i) := hqr i
      _ = stepCompetitionGraph D (q + ((r₀ + 1) % p + i) + ((r₀ + 1) / p) * p) := by rw [hidx]
      _ = stepCompetitionGraph D (q + ((r₀ + 1) % p + i)) :=
            (stepCompetitionGraph_cindex_add_mul_cperiod D ((r₀ + 1) % p + i) ((r₀ + 1) / p)).symm
      _ = stepCompetitionGraph D (q + (r₀ + 1) % p + i) := by rw [Nat.add_assoc]
  apply Nat.dvd_of_mod_eq_zero
  by_contra hrem
  have hpos : 1 ≤ (r₀ + 1) % p := Nat.pos_of_ne_zero hrem
  have hlt : (r₀ + 1) % p < p := Nat.mod_lt (r₀ + 1) hp
  exact Nat.find_min (cindex_spec D).2 hlt ⟨hpos, hmod⟩

private def HasPreyAt (D : Digraph V) (m : ℕ) (x : V) : Prop :=
  ∃ w : V, IsStepPrey D m x w

private lemma hasPreyAt_antitone (D : Digraph V) : Antitone (fun m x ↦ HasPreyAt D m x) :=
  antitone_nat_of_succ_le fun m x ⟨w, hmw⟩ ↦ by
    obtain ⟨z, hxz, _⟩ := isStepPrey_succ_right_iff.mp hmw
    exact ⟨z, hxz⟩

private lemma exists_hasPreyAt_stabilizes [Finite V] (D : Digraph V) :
    ∃ K : ℕ, ∀ m ≥ K, ∀ x : V, HasPreyAt D m x ↔ HasPreyAt D K x := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : ℕ → Finset V := fun m ↦ Finset.univ.filter (fun x ↦ HasPreyAt D m x)
  have hanti : Antitone S := antitone_nat_of_succ_le fun m x hx ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hasPreyAt_antitone D (Nat.le_succ m) x hx
  have hstep_eq : ∀ m : ℕ, S m = S (m + 1) →
      ∀ x : V, HasPreyAt D (m + 2) x ↔ HasPreyAt D (m + 1) x := by
    intro m heq x
    refine ⟨fun hx ↦ hasPreyAt_antitone D (Nat.le_succ _) x hx, fun ⟨w, hmw⟩ ↦ ?_⟩
    obtain ⟨y, hxy, hyw⟩ := isStepPrey_succ_iff.mp hmw
    have hyS : y ∈ S m := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, hyw⟩
    rw [heq, Finset.mem_filter] at hyS
    obtain ⟨z, hyz⟩ := hyS.2
    exact ⟨z, isStepPrey_succ_iff.mpr ⟨y, hxy, hyz⟩⟩
  have hconst_after : ∀ k : ℕ, S k = S (k + 1) →
      ∀ m ≥ k, ∀ x : V, HasPreyAt D m x ↔ HasPreyAt D k x := by
    intro k hk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => intro x; rfl
    | succ d ih =>
      have hSk : ∀ n : ℕ, S (k + n) = S (k + n + 1) := fun n ↦ by
        induction n with
        | zero => exact hk
        | succ n ihn =>
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show k + (n + 1) + 1 = k + n + 2 by omega, show k + (n + 1) = k + n + 1 by omega]
          exact (hstep_eq (k + n) ihn x).symm
      intro x
      rw [← Nat.add_assoc]
      have hx_iff : HasPreyAt D (k + d + 1) x ↔ HasPreyAt D (k + d) x := by
        simpa [S] using (Finset.ext_iff.mp (hSk d) x).symm
      exact hx_iff.trans (ih (Nat.le_add_right k d) x)
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ m : ℕ, (S (m + 1)).card < (S m).card := by
    intro m
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hanti (Nat.le_succ m), ?_⟩)
    intro heq
    obtain ⟨m', hm', x, hx⟩ := hnone m
    have hiff := hconst_after m heq.symm m' hm' x
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h1 (hiff.mpr h2)
  have hbound : ∀ m : ℕ, (S m).card + m ≤ (S 0).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := hstrict m; omega
  have := hbound ((S 0).card + 1)
  omega

private lemma stepCompetitionGraph_succ_adj_iff (D : Digraph V) (m : ℕ) (u v : V) :
    (stepCompetitionGraph D (m + 1)).Adj u v ↔
      u ≠ v ∧ ((∃ x : V, D.Adj u x ∧ D.Adj v x ∧ HasPreyAt D m x) ∨
        ∃ x y : V, D.Adj u x ∧ D.Adj v y ∧ (stepCompetitionGraph D m).Adj x y) := by
  rw [stepCompetitionGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨w, huw, hvw⟩
    obtain ⟨x, hux, hxw⟩ := isStepPrey_succ_iff.mp huw
    obtain ⟨y, hvy, hyw⟩ := isStepPrey_succ_iff.mp hvw
    by_cases hxy : x = y
    · exact .inl ⟨x, hux, hxy ▸ hvy, w, hxw⟩
    · exact .inr ⟨x, y, hux, hvy, hxy, w, hxw, hyw⟩
  · rintro (⟨x, hux, hvx, w, hxw⟩ | ⟨x, y, hux, hvy, -, w, hxw, hyw⟩)
    · exact ⟨w, isStepPrey_succ_iff.mpr ⟨x, hux, hxw⟩, isStepPrey_succ_iff.mpr ⟨x, hvx, hxw⟩⟩
    · exact ⟨w, isStepPrey_succ_iff.mpr ⟨x, hux, hxw⟩, isStepPrey_succ_iff.mpr ⟨y, hvy, hyw⟩⟩

private lemma stepCompetitionGraph_succ_eq_of_cindex_le [Finite V] {D : Digraph V}
    {m₁ m₂ : ℕ} (hm₁ : cindex D ≤ m₁) (hm₂ : cindex D ≤ m₂)
    (heq : stepCompetitionGraph D m₁ = stepCompetitionGraph D m₂) :
    stepCompetitionGraph D (m₁ + 1) = stepCompetitionGraph D (m₂ + 1) := by
  obtain ⟨K, hK⟩ := exists_hasPreyAt_stabilizes D
  have hp : 1 ≤ cperiod D := one_le_cperiod D
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℕ, K ≤ m₁ + t * cperiod D := ⟨K, by nlinarith⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t : ℕ, K ≤ m₂ + t * cperiod D := ⟨K, by nlinarith⟩
  obtain ⟨i₁, rfl⟩ := Nat.exists_eq_add_of_le hm₁
  obtain ⟨i₂, rfl⟩ := Nat.exists_eq_add_of_le hm₂
  have hg1 : stepCompetitionGraph D (cindex D + i₁) =
      stepCompetitionGraph D (cindex D + i₁ + t₁ * cperiod D) :=
    stepCompetitionGraph_cindex_add_mul_cperiod D i₁ t₁
  have hg1_s : stepCompetitionGraph D (cindex D + i₁ + 1) =
      stepCompetitionGraph D (cindex D + (i₁ + 1) + t₁ * cperiod D) := by
    simpa [Nat.add_assoc] using stepCompetitionGraph_cindex_add_mul_cperiod D (i₁ + 1) t₁
  have hg2 : stepCompetitionGraph D (cindex D + i₂) =
      stepCompetitionGraph D (cindex D + i₂ + t₂ * cperiod D) :=
    stepCompetitionGraph_cindex_add_mul_cperiod D i₂ t₂
  have hg2_s : stepCompetitionGraph D (cindex D + i₂ + 1) =
      stepCompetitionGraph D (cindex D + (i₂ + 1) + t₂ * cperiod D) := by
    simpa [Nat.add_assoc] using stepCompetitionGraph_cindex_add_mul_cperiod D (i₂ + 1) t₂
  ext u v
  rw [hg1_s, hg2_s,
    show cindex D + (i₁ + 1) + t₁ * cperiod D = (cindex D + i₁ + t₁ * cperiod D) + 1 by omega,
    show cindex D + (i₂ + 1) + t₂ * cperiod D = (cindex D + i₂ + t₂ * cperiod D) + 1 by omega,
    stepCompetitionGraph_succ_adj_iff, stepCompetitionGraph_succ_adj_iff, ← hg1, ← hg2, heq]
  simp only [hK _ ht₁, hK _ ht₂]

/-- On any finite digraph `D`, if `stepCompetitionGraph D (cindex D) = stepCompetitionGraph D
(cindex D + p)` for some `p ≥ 1`, then `cperiod D ∣ p`. Thus defining `cperiod D` via equality at
`cindex D` alone coincides with requiring `∀ i, C^{cindex D + i}(D) = C^{cindex D + p + i}(D)`. -/
theorem cperiod_dvd_of_stepCompetitionGraph_cindex_eq [Finite V] {D : Digraph V} {p : ℕ}
    (hp : 1 ≤ p)
    (heq : stepCompetitionGraph D (cindex D) = stepCompetitionGraph D (cindex D + p)) :
    cperiod D ∣ p := by
  refine cperiod_dvd_of_eventually_periodic (M := cindex D) hp fun i ↦ ?_
  induction i with
  | zero => simpa using heq
  | succ i ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact stepCompetitionGraph_succ_eq_of_cindex_le
      (Nat.le_add_right _ _) (by omega) ih

/-- Characterization of equality at `cindex D`: for `p ≥ 1`,
`stepCompetitionGraph D (cindex D) = stepCompetitionGraph D (cindex D + p)` holds if and only
if `cperiod D ∣ p`. -/
theorem stepCompetitionGraph_cindex_eq_iff_cperiod_dvd [Finite V] {D : Digraph V} {p : ℕ}
    (hp : 1 ≤ p) :
    stepCompetitionGraph D (cindex D) = stepCompetitionGraph D (cindex D + p) ↔
      cperiod D ∣ p := by
  refine ⟨cperiod_dvd_of_stepCompetitionGraph_cindex_eq hp, fun ⟨k, hk⟩ ↦ ?_⟩
  simpa [hk, Nat.mul_comm] using stepCompetitionGraph_cindex_add_mul_cperiod D 0 k

/-- Single-index minimality characterization of `cperiod D`: `cperiod D = p` if and only if
`1 ≤ p`, `stepCompetitionGraph D (cindex D) = stepCompetitionGraph D (cindex D + p)`, and no
smaller `p' ≥ 1` achieves equality at `cindex D`. -/
theorem cperiod_eq_iff_stepCompetitionGraph_cindex_eq [Finite V] {D : Digraph V} {p : ℕ} :
    cperiod D = p ↔
      1 ≤ p ∧ stepCompetitionGraph D (cindex D) = stepCompetitionGraph D (cindex D + p) ∧
        ∀ p' < p, 1 ≤ p' →
          stepCompetitionGraph D (cindex D) ≠ stepCompetitionGraph D (cindex D + p') := by
  constructor
  · rintro rfl
    refine ⟨one_le_cperiod D, stepCompetitionGraph_cindex_eq D, fun p' hp' hp1 heq ↦ ?_⟩
    have hdvd : cperiod D ∣ p' := cperiod_dvd_of_stepCompetitionGraph_cindex_eq hp1 heq
    exact Nat.not_le_of_gt hp' (Nat.le_of_dvd hp1 hdvd)
  · rintro ⟨hp1, heq, hmin⟩
    have hdvd : cperiod D ∣ p := cperiod_dvd_of_stepCompetitionGraph_cindex_eq hp1 heq
    have hle : cperiod D ≤ p := Nat.le_of_dvd hp1 hdvd
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (hmin _ hlt (one_le_cperiod D) (stepCompetitionGraph_cindex_eq D)).elim

/-- If `stepCompetitionGraph D` is periodic with positive period `r ≥ 1` from some threshold `M`
onward, then `cperiod D ≤ r`. -/
theorem cperiod_le_of_eventually_periodic [Finite V] {D : Digraph V} {M r : ℕ} (hr : 1 ≤ r)
    (hper : ∀ i : ℕ, stepCompetitionGraph D (M + i) = stepCompetitionGraph D (M + r + i)) :
    cperiod D ≤ r :=
  Nat.le_of_dvd hr (cperiod_dvd_of_eventually_periodic hr hper)

/-- If `stepCompetitionGraph D m` is eventually constant for all `m ≥ M`, then `cperiod D = 1`. -/
theorem cperiod_eq_one_of_eventually_const [Finite V] {D : Digraph V} {M : ℕ}
    {G : SimpleGraph V} (h : ∀ m ≥ M, stepCompetitionGraph D m = G) :
    cperiod D = 1 := by
  refine le_antisymm ?_ (one_le_cperiod D)
  refine cperiod_le_of_eventually_periodic (M := M) le_rfl fun i ↦ ?_
  rw [h (M + i) (Nat.le_add_right M i), h (M + 1 + i) (by omega)]

/-- If `stepCompetitionGraph D m = G` for all `m ≥ M` with `1 ≤ M`, then `cindex D ≤ M`. -/
theorem cindex_le_of_eventually_const [Finite V] {D : Digraph V} {M : ℕ} {G : SimpleGraph V}
    (hM : 1 ≤ M) (h : ∀ m ≥ M, stepCompetitionGraph D m = G) :
    cindex D ≤ M := by
  refine cindex_le_of_periodic hM le_rfl fun i ↦ ?_
  rw [h (M + i) (Nat.le_add_right M i), h (M + 1 + i) (by omega)]

/-- Sharp eventual-constancy criterion for `cindex D`: if `2 ≤ M`, `stepCompetitionGraph D m = G`
for all `m ≥ M`, and `stepCompetitionGraph D (M - 1) ≠ G`, then `cindex D = M`. -/
theorem cindex_eq_of_eventually_const [Finite V] {D : Digraph V} {M : ℕ} {G : SimpleGraph V}
    (hM : 2 ≤ M) (h : ∀ m ≥ M, stepCompetitionGraph D m = G)
    (hne : stepCompetitionGraph D (M - 1) ≠ G) :
    cindex D = M := by
  have hle : cindex D ≤ M := cindex_le_of_eventually_const (by omega) h
  by_contra hlt_ne
  have hlt : cindex D ≤ M - 1 := by omega
  have hp : 1 ≤ cperiod D := one_le_cperiod D
  have hstep := (cperiod_spec D).2 (M - 1 - cindex D)
  have h1 : cindex D + (M - 1 - cindex D) = M - 1 := by omega
  have h2 : M ≤ cindex D + cperiod D + (M - 1 - cindex D) := by omega
  rw [h1, h _ h2] at hstep
  exact hne hstep

/-- A digraph isomorphism `φ : D.Iso E` induces a graph isomorphism between the `m`-step
competition graphs `stepCompetitionGraph D m` and `stepCompetitionGraph E m`. -/
def Iso.stepCompetitionGraphIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (m : ℕ) :
    stepCompetitionGraph D m ≃g stepCompetitionGraph E m where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    have hcoe : ∀ x : V, φ.toEquiv x = φ x := fun _ ↦ rfl
    simp only [hcoe, stepCompetitionGraph_adj, ne_eq, φ.injective.eq_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨w', ⟨pu, hpu⟩, ⟨pv, hpv⟩⟩
      obtain ⟨w, rfl⟩ := φ.surjective w'
      refine ⟨w, ⟨(Digraph.Iso.mapArrowWalkLengthEquiv φ m u w).symm ⟨pu, hpu⟩,
          ((Digraph.Iso.mapArrowWalkLengthEquiv φ m u w).symm ⟨pu, hpu⟩).2⟩,
        ⟨(Digraph.Iso.mapArrowWalkLengthEquiv φ m v w).symm ⟨pv, hpv⟩,
          ((Digraph.Iso.mapArrowWalkLengthEquiv φ m v w).symm ⟨pv, hpv⟩).2⟩⟩
    · rintro ⟨w, ⟨pu, hpu⟩, ⟨pv, hpv⟩⟩
      exact ⟨φ w, ⟨Digraph.Iso.mapArrowWalkLengthEquiv φ m u w ⟨pu, hpu⟩,
          (Digraph.Iso.mapArrowWalkLengthEquiv φ m u w ⟨pu, hpu⟩).2⟩,
        ⟨Digraph.Iso.mapArrowWalkLengthEquiv φ m v w ⟨pv, hpv⟩,
          (Digraph.Iso.mapArrowWalkLengthEquiv φ m v w ⟨pv, hpv⟩).2⟩⟩

/-- Evaluation of `Iso.stepCompetitionGraphIso` on a vertex coincides with `φ`. -/
@[simp]
theorem Iso.stepCompetitionGraphIso_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (m : ℕ) (v : V) :
    Iso.stepCompetitionGraphIso φ m v = φ v :=
  rfl

private lemma Iso.stepCompetitionGraph_eq_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (a b : ℕ) :
    stepCompetitionGraph D a = stepCompetitionGraph D b ↔
      stepCompetitionGraph E a = stepCompetitionGraph E b := by
  have hadj : ∀ m u v,
      (stepCompetitionGraph E m).Adj (φ u) (φ v) ↔ (stepCompetitionGraph D m).Adj u v :=
    fun m u v ↦ (Iso.stepCompetitionGraphIso φ m).map_rel_iff
  constructor
  · intro h
    ext x y
    obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    rw [hadj, h, ← hadj]
  · intro h
    ext u v
    rw [← hadj, h, hadj]

private lemma Iso.cindex_le [Finite V] [Finite W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : cindex E ≤ cindex D := by
  obtain ⟨hq, r, hr, hper⟩ := cindex_spec D
  exact cindex_le_of_periodic hq hr fun i ↦
    (Iso.stepCompetitionGraph_eq_iff φ _ _).mp (hper i)

/-- Digraph isomorphisms preserve the competition index. -/
theorem Iso.cindex_eq [Finite V] [Finite W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    cindex E = cindex D :=
  le_antisymm (Iso.cindex_le φ) (Iso.cindex_le φ.symm)

private lemma Iso.cperiod_le [Finite V] [Finite W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : cperiod E ≤ cperiod D := by
  obtain ⟨hp, hper⟩ := cperiod_spec D
  exact cperiod_le_of_eventually_periodic (M := cindex D) hp fun i ↦
    (Iso.stepCompetitionGraph_eq_iff φ _ _).mp (hper i)

/-- Digraph isomorphisms preserve the competition period. -/
theorem Iso.cperiod_eq [Finite V] [Finite W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    cperiod E = cperiod D :=
  le_antisymm (Iso.cperiod_le φ) (Iso.cperiod_le φ.symm)

end IndexAndPeriod

/-! ### Empty-Graph Propagation and Sinkless Monotonicity -/

section EmptyAndSinkless

variable {V : Type*}

private lemma stepCompetitionGraph_succ_eq_bot_of_eq_bot {D : Digraph V} {M : ℕ} (hM : 1 ≤ M)
    (hbot : stepCompetitionGraph D M = ⊥) :
    stepCompetitionGraph D (M + 1) = ⊥ := by
  ext u v
  simp only [stepCompetitionGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
  intro hne z hz_u hz_v
  obtain ⟨u₁, huu₁, hu₁z⟩ := isStepPrey_succ_iff.mp hz_u
  obtain ⟨v₁, hvv₁, hv₁z⟩ := isStepPrey_succ_iff.mp hz_v
  by_cases huv₁ : u₁ = v₁
  · subst huv₁
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    obtain ⟨w, hu₁w, _⟩ := isStepPrey_succ_right_iff.mp hu₁z
    have hadj : (stepCompetitionGraph D (k + 1)).Adj u v :=
      ⟨hne, w, isStepPrey_succ_iff.mpr ⟨u₁, huu₁, hu₁w⟩,
        isStepPrey_succ_iff.mpr ⟨u₁, hvv₁, hu₁w⟩⟩
    rw [hbot] at hadj
    exact hadj
  · have hadj : (stepCompetitionGraph D M).Adj u₁ v₁ := ⟨huv₁, z, hu₁z, hv₁z⟩
    rw [hbot] at hadj
    exact hadj

/-- Eoh–Kim–Yoon empty-graph propagation: if $C^M(D)$ is the empty graph for some positive integer
`M ≥ 1`, then $C^m(D)$ is the empty graph for every `m ≥ M`. -/
theorem stepCompetitionGraph_eq_bot_of_ge {D : Digraph V} {M m : ℕ} (hM : 1 ≤ M) (hm : M ≤ m)
    (hbot : stepCompetitionGraph D M = ⊥) :
    stepCompetitionGraph D m = ⊥ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hbot
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact stepCompetitionGraph_succ_eq_bot_of_eq_bot (by omega) (ih (Nat.le_add_right M d))

/-- If $C^M(D) = \bot$ for some positive integer `M ≥ 1` on a finite digraph `D`, then
`cperiod D = 1`. -/
theorem cperiod_eq_one_of_stepCompetitionGraph_eq_bot [Finite V] {D : Digraph V} {M : ℕ}
    (hM : 1 ≤ M) (hbot : stepCompetitionGraph D M = ⊥) :
    cperiod D = 1 :=
  cperiod_eq_one_of_eventually_const (M := M) (G := ⊥) fun _ hm ↦
    stepCompetitionGraph_eq_bot_of_ge hM hm hbot

/-- Monotonicity of step competition graphs on sinkless digraphs: if `D` has no sinks, then
`stepCompetitionGraph D M ≤ stepCompetitionGraph D m` whenever `1 ≤ M` and `M ≤ m`. -/
theorem stepCompetitionGraph_mono_of_forall_not_isSink {D : Digraph V}
    (hsink : ∀ v : V, ¬ D.IsSink v) {M m : ℕ} (hM : 1 ≤ M) (hm : M ≤ m) :
    stepCompetitionGraph D M ≤ stepCompetitionGraph D m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hM)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (Nat.le_add_right (k + 1) d)).trans fun u v huv ↦ ?_
    obtain ⟨hne, z, hzu, hzv⟩ := huv
    have hz := hsink z
    rw [Digraph.isSink_iff] at hz
    push Not at hz
    obtain ⟨w, hzw⟩ := hz
    exact ⟨hne, w, isStepPrey_succ_right_iff.mpr ⟨z, hzu, hzw⟩,
      isStepPrey_succ_right_iff.mpr ⟨z, hzv, hzw⟩⟩

/-- Cho–Kim sinkless period theorem: every finite digraph without sinks has competition period `1`.
-/
theorem cperiod_eq_one_of_forall_not_isSink [Finite V] {D : Digraph V}
    (hsink : ∀ v : V, ¬ D.IsSink v) :
    cperiod D = 1 := by
  set q := cindex D
  set p := cperiod D
  have hq : 1 ≤ q := one_le_cindex D
  refine cperiod_eq_one_of_eventually_const (M := q) (G := stepCompetitionGraph D q) fun m hm ↦ ?_
  apply le_antisymm
  · have hle_per : m ≤ q + m * p := by
      have hp : 1 ≤ p := one_le_cperiod D
      nlinarith
    calc
      stepCompetitionGraph D m
          ≤ stepCompetitionGraph D (q + m * p) :=
            stepCompetitionGraph_mono_of_forall_not_isSink hsink (hq.trans hm) hle_per
      _ = stepCompetitionGraph D (q + 0 + m * p) := by rw [Nat.add_zero]
      _ = stepCompetitionGraph D (q + 0) :=
            (stepCompetitionGraph_cindex_add_mul_cperiod D 0 m).symm
      _ = stepCompetitionGraph D q := by rw [Nat.add_zero]
  · exact stepCompetitionGraph_mono_of_forall_not_isSink hsink hq hm

end EmptyAndSinkless

end Papers.arxiv_2012_08147
