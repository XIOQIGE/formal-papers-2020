module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Markgraf, Chih-Duo Hong, Anthony W.
   Lin, Muhammad Najib, Daniel Neider, "Parameterized Synthesis with Safety Properties",
   arXiv:2009.13459, https://arxiv.org/abs/2009.13459. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-!
# Safety Games, Winning Sets, and Maximal Winning Set Uniqueness

This module formalizes Section 3 (Preliminaries: safety games, plays, strategies, winning sets)
and Theorem 1 (uniqueness of the maximal winning set) of Oliver Markgraf, Chih-Duo Hong,
Anthony W. Lin, Muhammad Najib, and Daniel Neider, *Parameterized Synthesis with Safety
Properties* (`arXiv:2009.13459`), together with the Knaster–Tarski characterization via the
controllable predecessor operator, the Player-1 attractor duality, and finite-arena decidability.

## Main definitions

- `Papers.arxiv_2009_13459.relImage`, `Papers.arxiv_2009_13459.relPreimage`:
  image $E(A)$ and preimage $E^{-1}(B)$ of a binary relation (`main.tex:678`).
- `Papers.arxiv_2009_13459.Arena`, `Papers.arxiv_2009_13459.SafetyGame`:
  two-player game arenas $\mathcal{A} = (V_0, V_1, E)$ and safety games
  $\mathcal{G} = (\mathcal{A}, I, B)$ (`main.tex:717-723`).
- `Papers.arxiv_2009_13459.SafetyGame.IsWinningSet`:
  winning sets (Definition 1, `\label{defn:winning-set}`, `main.tex:743-752`).
- `Papers.arxiv_2009_13459.SafetyGame.maxSafeRegion`,
  `Papers.arxiv_2009_13459.SafetyGame.attr₁`:
  greatest safe region $\nu X.\,\mathrm{cpre}_0(X)$ and Player-1 attractor $\mathrm{Attr}_1(B)$.

## Main results

- `Papers.arxiv_2009_13459.SafetyGame.exists_positionalWinningStrategy_of_isWinningSet`:
  every winning set induces a positional winning strategy for Player 0 (`main.tex:754-758`).
- `Papers.arxiv_2009_13459.SafetyGame.maximalWinningSet_unique` and
  `Papers.arxiv_2009_13459.SafetyGame.existsUnique_maximalWinningSet`:
  Theorem 1 (`main.tex:884-886`), uniqueness of the maximal winning set.
- `Papers.arxiv_2009_13459.SafetyGame.attrIter_card_eq_attr₁` and
  `Papers.arxiv_2009_13459.SafetyGame.decidableMemMaxSafeRegion`:
  finite-horizon convergence of the Player-1 attractor and decidability of finite safety games
  (`main.tex:900`).
-/

public section

namespace Papers.arxiv_2009_13459

section Relations

variable {A B : Type*}

/-- The relational image $E(S) = \{ b \in B \mid \exists a \in S,\, (a, b) \in E \}$
(`main.tex:678`). -/
def relImage (E : A → B → Prop) (S : Set A) : Set B :=
  { b | ∃ a ∈ S, E a b }

/-- The relational preimage $E^{-1}(T) = \{ a \in A \mid \exists b \in T,\, (a, b) \in E \}$
(`main.tex:678`). -/
def relPreimage (E : A → B → Prop) (T : Set B) : Set A :=
  { a | ∃ b ∈ T, E a b }

/-- Membership characterization for `relImage`. -/
theorem mem_relImage {E : A → B → Prop} {S : Set A} {b : B} :
    b ∈ relImage E S ↔ ∃ a ∈ S, E a b :=
  Iff.rfl

/-- Membership characterization for `relImage` on a singleton set `{a}`. -/
@[simp]
theorem mem_relImage_singleton {E : A → B → Prop} {a : A} {b : B} :
    b ∈ relImage E {a} ↔ E a b := by
  simp [relImage]

/-- Membership characterization for `relPreimage`. -/
theorem mem_relPreimage {E : A → B → Prop} {T : Set B} {a : A} :
    a ∈ relPreimage E T ↔ ∃ b ∈ T, E a b :=
  Iff.rfl

/-- `relImage` is monotone in its set argument. -/
@[gcongr]
theorem relImage_mono {E : A → B → Prop} {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    relImage E S₁ ⊆ relImage E S₂ := by
  rintro b ⟨a, ha, hab⟩
  exact ⟨a, h ha, hab⟩

/-- `relPreimage` is monotone in its set argument. -/
@[gcongr]
theorem relPreimage_mono {E : A → B → Prop} {T₁ T₂ : Set B} (h : T₁ ⊆ T₂) :
    relPreimage E T₁ ⊆ relPreimage E T₂ := by
  rintro a ⟨b, hb, hab⟩
  exact ⟨b, h hb, hab⟩

/-- A vertex `a` lies in `E⁻¹(T)` iff its image `E({a})` meets `T`. -/
theorem mem_relPreimage_iff_inter_nonempty {E : A → B → Prop} {T : Set B} {a : A} :
    a ∈ relPreimage E T ↔ (relImage E {a} ∩ T).Nonempty := by
  constructor
  · rintro ⟨b, hb, hab⟩
    exact ⟨b, mem_relImage_singleton.mpr hab, hb⟩
  · rintro ⟨b, hab, hb⟩
    exact ⟨b, hb, mem_relImage_singleton.mp hab⟩

/-- All successors of `a` lie in `T` iff `a` is not in the preimage of `Tᶜ`. -/
theorem relImage_singleton_subset_iff_not_mem_relPreimage_compl
    {E : A → B → Prop} {T : Set B} {a : A} :
    relImage E {a} ⊆ T ↔ a ∉ relPreimage E Tᶜ := by
  constructor
  · rintro h ⟨b, hb, hab⟩
    exact hb (h (mem_relImage_singleton.mpr hab))
  · intro h b hab
    by_contra hb
    exact h ⟨b, hb, mem_relImage_singleton.mp hab⟩

end Relations

section ArenasAndGames

variable {V : Type*}

/-- A two-player game arena $\mathcal{A} = (V_0, V_1, E)$ with disjoint vertex sets $V_0, V_1$
and directed edge relation $E \subseteq V \times V$, where $V = V_0 \uplus V_1$
(`main.tex:717-718`). -/
@[ext]
structure Arena (V : Type*) where
  /-- Vertices controlled by Player 0 (the system). -/
  V₀ : Set V
  /-- Vertices controlled by Player 1 (the environment). -/
  V₁ : Set V
  /-- Player 0 and Player 1 control disjoint sets of vertices. -/
  disjoint : Disjoint V₀ V₁
  /-- Directed edge relation $E \subseteq V \times V$. -/
  edge : V → V → Prop
  /-- Every edge connects vertices in $V = V_0 \cup V_1$. -/
  edge_mem : ∀ ⦃u v⦄, edge u v → u ∈ V₀ ∪ V₁ ∧ v ∈ V₀ ∪ V₁

namespace Arena

/-- The vertex set $V = V_0 \uplus V_1$ of an arena. -/
def vertices (A : Arena V) : Set V :=
  A.V₀ ∪ A.V₁

/-- Membership in `A.vertices`. -/
theorem mem_vertices {A : Arena V} {v : V} : v ∈ A.vertices ↔ v ∈ A.V₀ ∨ v ∈ A.V₁ :=
  Iff.rfl

/-- `A.V₀` is a subset of `A.vertices`. -/
theorem V₀_subset_vertices (A : Arena V) : A.V₀ ⊆ A.vertices :=
  Set.subset_union_left

/-- `A.V₁` is a subset of `A.vertices`. -/
theorem V₁_subset_vertices (A : Arena V) : A.V₁ ⊆ A.vertices :=
  Set.subset_union_right

/-- Every successor under `A.edge` belongs to `A.vertices`. -/
theorem relImage_subset_vertices (A : Arena V) (S : Set V) :
    relImage A.edge S ⊆ A.vertices := by
  rintro v ⟨u, _, huv⟩
  exact (A.edge_mem huv).2

/-- A vertex in `A.V₀` cannot belong to `A.V₁`. -/
theorem not_mem_V₁_of_mem_V₀ {A : Arena V} {v : V} (hv : v ∈ A.V₀) : v ∉ A.V₁ :=
  Set.disjoint_left.mp A.disjoint hv

/-- A vertex in `A.V₁` cannot belong to `A.V₀`. -/
theorem not_mem_V₀_of_mem_V₁ {A : Arena V} {v : V} (hv : v ∈ A.V₁) : v ∉ A.V₀ :=
  Set.disjoint_right.mp A.disjoint hv

end Arena

/-- A two-player safety game $\mathcal{G} = (\mathcal{A}, I, B)$ consisting of an arena
$\mathcal{A}$, a set $I \subseteq V$ of initial vertices, and a set $B \subseteq V$ of bad
vertices (`main.tex:723`). -/
@[ext]
structure SafetyGame (V : Type*) where
  /-- The underlying two-player arena. -/
  arena : Arena V
  /-- Initial vertices $I \subseteq V$. -/
  init : Set V
  /-- Bad vertices $B \subseteq V$ that Player 0 must avoid. -/
  bad : Set V
  /-- Initial vertices lie inside the arena's vertex set. -/
  init_subset : init ⊆ arena.vertices
  /-- Bad vertices lie inside the arena's vertex set. -/
  bad_subset : bad ⊆ arena.vertices

/-- A general (history-dependent) strategy for Player 0 chooses a next vertex from the history
prefix and the current vertex (`main.tex:734`). -/
abbrev Strategy (V : Type*) :=
  List V → V → V

/-- A positional (memoryless) strategy for Player 0 depends only on the current vertex. -/
abbrev PositionalStrategy (V : Type*) :=
  V → V

/-- Lift a positional strategy to a general history-dependent strategy. -/
def PositionalStrategy.toStrategy (f : PositionalStrategy V) : Strategy V :=
  fun _ v ↦ f v

namespace SafetyGame

/-- An infinite sequence $\pi = v_0 v_1 \dots$ is a play from $v_0$ if $\pi(0) = v_0$ and
$(\pi(i), \pi(i+1)) \in E$ for all $i \in \mathbb{N}$ (`main.tex:725-726`). -/
def IsPlayFrom (G : SafetyGame V) (v₀ : V) (π : ℕ → V) : Prop :=
  π 0 = v₀ ∧ ∀ i, G.arena.edge (π i) (π (i + 1))

/-- An infinite sequence $\pi = v_0 v_1 \dots$ is a play of $\mathcal{G}$ if $\pi(0) \in I$ and
$(\pi(i), \pi(i+1)) \in E$ for all $i \in \mathbb{N}$ (`main.tex:725-726`). -/
def IsPlay (G : SafetyGame V) (π : ℕ → V) : Prop :=
  π 0 ∈ G.init ∧ ∀ i, G.arena.edge (π i) (π (i + 1))

/-- A play $\pi$ is winning for Player 0 if it never visits a bad vertex (`main.tex:729`). -/
def IsWinningPlay₀ (G : SafetyGame V) (π : ℕ → V) : Prop :=
  ∀ i, π i ∉ G.bad

/-- A play $\pi$ is winning for Player 1 if it visits some bad vertex (`main.tex:730`). -/
def IsWinningPlay₁ (G : SafetyGame V) (π : ℕ → V) : Prop :=
  ∃ i, π i ∈ G.bad

/-- Player 0 wins a play iff Player 1 does not win it (`main.tex:731`). -/
theorem isWinningPlay₀_iff_not_isWinningPlay₁ (G : SafetyGame V) (π : ℕ → V) :
    G.IsWinningPlay₀ π ↔ ¬ G.IsWinningPlay₁ π := by
  simp [IsWinningPlay₀, IsWinningPlay₁]

/-- Every play is won by either Player 0 or Player 1 (`main.tex:731`). -/
theorem isWinningPlay₀_or_isWinningPlay₁ (G : SafetyGame V) (π : ℕ → V) :
    G.IsWinningPlay₀ π ∨ G.IsWinningPlay₁ π := by
  rw [isWinningPlay₀_iff_not_isWinningPlay₁]
  exact em' _

/-- A play $\pi$ is played according to Player 0's strategy $\sigma$ if whenever $\pi(i) \in V_0$,
the next vertex is $\pi(i+1) = \sigma(\pi(0) \dots \pi(i-1), \pi(i))$ (`main.tex:735`). -/
def PlayConsistent (G : SafetyGame V) (σ : Strategy V) (π : ℕ → V) : Prop :=
  ∀ i, π i ∈ G.arena.V₀ → π (i + 1) = σ (List.ofFn (fun j : Fin i ↦ π j.1)) (π i)

/-- A finite play prefix $v_0 \dots v_k$ starting at $v_0$ and consistent with strategy $\sigma$.
Used to characterize existence of a winning set via strategies without deadlock assumptions. -/
inductive SafePrefix (G : SafetyGame V) (σ : Strategy V) (v₀ : V) : List V → V → Prop
  | init : SafePrefix G σ v₀ [] v₀
  | step₀ {h : List V} {u : V} :
      SafePrefix G σ v₀ h u → u ∈ G.arena.V₀ → G.arena.edge u (σ h u) →
      SafePrefix G σ v₀ (h ++ [u]) (σ h u)
  | step₁ {h : List V} {u v : V} :
      SafePrefix G σ v₀ h u → u ∈ G.arena.V₁ → G.arena.edge u v →
      SafePrefix G σ v₀ (h ++ [u]) v

/-- A strategy $\sigma$ is prefix-winning from a set $S \subseteq V$ if every reachable finite
play prefix starting in $S$ avoids $B$ and has a legal $\sigma$-move at every $V_0$ vertex. -/
def IsPrefixWinningStrategyOn (G : SafetyGame V) (S : Set V) (σ : Strategy V) : Prop :=
  ∀ v₀ ∈ S, ∀ h u, G.SafePrefix σ v₀ h u →
    u ∉ G.bad ∧ (u ∈ G.arena.V₀ → G.arena.edge u (σ h u))

/-- A strategy $\sigma$ is winning for Player 0 from vertex $v_0$ if it chooses legal outgoing
edges and avoids bad vertices along every reachable play prefix from $v_0$, and every infinite
play from $v_0$ consistent with $\sigma$ is winning for Player 0 (`main.tex:734-736`). -/
def IsWinningStrategyFrom (G : SafetyGame V) (v₀ : V) (σ : Strategy V) : Prop :=
  G.IsPrefixWinningStrategyOn {v₀} σ ∧
    ∀ π, G.IsPlayFrom v₀ π → G.PlayConsistent σ π → G.IsWinningPlay₀ π

/-- A strategy $\sigma$ is winning for Player 0 in $\mathcal{G}$ if it chooses legal outgoing
edges and avoids bad vertices along every reachable play prefix from $I$, and every infinite
play of $\mathcal{G}$ consistent with $\sigma$ is winning for Player 0 (`main.tex:734-736`). -/
def IsWinningStrategy (G : SafetyGame V) (σ : Strategy V) : Prop :=
  G.IsPrefixWinningStrategyOn G.init σ ∧
    ∀ π, G.IsPlay π → G.PlayConsistent σ π → G.IsWinningPlay₀ π

/-- **Definition 1 (Winning set)** (`\label{defn:winning-set}`, `main.tex:743-752`):
A winning set for $\mathcal{G} = (\mathcal{A}, I, B)$ is a set $W \subseteq V$ satisfying:
1. $I \subseteq W$ (initial condition),
2. $B \cap W = \emptyset$ (bad condition),
3. $E(\{v\}) \cap W \neq \emptyset$ for all $v \in W \cap V_0$ (existential closedness),
4. $E(\{v\}) \subseteq W$ for all $v \in W \cap V_1$ (universal closedness). -/
def IsWinningSet (G : SafetyGame V) (W : Set V) : Prop :=
  W ⊆ G.arena.vertices ∧
  G.init ⊆ W ∧
  G.bad ∩ W = ∅ ∧
  (∀ v ∈ W ∩ G.arena.V₀, (relImage G.arena.edge {v} ∩ W).Nonempty) ∧
  (∀ v ∈ W ∩ G.arena.V₁, relImage G.arena.edge {v} ⊆ W)

/-- Component characterization of `IsWinningSet`. -/
theorem isWinningSet_iff (G : SafetyGame V) (W : Set V) :
    G.IsWinningSet W ↔
      W ⊆ G.arena.vertices ∧
      G.init ⊆ W ∧
      G.bad ∩ W = ∅ ∧
      (∀ v ∈ W ∩ G.arena.V₀, (relImage G.arena.edge {v} ∩ W).Nonempty) ∧
      (∀ v ∈ W ∩ G.arena.V₁, relImage G.arena.edge {v} ⊆ W) :=
  Iff.rfl

/-- Every winning set is contained in `G.arena.vertices`. -/
theorem IsWinningSet.subset_vertices {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) : W ⊆ G.arena.vertices :=
  hW.1

/-- Every winning set contains `G.init`. -/
theorem IsWinningSet.init_subset {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) : G.init ⊆ W :=
  hW.2.1

/-- Every winning set is disjoint from `G.bad`. -/
theorem IsWinningSet.bad_inter_eq_empty {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) : G.bad ∩ W = ∅ :=
  hW.2.2.1

/-- No vertex in a winning set is bad. -/
theorem IsWinningSet.not_mem_bad {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) {v : V} (hv : v ∈ W) : v ∉ G.bad := by
  intro hb
  have hmem : v ∈ G.bad ∩ W := ⟨hb, hv⟩
  rw [hW.bad_inter_eq_empty] at hmem
  exact hmem

/-- Existential closedness of a winning set at Player 0 vertices (set form). -/
theorem IsWinningSet.existential_closed_set {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) :
    ∀ v ∈ W ∩ G.arena.V₀, (relImage G.arena.edge {v} ∩ W).Nonempty :=
  hW.2.2.2.1

/-- Universal closedness of a winning set at Player 1 vertices (set form). -/
theorem IsWinningSet.universal_closed_set {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) :
    ∀ v ∈ W ∩ G.arena.V₁, relImage G.arena.edge {v} ⊆ W :=
  hW.2.2.2.2

/-- Existential closedness of a winning set at Player 0 vertices. -/
theorem IsWinningSet.existential_closed {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) {v : V} (hvW : v ∈ W) (hv₀ : v ∈ G.arena.V₀) :
    ∃ u ∈ W, G.arena.edge v u := by
  obtain ⟨u, hvu, huW⟩ := hW.2.2.2.1 v ⟨hvW, hv₀⟩
  exact ⟨u, huW, mem_relImage_singleton.mp hvu⟩

/-- Universal closedness of a winning set at Player 1 vertices. -/
theorem IsWinningSet.universal_closed {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) {v u : V} (hvW : v ∈ W) (hv₁ : v ∈ G.arena.V₁)
    (hvu : G.arena.edge v u) : u ∈ W :=
  hW.2.2.2.2 v ⟨hvW, hv₁⟩ (mem_relImage_singleton.mpr hvu)

/-- **Deriving a winning strategy from a winning set** (`main.tex:754-758`):
Every winning set $W$ induces a positional strategy $f$ for Player 0 such that $f$ maps every
$v \in W \cap V_0$ along an edge into $W$, is winning from every $v \in W$, is winning on
$\mathcal{G}$, and is prefix-winning on $W$. -/
theorem exists_positionalWinningStrategy_of_isWinningSet {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) :
    ∃ f : PositionalStrategy V,
      (∀ v ∈ W ∩ G.arena.V₀, G.arena.edge v (f v) ∧ f v ∈ W) ∧
      (∀ v ∈ W, G.IsWinningStrategyFrom v f.toStrategy) ∧
      G.IsWinningStrategy f.toStrategy ∧
      G.IsPrefixWinningStrategyOn W f.toStrategy := by
  classical
  let f : PositionalStrategy V := fun v ↦
    if h : v ∈ W ∩ G.arena.V₀ then (hW.existential_closed h.1 h.2).choose else v
  have hf : ∀ v ∈ W ∩ G.arena.V₀, G.arena.edge v (f v) ∧ f v ∈ W := by
    intro v hv
    have hspec := (hW.existential_closed hv.1 hv.2).choose_spec
    simpa only [f, hv, ↓reduceDIte] using ⟨hspec.2, hspec.1⟩
  have hstay : ∀ v₀ ∈ W, ∀ π, G.IsPlayFrom v₀ π → G.PlayConsistent f.toStrategy π →
      ∀ i, π i ∈ W := by
    intro v₀ hv₀ π hplay hcons i
    induction i with
    | zero => rwa [hplay.1]
    | succ k ih =>
      have hv : π k ∈ G.arena.vertices := hW.subset_vertices ih
      rcases hv with h₀ | h₁
      · rw [hcons k h₀]
        exact (hf (π k) ⟨ih, h₀⟩).2
      · exact hW.universal_closed ih h₁ (hplay.2 k)
  have hprefix : G.IsPrefixWinningStrategyOn W f.toStrategy := by
    intro v₀ hv₀ h u hpref
    have huW : u ∈ W := by
      induction hpref with
      | init => exact hv₀
      | step₀ _ hu₀ _ ih => exact (hf _ ⟨ih, hu₀⟩).2
      | step₁ _ hu₁ hedge ih => exact hW.universal_closed ih hu₁ hedge
    exact ⟨hW.not_mem_bad huW, fun hu₀ ↦ (hf u ⟨huW, hu₀⟩).1⟩
  have hwinFrom : ∀ v ∈ W, G.IsWinningStrategyFrom v f.toStrategy := by
    intro v hv
    refine ⟨fun v₀ hv₀ ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff.mp hv₀]
      exact hprefix v hv
    · intro π hplay hcons i
      exact hW.not_mem_bad (hstay v hv π hplay hcons i)
  have hwin : G.IsWinningStrategy f.toStrategy := by
    refine ⟨fun v₀ hv₀ ↦ hprefix v₀ (hW.init_subset hv₀), ?_⟩
    intro π hplay hcons
    exact (hwinFrom (π 0) (hW.init_subset hplay.1)).2 π ⟨rfl, hplay.2⟩ hcons
  exact ⟨f, hf, hwinFrom, hwin, hprefix⟩

/-- Conversely, any prefix-winning strategy from `G.init` induces a winning set consisting of
all vertices reachable under that strategy. -/
theorem exists_isWinningSet_of_isPrefixWinningStrategy {G : SafetyGame V} {σ : Strategy V}
    (hσ : G.IsPrefixWinningStrategyOn G.init σ) :
    ∃ W, G.IsWinningSet W := by
  let W : Set V := { u | ∃ v₀ ∈ G.init, ∃ h, G.SafePrefix σ v₀ h u }
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨v₀, hv₀, h, hpref⟩
    cases hpref with
    | init => exact G.init_subset hv₀
    | step₀ _ _ hedge => exact (G.arena.edge_mem hedge).2
    | step₁ _ _ hedge => exact (G.arena.edge_mem hedge).2
  · intro v₀ hv₀
    exact ⟨v₀, hv₀, [], .init⟩
  · ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hbad ⟨v₀, hv₀, h, hpref⟩
    exact (hσ v₀ hv₀ h u hpref).1 hbad
  · rintro u ⟨⟨v₀, hv₀, h, hpref⟩, hu₀⟩
    have hedge : G.arena.edge u (σ h u) := (hσ v₀ hv₀ h u hpref).2 hu₀
    exact ⟨σ h u, mem_relImage_singleton.mpr hedge, v₀, hv₀, h ++ [u], .step₀ hpref hu₀ hedge⟩
  · rintro u ⟨⟨v₀, hv₀, h, hpref⟩, hu₁⟩ v huv
    exact ⟨v₀, hv₀, h ++ [u], .step₁ hpref hu₁ (mem_relImage_singleton.mp huv)⟩

/-! ### Controllable Predecessor, Greatest Safe Region, and Theorem 1 -/

/-- The Player-0 controllable predecessor operator on safe vertices:
$v \in \mathrm{cpre}_0(X)$ iff $v \in V \setminus B$, every $v \in V_0$ has a successor in $X$,
and every $v \in V_1$ has all successors in $X$. -/
def cpre₀ (G : SafetyGame V) : Set V →o Set V where
  toFun X :=
    { v | v ∈ G.arena.vertices ∧ v ∉ G.bad ∧
      (v ∈ G.arena.V₀ → (relImage G.arena.edge {v} ∩ X).Nonempty) ∧
      (v ∈ G.arena.V₁ → relImage G.arena.edge {v} ⊆ X) }
  monotone' := by
    intro X Y hXY v hv
    refine ⟨hv.1, hv.2.1, ?_, ?_⟩
    · intro hv₀
      obtain ⟨u, hvu, huX⟩ := hv.2.2.1 hv₀
      exact ⟨u, hvu, hXY huX⟩
    · intro hv₁
      exact (hv.2.2.2 hv₁).trans hXY

/-- Membership characterization for `cpre₀`. -/
theorem mem_cpre₀_iff {G : SafetyGame V} {X : Set V} {v : V} :
    v ∈ G.cpre₀ X ↔
      v ∈ G.arena.vertices ∧ v ∉ G.bad ∧
      (v ∈ G.arena.V₀ → (relImage G.arena.edge {v} ∩ X).Nonempty) ∧
      (v ∈ G.arena.V₁ → relImage G.arena.edge {v} ⊆ X) :=
  Iff.rfl

/-- A set $W$ is a winning set iff it contains `G.init` and is a post-fixed point of `G.cpre₀`. -/
theorem isWinningSet_iff_init_and_subset_cpre₀ (G : SafetyGame V) (W : Set V) :
    G.IsWinningSet W ↔ G.init ⊆ W ∧ W ⊆ G.cpre₀ W := by
  constructor
  · intro hW
    refine ⟨hW.init_subset, ?_⟩
    intro v hv
    refine ⟨hW.subset_vertices hv, hW.not_mem_bad hv, ?_, ?_⟩
    · intro hv₀
      exact hW.2.2.2.1 v ⟨hv, hv₀⟩
    · intro hv₁
      exact hW.2.2.2.2 v ⟨hv, hv₁⟩
  · rintro ⟨hinit, hcpre⟩
    refine ⟨?_, hinit, ?_, ?_, ?_⟩
    · intro v hv
      exact (hcpre hv).1
    · ext v
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hb hv
      exact (hcpre hv).2.1 hb
    · rintro v ⟨hv, hv₀⟩
      exact (hcpre hv).2.2.1 hv₀
    · rintro v ⟨hv, hv₁⟩
      exact (hcpre hv).2.2.2 hv₁

/-- The greatest safe region $W^* = \nu X.\,\mathrm{cpre}_0(X)$, i.e., the union of all safe
traps satisfying conditions (2)–(4) of Definition 1. When a winning set exists, $W^*$ is the
unique maximal (and greatest) winning set. -/
def maxSafeRegion (G : SafetyGame V) : Set V :=
  OrderHom.gfp G.cpre₀

/-- Fixed-point equation for `maxSafeRegion`. -/
theorem cpre₀_maxSafeRegion (G : SafetyGame V) :
    G.cpre₀ G.maxSafeRegion = G.maxSafeRegion :=
  OrderHom.map_gfp G.cpre₀

/-- Coinduction principle for `maxSafeRegion`. -/
theorem subset_maxSafeRegion {G : SafetyGame V} {W : Set V} (h : W ⊆ G.cpre₀ W) :
    W ⊆ G.maxSafeRegion :=
  OrderHom.le_gfp G.cpre₀ h

/-- Two safety games with the same arena and bad set have the same greatest safe region
(independently of their initial sets). -/
theorem maxSafeRegion_eq_of_arena_bad_eq {G₁ G₂ : SafetyGame V}
    (ha : G₁.arena = G₂.arena) (hb : G₁.bad = G₂.bad) :
    G₁.maxSafeRegion = G₂.maxSafeRegion := by
  have hc : G₁.cpre₀ = G₂.cpre₀ := by
    ext X v
    simp only [mem_cpre₀_iff, ha, hb]
  simp only [maxSafeRegion, hc]

/-- `maxSafeRegion` is contained in `G.arena.vertices`. -/
theorem maxSafeRegion_subset_vertices (G : SafetyGame V) :
    G.maxSafeRegion ⊆ G.arena.vertices := by
  intro v hv
  rw [← G.cpre₀_maxSafeRegion] at hv
  exact hv.1

/-- `maxSafeRegion` is disjoint from `G.bad`. -/
theorem maxSafeRegion_bad_inter_eq_empty (G : SafetyGame V) :
    G.bad ∩ G.maxSafeRegion = ∅ := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hb hv
  rw [← G.cpre₀_maxSafeRegion] at hv
  exact hv.2.1 hb

/-- `maxSafeRegion` is existentially closed on `V₀`. -/
theorem maxSafeRegion_existential_closed (G : SafetyGame V) {v : V}
    (hv : v ∈ G.maxSafeRegion) (hv₀ : v ∈ G.arena.V₀) :
    (relImage G.arena.edge {v} ∩ G.maxSafeRegion).Nonempty := by
  rw [← G.cpre₀_maxSafeRegion] at hv
  exact hv.2.2.1 hv₀

/-- `maxSafeRegion` is universally closed on `V₁`. -/
theorem maxSafeRegion_universal_closed (G : SafetyGame V) {v : V}
    (hv : v ∈ G.maxSafeRegion) (hv₁ : v ∈ G.arena.V₁) :
    relImage G.arena.edge {v} ⊆ G.maxSafeRegion := by
  rw [← G.cpre₀_maxSafeRegion] at hv
  exact hv.2.2.2 hv₁

/-- Every winning set is contained in `G.maxSafeRegion`. -/
theorem subset_maxSafeRegion_of_isWinningSet {G : SafetyGame V} {W : Set V}
    (hW : G.IsWinningSet W) : W ⊆ G.maxSafeRegion :=
  G.subset_maxSafeRegion ((G.isWinningSet_iff_init_and_subset_cpre₀ W).mp hW).2

/-- `G.maxSafeRegion` is a winning set iff `G.init ⊆ G.maxSafeRegion`. -/
theorem isWinningSet_maxSafeRegion_iff (G : SafetyGame V) :
    G.IsWinningSet G.maxSafeRegion ↔ G.init ⊆ G.maxSafeRegion := by
  rw [G.isWinningSet_iff_init_and_subset_cpre₀, G.cpre₀_maxSafeRegion]
  simp

/-- A safety game admits a winning set iff every initial vertex lies in `G.maxSafeRegion`. -/
theorem exists_isWinningSet_iff (G : SafetyGame V) :
    (∃ W, G.IsWinningSet W) ↔ G.init ⊆ G.maxSafeRegion := by
  constructor
  · rintro ⟨W, hW⟩
    exact hW.init_subset.trans (G.subset_maxSafeRegion_of_isWinningSet hW)
  · intro hinit
    exact ⟨G.maxSafeRegion, G.isWinningSet_maxSafeRegion_iff.mpr hinit⟩

/-- Winning sets are closed under binary union (`main.tex:883`). -/
theorem isWinningSet_union {G : SafetyGame V} {W₁ W₂ : Set V}
    (h₁ : G.IsWinningSet W₁) (h₂ : G.IsWinningSet W₂) :
    G.IsWinningSet (W₁ ∪ W₂) := by
  rw [G.isWinningSet_iff_init_and_subset_cpre₀] at h₁ h₂ ⊢
  refine ⟨h₁.1.trans Set.subset_union_left, ?_⟩
  rintro v (hv | hv)
  · exact G.cpre₀.monotone Set.subset_union_left (h₁.2 hv)
  · exact G.cpre₀.monotone Set.subset_union_right (h₂.2 hv)

/-- Winning sets are closed under arbitrary nonempty unions (`main.tex:883`). -/
theorem isWinningSet_sUnion {G : SafetyGame V} {𝒮 : Set (Set V)}
    (hne : 𝒮.Nonempty) (h𝒮 : ∀ W ∈ 𝒮, G.IsWinningSet W) :
    G.IsWinningSet (⋃₀ 𝒮) := by
  obtain ⟨W₀, hW₀⟩ := hne
  rw [G.isWinningSet_iff_init_and_subset_cpre₀]
  refine ⟨(h𝒮 W₀ hW₀).init_subset.trans (Set.subset_sUnion_of_mem hW₀), ?_⟩
  rintro v ⟨W, hW, hv⟩
  have hsub : W ⊆ G.cpre₀ W := ((G.isWinningSet_iff_init_and_subset_cpre₀ W).mp (h𝒮 W hW)).2
  exact G.cpre₀.monotone (Set.subset_sUnion_of_mem hW) (hsub hv)

/-- A winning set $W$ is *maximal* if no strictly larger winning set contains it
(`main.tex:882-886`). -/
def IsMaximalWinningSet (G : SafetyGame V) (W : Set V) : Prop :=
  G.IsWinningSet W ∧ ∀ W', G.IsWinningSet W' → W ⊆ W' → W' = W

/-- Every maximal winning set is a winning set. -/
theorem IsMaximalWinningSet.isWinningSet {G : SafetyGame V} {W : Set V}
    (h : G.IsMaximalWinningSet W) : G.IsWinningSet W :=
  h.1

/-- **Theorem 1** (`main.tex:884-886`):
The maximal winning set of a safety game is unique. -/
theorem maximalWinningSet_unique {G : SafetyGame V} {W₁ W₂ : Set V}
    (h₁ : G.IsMaximalWinningSet W₁) (h₂ : G.IsMaximalWinningSet W₂) :
    W₁ = W₂ := by
  have hu : G.IsWinningSet (W₁ ∪ W₂) := G.isWinningSet_union h₁.1 h₂.1
  have eq₁ : W₁ ∪ W₂ = W₁ := h₁.2 (W₁ ∪ W₂) hu Set.subset_union_left
  have eq₂ : W₁ ∪ W₂ = W₂ := h₂.2 (W₁ ∪ W₂) hu Set.subset_union_right
  exact eq₁.symm.trans eq₂

/-- A set $W$ is the maximal winning set iff `G.init ⊆ G.maxSafeRegion` and
$W = \mathrm{maxSafeRegion}(G)$. -/
theorem isMaximalWinningSet_iff_eq_maxSafeRegion (G : SafetyGame V) (W : Set V) :
    G.IsMaximalWinningSet W ↔ G.init ⊆ G.maxSafeRegion ∧ W = G.maxSafeRegion := by
  constructor
  · rintro ⟨hW, hmax⟩
    have hinit : G.init ⊆ G.maxSafeRegion := G.exists_isWinningSet_iff.mp ⟨W, hW⟩
    have hWmax : G.IsWinningSet G.maxSafeRegion := G.isWinningSet_maxSafeRegion_iff.mpr hinit
    have hsub : W ⊆ G.maxSafeRegion := G.subset_maxSafeRegion_of_isWinningSet hW
    exact ⟨hinit, (hmax G.maxSafeRegion hWmax hsub).symm⟩
  · rintro ⟨hinit, rfl⟩
    refine ⟨G.isWinningSet_maxSafeRegion_iff.mpr hinit, ?_⟩
    intro W' hW' hsub
    exact Set.Subset.antisymm (G.subset_maxSafeRegion_of_isWinningSet hW') hsub

/-- **Theorem 1 (existence and uniqueness of the greatest winning set)** (`main.tex:881-886`):
Whenever a safety game has at least one winning set, there exists a unique maximal winning set,
and it is the greatest winning set (equal to `G.maxSafeRegion`). -/
theorem existsUnique_maximalWinningSet {G : SafetyGame V} (h : ∃ W, G.IsWinningSet W) :
    ∃! W, G.IsMaximalWinningSet W := by
  have hinit : G.init ⊆ G.maxSafeRegion := G.exists_isWinningSet_iff.mp h
  refine ⟨G.maxSafeRegion, (G.isMaximalWinningSet_iff_eq_maxSafeRegion _).mpr ⟨hinit, rfl⟩, ?_⟩
  intro W hW
  exact ((G.isMaximalWinningSet_iff_eq_maxSafeRegion W).mp hW).2

/-- The maximal winning set is the greatest element in the poset of all winning sets. -/
theorem isGreatest_maxSafeRegion {G : SafetyGame V} (h : ∃ W, G.IsWinningSet W) :
    IsGreatest { W | G.IsWinningSet W } G.maxSafeRegion :=
  ⟨G.isWinningSet_maxSafeRegion_iff.mpr (G.exists_isWinningSet_iff.mp h),
    fun _ hW ↦ G.subset_maxSafeRegion_of_isWinningSet hW⟩

/-- Characterization of `maxSafeRegion` via single-vertex induced safety games:
$v \in W^*$ iff the safety game with initial set $\{v\}$ admits a winning set
(`main.tex:895-897`). -/
theorem mem_maxSafeRegion_iff_exists_winningSet_singleton (G : SafetyGame V) {v : V}
    (hv : v ∈ G.arena.vertices) :
    v ∈ G.maxSafeRegion ↔
      ∃ W, ({ arena := G.arena, init := {v}, bad := G.bad,
              init_subset := Set.singleton_subset_iff.mpr hv,
              bad_subset := G.bad_subset } : SafetyGame V).IsWinningSet W := by
  let Gv : SafetyGame V :=
    { arena := G.arena
      init := {v}
      bad := G.bad
      init_subset := Set.singleton_subset_iff.mpr hv
      bad_subset := G.bad_subset }
  have hcpre : Gv.cpre₀ = G.cpre₀ := rfl
  have hreg : Gv.maxSafeRegion = G.maxSafeRegion := by
    simp only [maxSafeRegion, hcpre]
  rw [Gv.exists_isWinningSet_iff, hreg]
  exact Set.singleton_subset_iff.symm

/-! ### Player-1 Attractor Duality and Finite-Arena Decidability -/

/-- One step of the Player-1 attractor operator: adds bad vertices, Player-0 vertices whose
successors all lie in $Y$ (including Player-0 dead ends), and Player-1 vertices having at least
one successor in $Y$. -/
def attrStep₁ (G : SafetyGame V) : Set V →o Set V where
  toFun Y :=
    G.bad ∪
    { v | v ∈ G.arena.V₀ ∧ relImage G.arena.edge {v} ⊆ Y } ∪
    { v | v ∈ G.arena.V₁ ∧ (relImage G.arena.edge {v} ∩ Y).Nonempty }
  monotone' := by
    intro X Y hXY v hv
    rcases hv with (hb | ⟨hv₀, hall⟩) | ⟨hv₁, u, hvu, huX⟩
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr ⟨hv₀, hall.trans hXY⟩)
    · exact Or.inr ⟨hv₁, u, hvu, hXY huX⟩

/-- `attrStep₁` always stays inside `G.arena.vertices`. -/
theorem attrStep₁_subset_vertices (G : SafetyGame V) (Y : Set V) :
    G.attrStep₁ Y ⊆ G.arena.vertices := by
  rintro v ((hb | ⟨hv₀, _⟩) | ⟨hv₁, _⟩)
  · exact G.bad_subset hb
  · exact G.arena.V₀_subset_vertices hv₀
  · exact G.arena.V₁_subset_vertices hv₁

/-- De Morgan duality between `cpre₀` and `attrStep₁` inside `G.arena.vertices`. -/
theorem cpre₀_sdiff_eq_sdiff_attrStep₁ (G : SafetyGame V) (Y : Set V) :
    G.cpre₀ (G.arena.vertices \ Y) = G.arena.vertices \ G.attrStep₁ Y := by
  ext v
  simp only [mem_cpre₀_iff, Set.mem_sdiff, attrStep₁]
  constructor
  · rintro ⟨hv, hnb, h₀, h₁⟩
    refine ⟨hv, ?_⟩
    rintro ((hb | ⟨hv₀, hall⟩) | ⟨hv₁, u, hvu, huY⟩)
    · exact hnb hb
    · obtain ⟨u, hvu, -, huNotY⟩ := h₀ hv₀
      exact huNotY (hall hvu)
    · exact (h₁ hv₁ hvu).2 huY
  · rintro ⟨hv, hnot⟩
    refine ⟨hv, fun hb ↦ hnot (Or.inl (Or.inl hb)), ?_, ?_⟩
    · intro hv₀
      by_contra hempty
      apply hnot
      refine Or.inl (Or.inr ⟨hv₀, ?_⟩)
      intro u hvu
      by_contra huY
      exact hempty ⟨u, hvu, (G.arena.edge_mem (mem_relImage_singleton.mp hvu)).2, huY⟩
    · intro hv₁ u hvu
      refine ⟨(G.arena.edge_mem (mem_relImage_singleton.mp hvu)).2, ?_⟩
      intro huY
      exact hnot (Or.inr ⟨hv₁, u, hvu, huY⟩)

/-- The Player-1 attractor $\mathrm{Attr}_1(B) = \mu Y.\,\mathrm{attrStep}_1(Y)$. -/
def attr₁ (G : SafetyGame V) : Set V :=
  OrderHom.lfp G.attrStep₁

/-- Fixed-point equation for `attr₁`. -/
theorem attrStep₁_attr₁ (G : SafetyGame V) : G.attrStep₁ G.attr₁ = G.attr₁ :=
  OrderHom.map_lfp G.attrStep₁

/-- `attr₁` is contained in `G.arena.vertices`. -/
theorem attr₁_subset_vertices (G : SafetyGame V) : G.attr₁ ⊆ G.arena.vertices := by
  rw [← G.attrStep₁_attr₁]
  exact G.attrStep₁_subset_vertices G.attr₁

/-- Duality between the greatest safe region and the Player-1 attractor:
$W^* = V \setminus \mathrm{Attr}_1(B)$. -/
theorem maxSafeRegion_eq_vertices_sdiff_attr₁ (G : SafetyGame V) :
    G.maxSafeRegion = G.arena.vertices \ G.attr₁ := by
  apply Set.Subset.antisymm
  · intro v hv
    refine ⟨G.maxSafeRegion_subset_vertices hv, ?_⟩
    have hpre : G.attrStep₁ (G.arena.vertices \ G.maxSafeRegion) ⊆
        G.arena.vertices \ G.maxSafeRegion := by
      intro u hu
      refine ⟨G.attrStep₁_subset_vertices _ hu, ?_⟩
      intro huW
      have hmem : u ∈ G.cpre₀ (G.arena.vertices \ (G.arena.vertices \ G.maxSafeRegion)) := by
        have heq : G.arena.vertices \ (G.arena.vertices \ G.maxSafeRegion) = G.maxSafeRegion := by
          ext x
          simp only [Set.mem_sdiff, not_and, not_not]
          exact ⟨fun h ↦ h.2 h.1, fun hx ↦ ⟨G.maxSafeRegion_subset_vertices hx, fun _ ↦ hx⟩⟩
        rw [heq, G.cpre₀_maxSafeRegion]
        exact huW
      rw [G.cpre₀_sdiff_eq_sdiff_attrStep₁] at hmem
      exact hmem.2 hu
    have hattr : G.attr₁ ⊆ G.arena.vertices \ G.maxSafeRegion := OrderHom.lfp_le G.attrStep₁ hpre
    intro hvAttr
    exact (hattr hvAttr).2 hv
  · apply G.subset_maxSafeRegion
    rw [G.cpre₀_sdiff_eq_sdiff_attrStep₁, G.attrStep₁_attr₁]

/-- Dual form: $\mathrm{Attr}_1(B) = V \setminus W^*$. -/
theorem attr₁_eq_vertices_sdiff_maxSafeRegion (G : SafetyGame V) :
    G.attr₁ = G.arena.vertices \ G.maxSafeRegion := by
  rw [G.maxSafeRegion_eq_vertices_sdiff_attr₁]
  ext v
  simp only [Set.mem_sdiff, not_and, not_not]
  exact ⟨fun hv ↦ ⟨G.attr₁_subset_vertices hv, fun _ ↦ hv⟩, fun h ↦ h.2 h.1⟩

/-- The $k$-step finite iteration of the Player-1 attractor operator starting from $\emptyset$. -/
def attrIter (G : SafetyGame V) : ℕ → Set V
  | 0 => ∅
  | k + 1 => G.attrStep₁ (G.attrIter k)

/-- `attrIter` is monotone in the iteration count `k`. -/
theorem attrIter_mono (G : SafetyGame V) : Monotone G.attrIter := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact Set.empty_subset _
  | succ m ih => exact G.attrStep₁.monotone ih

/-- Every finite iterate `attrIter k` is contained in `attr₁`. -/
theorem attrIter_subset_attr₁ (G : SafetyGame V) (k : ℕ) : G.attrIter k ⊆ G.attr₁ := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ m ih =>
    rw [attrIter, ← G.attrStep₁_attr₁]
    exact G.attrStep₁.monotone ih

/-- If `attrIter` stabilizes at step `k`, then `attrIter k` equals the full attractor `attr₁`. -/
theorem attrIter_eq_attr₁_of_fixed (G : SafetyGame V) {k : ℕ}
    (hfix : G.attrIter (k + 1) ⊆ G.attrIter k) : G.attrIter k = G.attr₁ :=
  Set.Subset.antisymm (G.attrIter_subset_attr₁ k) (OrderHom.lfp_le G.attrStep₁ hfix)

/-- On any finite vertex type `V`, the Player-1 attractor converges in at most `Fintype.card V`
iterations (`main.tex:900`). -/
theorem attrIter_card_eq_attr₁ [Fintype V] (G : SafetyGame V) :
    G.attrIter (Fintype.card V) = G.attr₁ := by
  classical
  by_cases hstab : ∃ k ≤ Fintype.card V, G.attrIter (k + 1) ⊆ G.attrIter k
  · obtain ⟨k, hk, hfix⟩ := hstab
    have heq : G.attrIter k = G.attr₁ := G.attrIter_eq_attr₁_of_fixed hfix
    exact Set.Subset.antisymm (G.attrIter_subset_attr₁ _) (heq ▸ G.attrIter_mono hk)
  · push Not at hstab
    have hcard : ∀ k ≤ Fintype.card V + 1, k ≤ (G.attrIter k).toFinset.card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m ≤ Fintype.card V := Nat.le_of_succ_le_succ hk
        have hlt : G.attrIter m ⊂ G.attrIter (m + 1) :=
          lt_iff_le_not_ge.mpr ⟨G.attrIter_mono (Nat.le_succ m), hstab m hm⟩
        have hflt : (G.attrIter m).toFinset ⊂ (G.attrIter (m + 1)).toFinset := by
          rw [Set.toFinset_ssubset_toFinset]
          exact hlt
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_trans hm (Nat.le_succ _)))
          (Finset.card_lt_card hflt))
    have hcontra := hcard (Fintype.card V + 1) le_rfl
    have hle : (G.attrIter (Fintype.card V + 1)).toFinset.card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega

/-- Computable `Finset` step of the Player-1 attractor on a finite vertex type `V`. -/
def attrStepFinset [Fintype V] [DecidableEq V] (G : SafetyGame V)
    [DecidablePred (· ∈ G.arena.V₀)] [DecidablePred (· ∈ G.arena.V₁)]
    [DecidablePred (· ∈ G.bad)] [DecidableRel G.arena.edge]
    (Y : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦
    v ∈ G.bad ∨
    (v ∈ G.arena.V₀ ∧ ∀ u : V, G.arena.edge v u → u ∈ Y) ∨
    (v ∈ G.arena.V₁ ∧ ∃ u : V, G.arena.edge v u ∧ u ∈ Y)

/-- Computable `k`-step `Finset` attractor iteration on a finite vertex type `V`. -/
def attrIterFinset [Fintype V] [DecidableEq V] (G : SafetyGame V)
    [DecidablePred (· ∈ G.arena.V₀)] [DecidablePred (· ∈ G.arena.V₁)]
    [DecidablePred (· ∈ G.bad)] [DecidableRel G.arena.edge] : ℕ → Finset V
  | 0 => ∅
  | k + 1 => G.attrStepFinset (G.attrIterFinset k)

/-- `attrIterFinset` coincides set-theoretically with `attrIter`. -/
theorem coe_attrIterFinset [Fintype V] [DecidableEq V] (G : SafetyGame V)
    [DecidablePred (· ∈ G.arena.V₀)] [DecidablePred (· ∈ G.arena.V₁)]
    [DecidablePred (· ∈ G.bad)] [DecidableRel G.arena.edge] (k : ℕ) :
    (G.attrIterFinset k : Set V) = G.attrIter k := by
  induction k with
  | zero => simp [attrIterFinset, attrIter]
  | succ m ih =>
    ext v
    rw [Finset.mem_coe, attrIterFinset, attrStepFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    simp only [attrIter, attrStep₁, ← Finset.mem_coe, ih]
    constructor
    · rintro (hb | ⟨hv₀, hall⟩ | ⟨hv₁, u, hvu, hu⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr ⟨hv₀, fun u hvu ↦ hall u (mem_relImage_singleton.mp hvu)⟩)
      · exact Or.inr ⟨hv₁, u, mem_relImage_singleton.mpr hvu, hu⟩
    · rintro ((hb | ⟨hv₀, hall⟩) | ⟨hv₁, u, hvu, hu⟩)
      · exact Or.inl hb
      · exact Or.inr (Or.inl ⟨hv₀, fun u hvu ↦ hall (mem_relImage_singleton.mpr hvu)⟩)
      · exact Or.inr (Or.inr ⟨hv₁, u, mem_relImage_singleton.mp hvu, hu⟩)

/-- **Decidability of finite safety games** (`main.tex:900`):
On a finite vertex type `V` with decidable game predicates, membership in `G.maxSafeRegion` is
decidable via `attrIterFinset G (Fintype.card V)`. -/
@[instance_reducible]
def decidableMemMaxSafeRegion [Fintype V] [DecidableEq V] (G : SafetyGame V)
    [DecidablePred (· ∈ G.arena.V₀)] [DecidablePred (· ∈ G.arena.V₁)]
    [DecidablePred (· ∈ G.bad)] [DecidableRel G.arena.edge] :
    DecidablePred (· ∈ G.maxSafeRegion) := fun v ↦
  decidable_of_iff
    ((v ∈ G.arena.V₀ ∨ v ∈ G.arena.V₁) ∧ v ∉ G.attrIterFinset (Fintype.card V)) <| by
    rw [G.maxSafeRegion_eq_vertices_sdiff_attr₁, ← G.attrIter_card_eq_attr₁,
      ← G.coe_attrIterFinset]
    rfl

end SafetyGame

end ArenasAndGames

end Papers.arxiv_2009_13459
