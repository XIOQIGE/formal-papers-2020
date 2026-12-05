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

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import Mathlib.NumberTheory.FrobeniusNumber
public import Papers.arxiv_2012_08147.CompetitionGraph
public import Papers.arxiv_2012_08147.MultipartiteCyclePancyclicity

import TauCeti.NumberTheory.FrobeniusNumber

/-!
# Primitive Digraphs and Strongly Connected Multipartite Tournaments

This module formalizes Section 4 (*Strongly connected multipartite tournaments*) of
`arXiv:2012.08147v1` (Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun Yoon, *On competition indices and
periods of multipartite tournaments*):

1. **Primitive digraphs and the exponent $\exp(D)$**:
   `IsPrimitiveDigraph`, converse and isomorphism invariance, nonemptiness, absence of sinks, the
   oriented order bound $4 \le |V(D)|$, Brualdi–Ryser eventual universal walk existence, and
   `primExponent` ($\exp(D)$).
2. **Step competition graphs, competition index, and competition period of primitive digraphs**:
   $C^m(D) = \top$ for $m \ge \exp(D)$, $\mathrm{cindex}(D) \le \exp(D)$, and
   $\mathrm{cperiod}(D) = 1$.
3. **Frobenius numbers for $\{3, 4, \ldots, k\}$**:
   $F(3, 4) = 5$ and $F(3, 4, \ldots, k) = 2$ ($k \ge 5$).
4. **Primitivity of strongly connected $k$-partite tournaments ($k \ge 4$)**:
   combining Bondy's cycle theorem (`MultipartiteCyclePancyclicity`) for $m = 3, 4$ to deduce
   `isPrimitiveDigraph_of_isMultipartiteTournament_of_isStronglyConnected`.
5. **Exponent and competition-index bounds for longest cycle length $k$**:
   $\exp(D) \le (5\text{ if }k = 4\text{ else }2) + n$,
   $\mathrm{cindex}(D) \le (5\text{ if }k = 4\text{ else }2) + n$, and a concrete $5$-vertex
   $4$-partite witness.

## Main declarations

- `Papers.arxiv_2012_08147.IsPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.nonempty_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.forall_not_isSink_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.four_le_card_of_isPrimitiveDigraph_of_isOriented`
- `Papers.arxiv_2012_08147.exists_eventually_isStepPrey_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.primExponent`,
  `Papers.arxiv_2012_08147.one_le_primExponent_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.isStepPrey_primExponent_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.isStepPrey_of_primExponent_le`,
  `Papers.arxiv_2012_08147.primExponent_le_of_forall_isStepPrey`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_top_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.cindex_le_primExponent_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.cperiod_eq_one_of_isPrimitiveDigraph`,
  `Papers.arxiv_2012_08147.primitive_digraph_competition_properties`
- `Papers.arxiv_2012_08147.frobeniusNumber_three_four`,
  `Papers.arxiv_2012_08147.frobeniusNumber_three_to_k`,
  `Papers.arxiv_2012_08147.frobeniusNumber_three_to_k_of_four_le`
- `Papers.arxiv_2012_08147.isPrimitiveDigraph_of_isMultipartiteTournament_of_isStronglyConnected`
- `Papers.arxiv_2012_08147.primExponent_le_of_longest_cycle_eq_card`,
  `Papers.arxiv_2012_08147.cindex_le_of_longest_cycle_eq_card`,
  `Papers.arxiv_2012_08147.cindex_le_of_longest_cycle_eq_fintype_card`,
  `Papers.arxiv_2012_08147.twinFourCycleDigraph`,
  `Papers.arxiv_2012_08147.exists_fin_five_four_partite_longest_cycle_four`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`):
  - Section 1, lines 181–188: `IsPrimitiveDigraph`, `primExponent`, and Brualdi–Ryser lemmas.
  - Section 4, lines 885, 888–901: imported from
    `Papers.arxiv_2012_08147.CompetitionGraph`.
  - Section 4, lines 929–946:
    `four_le_card_of_isPrimitiveDigraph_of_isOriented`,
    `stepCompetitionGraph_eq_top_of_isPrimitiveDigraph`,
    `cindex_le_primExponent_of_isPrimitiveDigraph`,
    `cperiod_eq_one_of_isPrimitiveDigraph`, `primitive_digraph_competition_properties`.
  - Section 4, lines 948–965: Bondy's theorem and Volkmann's theorem (in
    `Papers.arxiv_2012_08147.MultipartiteCyclePancyclicity`), primitivity for $k \ge 4$,
    Frobenius bounds, and `primExponent_le_of_longest_cycle_eq_card`.
  - Section 4, lines 968–977: `cindex_le_of_longest_cycle_eq_card`,
    `cindex_le_of_longest_cycle_eq_fintype_card`.

## Source discrepancy

None. Note that  holds on any finite primitive digraph (even
without the paper's standing orientedness assumption, which gives $4 \le |V(D)|$ via
`four_le_card_of_isPrimitiveDigraph_of_isOriented`), because `SimpleGraph` completeness on a
one-vertex looped primitive digraph is `⊥ = ⊤`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2012_08147

/-! ### Primitive Digraphs and Exponent $\exp(D)$ -/

section PrimitiveDigraphs

variable {V W : Type*}

/-- A digraph `D` is primitive if it is strongly connected and the greatest common divisor of the
lengths of its directed cycles equals `1`. -/
def IsPrimitiveDigraph (D : Digraph V) : Prop :=
  D.IsStronglyConnected ∧
    Nat.setGcd {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ l = c.length} = 1

/-- Definitional unfolding of `IsPrimitiveDigraph`. -/
lemma isPrimitiveDigraph_def (D : Digraph V) :
    IsPrimitiveDigraph D = (D.IsStronglyConnected ∧ Nat.setGcd
      {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ l = c.length} = 1) :=
  rfl

/-- Characterization of `IsPrimitiveDigraph` by strong connectivity and cycle-length gcd `1`. -/
@[grind =]
theorem isPrimitiveDigraph_iff {D : Digraph V} :
    IsPrimitiveDigraph D ↔ D.IsStronglyConnected ∧ Nat.setGcd
      {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ l = c.length} = 1 :=
  .rfl

/-- Every primitive digraph is strongly connected. -/
theorem IsPrimitiveDigraph.isStronglyConnected {D : Digraph V} (h : IsPrimitiveDigraph D) :
    D.IsStronglyConnected := h.1

/-- The greatest common divisor of the directed cycle lengths of a primitive digraph is `1`. -/
theorem IsPrimitiveDigraph.setGcd_cycleLengths_eq_one {D : Digraph V} (h : IsPrimitiveDigraph D) :
    Nat.setGcd {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ l = c.length} = 1 := h.2

private lemma cycleLengths_reverse_eq (D : Digraph V) :
    {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.reverse.AdjHom v v),
        c.IsCycle ∧ l = c.length} =
      {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ l = c.length} := by
  have hsub : ∀ E : Digraph V,
      {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk E.AdjHom v v), c.IsCycle ∧ l = c.length} ⊆
        {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk E.reverse.AdjHom v v),
          c.IsCycle ∧ l = c.length} := by
    rintro E l ⟨v, c, hc, rfl⟩
    have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mp
      ⟨v, c, hc, rfl⟩
    obtain ⟨v', c', hc', hlen'⟩ :=
      (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mpr
        ⟨reverseIndexedCycle C⟩
    exact ⟨v', c', hc', hlen'.symm⟩
  exact Set.Subset.antisymm (by simpa using hsub D.reverse) (hsub D)

/-- Arc reversal preserves and reflects primitivity of digraphs. -/
@[simp]
theorem isPrimitiveDigraph_reverse_iff {D : Digraph V} :
    IsPrimitiveDigraph D.reverse ↔ IsPrimitiveDigraph D := by
  rw [isPrimitiveDigraph_iff, isPrimitiveDigraph_iff, Digraph.isStronglyConnected_reverse_iff,
    cycleLengths_reverse_eq]

private lemma reflTransGen_map_iso {G₁ : Digraph V} {G₂ : Digraph W} (ψ : G₁.Iso G₂)
    {a b : V} (hab : ReflTransGen G₁.Adj a b) : ReflTransGen G₂.Adj (ψ a) (ψ b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (ψ.map_rel_iff.mpr hadj)

private lemma cycleLengths_subset_iso {G₁ : Digraph V} {G₂ : Digraph W} (ψ : G₁.Iso G₂) :
    {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk G₁.AdjHom v v), c.IsCycle ∧ l = c.length} ⊆
      {l : ℕ | ∃ (w : W) (c : TauCeti.ArrowWalk G₂.AdjHom w w), c.IsCycle ∧ l = c.length} := by
  rintro l ⟨v, c, hc, rfl⟩
  let f : G₁.Hom G₂ := ψ.toRelEmbedding.toRelHom
  refine ⟨f v, f.mapArrowWalk c, ?_, (f.length_mapArrowWalk c).symm⟩
  rw [TauCeti.ArrowWalk.isCycle_def] at hc ⊢
  refine ⟨by rw [f.length_mapArrowWalk]; exact hc.1, ?_⟩
  rw [f.vertices_mapArrowWalk, ← List.map_tail]; exact hc.2.map ψ.injective

/-- Digraph isomorphisms preserve and reflect `IsPrimitiveDigraph`. -/
theorem Iso.isPrimitiveDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsPrimitiveDigraph D ↔ IsPrimitiveDigraph E := by
  have hsc : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen,
      Digraph.isStronglyConnected_iff_forall_reflTransGen]
    refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
      exact reflTransGen_map_iso φ (h u v)
    · simpa using reflTransGen_map_iso φ.symm (h (φ u) (φ v))
  rw [Papers.arxiv_2012_08147.isPrimitiveDigraph_iff,
    Papers.arxiv_2012_08147.isPrimitiveDigraph_iff, hsc,
    Set.Subset.antisymm (cycleLengths_subset_iso φ) (cycleLengths_subset_iso φ.symm)]

/-- Every primitive digraph has at least one vertex. -/
theorem nonempty_of_isPrimitiveDigraph {D : Digraph V} (h : IsPrimitiveDigraph D) :
    Nonempty V := by
  obtain ⟨_, ⟨v, _, _, _⟩, _⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (by rw [h.2]; decide)
  exact ⟨v⟩

/-- No vertex of a primitive digraph is a sink. -/
theorem forall_not_isSink_of_isPrimitiveDigraph {D : Digraph V} (h : IsPrimitiveDigraph D)
    (v : V) : ¬ D.IsSink v := by
  rw [Digraph.isSink_iff]; push Not
  obtain ⟨_, ⟨v₀, c, hc, _⟩, _⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (by rw [h.2]; decide)
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  by_cases hvv₀ : v = v₀
  · subst hvv₀
    obtain ⟨w, hw, _⟩ := (isStepPrey_succ_iff (m := c.length - 1)).mp
      ⟨c, show c.length = (c.length - 1) + 1 by omega⟩
    exact ⟨w, hw⟩
  · obtain ⟨p⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr (h.1.reflTransGen v v₀)
    have hp_pos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦
      hvv₀ (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v v₀ p h0)
    obtain ⟨w, hw, _⟩ := (isStepPrey_succ_iff (m := p.length - 1)).mp
      ⟨p, show p.length = (p.length - 1) + 1 by omega⟩
    exact ⟨w, hw⟩

private lemma three_le_length_of_isCycle_of_isOriented {D : Digraph V} (hor : D.IsOriented)
    {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  have h2 : 2 ≤ c.length := hor.isLoopless.two_le_length_of_isCycle hc
  by_contra hlt
  obtain ⟨w, hw1, h2'⟩ := (isStepPrey_succ_iff (m := 1)).mp ⟨c, by omega⟩
  rw [isStepPrey_one_iff] at h2'; exact hor.not_adj_symm hw1 h2'

/-- Every finite oriented primitive digraph has at least `4` vertices. -/
theorem four_le_card_of_isPrimitiveDigraph_of_isOriented [Fintype V] {D : Digraph V}
    (hor : D.IsOriented) (hprim : IsPrimitiveDigraph D) : 4 ≤ Fintype.card V := by
  by_contra hlt
  have h3dvd : 3 ∣ Nat.setGcd {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ l = c.length} := by
    rw [Nat.dvd_setGcd_iff]; rintro l ⟨v, c, hc, rfl⟩
    have hge3 : 3 ≤ c.length := three_le_length_of_isCycle_of_isOriented hor hc
    have hvlen : c.vertices.length = c.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
    have hleV : c.length ≤ Fintype.card V := by
      classical
      calc c.length = c.vertices.tail.length := by rw [List.length_tail, hvlen]; omega
        _ = #c.vertices.tail.toFinset :=
          (List.toFinset_card_of_nodup ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2).symm
        _ ≤ #(Finset.univ : Finset V) := Finset.card_le_univ _
        _ = Fintype.card V := Finset.card_univ
    exact (show c.length = 3 by omega) ▸ dvd_rfl
  rw [hprim.2] at h3dvd; exact absurd (Nat.le_of_dvd Nat.one_pos h3dvd) (by decide)

private lemma length_isPath_le_card_sub_one [Fintype V] {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) : p.length ≤ Fintype.card V - 1 := by
  classical
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  have hle : p.length + 1 ≤ Fintype.card V := by
    calc p.length + 1 = p.vertices.length := hvlen.symm
      _ = #p.vertices.toFinset := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ #(Finset.univ : Finset V) := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  omega

/-- Brualdi–Ryser eventual universal walk theorem: if `D` is a finite primitive digraph, there
exists `t ≥ 1` such that for every `m ≥ t` and every pair of vertices `u, v : V`, there is a
directed walk from `u` to `v` of length `m`. -/
theorem exists_eventually_isStepPrey_of_isPrimitiveDigraph [Finite V] {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ m ≥ t, ∀ u v : V, IsStepPrey D m u v := by
  cases nonempty_fintype V
  obtain ⟨v₀⟩ := nonempty_of_isPrimitiveDigraph hprim
  let S : Set ℕ := {l : ℕ | 1 ≤ l ∧ IsStepPrey D l v₀ v₀}
  have hS_add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb ↦
    ⟨by have := ha.1; have := hb.1; omega, isStepPrey_add_iff.mpr ⟨v₀, ha.2, hb.2⟩⟩
  have hS_gcd : Nat.setGcd S = 1 := by
    apply Nat.dvd_one.mp; rw [← hprim.2, Nat.dvd_setGcd_iff]; rintro l ⟨v, c, hc, rfl⟩
    have hc_pos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
    obtain ⟨p⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr (hprim.1.reflTransGen v₀ v)
    obtain ⟨q⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr (hprim.1.reflTransGen v v₀)
    have hsp : IsStepPrey D p.length v₀ v := ⟨p, rfl⟩
    have hsq : IsStepPrey D q.length v v₀ := ⟨q, rfl⟩
    have hsc : IsStepPrey D c.length v v := ⟨c, rfl⟩
    have h1_mem : p.length + c.length + q.length ∈ S :=
      ⟨by omega, isStepPrey_add_iff.mpr ⟨v, isStepPrey_add_iff.mpr ⟨v, hsp, hsc⟩, hsq⟩⟩
    have h2_mem : (p.length + c.length + q.length) + c.length ∈ S := by
      refine ⟨by omega, ?_⟩
      rw [show p.length + c.length + q.length + c.length =
        p.length + c.length + c.length + q.length by omega]
      exact isStepPrey_add_iff.mpr
        ⟨v, isStepPrey_add_iff.mpr ⟨v, isStepPrey_add_iff.mpr ⟨v, hsp, hsc⟩, hsc⟩, hsq⟩
    exact (Nat.dvd_add_right (Nat.setGcd_dvd_of_mem h1_mem)).mp (Nat.setGcd_dvd_of_mem h2_mem)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Nat.eventually_mem_of_setGcd_eq_one hS_add hS_gcd)
  refine ⟨max 1 N₀ + 2 * Fintype.card V, by omega, fun m hm u v ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top
    (D.edist_ne_top_iff_reflTransGen.mpr (hprim.1.reflTransGen u v₀))
  obtain ⟨q₁, hq₁, _⟩ := D.edist_le_iff_exists_isPath.mp hp₁.symm.le
  obtain ⟨p₂, hp₂⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top
    (D.edist_ne_top_iff_reflTransGen.mpr (hprim.1.reflTransGen v₀ v))
  obtain ⟨q₂, hq₂, _⟩ := D.edist_le_iff_exists_isPath.mp hp₂.symm.le
  have hlen₁ : q₁.length ≤ Fintype.card V := (length_isPath_le_card_sub_one hq₁).trans (by omega)
  have hlen₂ : q₂.length ≤ Fintype.card V := (length_isPath_le_card_sub_one hq₂).trans (by omega)
  let mid := m - q₁.length - q₂.length
  rw [show m = q₁.length + mid + q₂.length by omega]
  exact isStepPrey_add_iff.mpr
    ⟨v₀, isStepPrey_add_iff.mpr ⟨v₀, ⟨q₁, rfl⟩, (hN₀ mid (by omega)).2⟩, ⟨q₂, rfl⟩⟩

/-- In a finite primitive digraph, there exists a positive length `t ≥ 1` realizing walks between
all ordered pairs of vertices. -/
theorem exists_forall_isStepPrey_of_isPrimitiveDigraph [Finite V] {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ u v : V, IsStepPrey D t u v :=
  let ⟨t, ht1, ht⟩ := exists_eventually_isStepPrey_of_isPrimitiveDigraph hprim
  ⟨t, ht1, ht t le_rfl⟩

/-- The exponent $\exp(D)$ of a digraph `D`: the smallest positive integer `t ≥ 1` such that
every ordered pair `(u, v)` of vertices has a directed walk of length `t`, or `0` if no such
positive integer exists. -/
noncomputable def primExponent (D : Digraph V) : ℕ := by
  classical exact
    if h : ∃ t : ℕ, 1 ≤ t ∧ ∀ u v : V, IsStepPrey D t u v then Nat.find h else 0

/-- Definitional unfolding of `primExponent`. -/
lemma primExponent_def (D : Digraph V) :
    primExponent D = by
      classical exact
        if h : ∃ t : ℕ, 1 ≤ t ∧ ∀ u v : V, IsStepPrey D t u v then Nat.find h else 0 := rfl

/-- If `1 ≤ t` and every pair of vertices is connected by a walk of length `t`, then
`primExponent D ≤ t`. -/
theorem primExponent_le_of_forall_isStepPrey {D : Digraph V} {t : ℕ} (ht : 1 ≤ t)
    (hall : ∀ u v : V, IsStepPrey D t u v) : primExponent D ≤ t := by
  classical
  have hex : ∃ s : ℕ, 1 ≤ s ∧ ∀ u v : V, IsStepPrey D s u v := ⟨t, ht, hall⟩
  rw [primExponent_def]; split_ifs; exact Nat.find_min' hex ⟨ht, hall⟩

/-- For any finite primitive digraph `D`, `1 ≤ primExponent D`. -/
theorem one_le_primExponent_of_isPrimitiveDigraph [Finite V] {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) : 1 ≤ primExponent D := by
  classical
  have hex := exists_forall_isStepPrey_of_isPrimitiveDigraph hprim
  rw [primExponent_def]; split_ifs; exact (Nat.find_spec hex).1

/-- For any finite primitive digraph `D` and any `u, v : V`, there is a directed walk of length
`primExponent D` from `u` to `v`. -/
theorem isStepPrey_primExponent_of_isPrimitiveDigraph [Finite V] {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) (u v : V) : IsStepPrey D (primExponent D) u v := by
  classical
  have hex := exists_forall_isStepPrey_of_isPrimitiveDigraph hprim
  rw [primExponent_def]; split_ifs; exact (Nat.find_spec hex).2 u v

/-- Minimality characterization of `primExponent D = t` on a finite primitive digraph. -/
theorem primExponent_eq_iff_of_isPrimitiveDigraph [Finite V] {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) {t : ℕ} :
    primExponent D = t ↔
      (1 ≤ t ∧ ∀ u v : V, IsStepPrey D t u v) ∧
        ∀ t' < t, 1 ≤ t' → ¬ ∀ u v : V, IsStepPrey D t' u v := by
  classical
  have hex := exists_forall_isStepPrey_of_isPrimitiveDigraph hprim
  rw [primExponent_def]; split_ifs; rw [Nat.find_eq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  simp only [not_and]

/-- In a finite primitive digraph `D`, for every `m ≥ primExponent D` and every `u, v : V`, there
is a directed walk from `u` to `v` of length `m`. -/
theorem isStepPrey_of_primExponent_le [Finite V] {D : Digraph V} (hprim : IsPrimitiveDigraph D)
    {m : ℕ} (hm : primExponent D ≤ m) (u v : V) : IsStepPrey D m u v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing u with
  | zero => simpa using isStepPrey_primExponent_of_isPrimitiveDigraph hprim u v
  | succ d ih =>
    have hns := forall_not_isSink_of_isPrimitiveDigraph hprim u
    rw [Digraph.isSink_iff] at hns; push Not at hns
    obtain ⟨w, huw⟩ := hns
    rw [← Nat.add_assoc]
    exact isStepPrey_succ_iff.mpr ⟨w, huw, ih w (Nat.le_add_right _ d)⟩

private lemma isStepPrey_reverse_iff (D : Digraph V) (m : ℕ) (u v : V) :
    IsStepPrey D.reverse m u v ↔ IsStepPrey D m v u := by
  have hfwd : ∀ (E : Digraph V) (k : ℕ) (x y : V),
      IsStepPrey E k x y → IsStepPrey E.reverse k y x := fun E k ↦ by
    induction k with
    | zero => intro x y h; rw [isStepPrey_zero_iff] at h ⊢; exact h.symm
    | succ k ih =>
      intro x y h; obtain ⟨z, hxz, hzy⟩ := isStepPrey_succ_right_iff.mp h
      exact isStepPrey_succ_iff.mpr ⟨z, (Digraph.reverse_adj E y z).mpr hzy, ih x z hxz⟩
  exact ⟨fun h ↦ by simpa using hfwd D.reverse m u v h, hfwd D m v u⟩

/-- Arc reversal preserves `primExponent`. -/
@[simp]
theorem primExponent_reverse (D : Digraph V) :
    primExponent D.reverse = primExponent D := by
  classical
  have hiff : ∀ t : ℕ, (∀ u v : V, IsStepPrey D.reverse t u v) ↔
      (∀ u v : V, IsStepPrey D t u v) := fun t ↦ by
    simp_rw [isStepPrey_reverse_iff]; exact forall_comm
  simp_rw [primExponent_def, hiff]

private lemma isStepPrey_map_iso {G₁ : Digraph V} {G₂ : Digraph W} (ψ : G₁.Iso G₂)
    (t : ℕ) (a b : V) (h : IsStepPrey G₁ t a b) : IsStepPrey G₂ t (ψ a) (ψ b) := by
  obtain ⟨p, hp⟩ := h; let f : G₁.Hom G₂ := ψ.toRelEmbedding.toRelHom
  exact ⟨f.mapArrowWalk p, (f.length_mapArrowWalk p).trans hp⟩

/-- Digraph isomorphisms preserve `primExponent`. -/
theorem Iso.primExponent_eq {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : primExponent E = primExponent D := by
  classical
  have hstep : ∀ (t : ℕ) (u v : V), IsStepPrey E t (φ u) (φ v) ↔ IsStepPrey D t u v :=
    fun t u v ↦ ⟨fun h ↦ by simpa using isStepPrey_map_iso φ.symm t (φ u) (φ v) h,
      isStepPrey_map_iso φ t u v⟩
  have hiff : ∀ t : ℕ, (∀ x y : W, IsStepPrey E t x y) ↔ (∀ u v : V, IsStepPrey D t u v) :=
    fun t ↦ ⟨fun h u v ↦ (hstep t u v).mp (h (φ u) (φ v)), fun h x y ↦ by
      obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
      exact (hstep t u v).mpr (h u v)⟩
  simp_rw [primExponent_def, hiff]

end PrimitiveDigraphs

/-! ### Competition Index and Period of Primitive Digraphs -/

section PrimitiveCompetition

variable {V : Type*} [Finite V]

/-- For any finite primitive digraph `D` and every integer `m ≥ primExponent D`, the `m`-step
competition graph `stepCompetitionGraph D m` is the complete graph `⊤`. -/
theorem stepCompetitionGraph_eq_top_of_isPrimitiveDigraph {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) {m : ℕ} (hm : primExponent D ≤ m) :
    stepCompetitionGraph D m = ⊤ := by
  ext u v; rw [stepCompetitionGraph_adj, SimpleGraph.top_adj]
  exact ⟨And.left, fun hne ↦ ⟨hne, u,
    isStepPrey_of_primExponent_le hprim hm u u, isStepPrey_of_primExponent_le hprim hm v u⟩⟩

/-- The competition index of any finite primitive digraph is at most its exponent:
`cindex D ≤ primExponent D`. -/
theorem cindex_le_primExponent_of_isPrimitiveDigraph {D : Digraph V}
    (hprim : IsPrimitiveDigraph D) : cindex D ≤ primExponent D :=
  cindex_le_of_eventually_const (one_le_primExponent_of_isPrimitiveDigraph hprim) fun _ hm ↦
    stepCompetitionGraph_eq_top_of_isPrimitiveDigraph hprim hm

/-- Every finite primitive digraph has competition period `1`. -/
theorem cperiod_eq_one_of_isPrimitiveDigraph {D : Digraph V} (hprim : IsPrimitiveDigraph D) :
    cperiod D = 1 :=
  cperiod_eq_one_of_forall_not_isSink (forall_not_isSink_of_isPrimitiveDigraph hprim)

/-- Combined competition-graph theorem for finite primitive digraphs:
(i) `stepCompetitionGraph D m = ⊤` for all `m ≥ primExponent D`;
(ii) `cindex D ≤ primExponent D`; and
(iii) `cperiod D = 1`. -/
theorem primitive_digraph_competition_properties {D : Digraph V} (hprim : IsPrimitiveDigraph D) :
    (∀ m ≥ primExponent D, stepCompetitionGraph D m = ⊤) ∧
      cindex D ≤ primExponent D ∧ cperiod D = 1 :=
  ⟨fun _ hm ↦ stepCompetitionGraph_eq_top_of_isPrimitiveDigraph hprim hm,
    cindex_le_primExponent_of_isPrimitiveDigraph hprim,
    cperiod_eq_one_of_isPrimitiveDigraph hprim⟩

end PrimitiveCompetition

/-! ### Frobenius Numbers for $\{3, 4, \ldots, k\}$ -/

section FrobeniusBounds

/-- The Frobenius number of `{3, 4}` is `5` ($F(3, 4) = 5$). -/
theorem frobeniusNumber_three_four : FrobeniusNumber 5 ({3, 4} : Set ℕ) := by
  simpa using frobeniusNumber_pair (m := 3) (n := 4) (by decide) (by decide) (by decide)

/-- For every integer `k ≥ 5`, the Frobenius number of `{m : ℕ | 3 ≤ m ∧ m ≤ k}` is `2`
($F(3, 4, \ldots, k) = 2$). -/
theorem frobeniusNumber_three_to_k {k : ℕ} (hk : 5 ≤ k) :
    FrobeniusNumber 2 {m : ℕ | 3 ≤ m ∧ m ≤ k} := by
  rw [frobeniusNumber_iff]; refine ⟨?_, fun t ht ↦ ?_⟩
  · intro h2
    have hge : ∀ n ∈ AddSubmonoid.closure {m : ℕ | 3 ≤ m ∧ m ≤ k}, n = 0 ∨ 3 ≤ n := fun n hn ↦
      AddSubmonoid.closure_induction (fun m hm ↦ .inr hm.1) (.inl rfl)
        (fun a b _ _ ha hb ↦ by omega) hn
    rcases hge 2 h2 with h | h <;> omega
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = d + 3 := ⟨t - 3, by omega⟩
    clear ht
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases d with _ | _ | _ | d'
      · exact AddSubmonoid.subset_closure ⟨le_rfl, by omega⟩
      · exact AddSubmonoid.subset_closure ⟨by omega, by omega⟩
      · exact AddSubmonoid.subset_closure ⟨by omega, hk⟩
      · exact add_mem (ih d' (by omega)) (AddSubmonoid.subset_closure ⟨le_rfl, by omega⟩)

/-- Unified Frobenius number formula for `{3, 4, ..., k}` when `4 ≤ k`: equal to `5` when `k = 4`
and `2` when `k ≥ 5`. -/
theorem frobeniusNumber_three_to_k_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    FrobeniusNumber (if k = 4 then 5 else 2) {m : ℕ | 3 ≤ m ∧ m ≤ k} := by
  by_cases hk4 : k = 4
  · subst hk4
    have hset : {m : ℕ | 3 ≤ m ∧ m ≤ 4} = ({3, 4} : Set ℕ) := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    simpa [hset] using frobeniusNumber_three_four
  · simp only [hk4, ↓reduceIte]; exact frobeniusNumber_three_to_k (by omega)

end FrobeniusBounds

/-! ### Primitivity, Exponent, and Competition Index Bounds for Longest Cycle Length $k$ -/

section LongestCycleBounds

variable {V : Type*}

/-- Every finite strongly connected `k`-partite tournament with `4 ≤ k` is a primitive digraph. -/
theorem isPrimitiveDigraph_of_isMultipartiteTournament_of_isStronglyConnected [Finite V]
    {ι : Type*} {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hstrong : D.IsStronglyConnected) (hk : 4 ≤ Nat.card ι) : IsPrimitiveDigraph D := by
  refine ⟨hstrong, ?_⟩
  obtain ⟨v₃, c₃, hc₃, hlen₃⟩ :=
    exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected hmp hstrong
      (m := 3) le_rfl (by omega)
  obtain ⟨v₄, c₄, hc₄, hlen₄⟩ :=
    exists_isCycle_of_isMultipartiteTournament_of_isStronglyConnected hmp hstrong
      (m := 4) (by decide) hk
  apply Nat.dvd_one.mp
  have h3_dvd : Nat.setGcd {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ l = c.length} ∣ 3 :=
    Nat.setGcd_dvd_of_mem ⟨v₃, c₃, hc₃, hlen₃.symm⟩
  have h4_dvd : Nat.setGcd {l : ℕ | ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ l = c.length} ∣ 4 :=
    Nat.setGcd_dvd_of_mem ⟨v₄, c₄, hc₄, hlen₄.symm⟩
  exact (Nat.dvd_add_right h3_dvd).mp (by simpa using h4_dvd)

/-- Exponent bound for strongly connected `k`-partite tournaments (`4 ≤ k ≤ |V|`) whose longest
directed cycle has length `k`:
`primExponent D ≤ (if Nat.card ι = 4 then 5 else 2) + Fintype.card V`. -/
theorem primExponent_le_of_longest_cycle_eq_card [Fintype V] {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hstrong : D.IsStronglyConnected)
    (hk : 4 ≤ Nat.card ι)
    (hmax : ∀ (w : V) (c : TauCeti.ArrowWalk D.AdjHom w w), c.IsCycle → c.length ≤ Nat.card ι) :
    primExponent D ≤ (if Nat.card ι = 4 then 5 else 2) + Fintype.card V := by
  set F := if Nat.card ι = 4 then 5 else 2
  have hF2 : 2 ≤ F := by dsimp [F]; split_ifs <;> omega
  have hF_gt := (frobeniusNumber_iff.mp (frobeniusNumber_three_to_k_of_four_le hk)).2
  refine primExponent_le_of_forall_isStepPrey (by omega) fun u v ↦ ?_
  obtain ⟨p₀, hp₀⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top
    (D.edist_ne_top_iff_reflTransGen.mpr (hstrong.reflTransGen u v))
  obtain ⟨p, hp_path, _⟩ := D.edist_le_iff_exists_isPath.mp hp₀.symm.le
  have hplen : p.length ≤ Fintype.card V - 1 := length_isPath_le_card_sub_one hp_path
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hmp.nonempty
  set rem := F + Fintype.card V - p.length
  have hrem_mem := hF_gt rem (by omega)
  have hclosed_u : ∀ n ∈ AddSubmonoid.closure {m : ℕ | 3 ≤ m ∧ m ≤ Nat.card ι},
      IsStepPrey D n u u := fun n hn ↦ by
    induction hn using AddSubmonoid.closure_induction with
    | mem m hm =>
      obtain ⟨c, _, hclen⟩ := exists_isCycle_at_vertex_of_longest_cycle_eq_card hmp hstrong
        (by omega) hmax u hm.1 hm.2
      exact ⟨c, hclen⟩
    | zero => exact isStepPrey_zero_iff.mpr rfl
    | add a b _ _ ha hb => exact isStepPrey_add_iff.mpr ⟨u, ha, hb⟩
  rw [show F + Fintype.card V = rem + p.length by omega]
  exact isStepPrey_add_iff.mpr ⟨u, hclosed_u rem hrem_mem, ⟨p, rfl⟩⟩

/-- Competition-index bound for a finite strongly connected `k`-partite tournament (`4 ≤ k`) whose
longest directed cycle has length `k`:
`cindex D ≤ (if Nat.card ι = 4 then 5 else 2) + Nat.card V`. -/
theorem cindex_le_of_longest_cycle_eq_card [Finite V] {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hstrong : D.IsStronglyConnected)
    (hk : 4 ≤ Nat.card ι)
    (hmax : ∀ (w : V) (c : TauCeti.ArrowWalk D.AdjHom w w), c.IsCycle → c.length ≤ Nat.card ι) :
    cindex D ≤ (if Nat.card ι = 4 then 5 else 2) + Nat.card V := by
  cases nonempty_fintype V
  have hprim := isPrimitiveDigraph_of_isMultipartiteTournament_of_isStronglyConnected hmp hstrong hk
  calc cindex D ≤ primExponent D := cindex_le_primExponent_of_isPrimitiveDigraph hprim
    _ ≤ (if Nat.card ι = 4 then 5 else 2) + Fintype.card V :=
      primExponent_le_of_longest_cycle_eq_card hmp hstrong hk hmax
    _ = (if Nat.card ι = 4 then 5 else 2) + Nat.card V := by
      rw [Nat.card_eq_fintype_card (α := V)]

/-- `Fintype` specialization of `cindex_le_of_longest_cycle_eq_card`. -/
theorem cindex_le_of_longest_cycle_eq_fintype_card [Fintype V] {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hstrong : D.IsStronglyConnected)
    (hk : 4 ≤ Nat.card ι)
    (hmax : ∀ (w : V) (c : TauCeti.ArrowWalk D.AdjHom w w), c.IsCycle → c.length ≤ Nat.card ι) :
    cindex D ≤ (if Nat.card ι = 4 then 5 else 2) + Fintype.card V := by
  simpa [Nat.card_eq_fintype_card (α := V)] using
    cindex_le_of_longest_cycle_eq_card hmp hstrong hk hmax

/-! ### Non-Vacuity Witness for Longest Cycle Length $k$ -/

/-- A concrete `5`-vertex `4`-partite tournament (`0, 4` in part `0`; `1, 2, 3` in parts `1, 2, 3`)
in which `1` is the unique in-neighbor of both `0` and `4`, preventing any `5`-cycle while
remaining strongly connected (`0 → 3 → 2 → 1 → 0`, `3 → 2 → 1 → 4 → 3`). -/
def twinFourCycleDigraph : Digraph (Fin 5) where
  Adj u v :=
    ((u = 0 ∨ u = 4) ∧ (v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
    (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2))

/-- Definitional unfolding of `twinFourCycleDigraph`. -/
lemma twinFourCycleDigraph_def :
    twinFourCycleDigraph =
      { Adj := fun u v ↦
          ((u = 0 ∨ u = 4) ∧ (v = 2 ∨ v = 3)) ∨
          (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
          (u = 2 ∧ v = 1) ∨
          (u = 3 ∧ (v = 1 ∨ v = 2)) } := rfl

/-- Adjacency characterization for `twinFourCycleDigraph`. -/
@[simp, grind =]
theorem twinFourCycleDigraph_adj (u v : Fin 5) :
    twinFourCycleDigraph.Adj u v ↔
      ((u = 0 ∨ u = 4) ∧ (v = 2 ∨ v = 3)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
      (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ (v = 1 ∨ v = 2)) := .rfl

/-- Concrete `5`-vertex `4`-partite tournament witness whose longest directed cycle has length `4`,
showing joint non-vacuity of `primExponent_le_of_longest_cycle_eq_card` and
`cindex_le_of_longest_cycle_eq_card` (yielding `primExponent ≤ 10` and `cindex ≤ 10`). -/
theorem exists_fin_five_four_partite_longest_cycle_four :
    let part : Fin 5 → Fin 4 := fun i ↦ if h : i.val < 4 then ⟨i.val, h⟩ else 0
    twinFourCycleDigraph.IsMultipartiteTournament part ∧
      twinFourCycleDigraph.IsStronglyConnected ∧
      (∀ (w : Fin 5) (c : TauCeti.ArrowWalk twinFourCycleDigraph.AdjHom w w),
        c.IsCycle → c.length ≤ Nat.card (Fin 4)) ∧
      cindex twinFourCycleDigraph ≤ 5 + 5 := by
  intro part
  have hmp : twinFourCycleDigraph.IsMultipartiteTournament part := by
    refine ⟨?_, ?_, ?_, inferInstance⟩
    · intro u v huv hvu; fin_cases u <;> fin_cases v <;> simp at huv hvu
    · intro u v; fin_cases u <;> fin_cases v <;> simp [part]
    · intro i; fin_cases i
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hstrong : twinFourCycleDigraph.IsStronglyConnected := by
    have h03 : twinFourCycleDigraph.Adj 0 3 := by simp
    have h32 : twinFourCycleDigraph.Adj 3 2 := by simp
    have h21 : twinFourCycleDigraph.Adj 2 1 := by simp
    have h10 : twinFourCycleDigraph.Adj 1 0 := by simp
    have h14 : twinFourCycleDigraph.Adj 1 4 := by simp
    have h43 : twinFourCycleDigraph.Adj 4 3 := by simp
    have h0_all : ∀ v : Fin 5, ReflTransGen twinFourCycleDigraph.Adj 0 v := fun v ↦ by
      fin_cases v
      · exact .refl
      · exact ((ReflTransGen.single h03).tail h32).tail h21
      · exact (ReflTransGen.single h03).tail h32
      · exact ReflTransGen.single h03
      · exact (((ReflTransGen.single h03).tail h32).tail h21).tail h14
    have hall_0 : ∀ u : Fin 5, ReflTransGen twinFourCycleDigraph.Adj u 0 := fun u ↦ by
      fin_cases u
      · exact .refl
      · exact ReflTransGen.single h10
      · exact (ReflTransGen.single h21).tail h10
      · exact ((ReflTransGen.single h32).tail h21).tail h10
      · exact (((ReflTransGen.single h43).tail h32).tail h21).tail h10
    exact fun u v ↦ (hall_0 u).trans (h0_all v)
  have hmax : ∀ (w : Fin 5) (c : TauCeti.ArrowWalk twinFourCycleDigraph.AdjHom w w),
      c.IsCycle → c.length ≤ Nat.card (Fin 4) := by
    intro w c hc; rw [Nat.card_fin]; by_contra hlt
    obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle
      ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1).mp ⟨w, c, hc, rfl⟩
    have hle5 : c.length ≤ 5 := by
      have hvl : c.vertices.length = c.length + 1 :=
        @Quiver.Path.vertices_length (Fin 5) ⟨twinFourCycleDigraph.AdjHom⟩ w w c
      calc c.length = c.vertices.tail.length := by rw [List.length_tail, hvl]; omega
        _ = #c.vertices.tail.toFinset :=
          (List.toFinset_card_of_nodup ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2).symm
        _ ≤ #(Finset.univ : Finset (Fin 5)) := Finset.card_le_univ _
        _ = 5 := Finset.card_fin 5
    let C5 := castIndexedCycle (by omega : c.length = 5) C
    have hsurj : Surjective C5.vertex :=
      (Fintype.bijective_iff_injective_and_card C5.vertex).mpr ⟨C5.injective, by simp⟩ |>.2
    obtain ⟨i0, hi0⟩ := hsurj 0; obtain ⟨i4, hi4⟩ := hsurj 4
    let p0 : Fin 5 := ⟨(i0.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
    let p4 : Fin 5 := ⟨(i4.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
    have hadj0 : twinFourCycleDigraph.Adj (C5.vertex p0) 0 := by
      have hsucc : (⟨(p0.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i0 := Fin.ext (by
        dsimp [p0]; have := i0.isLt; rw [Nat.mod_add_mod,
          show i0.val + 4 + 1 = i0.val + 5 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this])
      simpa [hsucc, hi0] using C5.adj_step p0
    have hadj4 : twinFourCycleDigraph.Adj (C5.vertex p4) 4 := by
      have hsucc : (⟨(p4.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i4 := Fin.ext (by
        dsimp [p4]; have := i4.isLt; rw [Nat.mod_add_mod,
          show i4.val + 4 + 1 = i4.val + 5 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this])
      simpa [hsucc, hi4] using C5.adj_step p4
    have hp0_eq : C5.vertex p0 = 1 := by
      rcases hadj0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
    have hp4_eq : C5.vertex p4 = 1 := by
      rcases hadj4 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
    have hi_eq : i0 = i4 := Fin.ext (by
      have hpv : (i0.val + 4) % 5 = (i4.val + 4) % 5 :=
        congrArg Fin.val (C5.injective (hp0_eq.trans hp4_eq.symm))
      have := i0.isLt; have := i4.isLt; omega)
    exact absurd (hi0.symm.trans (hi_eq ▸ hi4)) (by decide)
  exact ⟨hmp, hstrong, hmax, by
    have := cindex_le_of_longest_cycle_eq_card hmp hstrong (by rw [Nat.card_fin]) hmax
    simpa [Nat.card_fin] using this⟩

end LongestCycleBounds

end Papers.arxiv_2012_08147
