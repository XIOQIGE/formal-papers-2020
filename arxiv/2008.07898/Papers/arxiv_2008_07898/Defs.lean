module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.StructuralDecomposition.ModularWidth
public import PaperLib.Combinatorics.SimpleGraph.MaxLeafNumber
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Shared Definitions and Preliminaries for MESP (arXiv:2008.07898)

This module defines the Minimum Eccentricity Shortest Path (MESP) problem and the structural graph
parameters studied in Kučera–Suchý (arXiv:2008.07898, Section 2), reusing canonical carriers from
`Mathlib`, `PaperLib`, and `CslibFrontier`, and proves the two preliminary lemmas:
- Lemma 1 (`alg:modulator-to-disjoint-paths`, `main.tex:289–310`): branching characterization and
  `O(4^c (n + m))` recurrence bound for finding a modulator to disjoint paths.
- Lemma 2 (`th:unique-permutation`, `main.tex:330–351`): uniqueness and distance-sum
  characterization of the vertex ordering of a set `S` along a shortest path starting at `s`,
  along with core shortest-path distance helpers such as `dist_pos_of_reachable_ne`.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### 1. Shortest Paths, Set Distance, Eccentricity, and MESP -/

section MESPDefs

variable {V : Type*} (G : SimpleGraph V)

/-- A walk `p : G.Walk u v` is a *shortest path* if its length equals `G.dist u v` (in particular,
any shortest walk is automatically a simple path, `IsShortestPath.isPath`). -/
def IsShortestPath {u v : V} (p : G.Walk u v) : Prop :=
  p.length = G.dist u v

/-- Equivalence unfolding `IsShortestPath`. -/
theorem isShortestPath_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v} :
    IsShortestPath G p ↔ p.length = G.dist u v := by
  rfl

/-- Every shortest walk is a simple path (no repeated vertices). -/
theorem IsShortestPath.isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) : p.IsPath := by
  classical
  rw [Walk.isPath_def]
  by_contra hnd
  have hlt : p.bypass.length < p.length := by
    have hle := p.length_bypass_le_length
    have hne : p.bypass.length ≠ p.length := fun heq => by
      have hsup : p.bypass.support.length = p.support.length := by
        simp [Walk.length_support, heq]
      have hsub := p.support_bypass_sublist_support
      exact hnd ((hsub.eq_of_length hsup) ▸ p.bypass_isPath.support_nodup)
    omega
  have hdist : G.dist u v ≤ p.bypass.length := G.dist_le p.bypass
  rw [isShortestPath_iff] at hp
  omega

/-- Every shortest walk has length at most any walk with the same endpoints. -/
theorem IsShortestPath.length_le {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) (q : G.Walk u v) : p.length ≤ q.length := by
  rw [isShortestPath_iff.mp hp]
  exact G.dist_le q

/-- If a walk `p` is shortest, then `G.edist u v = p.length`. -/
theorem IsShortestPath.edist_eq {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) : G.edist u v = p.length :=
  (SimpleGraph.Reachable.coe_dist_eq_edist ⟨p⟩).symm.trans
    (congrArg Nat.cast (isShortestPath_iff.mp hp).symm)

/-- Any prefix `p.takeUntil x hx` of a shortest path is a shortest path. -/
theorem IsShortestPath.takeUntil {G : SimpleGraph V} [DecidableEq V] {u v x : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) (hx : x ∈ p.support) : IsShortestPath G (p.takeUntil x hx) := by
  rw [isShortestPath_iff]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨q, hq⟩ := (p.takeUntil x hx).reachable.exists_walk_length_eq_dist
    have hlt : (q.append (p.dropUntil x hx)).length < p.length := by
      rw [Walk.length_append, hq]
      have hspec := congrArg Walk.length (p.take_spec hx)
      rw [Walk.length_append] at hspec
      omega
    exact not_lt.mpr (hp.length_le (q.append (p.dropUntil x hx))) hlt
  · exact G.dist_le _

/-- Any suffix `p.dropUntil x hx` of a shortest path is a shortest path. -/
theorem IsShortestPath.dropUntil {G : SimpleGraph V} [DecidableEq V] {u v x : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) (hx : x ∈ p.support) : IsShortestPath G (p.dropUntil x hx) := by
  rw [isShortestPath_iff]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨q, hq⟩ := (p.dropUntil x hx).reachable.exists_walk_length_eq_dist
    have hlt : ((p.takeUntil x hx).append q).length < p.length := by
      rw [Walk.length_append, hq]
      have hspec := congrArg Walk.length (p.take_spec hx)
      rw [Walk.length_append] at hspec
      omega
    exact not_lt.mpr (hp.length_le ((p.takeUntil x hx).append q)) hlt
  · exact G.dist_le _

/-- Reversing a shortest path yields a shortest path. -/
theorem IsShortestPath.reverse {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) : IsShortestPath G p.reverse := by
  rw [isShortestPath_iff, Walk.length_reverse, dist_comm, isShortestPath_iff.mp hp]

/-- Every walk's support starts with its start vertex followed by its tail. -/
theorem walk_support_eq_cons {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

/-- Any walk of length `0` has equal endpoints. -/
theorem walk_eq_of_length_zero {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (h : p.length = 0) : u = v := by
  cases p <;> simp_all

/-- Distinct reachable vertices have strictly positive distance. -/
theorem dist_pos_of_reachable_ne {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v)
    (hne : u ≠ v) : 0 < G.dist u v :=
  Nat.pos_of_ne_zero (fun h0 => hne (hr.dist_eq_zero_iff.mp h0))

/-- Along a shortest path `p` from `u` to `v`, `G.dist u (p.getVert i) = i` for `i ≤ p.length`. -/
theorem IsShortestPath.dist_getVert {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) {i : ℕ} (hi : i ≤ p.length) : G.dist u (p.getVert i) = i := by
  have hsplit : ∀ {a b : V} (q : G.Walk a b) (j : ℕ), j ≤ q.length →
      ∃ (q₁ : G.Walk a (q.getVert j)) (q₂ : G.Walk (q.getVert j) b),
        q₁.length = j ∧ q₂.length = q.length - j := by
    intro a b q; induction q with
    | nil =>
      intro j hj; obtain rfl : j = 0 := by simpa using hj
      exact ⟨Walk.nil, Walk.nil, rfl, rfl⟩
    | @cons x y z hxy q ih =>
      intro j hj
      cases j with
      | zero => exact ⟨Walk.nil, Walk.cons hxy q, rfl, rfl⟩
      | succ j =>
        obtain ⟨q₁, q₂, h1, h2⟩ := ih j (by simpa using hj)
        exact ⟨Walk.cons hxy q₁, q₂, by simp [h1], by simp [h2, Nat.succ_sub_succ]⟩
  obtain ⟨q₁, q₂, hq1, hq2⟩ := hsplit p i hi
  have h1 : G.dist u (p.getVert i) ≤ i := (G.dist_le q₁).trans_eq hq1
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := (G.dist_le q₂).trans_eq hq2
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    SimpleGraph.Reachable.dist_triangle_left q₁.reachable v
  rw [← isShortestPath_iff.mp hp] at htri
  omega

/-- Two vertices on the same shortest path from `u` at equal distance from `u` are equal. -/
theorem eq_of_mem_support_shortest_of_dist_eq {G : SimpleGraph V} {u v x y : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) (hx : x ∈ p.support) (hy : y ∈ p.support)
    (h : G.dist u x = G.dist u y) : x = y := by
  obtain ⟨i, hix, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, hjy, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hdi := hp.dist_getVert hi
  have hdj := hp.dist_getVert hj
  rw [hix] at hdi; rw [hjy] at hdj
  have hij : i = j := by omega
  rw [← hix, ← hjy, hij]

private lemma mem_takeUntil_of_sublist_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v a b : V} {p : G.Walk u v} (hnd : p.support.Nodup) (hb : b ∈ p.support)
    (hsub : [a, b].Sublist p.support) : a ∈ (p.takeUntil b hb).support := by
  induction p with
  | nil => simp at hsub
  | @cons x y z hxy q ih =>
    simp only [Walk.support_cons] at hnd hsub
    obtain ⟨hxq, hqnd⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ hsub' =>
      have hbq : b ∈ q.support := hsub'.subset (by simp)
      have hxb : x ≠ b := fun heq => hxq (heq ▸ hbq)
      rw [Walk.takeUntil_cons hbq hxb]
      exact List.mem_cons_of_mem x (ih hqnd hbq hsub')
    | cons_cons _ _ =>
      exact Walk.start_mem_support _

/-- Along a shortest path `p` from `u` to `v`, any two vertices `a, b` with `a` before `b`
satisfy `G.dist u a + G.dist a b = G.dist u b`. -/
theorem IsShortestPath.dist_add_dist_of_sublist_pair {G : SimpleGraph V} {u v a b : V}
    {p : G.Walk u v} (hp : IsShortestPath G p) (hsub : [a, b].Sublist p.support) :
    G.dist u a + G.dist a b = G.dist u b := by
  classical
  have hb : b ∈ p.support := hsub.subset (by simp)
  have htb : IsShortestPath G (p.takeUntil b hb) := hp.takeUntil hb
  have ha_in_tb : a ∈ (p.takeUntil b hb).support :=
    mem_takeUntil_of_sublist_pair hp.isPath.support_nodup hb hsub
  have h1 := congrArg Walk.length ((p.takeUntil b hb).take_spec ha_in_tb)
  rw [Walk.length_append] at h1
  have hta := htb.takeUntil ha_in_tb
  have hda := htb.dropUntil ha_in_tb
  rw [isShortestPath_iff.mp htb, isShortestPath_iff.mp hta, isShortestPath_iff.mp hda] at h1
  exact h1

/-- Extended distance `edistSet G u S : ℕ∞` from vertex `u` to vertex set `S` (equal to `⊤` when
`S` is empty or unreachable from `u`). -/
noncomputable def edistSet (u : V) (S : Set V) : ℕ∞ :=
  ⨅ s ∈ S, G.edist u s

/-- Empty set has infinite extended distance from every vertex. -/
@[simp]
theorem edistSet_empty (u : V) : edistSet G u ∅ = ⊤ := by
  simp [edistSet]

/-- Unfolding equation for `edistSet`. -/
theorem edistSet_eq_iInf (u : V) (S : Set V) : edistSet G u S = ⨅ s ∈ S, G.edist u s := by
  rfl

/-- Extended eccentricity `eccentricitySet G S : ℕ∞` of a vertex set `S`. -/
noncomputable def eccentricitySet (S : Set V) : ℕ∞ :=
  ⨆ u : V, edistSet G u S

/-- Propositional eccentricity bound `HasEccentricityLe G S k`: every vertex `u` lies at extended
distance at most `k` from some vertex `s ∈ S`. -/
def HasEccentricityLe (S : Set V) (k : ℕ) : Prop :=
  ∀ u : V, ∃ s ∈ S, G.edist u s ≤ k

/-- Characterization of `HasEccentricityLe`. -/
theorem hasEccentricityLe_iff {G : SimpleGraph V} {S : Set V} {k : ℕ} :
    HasEccentricityLe G S k ↔ ∀ u : V, ∃ s ∈ S, G.edist u s ≤ k := by
  rfl

/-- `HasEccentricityLe` for finite sets `S` is equivalent to `eccentricitySet G S ≤ k`. -/
theorem hasEccentricityLe_iff_eccentricitySet_le {G : SimpleGraph V} {S : Set V} (hfin : S.Finite)
    {k : ℕ} : HasEccentricityLe G S k ↔ eccentricitySet G S ≤ k := by
  constructor
  · intro h
    refine iSup_le fun u => ?_
    obtain ⟨s, hs, hle⟩ := h u
    exact (biInf_le (fun s => G.edist u s) hs).trans hle
  · intro h u
    have hu : edistSet G u S ≤ k := (le_iSup (fun u => edistSet G u S) u).trans h
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs, hmin⟩ :=
        Finset.exists_min_image hfin.toFinset (fun s => G.edist u s) (by simpa using hne)
      have hs' : s ∈ S := hfin.mem_toFinset.mp hs
      have hmin' : edistSet G u S = G.edist u s :=
        le_antisymm (biInf_le (fun s => G.edist u s) hs')
          (le_iInf fun t => le_iInf fun ht => hmin t (hfin.mem_toFinset.mpr ht))
      exact ⟨s, hs', hmin' ▸ hu⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, edistSet_empty] at hu
      simp at hu

/-- The Minimum Eccentricity Shortest Path (MESP) decision property: there exists a shortest path
`p` in `G` whose vertex set has eccentricity at most `k`. -/
def HasMESP (k : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k

/-- Equivalence unfolding `HasMESP`. -/
theorem hasMESP_iff {G : SimpleGraph V} {k : ℕ} :
    HasMESP G k ↔
      ∃ (u v : V) (p : G.Walk u v),
        IsShortestPath G p ∧ HasEccentricityLe G {x | x ∈ p.support} k := by
  rfl

/-- `HasMESP` is monotone in `k`. -/
@[gcongr]
theorem HasMESP.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : HasMESP G k₁) (hk : k₁ ≤ k₂) :
    HasMESP G k₂ := by
  obtain ⟨u, v, p, hp, hecc⟩ := h
  exact ⟨u, v, p, hp, fun w => let ⟨s, hs, hd⟩ := hecc w; ⟨s, hs, hd.trans (by exact_mod_cast hk)⟩⟩

end MESPDefs

/-! ### 2. Structural Graph Parameters (§2 Preliminaries) -/

section Parameters

universe u

/-- A simple graph is a *cluster graph* if every connected component is a clique (equivalently,
adjacency is transitive up to equality, i.e., `P₃`-free). -/
def IsClusterGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c

/-- Characterization of `IsClusterGraph` by transitivity of adjacency up to equality. -/
theorem isClusterGraph_iff_adj_trans {V : Type*} {G : SimpleGraph V} :
    IsClusterGraph G ↔ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c :=
  Iff.rfl

/-- `U : Set V` is a *modulator* to a graph class `P` in `G` if `G.induce Uᶜ` belongs to `P`. -/
def IsModulator {V : Type u} (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (G : SimpleGraph V) (U : Set V) : Prop :=
  P (G.induce Uᶜ)

/-- Unfolding `IsModulator`. -/
theorem isModulator_iff {V : Type u} {P : ∀ {W : Type u}, SimpleGraph W → Prop}
    {G : SimpleGraph V} {U : Set V} :
    IsModulator P G U ↔ P (G.induce Uᶜ) :=
  Iff.rfl

/-- Minimum size of a finite modulator from `G` to graph class `P`. -/
noncomputable def distanceToClass {V : Type u} (G : SimpleGraph V)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsModulator P G (S : Set V)}

/-- Distance to cluster graph (cluster vertex deletion number). -/
noncomputable def clusterVertexDeletionNumber {V : Type u} (G : SimpleGraph V) : ℕ :=
  distanceToClass G IsClusterGraph

/-- Every finite graph admits a cluster modulator of size `clusterVertexDeletionNumber G`. -/
theorem exists_finset_isModulator_isClusterGraph {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsModulator IsClusterGraph G (S : Set V) ∧
      S.card = clusterVertexDeletionNumber G := by
  have := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧
    IsModulator IsClusterGraph G (S : Set V)}.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, ?_⟩
    intro a; exact (a.2 (Finset.mem_univ a.1)).elim
  obtain ⟨S, hSc, hSm⟩ := Nat.sInf_mem hne
  exact ⟨S, hSm, hSc⟩

/-- A simple graph is a *disjoint union of paths* (a linear forest) if it is acyclic and every
vertex has at most `2` neighbors (`encard ≤ 2`, guarding against infinite degree). -/
def IsDisjointPaths {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v : V, (G.neighborSet v).encard ≤ 2

/-- On a finite vertex type, `IsDisjointPaths G` is equivalent to acyclicity and `G.degree v ≤ 2`
for every vertex `v`. -/
theorem isDisjointPaths_iff_finite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsDisjointPaths G ↔ G.IsAcyclic ∧ ∀ v : V, G.degree v ≤ 2 := by
  simp only [IsDisjointPaths, ← G.card_neighborFinset_eq_degree]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have hcoe : (G.neighborFinset v : Set V) = G.neighborSet v := G.coe_neighborFinset v
  have henc : (G.neighborSet v).encard = ((G.neighborFinset v).card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hcoe]
  rw [henc]
  exact Nat.cast_le

/-- `IsDisjointPaths` is preserved under induced embeddings (`↪g`). -/
theorem isDisjointPaths_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsDisjointPaths G) (f : H ↪g G) : IsDisjointPaths H := by
  refine ⟨hG.1.embedding f, fun v => ?_⟩
  have hsub : f '' H.neighborSet v ⊆ G.neighborSet (f v) := by
    rintro _ ⟨w, hw, rfl⟩
    exact f.map_rel_iff.mpr hw
  calc (H.neighborSet v).encard
      = (f '' H.neighborSet v).encard := (f.injective.encard_image (H.neighborSet v)).symm
    _ ≤ (G.neighborSet (f v)).encard := Set.encard_le_encard hsub
    _ ≤ 2 := hG.2 (f v)

/-- Distance to disjoint paths, defined via `distanceToClass`. -/
noncomputable def distanceToDisjointPaths {V : Type u} (G : SimpleGraph V) : ℕ :=
  distanceToClass G IsDisjointPaths

/-- Every finite graph admits a disjoint-paths modulator of size `distanceToDisjointPaths G`. -/
theorem exists_finset_isModulator_isDisjointPaths {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsModulator IsDisjointPaths G (S : Set V) ∧
      S.card = distanceToDisjointPaths G := by
  have := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧
    IsModulator IsDisjointPaths G (S : Set V)}.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, ?_⟩
    refine ⟨?_, fun a => (a.2 (Finset.mem_univ a.1)).elim⟩
    intro a; exact (a.2 (Finset.mem_univ a.1)).elim
  obtain ⟨S, hSc, hSm⟩ := Nat.sInf_mem hne
  exact ⟨S, hSm, hSc⟩

end Parameters

/-! ### 3. Lemma 2 (`th:unique-permutation`, `main.tex:330–351`) -/

section UniquePermutation

variable {V : Type*} (G : SimpleGraph V)

/-- Every shortest path `p` from `s` has its support strictly sorted by `G.dist s`. -/
theorem IsShortestPath.support_pairwise_dist_lt {s t : V} {p : G.Walk s t}
    (hp : IsShortestPath G p) :
    p.support.Pairwise (fun a b => G.dist s a < G.dist s b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i ≤ p.length := by rw [Walk.length_support] at hi; omega
  have hj' : j ≤ p.length := by rw [Walk.length_support] at hj; omega
  rw [← Walk.getVert_eq_support_getElem p hi', ← Walk.getVert_eq_support_getElem p hj',
    hp.dist_getVert hi', hp.dist_getVert hj']
  exact hij

/-- **Lemma 2 (`th:unique-permutation`, uniqueness part, `main.tex:330–339`)**: for any graph `G`,
vertex set `S`, and start vertex `s`, any two duplicate-free lists `π₁, π₂` of the elements of `S`
appearing in order on shortest paths starting at `s` must be equal. -/
theorem unique_permutation_of_shortest_path {S : Set V} {s : V}
    {π₁ π₂ : List V} (hnd₁ : π₁.Nodup) (hnd₂ : π₂.Nodup)
    (hmem₁ : ∀ x, x ∈ π₁ ↔ x ∈ S) (hmem₂ : ∀ x, x ∈ π₂ ↔ x ∈ S)
    {t₁ t₂ : V} {p₁ : G.Walk s t₁} {p₂ : G.Walk s t₂}
    (hp₁ : IsShortestPath G p₁) (hp₂ : IsShortestPath G p₂)
    (hsub₁ : π₁.Sublist p₁.support) (hsub₂ : π₂.Sublist p₂.support) :
    π₁ = π₂ := by
  have hpw₁ := hp₁.support_pairwise_dist_lt.sublist hsub₁
  have hpw₂ := hp₂.support_pairwise_dist_lt.sublist hsub₂
  have hperm : π₁.Perm π₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x =>
    (hmem₁ x).trans (hmem₂ x).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hpw₁ hpw₂

private lemma sublist_pair_of_mem_zip_tail {α : Type*} {l : List α} {a b : α}
    (h : (a, b) ∈ l.zip l.tail) : [a, b].Sublist l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h1 | h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.nil_sublist ys))
      · exact List.Sublist.cons x (ih h2)

/-- Telescoping sum of pairwise distances along a sublist of a shortest path starting at `s`. -/
theorem dist_sum_of_sublist_shortest {s t : V} {p : G.Walk s t}
    (hp : IsShortestPath G p) :
    ∀ {π : List V} (hne : π ≠ []), π.Sublist p.support →
      G.dist s (π.head hne) + ((π.zip π.tail).map (fun pq => G.dist pq.1 pq.2)).sum =
        G.dist s (π.getLast hne) := by
  intro π hne hsub
  induction π with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have hne' : b :: ys ≠ [] := List.cons_ne_nil b ys
      have hsub' : (b :: ys).Sublist p.support := (List.sublist_cons_self a (b :: ys)).trans hsub
      have hpair : [a, b].Sublist p.support :=
        (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.nil_sublist ys))).trans hsub
      have hab : G.dist s a + G.dist a b = G.dist s b :=
        hp.dist_add_dist_of_sublist_pair hpair
      have hrec := ih hne' hsub'
      simp only [List.head_cons, List.tail_cons, List.zip_cons_cons, List.map_cons,
        List.sum_cons, List.getLast_cons hne'] at hrec ⊢
      omega

/-- Constructing a walk containing a duplicate-free list `π` in order whose length equals the
distance sum. -/
private lemma exists_walk_sublist_length_eq_dist_sum (hConn : G.Connected) :
    ∀ (s : V) (π : List V) (hne : π ≠ []) (_hnd : π.Nodup),
      ∃ (p : G.Walk s (π.getLast hne)),
        p.length = G.dist s (π.head hne) +
          ((π.zip π.tail).map (fun pq => G.dist pq.1 pq.2)).sum ∧
        π.Sublist p.support := by
  intro s π hne hnd
  induction π generalizing s with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    cases xs with
    | nil =>
      obtain ⟨p, hp⟩ := (hConn s a).exists_walk_length_eq_dist
      refine ⟨p, by simp [hp], ?_⟩
      simp
    | cons b ys =>
      have hne' : b :: ys ≠ [] := List.cons_ne_nil b ys
      have hnd' : (b :: ys).Nodup := (List.nodup_cons.mp hnd).2
      have hab : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
      obtain ⟨p₁, hp₁⟩ := (hConn s a).exists_walk_length_eq_dist
      obtain ⟨p₂, hp₂, hsub₂⟩ := ih a hne' hnd'
      refine ⟨p₁.append (p₂.copy rfl (List.getLast_cons hne').symm), ?_, ?_⟩
      · simp only [Walk.length_append, Walk.length_copy, hp₁, hp₂, List.head_cons,
          List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      · rw [Walk.support_append, Walk.support_copy]
        have ha_sub : [a].Sublist p₁.support :=
          List.singleton_sublist.mpr (Walk.end_mem_support p₁)
        have hsub_tail : (b :: ys).Sublist p₂.support.tail := by
          generalize (b :: ys).getLast hne' = w at p₂ hsub₂
          cases p₂ with
          | nil =>
            simp only [Walk.support_nil] at hsub₂
            cases hsub₂ with
            | cons _ h => exact (List.not_mem_nil (h.subset List.mem_cons_self)).elim
            | cons_cons _ _ => exact (hab rfl).elim
          | cons _ _ =>
            simp only [Walk.support_cons] at hsub₂ ⊢
            cases hsub₂ with
            | cons _ h => exact h
            | cons_cons _ _ => exact (hab rfl).elim
        simpa using ha_sub.append hsub_tail

/-- **Lemma 2 (`th:unique-permutation`, distance-sum characterization, `main.tex:348–350`)**:
for a connected graph `G`, start vertex `s`, and nonempty duplicate-free list `π = [π₁, ..., π_r]`,
there exists a shortest path starting at `s` containing `π` in order if and only if
`d_G(s, π₁) + ∑ d_G(π_i, π_{i+1}) = d_G(s, π_r)`. -/
theorem exists_shortest_path_sublist_iff_dist_sum (hConn : G.Connected) {s : V} {π : List V}
    (hne : π ≠ []) (hnd : π.Nodup) :
    (∃ (t : V) (p : G.Walk s t), IsShortestPath G p ∧ π.Sublist p.support) ↔
      G.dist s (π.head hne) +
        ((π.zip π.tail).map (fun pq => G.dist pq.1 pq.2)).sum =
        G.dist s (π.getLast hne) := by
  constructor
  · rintro ⟨t, p, hp, hsub⟩
    exact dist_sum_of_sublist_shortest G hp hne hsub
  · intro hsum
    obtain ⟨p, hlen, hsub⟩ := exists_walk_sublist_length_eq_dist_sum G hConn s π hne hnd
    exact ⟨π.getLast hne, p, by rw [isShortestPath_iff, hlen, hsum], hsub⟩

end UniquePermutation

/-! ### 4. Lemma 1 (`alg:modulator-to-disjoint-paths`, `main.tex:289–310`) -/

section ModulatorBranching

/-- **Binomial branching inequality (`main.tex:307`)**: for every `d ≥ 3`,
`Nat.choose d 2 ≤ 3 * 4 ^ (d - 3)`. -/
theorem choose_two_le_three_mul_four_pow (d : ℕ) (hd : 3 ≤ d) :
    Nat.choose d 2 ≤ 3 * 4 ^ (d - 3) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hk4
    · decide
    · have hrec : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      have hk_le : k ≤ 9 * 4 ^ (k - 3) := by
        have h4 : k ≤ 4 ^ (k - 2) := by
          have : ∀ m, 4 ≤ m → m ≤ 4 ^ (m - 2) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => decide
            | succ r hr ihr =>
              have hsub : r + 1 - 2 = (r - 2) + 1 := by omega
              rw [hsub, pow_succ]
              omega
          exact this k hk4
        have hsub : k - 2 = (k - 3) + 1 := by omega
        rw [hsub, pow_succ] at h4
        omega
      have hsub : k + 1 - 3 = (k - 3) + 1 := by omega
      rw [hrec, hsub, pow_succ]
      omega

/-- **Branching rule soundness (`main.tex:301–302`)**: if `u` has degree `d ≥ 3` in `G` and `C` is
a modulator to disjoint paths, then either `u ∈ C` or `C` contains a subset of `G.neighborFinset u`
of cardinality `d - 2`. -/
theorem modulator_disjointPaths_branch {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : IsDisjointPaths (G.induce (C : Set V)ᶜ)) {u : V} (hd : 3 ≤ G.degree u) :
    u ∈ C ∨ ∃ S : Finset V, S ⊆ G.neighborFinset u ∧ S.card = G.degree u - 2 ∧ S ⊆ C := by
  classical
  by_cases hu : u ∈ C
  · exact Or.inl hu
  · right
    have hdeg_ind : (G.induce (C : Set V)ᶜ).degree ⟨u, hu⟩ ≤ 2 :=
      (isDisjointPaths_iff_finite.mp hC).2 ⟨u, hu⟩
    let rem : Finset V := G.neighborFinset u \ C
    have hrem_le : rem.card ≤ 2 := by
      have hinj : rem.card ≤ ((G.induce (C : Set V)ᶜ).neighborFinset ⟨u, hu⟩).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v ∈ C then ⟨u, hu⟩ else ⟨v, hv⟩)
          (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ h => ?_)
        · obtain ⟨hvu, hvC⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
          simp only [hvC, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
          exact (mem_neighborFinset G u v).mp hvu
        · obtain ⟨_, hv₁C⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv₁)
          obtain ⟨_, hv₂C⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv₂)
          simp only [hv₁C, hv₂C, ↓reduceDIte, Subtype.mk.injEq] at h
          exact h
      rw [card_neighborFinset_eq_degree] at hinj
      omega
    let inter : Finset V := G.neighborFinset u ∩ C
    have hpart : inter.card + rem.card = G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_inter_add_card_sdiff (G.neighborFinset u) C
    have hge : G.degree u - 2 ≤ inter.card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
    exact ⟨S, hSsub.trans Finset.inter_subset_left, hScard, hSsub.trans Finset.inter_subset_right⟩

/-- **Branching recurrence bound (`main.tex:305–309`)**: any recurrence satisfying the degree-`d`
branching inequality for finding a modulator to disjoint paths of size at most `c` is bounded by
`2 * 4^c * w = O(4^c * (n + m))`. -/
theorem modulator_branching_recurrence_le {T : ℕ → ℕ} {w : ℕ}
    (h0 : T 0 ≤ w)
    (hstep : ∀ c ≥ 1, T c ≤ w + T (c - 1) ∨
      ∃ d ≥ 3, d - 2 ≤ c ∧ T c ≤ w + T (c - 1) + Nat.choose d 2 * T (c - (d - 2))) :
    ∀ c, T c ≤ (2 * 4 ^ c - 1) * w := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simpa using h0
    · rcases hstep c hc with h1 | ⟨d, hd3, hdc, hrec⟩
      · have ih1 := ih (c - 1) (by omega)
        have hpow : 4 ^ c = 4 * 4 ^ (c - 1) := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ, mul_comm]
        have hpos : 1 ≤ 4 ^ (c - 1) := Nat.one_le_pow _ _ (by decide)
        have hsub1 : (2 * 4 ^ (c - 1) - 1) * w + w = 2 * 4 ^ (c - 1) * w := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ 2 * 4 ^ (c - 1))
          nlinarith
        have hsub2 : (2 * 4 ^ c - 1) * w + w = 2 * 4 ^ c * w := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ 2 * 4 ^ c)
          nlinarith
        nlinarith
      · have ih1 := ih (c - 1) (by omega)
        have ih2 := ih (c - (d - 2)) (by omega)
        have hbin : Nat.choose d 2 ≤ 3 * 4 ^ (d - 3) := choose_two_le_three_mul_four_pow d hd3
        have hpow1 : 4 ^ (c - 1) * 4 = 4 ^ c := by
          rw [← pow_succ, show c - 1 + 1 = c by omega]
        have hpow2 : 4 ^ (d - 3) * 4 ^ (c - (d - 2)) = 4 ^ (c - 1) := by
          rw [← pow_add, show d - 3 + (c - (d - 2)) = c - 1 by omega]
        have hge3 : 3 ≤ Nat.choose d 2 := by
          have : Nat.choose 3 2 ≤ Nat.choose d 2 := Nat.choose_le_choose 2 hd3
          simpa using this
        have hpos2 : 1 ≤ 4 ^ (c - (d - 2)) := Nat.one_le_pow _ _ (by decide)
        have hpos1 : 1 ≤ 4 ^ (c - 1) := Nat.one_le_pow _ _ (by decide)
        have hpos0 : 1 ≤ 4 ^ c := Nat.one_le_pow _ _ (by decide)
        have hstep_main : w + (2 * 4 ^ (c - 1) - 1) * w +
            Nat.choose d 2 * ((2 * 4 ^ (c - (d - 2)) - 1) * w) ≤ (2 * 4 ^ c - 1) * w := by
          have ha : w + (2 * 4 ^ (c - 1) - 1) * w = 2 * 4 ^ (c - 1) * w := by
            calc w + (2 * 4 ^ (c - 1) - 1) * w
                = (1 + (2 * 4 ^ (c - 1) - 1)) * w := by rw [Nat.add_mul, Nat.one_mul]
              _ = 2 * 4 ^ (c - 1) * w := by rw [Nat.add_sub_cancel' (by omega)]
          have hb : (2 * 4 ^ (c - (d - 2)) - 1) * w ≤ 2 * 4 ^ (c - (d - 2)) * w :=
            Nat.mul_le_mul_right w (Nat.sub_le _ _)
          have hsub_ge : 1 ≤ Nat.choose d 2 * (2 * 4 ^ (c - (d - 2))) := by
            have := Nat.mul_le_mul hge3 (show 2 ≤ 2 * 4 ^ (c - (d - 2)) by omega)
            omega
          have hprod : Nat.choose d 2 * (2 * 4 ^ (c - (d - 2))) ≤ 6 * 4 ^ (c - 1) := by
            calc Nat.choose d 2 * (2 * 4 ^ (c - (d - 2)))
                ≤ (3 * 4 ^ (d - 3)) * (2 * 4 ^ (c - (d - 2))) :=
                  Nat.mul_le_mul_right _ hbin
              _ = 6 * (4 ^ (d - 3) * 4 ^ (c - (d - 2))) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (d - 3)) 2, ← Nat.mul_assoc]
              _ = 6 * 4 ^ (c - 1) := by rw [hpow2]
          have hle_c2 : 2 * 4 ^ (c - 1) + Nat.choose d 2 * (2 * 4 ^ (c - (d - 2)) - 1) ≤
              2 * 4 ^ c - 1 := by
            have h1 : Nat.choose d 2 * (2 * 4 ^ (c - (d - 2)) - 1) + Nat.choose d 2 =
                Nat.choose d 2 * (2 * 4 ^ (c - (d - 2))) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one,
                Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
            have h4c : 2 * 4 ^ c = 8 * 4 ^ (c - 1) := by rw [← hpow1]; omega
            omega
          calc w + (2 * 4 ^ (c - 1) - 1) * w +
                Nat.choose d 2 * ((2 * 4 ^ (c - (d - 2)) - 1) * w)
              = 2 * 4 ^ (c - 1) * w +
                (Nat.choose d 2 * (2 * 4 ^ (c - (d - 2)) - 1)) * w := by
                  rw [ha, ← Nat.mul_assoc]
            _ = (2 * 4 ^ (c - 1) + Nat.choose d 2 * (2 * 4 ^ (c - (d - 2)) - 1)) * w := by
                  rw [Nat.add_mul]
            _ ≤ (2 * 4 ^ c - 1) * w := Nat.mul_le_mul_right w hle_c2
        exact (hrec.trans (Nat.add_le_add (Nat.add_le_add_left ih1 w)
          (Nat.mul_le_mul_left _ ih2))).trans hstep_main

end ModulatorBranching

end Papers.arxiv_2008_07898
