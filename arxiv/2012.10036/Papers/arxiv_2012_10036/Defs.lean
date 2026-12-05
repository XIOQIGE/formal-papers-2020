module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-!
# Core Definitions and Observations for `arXiv:2012.10036`

Formalizes the foundational definitions and observations of Palash Dey, Suman Kalyan Maity,
Sourav Medya, and Arlei Silva, *Network Robustness via Global k-cores* (`arXiv:2012.10036`):

- **Definitions 1–3 (`main.tex:307-314`)**: $k$-core (`kCoreVerts`, `kCore`), vertex coreness
  `coreness` (`C(v, G)`), and degeneracy (reusing `SimpleGraph.degeneracy` from
  `PaperLib.Combinatorics.SimpleGraph.Degeneracy`), together with the equivalences
  `degeneracy_eq_sup_coreness` and `kCoreVerts_nonempty_iff_le_degeneracy`.
- **Definition 4 (`main.tex:336-337`)**: Total Minimization of Coreness via
  Vertex deletion (`TMCV`), both abstractly on `SimpleGraph V` (`affectedVertices`, `tmcvObj`,
  `tmcvOpt`) and as an encoded complexity problem (`TMCVInstance`, `TMCVDecisionInstance`, `TMCV`)
  on `Cslib.Complexity.Graph`, with polynomial-time executable coreness (`corenessList`,
  `tmcvObjList`) and `TMCV ∈ NP`.
- **Observations 2–3 (`main.tex:708-714`)**: single-node coreness monotonicity
  (`observation_2_coreness_unchanged`), single-node greedy pruning
  (`observation_3_single_node_pruning`), and a concrete 14-vertex counterexample
  (`observation_3_multi_node_counterexample`) showing that permanent pruning from `Γ` does not
  preserve the global multi-node optimum for budget `b ≥ 2`.
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Coreness, Degeneracy, and Vertex Deletion on `SimpleGraph` -/

section GraphCoreness

variable {V W : Type*}

/-- One step of parallel `k`-core peeling on a vertex finset `S`, retaining vertices with at least
`k` neighbors inside `S`. -/
def kCoreStep (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Finset V :=
  S.filter fun v => k ≤ #(S.filter (G.Adj v))

/-- Membership characterization of `kCoreStep`. -/
theorem mem_kCoreStep_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V}
    {v : V} : v ∈ kCoreStep G k S ↔ v ∈ S ∧ k ≤ #(S.filter (G.Adj v)) := by
  simp [kCoreStep]

/-- Every `k`-core peeling step produces a subset of `S`. -/
theorem kCoreStep_subset (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    kCoreStep G k S ⊆ S :=
  fun _ hv => (mem_kCoreStep_iff.mp hv).1

/-- `kCoreStep` is monotone with respect to subset inclusion. -/
theorem kCoreStep_mono (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : kCoreStep G k S ⊆ kCoreStep G k T := by
  intro v hv
  rcases mem_kCoreStep_iff.mp hv with ⟨hvS, hdeg⟩
  refine mem_kCoreStep_iff.mpr ⟨hST hvS, hdeg.trans ?_⟩
  exact Finset.card_le_card fun w hw => by
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hST hw.1, hw.2⟩

/-- A subset `S` is fixed by `kCoreStep G k` iff every vertex in `S` has at least `k`
neighbors inside `S`. -/
theorem kCoreStep_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    kCoreStep G k S = S ↔ ∀ v ∈ S, k ≤ #(S.filter (G.Adj v)) := by
  constructor
  · intro h v hv
    rw [← h] at hv
    exact (mem_kCoreStep_iff.mp hv).2
  · intro h
    ext v
    exact ⟨fun hv => (mem_kCoreStep_iff.mp hv).1, fun hv => mem_kCoreStep_iff.mpr ⟨hv, h v hv⟩⟩

private lemma card_kCoreStep_lt_of_ne {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} (hne : kCoreStep G k S ≠ S) : #(kCoreStep G k S) < #S :=
  Finset.card_lt_card ⟨kCoreStep_subset G k S, fun hsub =>
    hne (kCoreStep_eq_self_iff.mpr fun _ hv => (mem_kCoreStep_iff.mp (hsub hv)).2)⟩

private lemma iterate_kCoreStep_eq_of_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} {t₀ : ℕ} (hfix : kCoreStep G k ((kCoreStep G k)^[t₀] S) =
      (kCoreStep G k)^[t₀] S) :
    ∀ d : ℕ, (kCoreStep G k)^[t₀ + d] S = (kCoreStep G k)^[t₀] S
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', iterate_kCoreStep_eq_of_eq hfix d, hfix]

/-- **Vertex set of the `k`-core** (Definition 1, `main.tex:307-308`): obtained by iterating
`kCoreStep G k` `Fintype.card V` times starting from `Finset.univ`. -/
def kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  (kCoreStep G k)^[Fintype.card V] Finset.univ

/-- **`k`-core subgraph** (Definition 1, `main.tex:307-308`): the subgraph induced on
`kCoreVerts G k`. -/
def kCore (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    SimpleGraph (kCoreVerts G k) :=
  G.induce (kCoreVerts G k : Set V)

/-- `kCoreVerts G k` is a fixed point of `kCoreStep G k`. -/
theorem kCoreStep_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (k : ℕ) :
    kCoreStep G k (kCoreVerts G k) = kCoreVerts G k := by
  by_contra hne
  have hchain : ∀ t ≤ Fintype.card V,
      #((kCoreStep G k)^[t] Finset.univ) + t ≤ Fintype.card V := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : kCoreStep G k ((kCoreStep G k)^[t] Finset.univ) ≠
          (kCoreStep G k)^[t] Finset.univ := fun hfix => by
        have heq := iterate_kCoreStep_eq_of_eq hfix (Fintype.card V - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hne (by rw [kCoreVerts, heq, hfix])
      have hlt := card_kCoreStep_lt_of_ne hne_t
      rw [Function.iterate_succ_apply']
      omega
  have hlast := hchain (Fintype.card V) le_rfl
  have hlt := card_kCoreStep_lt_of_ne hne
  rw [kCoreVerts] at hlt
  omega

/-- Every vertex in `kCoreVerts G k` has at least `k` neighbors inside `kCoreVerts G k`. -/
theorem le_card_filter_adj_kCoreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) : ∀ v ∈ kCoreVerts G k, k ≤ #((kCoreVerts G k).filter (G.Adj v)) :=
  kCoreStep_eq_self_iff.mp (kCoreStep_kCoreVerts G k)

/-- Maximality of the `k`-core: every vertex finset `S` whose induced subgraph has minimum degree
at least `k` is contained in `kCoreVerts G k`. -/
theorem subset_kCoreVerts_of_minDegree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} (hmin : ∀ v ∈ S, k ≤ #(S.filter (G.Adj v))) :
    S ⊆ kCoreVerts G k := by
  have hit : ∀ t : ℕ, S ⊆ (kCoreStep G k)^[t] Finset.univ := fun t => by
    induction t with
    | zero => exact Finset.subset_univ S
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← kCoreStep_eq_self_iff.mpr hmin]
      exact kCoreStep_mono G k ih
  exact hit (Fintype.card V)

/-- The `0`-core vertex finset equals `Finset.univ`. -/
@[simp]
theorem kCoreVerts_zero_eq_univ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    kCoreVerts G 0 = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_kCoreVerts_of_minDegree fun _ _ => Nat.zero_le _)

/-- The `k`-core vertex set is antitone in `k`. -/
theorem kCoreVerts_antitone (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : kCoreVerts G k₂ ⊆ kCoreVerts G k₁ :=
  subset_kCoreVerts_of_minDegree fun v hv =>
    h.trans (le_card_filter_adj_kCoreVerts G k₂ v hv)

/-- No vertex of a finite graph belongs to its `|V|`-core. -/
theorem notMem_kCoreVerts_card (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    v ∉ kCoreVerts G (Fintype.card V) := by
  classical
  intro hv
  have hdeg := le_card_filter_adj_kCoreVerts G (Fintype.card V) v hv
  have hsub : (kCoreVerts G (Fintype.card V)).filter (G.Adj v) ⊆ Finset.univ.erase v := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hadj⟩
    exact Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ w⟩
  have hlt : #((kCoreVerts G (Fintype.card V)).filter (G.Adj v)) ≤ Fintype.card V - 1 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
    exact hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma corenessRange_nonempty (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    ((Finset.range (Fintype.card V)).filter fun k => v ∈ kCoreVerts G k).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨v⟩), ?_⟩⟩
  rw [kCoreVerts_zero_eq_univ]
  exact Finset.mem_univ v

/-- **Coreness** (Definition 2, `main.tex:310-311`): the coreness `C(v, G)` of a vertex `v` in a
finite simple graph `G` is the largest `k` such that `v` belongs to the `k`-core of `G`. -/
def coreness (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) : ℕ :=
  ((Finset.range (Fintype.card V)).filter fun k => v ∈ kCoreVerts G k).max'
    (corenessRange_nonempty G v)

/-- `coreness G v` is strictly less than the number of vertices of `G`. -/
theorem coreness_lt_card (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : coreness G v < Fintype.card V := by
  have hmem := Finset.max'_mem _ (corenessRange_nonempty G v)
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

/-- Every vertex belongs to its own `coreness G v`-core. -/
theorem mem_kCoreVerts_coreness (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : v ∈ kCoreVerts G (coreness G v) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (corenessRange_nonempty G v))).2

/-- Characterization of coreness: `v` belongs to the `k`-core if and only if `k ≤ coreness G v`. -/
theorem mem_kCoreVerts_iff_le_coreness (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (k : ℕ) : v ∈ kCoreVerts G k ↔ k ≤ coreness G v := by
  constructor
  · intro hv
    have hklt : k < Fintype.card V := by
      by_contra hge
      exact notMem_kCoreVerts_card G v (kCoreVerts_antitone G (Nat.le_of_not_lt hge) hv)
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hv⟩)
  · intro hle
    exact kCoreVerts_antitone G hle (mem_kCoreVerts_coreness G v)

/-- A vertex's coreness never exceeds its degree in `G`. -/
theorem coreness_le_degree (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : coreness G v ≤ G.degree v := by
  have h := le_card_filter_adj_kCoreVerts G (coreness G v) v (mem_kCoreVerts_coreness G v)
  rw [← G.card_neighborFinset_eq_degree]
  refine h.trans (Finset.card_le_card fun w hw => ?_)
  exact (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2

/-- A vertex has coreness `0` if and only if it is isolated (degree `0`). -/
theorem coreness_eq_zero_iff_degree_eq_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : coreness G v = 0 ↔ G.degree v = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < G.degree v := Nat.pos_of_ne_zero hne
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
    obtain ⟨u, hu⟩ := hpos
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hsub : ({v, u} : Finset V) ⊆ kCoreVerts G 1 := by
      refine subset_kCoreVerts_of_minDegree fun w hw => ?_
      rcases Finset.mem_insert.mp hw with rfl | hwu
      · refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨?_, huv⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
      · rw [Finset.mem_singleton.mp hwu]
        refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_self v {u},
          huv.symm⟩⟩
    have h1 : 1 ≤ coreness G v :=
      (mem_kCoreVerts_iff_le_coreness G v 1).mp (hsub (Finset.mem_insert_self v {u}))
    omega
  · intro hdeg
    exact Nat.eq_zero_of_le_zero ((coreness_le_degree G v).trans_eq hdeg)

/-- Graph isomorphisms transport `kCoreVerts`. -/
theorem Iso.mem_kCoreVerts_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) (v : V) : e v ∈ kCoreVerts H k ↔ v ∈ kCoreVerts G k := by
  constructor
  · intro hv
    have hsub : (kCoreVerts H k).map e.symm.toEquiv.toEmbedding ⊆ kCoreVerts G k := by
      refine subset_kCoreVerts_of_minDegree fun u hu => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
      have hdeg := le_card_filter_adj_kCoreVerts H k w hw
      refine hdeg.trans (Finset.card_le_card_of_injOn e.symm (fun x hx => ?_) ?_)
      · rcases Finset.mem_filter.mp hx with ⟨hxk, hwx⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hxk, rfl⟩, ?_⟩
        simpa using e.symm.map_adj_iff.mpr hwx
      · intro x _ y _ hxy
        exact e.symm.injective hxy
    have hmem : v ∈ (kCoreVerts H k).map e.symm.toEquiv.toEmbedding :=
      Finset.mem_map.mpr ⟨e v, hv, by simp⟩
    exact hsub hmem
  · intro hv
    have hsub : (kCoreVerts G k).map e.toEquiv.toEmbedding ⊆ kCoreVerts H k := by
      refine subset_kCoreVerts_of_minDegree fun u hu => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
      have hdeg := le_card_filter_adj_kCoreVerts G k w hw
      refine hdeg.trans (Finset.card_le_card_of_injOn e (fun x hx => ?_) ?_)
      · rcases Finset.mem_filter.mp hx with ⟨hxk, hwx⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hxk, rfl⟩, ?_⟩
        exact e.map_adj_iff.mpr hwx
      · intro x _ y _ hxy
        exact e.injective hxy
    exact hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)

/-- Graph isomorphisms preserve vertex coreness. -/
theorem Iso.coreness_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : coreness H (e v) = coreness G v := by
  apply le_antisymm
  · exact (mem_kCoreVerts_iff_le_coreness G v _).mp
      ((Iso.mem_kCoreVerts_iff e _ v).mp (mem_kCoreVerts_coreness H (e v)))
  · exact (mem_kCoreVerts_iff_le_coreness H (e v) _).mp
      ((Iso.mem_kCoreVerts_iff e _ v).mpr (mem_kCoreVerts_coreness G v))

/-- On a finite nonempty graph, the `k`-core is nonempty iff `k ≤ G.degeneracy`. -/
theorem kCoreVerts_nonempty_iff_le_degeneracy (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nonempty V] (k : ℕ) :
    (kCoreVerts G k).Nonempty ↔ k ≤ G.degeneracy := by
  classical
  cases k with
  | zero =>
    simp [kCoreVerts_zero_eq_univ, Finset.univ_nonempty]
  | succ k =>
    rw [Nat.succ_le_iff, ← not_le, G.degeneracy_le_iff_of_finite]
    constructor
    · intro hne hdeg
      obtain ⟨v, hv, hncard⟩ := hdeg (kCoreVerts G (k + 1) : Set V) (Finset.finite_toSet _) hne
      have hcard := le_card_filter_adj_kCoreVerts G (k + 1) v hv
      have hset : ({w ∈ (kCoreVerts G (k + 1) : Set V) | G.Adj v w} : Set V) =
          (((kCoreVerts G (k + 1)).filter (G.Adj v) : Finset V) : Set V) := by
        ext w; simp
      rw [hset, Set.ncard_coe_finset] at hncard
      omega
    · intro hnot
      rw [SimpleGraph.isSubgraphDegenerate_iff] at hnot
      push Not at hnot
      obtain ⟨S, hSfin, hSne, hall⟩ := hnot
      let Sf : Finset V := hSfin.toFinset
      have hSf_sub : Sf ⊆ kCoreVerts G (k + 1) := by
        refine subset_kCoreVerts_of_minDegree fun v hv => ?_
        have hvS : v ∈ S := hSfin.mem_toFinset.mp hv
        have hlt := hall v hvS
        have hset : ({w ∈ S | G.Adj v w} : Set V) = ((Sf.filter (G.Adj v) : Finset V) : Set V) := by
          ext w; simp [Sf]
        rw [hset, Set.ncard_coe_finset] at hlt
        omega
      obtain ⟨v, hv⟩ := hSne
      exact ⟨v, hSf_sub (hSfin.mem_toFinset.mpr hv)⟩

/-- **Degeneracy equals maximum coreness** (Definition 3, `main.tex:313-314`): `D(G)` is the
supremum of `coreness G v` over all vertices `v` (and `0` on the empty graph). -/
theorem degeneracy_eq_sup_coreness (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.degeneracy = Finset.univ.sup (coreness G) := by
  cases isEmpty_or_nonempty V
  · have hbot : G = ⊥ := by ext u v; exact IsEmpty.elim ‹IsEmpty V› u
    have hdeg : G.degeneracy = 0 := by rw [hbot, SimpleGraph.degeneracy_bot]
    rw [hdeg, Finset.univ_eq_empty, Finset.sup_empty]
    rfl
  · apply le_antisymm
    · obtain ⟨v, hv⟩ := (kCoreVerts_nonempty_iff_le_degeneracy G G.degeneracy).mpr le_rfl
      have hle : G.degeneracy ≤ coreness G v := (mem_kCoreVerts_iff_le_coreness G v _).mp hv
      exact hle.trans (Finset.le_sup (f := coreness G) (Finset.mem_univ v))
    · refine Finset.sup_le fun v _ => ?_
      exact (kCoreVerts_nonempty_iff_le_degeneracy G (coreness G v)).mp
        ⟨v, mem_kCoreVerts_coreness G v⟩

/-- The graph obtained from `G` by deleting the vertex set `B`. -/
@[expose] def deleteGraph (G : SimpleGraph V) (B : Finset V) : SimpleGraph {v : V // v ∉ B} :=
  G.induce {v : V | v ∉ B}

/-- Decidable adjacency on `deleteGraph`. -/
instance instDecidableRelDeleteGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    DecidableRel (deleteGraph G B).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- Every `k`-core vertex of `G \ B` also belongs to the `k`-core of `G`. -/
theorem val_mem_kCoreVerts_of_mem_deleteGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Finset V) (k : ℕ) (v : {v : V // v ∉ B})
    (hv : v ∈ kCoreVerts (deleteGraph G B) k) : v.1 ∈ kCoreVerts G k := by
  have hsub : (kCoreVerts (deleteGraph G B) k).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      kCoreVerts G k := by
    refine subset_kCoreVerts_of_minDegree fun u hu => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
    have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) k w hw
    refine hdeg.trans (Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) ?_)
    · rcases Finset.mem_filter.mp hx with ⟨hxk, hwx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hxk, rfl⟩, hwx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
  exact hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)

/-- Deleting vertices never increases the coreness of any surviving vertex. -/
theorem coreness_deleteGraph_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Finset V) (v : {v : V // v ∉ B}) :
    coreness (deleteGraph G B) v ≤ coreness G v.1 :=
  (mem_kCoreVerts_iff_le_coreness G v.1 _).mp
    (val_mem_kCoreVerts_of_mem_deleteGraph G B _ v (mem_kCoreVerts_coreness _ v))

/-- The set of surviving vertices `v ∈ V \ B` whose coreness strictly drops after deleting `B`. -/
def affectedVertices (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Finset V) : Finset V :=
  Finset.univ.filter fun v => ∃ hv : v ∉ B, coreness (deleteGraph G B) ⟨v, hv⟩ < coreness G v

/-- Membership characterization of `affectedVertices`. -/
theorem mem_affectedVertices_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Finset V) (v : V) :
    v ∈ affectedVertices G B ↔
      ∃ hv : v ∉ B, coreness (deleteGraph G B) ⟨v, hv⟩ < coreness G v := by
  simp [affectedVertices]

/-- **TMCV objective function** (Definition 4, `main.tex:336-337`):
`f(B) = |{v ∈ V \ B : C(v, G) > C(v, G \ B)}|`. -/
def tmcvObj (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Finset V) : ℕ :=
  #(affectedVertices G B)

/-- `tmcvObj G B` is the cardinality of `affectedVertices G B`. -/
theorem tmcvObj_eq_card_affectedVertices (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (B : Finset V) :
    tmcvObj G B = #(affectedVertices G B) := by
  rfl

/-- `tmcvObj G B` never exceeds `|V \ B|`. -/
theorem tmcvObj_le_card_sdiff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Finset V) : tmcvObj G B ≤ #(Finset.univ \ B) := by
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨hvB, _⟩ := (mem_affectedVertices_iff G B v).mp hv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩

/-- `tmcvObj G B` never exceeds `|V|`. -/
theorem tmcvObj_le_card (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Finset V) : tmcvObj G B ≤ Fintype.card V :=
  (tmcvObj_le_card_sdiff G B).trans (Finset.card_le_univ _)

/-- Deleting the empty set affects no vertices. -/
theorem tmcvObj_empty (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    tmcvObj G ∅ = 0 := by
  rw [tmcvObj, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hv0, hlt⟩ := (mem_affectedVertices_iff G ∅ v).mp hv
  let e : deleteGraph G ∅ ≃g G :=
    { toFun := Subtype.val
      invFun := fun u => ⟨u, Finset.notMem_empty u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have heq : coreness G v = coreness (deleteGraph G ∅) ⟨v, hv0⟩ := Iso.coreness_eq e ⟨v, hv0⟩
  omega

/-- **Exact characterization of positive TMCV objective**: deleting `B` affects at least one
surviving vertex if and only if some `v ∉ B` loses enough neighbors in its own `C(v, G)`-core
to drop below degree `C(v, G)`. -/
theorem tmcvObj_pos_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Finset V) :
    0 < tmcvObj G B ↔
      ∃ v : V, v ∉ B ∧
        #(((kCoreVerts G (coreness G v)) \ B).filter (G.Adj v)) < coreness G v := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hstay : ∀ (k : ℕ) (v : {w : V // w ∉ B}),
        v.1 ∈ kCoreVerts G k → v ∈ kCoreVerts (deleteGraph G B) k := by
      intro k
      let S : Finset {w : V // w ∉ B} := Finset.univ.filter fun w => w.1 ∈ kCoreVerts G k
      have hSsub : S ⊆ kCoreVerts (deleteGraph G B) k := by
        refine subset_kCoreVerts_of_minDegree fun u hu => ?_
        have huk : u.1 ∈ kCoreVerts G k := (Finset.mem_filter.mp hu).2
        have hkc : k ≤ coreness G u.1 := (mem_kCoreVerts_iff_le_coreness G u.1 k).mp huk
        have hge : coreness G u.1 ≤
            #(((kCoreVerts G (coreness G u.1)) \ B).filter (G.Adj u.1)) := hno u.1 u.2
        refine hkc.trans (hge.trans ?_)
        refine Finset.card_le_card_of_injOn (fun w =>
            if hw : w ∉ B then ⟨w, hw⟩ else u) (fun w hw => ?_) (fun x hx y hy hxy => ?_)
        · rcases Finset.mem_filter.mp hw with ⟨hws, hadj⟩
          rcases Finset.mem_sdiff.mp hws with ⟨hwc, hwB⟩
          simp only [hwB, not_false_eq_true, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            kCoreVerts_antitone G hkc hwc⟩, hadj⟩
        · have hxB : x ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
          have hyB : y ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
          simp only [hxB, hyB, not_false_eq_true, ↓reduceDIte, Subtype.mk.injEq] at hxy
          exact hxy
      intro v hv
      exact hSsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    obtain ⟨hvB, hlt⟩ := (mem_affectedVertices_iff G B v).mp hv
    have hmem := hstay (coreness G v) ⟨v, hvB⟩ (mem_kCoreVerts_coreness G v)
    have hge := (mem_kCoreVerts_iff_le_coreness (deleteGraph G B) ⟨v, hvB⟩ _).mp hmem
    omega
  · rintro ⟨v, hvB, hlt⟩
    refine Finset.card_pos.mpr ⟨v, (mem_affectedVertices_iff G B v).mpr ⟨hvB, ?_⟩⟩
    by_contra hge
    have hle : coreness G v ≤ coreness (deleteGraph G B) ⟨v, hvB⟩ := Nat.le_of_not_lt hge
    have hmem : (⟨v, hvB⟩ : {w : V // w ∉ B}) ∈ kCoreVerts (deleteGraph G B) (coreness G v) :=
      (mem_kCoreVerts_iff_le_coreness _ _ _).mpr hle
    have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) (coreness G v) ⟨v, hvB⟩ hmem
    have hle' : #((kCoreVerts (deleteGraph G B) (coreness G v)).filter
        ((deleteGraph G B).Adj ⟨v, hvB⟩)) ≤
        #(((kCoreVerts G (coreness G v)) \ B).filter (G.Adj v)) := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
        (fun _ _ _ _ h => Subtype.ext h)
      rcases Finset.mem_filter.mp hw with ⟨hwk, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨val_mem_kCoreVerts_of_mem_deleteGraph G B _ w hwk, w.2⟩, hadj⟩
    omega

private lemma feasibleDeletions_nonempty (Γ : Finset V) (b : ℕ) :
    (Γ.powerset.filter fun B => B.card ≤ b).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Γ, Nat.zero_le b⟩⟩

/-- **Optimal TMCV value** (Definition 4, `main.tex:336-337`): maximum of `tmcvObj G B` over
all `B ⊆ Γ` with `|B| ≤ b`. -/
def tmcvOpt (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (Γ : Finset V) (b : ℕ) : ℕ :=
  ((Γ.powerset.filter fun B => B.card ≤ b).image (tmcvObj G)).max'
    ((feasibleDeletions_nonempty Γ b).image _)

/-- Every feasible deletion `B ⊆ Γ` with `|B| ≤ b` achieves at most `tmcvOpt G Γ b`. -/
theorem tmcvObj_le_tmcvOpt (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Γ B : Finset V} {b : ℕ} (hBΓ : B ⊆ Γ) (hBb : B.card ≤ b) :
    tmcvObj G B ≤ tmcvOpt G Γ b :=
  Finset.le_max' _ (tmcvObj G B) (Finset.mem_image.mpr
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBΓ, hBb⟩, rfl⟩)

/-- Some feasible deletion `B ⊆ Γ` with `|B| ≤ b` attains `tmcvOpt G Γ b`. -/
theorem exists_tmcvObj_eq_tmcvOpt (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (Γ : Finset V) (b : ℕ) :
    ∃ B : Finset V, B ⊆ Γ ∧ B.card ≤ b ∧ tmcvObj G B = tmcvOpt G Γ b := by
  have hmem := Finset.max'_mem _ ((feasibleDeletions_nonempty Γ b).image (tmcvObj G))
  obtain ⟨B, hB, heq⟩ := Finset.mem_image.mp hmem
  rcases Finset.mem_filter.mp hB with ⟨hBp, hBb⟩
  exact ⟨B, Finset.mem_powerset.mp hBp, hBb, heq⟩

/-- Threshold characterization of `tmcvOpt`. -/
theorem le_tmcvOpt_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (Γ : Finset V) (b t : ℕ) :
    t ≤ tmcvOpt G Γ b ↔ ∃ B : Finset V, B ⊆ Γ ∧ B.card ≤ b ∧ t ≤ tmcvObj G B := by
  constructor
  · intro ht
    obtain ⟨B, hBΓ, hBb, heq⟩ := exists_tmcvObj_eq_tmcvOpt G Γ b
    exact ⟨B, hBΓ, hBb, heq ▸ ht⟩
  · rintro ⟨B, hBΓ, hBb, ht⟩
    exact ht.trans (tmcvObj_le_tmcvOpt G hBΓ hBb)

/-- `tmcvOpt G Γ b` never exceeds `|V|`. -/
theorem tmcvOpt_le_card (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (Γ : Finset V) (b : ℕ) : tmcvOpt G Γ b ≤ Fintype.card V := by
  obtain ⟨B, -, -, heq⟩ := exists_tmcvObj_eq_tmcvOpt G Γ b
  exact heq ▸ tmcvObj_le_card G B

end GraphCoreness

/-! ### Encoded TMCV Complexity Problem and Polynomial-Time Coreness -/

section EncodedTMCV

/-- An optimization instance `(G, Γ, b)` of **Total Minimization of Coreness via Vertex deletion**
(Definition 4, `main.tex:336-337`) on an encoded graph `Cslib.Complexity.Graph`. -/
@[ext]
structure TMCVInstance where
  /-- The input undirected graph `G = (V, E)`. -/
  graph : Cslib.Complexity.Graph
  /-- The list of candidate vertices `Γ ⊆ V` eligible for deletion. -/
  candidates : List ℕ
  /-- The deletion budget `b`. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `TMCVInstance`. -/
enc_structure encTMCVInstance : TMCVInstance where
  graph : encGraph,
  candidates : (encList encNat),
  budget : encNat

attribute [local fun_prop] encTMCVInstance_graph_polyTime encTMCVInstance_candidates_polyTime
  encTMCVInstance_budget_polyTime encTMCVInstance_mk_polyTime

/-- A decision instance `((G, Γ, b), t)` of TMCV asking whether `tmcvOpt G Γ b ≥ t`. -/
@[ext]
structure TMCVDecisionInstance where
  /-- The underlying TMCV optimization instance `(G, Γ, b)`. -/
  inst : TMCVInstance
  /-- The target number `t` of affected vertices. -/
  threshold : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `TMCVDecisionInstance`. -/
enc_structure encTMCVDecisionInstance : TMCVDecisionInstance where
  inst : encTMCVInstance,
  threshold : encNat

attribute [local fun_prop] encTMCVDecisionInstance_inst_polyTime
  encTMCVDecisionInstance_threshold_polyTime encTMCVDecisionInstance_mk_polyTime

namespace TMCVInstance

/-- The finite set of declared candidate vertices `Γ ∩ V(G)` as a `Finset` of `G.induced`. -/
def candFinset (x : TMCVInstance) : Finset {v : ℕ // v ∈ x.graph.vertices} :=
  Finset.univ.filter fun v => v.1 ∈ x.candidates

/-- The optimal TMCV value `max { f(B) : B ⊆ Γ ∩ V(G), |B| ≤ b }`. -/
def opt (x : TMCVInstance) : ℕ :=
  tmcvOpt x.graph.induced x.candFinset x.budget

/-- The degeneracy `D(G)` of the underlying graph `G.induced`. -/
noncomputable def degeneracy (x : TMCVInstance) : ℕ :=
  x.graph.induced.degeneracy

/-- The maximum vertex degree `Δ(G)` of `G.induced`. -/
def maxDegree (x : TMCVInstance) : ℕ :=
  x.graph.induced.maxDegree

/-- The number `|V(G)|` of distinct declared vertices. -/
def numVertices (x : TMCVInstance) : ℕ :=
  Fintype.card {v : ℕ // v ∈ x.graph.vertices}

/-- The number `|E(G)|` of undirected edges in `G.induced`. -/
noncomputable def numEdges (x : TMCVInstance) : ℕ :=
  Nat.card x.graph.induced.edgeSet

/-- The number `|Γ ∩ V(G)|` of distinct declared candidate vertices. -/
def numCandidates (x : TMCVInstance) : ℕ :=
  x.candFinset.card

/-- Membership in `candFinset`. -/
theorem mem_candFinset (x : TMCVInstance) (v : {w : ℕ // w ∈ x.graph.vertices}) :
    v ∈ x.candFinset ↔ v.1 ∈ x.candidates := by
  simp [candFinset]

/-- Unfolding lemma for `TMCVInstance.opt`. -/
theorem opt_eq (x : TMCVInstance) :
    x.opt = tmcvOpt x.graph.induced x.candFinset x.budget := by rfl

/-- Unfolding lemma for `TMCVInstance.degeneracy`. -/
theorem degeneracy_eq (x : TMCVInstance) :
    x.degeneracy = x.graph.induced.degeneracy := by rfl

/-- Unfolding lemma for `TMCVInstance.maxDegree`. -/
theorem maxDegree_eq (x : TMCVInstance) :
    x.maxDegree = x.graph.induced.maxDegree := by rfl

/-- Unfolding lemma for `TMCVInstance.numVertices`. -/
theorem numVertices_eq (x : TMCVInstance) :
    x.numVertices = Fintype.card {v : ℕ // v ∈ x.graph.vertices} := by rfl

/-- Unfolding lemma for `TMCVInstance.numEdges`. -/
theorem numEdges_eq (x : TMCVInstance) [Fintype x.graph.induced.edgeSet] :
    x.numEdges = #x.graph.induced.edgeFinset := by
  rw [numEdges, SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]

/-- Unfolding lemma for `TMCVInstance.numCandidates`. -/
theorem numCandidates_eq (x : TMCVInstance) :
    x.numCandidates = x.candFinset.card := by rfl

/-- The list of distinct declared candidate vertices in `G`. -/
def distinctCandidates (x : TMCVInstance) : List ℕ :=
  x.graph.distinctVertices.filter fun v => decide (v ∈ x.candidates)

/-- `distinctCandidates` is duplicate-free. -/
theorem nodup_distinctCandidates (x : TMCVInstance) : x.distinctCandidates.Nodup :=
  x.graph.nodup_distinctVertices.filter _

/-- Membership in `distinctCandidates`. -/
theorem mem_distinctCandidates (x : TMCVInstance) (v : ℕ) :
    v ∈ x.distinctCandidates ↔ v ∈ x.graph.vertices ∧ v ∈ x.candidates := by
  simp [distinctCandidates, Graph.mem_distinctVertices]

/-- Length of `distinctCandidates` equals `numCandidates`. -/
theorem length_distinctCandidates (x : TMCVInstance) :
    x.distinctCandidates.length = x.numCandidates := by
  rw [numCandidates, candFinset, ← List.toFinset_card_of_nodup x.nodup_distinctCandidates]
  refine Finset.card_bij (fun v hv => ⟨v, (x.mem_distinctCandidates v).mp
      (List.mem_toFinset.mp hv) |>.1⟩) (fun v hv => ?_) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v hv => ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((x.mem_distinctCandidates v).mp (List.mem_toFinset.mp hv)).2⟩
  · refine ⟨v.1, List.mem_toFinset.mpr ((x.mem_distinctCandidates v.1).mpr
      ⟨v.2, (Finset.mem_filter.mp hv).2⟩), rfl⟩

/-- `distinctCandidates` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_distinctCandidates :
    ComputableInPolyTime distinctCandidates encTMCVInstance (encList encNat) := by
  unfold distinctCandidates
  fun_prop

/-- `numCandidates` is computable in unary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_numCandidates :
    ComputableInPolyTime numCandidates encTMCVInstance encUnary := by
  have heq : numCandidates = fun x => x.distinctCandidates.length :=
    funext fun x => x.length_distinctCandidates.symm
  rw [heq]
  fun_prop

end TMCVInstance

/-- **The TMCV decision problem** (Definition 4, `main.tex:336-337`): instances `((G, Γ, b), t)`
admitting a candidate deletion set `B ⊆ Γ ∩ V(G)` of size `≤ b` affecting at least `t` vertices
in `V(G) \ B`. -/
def TMCV : Set TMCVDecisionInstance :=
  {x | x.threshold ≤ x.inst.opt}

/-- Membership characterization of `TMCV`. -/
theorem mem_TMCV_iff (x : TMCVDecisionInstance) :
    x ∈ TMCV ↔
      ∃ B : Finset {v : ℕ // v ∈ x.inst.graph.vertices},
        B ⊆ x.inst.candFinset ∧ B.card ≤ x.inst.budget ∧
          x.threshold ≤ tmcvObj x.inst.graph.induced B :=
  le_tmcvOpt_iff x.inst.graph.induced x.inst.candFinset x.inst.budget x.threshold

/-! ### Executable Polynomial-Time `k`-Core, Coreness, and TMCV Objective on `Graph` -/

/-- One peeling step of `k`-core computation on a list `S` of distinct vertices in `G`. -/
def kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ) : List ℕ :=
  S.filter fun v => decide (k ≤ (S.filter fun w => G.adjBool v w).length)

/-- Executable `k`-core vertex list of `G` restricted to vertex list `V` (assumed `Nodup`). -/
def kCoreListOn (G : Cslib.Complexity.Graph) (V : List ℕ) (k : ℕ) : List ℕ :=
  (kCoreStepList G k)^[V.length] V

/-- Executable `k`-core vertex list of `G`. -/
def kCoreList (G : Cslib.Complexity.Graph) (k : ℕ) : List ℕ :=
  kCoreListOn G G.distinctVertices k

/-- Executable vertex coreness of `v` in `G` restricted to `V`. -/
def corenessListOn (G : Cslib.Complexity.Graph) (V : List ℕ) (v : ℕ) : ℕ :=
  ((List.range V.length).filter fun k => decide (v ∈ kCoreListOn G V k)).foldl max 0

/-- Executable vertex coreness of `v` in `G`. -/
def corenessList (G : Cslib.Complexity.Graph) (v : ℕ) : ℕ :=
  corenessListOn G G.distinctVertices v

/-- Executable TMCV objective `f(B)` for a deleted vertex list `B` on `G`. -/
def tmcvObjList (G : Cslib.Complexity.Graph) (B : List ℕ) : ℕ :=
  let V := G.distinctVertices
  let V' := V.filter fun v => decide (v ∉ B)
  (V'.filter fun v => decide (corenessListOn G V' v < corenessListOn G V v)).length

private lemma nodup_kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) {S : List ℕ}
    (hnd : S.Nodup) : (kCoreStepList G k S).Nodup :=
  hnd.filter _

private lemma sublist_kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ) :
    (kCoreStepList G k S).Sublist S :=
  List.filter_sublist

private lemma iterate_sublist_kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) (V : List ℕ) :
    ∀ t : ℕ, ((kCoreStepList G k)^[t] V).Sublist V
  | 0 => List.Sublist.refl V
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact (sublist_kCoreStepList G k _).trans (iterate_sublist_kCoreStepList G k V t)

private lemma iterate_nodup_kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) {V : List ℕ}
    (hnd : V.Nodup) (t : ℕ) : ((kCoreStepList G k)^[t] V).Nodup :=
  hnd.sublist (iterate_sublist_kCoreStepList G k V t)

/-- `kCoreStepList` on a duplicate-free list `S ⊆ V` agrees with `kCoreStep` on
the induced subgraph `(⟨V, G.edges⟩ : Graph).induced`. -/
private lemma toFinset_kCoreStepList_eq {G : Cslib.Complexity.Graph} {V : List ℕ}
    (hVnd : V.Nodup) (k : ℕ) (S : List ℕ) (hSsub : S.Sublist V) :
    (Finset.univ.filter fun u : {w : ℕ // w ∈ (⟨V, G.edges⟩ : Cslib.Complexity.Graph).vertices} =>
        u.1 ∈ kCoreStepList G k S) =
      kCoreStep (⟨V, G.edges⟩ : Cslib.Complexity.Graph).induced k
        (Finset.univ.filter fun u :
          {w : ℕ // w ∈ (⟨V, G.edges⟩ : Cslib.Complexity.Graph).vertices} => u.1 ∈ S) := by
  let GV : Cslib.Complexity.Graph := ⟨V, G.edges⟩
  have hSnd : S.Nodup := hVnd.sublist hSsub
  ext u
  rw [Finset.mem_filter, mem_kCoreStep_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, kCoreStepList, List.mem_filter, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  have hcard : (S.filter fun w => G.adjBool u.1 w).length =
      #((Finset.univ.filter fun w : {x : ℕ // x ∈ GV.vertices} => w.1 ∈ S).filter
        (GV.induced.Adj u)) := by
    rw [← List.toFinset_card_of_nodup (hSnd.filter _)]
    refine Finset.card_bij
      (fun w hw => ⟨w, hSsub.subset (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
      (fun w hw => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun w hw => ?_)
    · rcases List.mem_filter.mp (List.mem_toFinset.mp hw) with ⟨hwS, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩,
        (Graph.adjBool_eq_true_iff G u.1 w).mp hadj⟩
    · rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(Finset.mem_filter.mp hwS).2,
        (Graph.adjBool_eq_true_iff G u.1 w.1).mpr hadj⟩), rfl⟩
  rw [hcard]

/-- `kCoreListOn G V k` computes the exact `k`-core of `(⟨V, G.edges⟩ : Graph).induced`
for any duplicate-free list `V`. -/
theorem mem_kCoreListOn_iff {G : Cslib.Complexity.Graph} {V : List ℕ} (hVnd : V.Nodup) (k : ℕ)
    (u : {w : ℕ // w ∈ (⟨V, G.edges⟩ : Cslib.Complexity.Graph).vertices}) :
    u.1 ∈ kCoreListOn G V k ↔
      u ∈ kCoreVerts (⟨V, G.edges⟩ : Cslib.Complexity.Graph).induced k := by
  let GV : Cslib.Complexity.Graph := ⟨V, G.edges⟩
  have hcardV : V.length = Fintype.card {w : ℕ // w ∈ GV.vertices} := by
    rw [Graph.card_vertexSubtype, List.toFinset_card_of_nodup hVnd]
  have hiter : ∀ t : ℕ,
      (Finset.univ.filter fun x : {w : ℕ // w ∈ GV.vertices} =>
          x.1 ∈ (kCoreStepList G k)^[t] V) =
        (kCoreStep GV.induced k)^[t] Finset.univ := by
    intro t
    induction t with
    | zero =>
      ext x
      exact ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ x, x.2⟩⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        toFinset_kCoreStepList_eq hVnd k _ (iterate_sublist_kCoreStepList G k V t), ih]
  have hmem := congrArg (u ∈ ·) (hiter V.length)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [kCoreListOn, hmem, hcardV]
  rfl

private lemma le_foldl_max_of_le_init (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact (le_max_left init a).trans (ih (max init a))

private lemma mem_le_foldl_max {l : List ℕ} {init m : ℕ} (hm : m ∈ l) :
    m ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hm
  | cons a t ih =>
    rcases List.mem_cons.mp hm with rfl | ht
    · exact (le_max_right init m).trans (le_foldl_max_of_le_init t (max init m))
    · exact ih ht

private lemma foldl_max_le {l : List ℕ} {init B : ℕ} (hinit : init ≤ B)
    (hall : ∀ m ∈ l, m ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    exact ih (max_le hinit (hall a List.mem_cons_self))
      fun m hm => hall m (List.mem_cons_of_mem a hm)

/-- `corenessListOn G V u.1` equals `coreness (⟨V, G.edges⟩ : Graph).induced u`. -/
theorem corenessListOn_eq_coreness {G : Cslib.Complexity.Graph} {V : List ℕ} (hVnd : V.Nodup)
    (u : {w : ℕ // w ∈ (⟨V, G.edges⟩ : Cslib.Complexity.Graph).vertices}) :
    corenessListOn G V u.1 = coreness (⟨V, G.edges⟩ : Cslib.Complexity.Graph).induced u := by
  let GV : Cslib.Complexity.Graph := ⟨V, G.edges⟩
  have hcardV : V.length = Fintype.card {w : ℕ // w ∈ GV.vertices} := by
    rw [Graph.card_vertexSubtype, List.toFinset_card_of_nodup hVnd]
  rw [corenessListOn]
  apply le_antisymm
  · refine foldl_max_le (Nat.zero_le _) fun k hk => ?_
    rcases List.mem_filter.mp hk with ⟨_, hmem⟩
    exact (mem_kCoreVerts_iff_le_coreness GV.induced u k).mp
      ((mem_kCoreListOn_iff hVnd k u).mp (of_decide_eq_true hmem))
  · refine mem_le_foldl_max (List.mem_filter.mpr ⟨List.mem_range.mpr ?_, decide_eq_true ?_⟩)
    · rw [hcardV]
      exact coreness_lt_card GV.induced u
    · exact (mem_kCoreListOn_iff hVnd _ u).mpr (mem_kCoreVerts_coreness GV.induced u)

/-- `corenessList G u.1` equals `coreness G.induced u`. -/
theorem corenessList_eq_coreness (G : Cslib.Complexity.Graph) (u : {w : ℕ // w ∈ G.vertices}) :
    corenessList G u.1 = coreness G.induced u := by
  let GV : Cslib.Complexity.Graph := ⟨G.distinctVertices, G.edges⟩
  let e : GV.induced ≃g G.induced :=
    { toFun := fun x => ⟨x.1, Graph.mem_distinctVertices.mp x.2⟩
      invFun := fun x => ⟨x.1, Graph.mem_distinctVertices.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have h1 := corenessListOn_eq_coreness (G := G) G.nodup_distinctVertices
    ⟨u.1, Graph.mem_distinctVertices.mpr u.2⟩
  have h2 := Iso.coreness_eq e ⟨u.1, Graph.mem_distinctVertices.mpr u.2⟩
  exact h1.trans h2.symm

/-- `tmcvObjList G B` equals `tmcvObj G.induced` on the corresponding vertex subset. -/
theorem tmcvObjList_eq_tmcvObj (G : Cslib.Complexity.Graph) (B : List ℕ) :
    tmcvObjList G B =
      tmcvObj G.induced (Finset.univ.filter fun v : {w : ℕ // w ∈ G.vertices} => v.1 ∈ B) := by
  let Bf : Finset {w : ℕ // w ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ B
  let V := G.distinctVertices
  let V' := V.filter fun v => decide (v ∉ B)
  have hVnd : V.Nodup := G.nodup_distinctVertices
  have hV'nd : V'.Nodup := hVnd.filter _
  let GV' : Cslib.Complexity.Graph := ⟨V', G.edges⟩
  let eDel : GV'.induced ≃g deleteGraph G.induced Bf :=
    { toFun := fun x =>
        ⟨⟨x.1, Graph.mem_distinctVertices.mp (List.mem_filter.mp x.2).1⟩, by
          simp only [Bf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact of_decide_eq_true (List.mem_filter.mp x.2).2⟩
      invFun := fun x =>
        ⟨x.1.1, List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr x.1.2,
          decide_eq_true (by simpa [Bf] using x.2)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [tmcvObjList, tmcvObj, ← List.toFinset_card_of_nodup (hV'nd.filter _)]
  refine Finset.card_bij
    (fun v hv => ⟨v, Graph.mem_distinctVertices.mp
      (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1).1⟩)
    (fun v hv => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun v hv => ?_)
  · rcases List.mem_filter.mp (List.mem_toFinset.mp hv) with ⟨hvV', hlt⟩
    rcases List.mem_filter.mp hvV' with ⟨hvV, hvB⟩
    have hvB' : (⟨v, Graph.mem_distinctVertices.mp hvV⟩ : {w // w ∈ G.vertices}) ∉ Bf := by
      simpa [Bf] using of_decide_eq_true hvB
    rw [mem_affectedVertices_iff]
    refine ⟨hvB', ?_⟩
    have hc1 : corenessList G v =
        coreness G.induced ⟨v, Graph.mem_distinctVertices.mp hvV⟩ :=
      corenessList_eq_coreness G ⟨v, Graph.mem_distinctVertices.mp hvV⟩
    have hc2 : corenessListOn G V' v =
        coreness (deleteGraph G.induced Bf) ⟨⟨v, Graph.mem_distinctVertices.mp hvV⟩, hvB'⟩ := by
      have h1 := corenessListOn_eq_coreness (G := G) hV'nd ⟨v, List.mem_filter.mpr ⟨hvV, hvB⟩⟩
      have h2 := Iso.coreness_eq eDel ⟨v, List.mem_filter.mpr ⟨hvV, hvB⟩⟩
      exact h1.trans h2.symm
    have hlt' : corenessListOn G V' v < corenessList G v := of_decide_eq_true hlt
    change coreness (deleteGraph G.induced Bf) ⟨⟨v, Graph.mem_distinctVertices.mp hvV⟩, hvB'⟩ <
      coreness G.induced ⟨v, Graph.mem_distinctVertices.mp hvV⟩
    omega
  · obtain ⟨hvB', hlt⟩ := (mem_affectedVertices_iff G.induced Bf v).mp hv
    have hvB : v.1 ∉ B := by simpa [Bf] using hvB'
    have hvV' : v.1 ∈ V' :=
      List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr v.2, decide_eq_true hvB⟩
    have hc1 := corenessList_eq_coreness G v
    have hc2 : corenessListOn G V' v.1 = coreness (deleteGraph G.induced Bf) ⟨v, hvB'⟩ := by
      have h1 := corenessListOn_eq_coreness (G := G) hV'nd ⟨v.1, hvV'⟩
      have h2 := Iso.coreness_eq eDel ⟨v.1, hvV'⟩
      exact h1.trans h2.symm
    refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvV', decide_eq_true ?_⟩), rfl⟩
    change corenessListOn G V' v.1 < corenessList G v.1
    omega

/-- One step of `kCoreStepList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_kCoreStepList :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => kCoreStepList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) := by
  unfold kCoreStepList
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  have hdeg : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
        (q.1.2.filter fun w => q.1.1.1.adjBool q.2 w).length)
      (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encNat) encUnary := by
    have hfilt : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
          q.1.2.filter fun w => q.1.1.1.adjBool q.2 w)
        (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encNat) (encList encNat) :=
      ComputableInPolyTime.filterWithInput (by fun_prop) (by fun_prop)
    exact (ComputableInPolyTime.length_list encNat).comp hfilt
  exact ComputableInPolyTime.unary_le' (by fun_prop) hdeg

/-- `kCoreListOn` is computable in polynomial time (unary `k`). -/
@[fun_prop]
theorem computableInPolyTime_kCoreListOn :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => kCoreListOn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
  unfold kCoreListOn
  have hpar : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => (p.1.1, p.2))
      (encPair (encPair encGraph (encList encNat)) encUnary) (encPair encGraph encUnary) := by
    fun_prop
  have hcnt : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.length)
      (encPair (encPair encGraph (encList encNat)) encUnary) encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
    fun_prop
  refine ComputableInPolyTime.iterateWith
    (step := fun par S => kCoreStepList par.1 par.2 S)
    hpar hcnt hinit computableInPolyTime_kCoreStepList
    (bound := fun p => (encList encNat p.1.2).length) ?_ ?_
  · exact hinit.polyBounded_length
  · intro p i _
    exact length_encList_sublist encNat (iterate_sublist_kCoreStepList p.1.1 p.2 p.1.2 i)

/-- `corenessListOn` is computable in polynomial time (returning unary `ℕ`). -/
@[fun_prop]
theorem computableInPolyTime_corenessListOn :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => corenessListOn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
  unfold corenessListOn
  have hlist : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (List.range p.1.2.length).filter fun k => decide (p.2 ∈ kCoreListOn p.1.1 p.1.2 k))
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => ((q.1.1.1, q.1.1.2), q.2))
        (encPair (encPair (encPair encGraph (encList encNat)) encNat) encUnary)
        (encPair (encPair encGraph (encList encNat)) encUnary) := by fun_prop
    have hkcore : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => kCoreListOn q.1.1.1 q.1.1.2 q.2)
        (encPair (encPair (encPair encGraph (encList encNat)) encNat) encUnary) (encList encNat) :=
      computableInPolyTime_kCoreListOn.comp' harg
    exact ComputableInPolyTime.decide_mem hkcore (by fun_prop)
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have heq : (fun p : ℕ × ℕ => max p.1 p.2) =
        fun p => if decide (p.1 ≤ p.2) then p.2 else p.1 := by
      funext ⟨a, b⟩; simp [max_def]
    rw [heq]
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have hB : PolyBounded (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      (encPair (encPair encGraph (encList encNat)) encNat p).length)
      (fun p => p.1.2.length) := by
    exact (show ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.length)
        (encPair (encPair encGraph (encList encNat)) encNat) encUnary by fun_prop).polyBounded
  refine ComputableInPolyTime.foldl' hlist (ComputableInPolyTime.const 0) hstep hB ?_
  intro p i _
  simp only [encUnary_apply, List.length_replicate]
  have hall : ∀ k ∈ ((List.range p.1.2.length).filter
      fun k => decide (p.2 ∈ kCoreListOn p.1.1 p.1.2 k)).take i, k ≤ p.1.2.length := by
    intro k hk
    have hk' := List.mem_of_mem_take hk
    exact (List.mem_range.mp (List.mem_filter.mp hk').1).le
  have hfold_le : ∀ (l : List ℕ) (acc : ℕ), acc ≤ p.1.2.length →
      (∀ k ∈ l, k ≤ p.1.2.length) → l.foldl max acc ≤ p.1.2.length := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc ht
      exact ih (max acc a) (max_le hacc (ht a List.mem_cons_self))
        fun k hk => ht k (List.mem_cons_of_mem a hk)
  exact hfold_le _ 0 (Nat.zero_le _) hall

/-- `corenessList` is computable in polynomial time (unary output). -/
@[fun_prop]
theorem computableInPolyTime_corenessList :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => corenessList p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  have harg : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => ((p.1, p.1.distinctVertices), p.2))
      (encPair encGraph encNat) (encPair (encPair encGraph (encList encNat)) encNat) := by fun_prop
  exact computableInPolyTime_corenessListOn.comp' harg

/-- `tmcvObjList` is computable in polynomial time (unary output). -/
@[fun_prop]
theorem computableInPolyTime_tmcvObjList :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => tmcvObjList p.1 p.2)
      (encPair encGraph (encList encNat)) encUnary := by
  unfold tmcvObjList
  have hV : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) := by fun_prop
  have hV' : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        p.1.distinctVertices.filter fun v => decide (v ∉ p.2))
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    exact ComputableInPolyTime.bool_not.comp'
      (ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop))
  have haff : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        (p.1.distinctVertices.filter fun v => decide (v ∉ p.2)).filter fun v =>
          decide (corenessListOn p.1 (p.1.distinctVertices.filter fun w => decide (w ∉ p.2)) v <
            corenessListOn p.1 p.1.distinctVertices v))
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV' ?_
    have harg1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          ((q.1.1, q.1.1.distinctVertices.filter fun w => decide (w ∉ q.1.2)), q.2))
        (encPair (encPair encGraph (encList encNat)) encNat)
        (encPair (encPair encGraph (encList encNat)) encNat) :=
      (((ComputableInPolyTime.fst encGraph (encList encNat)).comp'
          (ComputableInPolyTime.fst _ _)).prod
        (hV'.comp' (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)
    have hc1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          corenessListOn q.1.1 (q.1.1.distinctVertices.filter fun w => decide (w ∉ q.1.2)) q.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encUnary :=
      computableInPolyTime_corenessListOn.comp' harg1
    have harg2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          ((q.1.1, q.1.1.distinctVertices), q.2))
        (encPair (encPair encGraph (encList encNat)) encNat)
        (encPair (encPair encGraph (encList encNat)) encNat) := by fun_prop
    have hc2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          corenessListOn q.1.1 q.1.1.distinctVertices q.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encUnary :=
      computableInPolyTime_corenessListOn.comp' harg2
    exact ComputableInPolyTime.unary_lt' hc1 hc2
  exact (ComputableInPolyTime.length_list encNat).comp' haff

private def tmcvCheck (q : TMCVDecisionInstance × List ℕ) : Bool :=
  decide (q.2.length ≤ q.1.inst.budget) &&
    decide (q.1.threshold ≤ tmcvObjList q.1.inst.graph q.2)

private lemma computableInPolyTime_tmcvCheck :
    ComputableInPolyTime tmcvCheck
      (encPair encTMCVDecisionInstance (encList encNat)) encBool := by
  unfold tmcvCheck
  have hfst : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.1)
      (encPair encTMCVDecisionInstance (encList encNat)) encTMCVDecisionInstance :=
    ComputableInPolyTime.fst _ _
  have hsnd : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.2)
      (encPair encTMCVDecisionInstance (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hinst : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.1.inst)
      (encPair encTMCVDecisionInstance (encList encNat)) encTMCVInstance :=
    encTMCVDecisionInstance_inst_polyTime hfst
  have hgraph : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.1.inst.graph)
      (encPair encTMCVDecisionInstance (encList encNat)) encGraph :=
    encTMCVInstance_graph_polyTime hinst
  have hbud : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.1.inst.budget)
      (encPair encTMCVDecisionInstance (encList encNat)) encNat :=
    encTMCVInstance_budget_polyTime hinst
  have hthr : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.1.threshold)
      (encPair encTMCVDecisionInstance (encList encNat)) encNat :=
    encTMCVDecisionInstance_threshold_polyTime hfst
  have hlen : ComputableInPolyTime (fun q : TMCVDecisionInstance × List ℕ => q.2.length)
      (encPair encTMCVDecisionInstance (encList encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      ((ComputableInPolyTime.length_list encNat).comp' hsnd)
  have hpair : ComputableInPolyTime
      (fun q : TMCVDecisionInstance × List ℕ => (q.1.inst.graph, q.2))
      (encPair encTMCVDecisionInstance (encList encNat))
      (encPair encGraph (encList encNat)) :=
    hgraph.prod hsnd
  have hobjU : ComputableInPolyTime
      (fun q : TMCVDecisionInstance × List ℕ => tmcvObjList q.1.inst.graph q.2)
      (encPair encTMCVDecisionInstance (encList encNat)) encUnary :=
    ComputableInPolyTime.comp'
      (f := fun p : Cslib.Complexity.Graph × List ℕ => tmcvObjList p.1 p.2)
      (g := fun q : TMCVDecisionInstance × List ℕ => (q.1.inst.graph, q.2))
      computableInPolyTime_tmcvObjList hpair
  have hobj : ComputableInPolyTime
      (fun q : TMCVDecisionInstance × List ℕ => tmcvObjList q.1.inst.graph q.2)
      (encPair encTMCVDecisionInstance (encList encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp' hobjU
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' hlen hbud)
    (ComputableInPolyTime.binary_le' hthr hobj)

/-- `TMCV` belongs to `NP` via subset witnesses over `distinctCandidates`. -/
theorem TMCV_mem_NP : TMCV ∈ NP encTMCVDecisionInstance := by
  let vs : TMCVDecisionInstance → List ℕ := fun x => x.inst.distinctCandidates
  have hvs : ComputableInPolyTime vs encTMCVDecisionInstance (encList encNat) :=
    TMCVInstance.computableInPolyTime_distinctCandidates.comp'
      (encTMCVDecisionInstance_inst_polyTime .id')
  let P : TMCVDecisionInstance → Finset ℕ → Prop := fun x S =>
    S.card ≤ x.inst.budget ∧
      x.threshold ≤ tmcvObj x.inst.graph.induced
        (Finset.univ.filter fun v : {w : ℕ // w ∈ x.inst.graph.vertices} => v.1 ∈ S)
  have hP : ∀ (x : TMCVDecisionInstance) (l : List ℕ), l.Nodup → (∀ v ∈ l, v ∈ vs x) →
      (tmcvCheck (x, l) = true ↔ P x l.toFinset) := by
    intro x l hnd _
    simp only [tmcvCheck, P, Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd,
      tmcvObjList_eq_tmcvObj, List.mem_toFinset]
  have hmem := mem_NP_of_subsetWitness (encγ := encNat) (P := P) hvs
    computableInPolyTime_tmcvCheck hP
  have hEq : TMCV = {x | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs x) ∧ P x S} := by
    ext x
    rw [mem_TMCV_iff]
    constructor
    · rintro ⟨B, hBΓ, hBb, hthr⟩
      refine ⟨B.image Subtype.val, fun v hv => ?_, ?_, ?_⟩
      · obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hv
        exact (x.inst.mem_distinctCandidates u.1).mpr ⟨u.2, (Finset.mem_filter.mp (hBΓ huB)).2⟩
      · exact Finset.card_image_le.trans hBb
      · have hfilt : (Finset.univ.filter fun v : {w : ℕ // w ∈ x.inst.graph.vertices} =>
            v.1 ∈ B.image Subtype.val) = B := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨w, hwB, hwu⟩ => Subtype.ext hwu ▸ hwB, fun huB => ⟨u, huB, rfl⟩⟩
        rwa [hfilt]
    · rintro ⟨S, hSvs, hSb, hthr⟩
      let B : Finset {w : ℕ // w ∈ x.inst.graph.vertices} :=
        Finset.univ.filter fun v => v.1 ∈ S
      refine ⟨B, fun u hu => ?_, ?_, hthr⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          ((x.inst.mem_distinctCandidates u.1).mp (hSvs u.1 (Finset.mem_filter.mp hu).2)).2⟩
      · have hle : B.card ≤ S.card :=
          Finset.card_le_card_of_injOn Subtype.val (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => Subtype.ext h)
        exact hle.trans hSb
  rwa [hEq]

/-- Intended-domain non-vacuity witness: `K₄` with all 4 vertices as candidates and budget `1`
has degeneracy `3`, maximum degree `3`, and optimal TMCV objective `3`. -/
theorem tmcv_nonvacuity_k4 :
    ∃ x : TMCVDecisionInstance,
      x.inst.degeneracy = 3 ∧ x.inst.maxDegree = 3 ∧ x.inst.opt = 3 ∧ x ∈ TMCV := by
  let G : Cslib.Complexity.Graph :=
    ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩
  let inst : TMCVInstance := ⟨G, [0, 1, 2, 3], 1⟩
  let x : TMCVDecisionInstance := ⟨inst, 3⟩
  have hcard4 : Fintype.card {w : ℕ // w ∈ G.vertices} = 4 := by
    rw [Graph.card_vertexSubtype]; decide
  have hadj_ne : ∀ u v : {w : ℕ // w ∈ G.vertices}, u ≠ v → G.induced.Adj u v := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ hne
    have hne' : u ≠ v := fun h => hne (Subtype.ext h)
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [G] using hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [G] using hv
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff]
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne' | (dsimp only; decide)
  have hdeg_all : ∀ v : {w : ℕ // w ∈ G.vertices}, G.induced.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G.induced.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.ne', fun h => hadj_ne v w h.symm⟩
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard4]
  have hcore_all : ∀ v : {w : ℕ // w ∈ G.vertices}, coreness G.induced v = 3 := by
    intro v
    apply le_antisymm ((coreness_le_degree G.induced v).trans_eq (hdeg_all v))
    rw [← mem_kCoreVerts_iff_le_coreness]
    have hsub : (Finset.univ : Finset {w : ℕ // w ∈ G.vertices}) ⊆ kCoreVerts G.induced 3 := by
      refine subset_kCoreVerts_of_minDegree fun u _ => ?_
      have hfilt : Finset.univ.filter (G.induced.Adj u) = G.induced.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hdeg_all u]
    exact hsub (Finset.mem_univ v)
  have hdeg3 : inst.degeneracy = 3 := by
    change G.induced.degeneracy = 3
    rw [degeneracy_eq_sup_coreness]
    have hne : (Finset.univ : Finset {w : ℕ // w ∈ G.vertices}).Nonempty :=
      ⟨⟨0, by simp [G]⟩, Finset.mem_univ _⟩
    have hfn : coreness G.induced = fun _ => 3 := funext hcore_all
    rw [hfn, Finset.sup_const hne]
  have hmax3 : inst.maxDegree = 3 := by
    change G.induced.maxDegree = 3
    have hle : G.induced.maxDegree ≤ 3 :=
      G.induced.maxDegree_le_of_forall_degree_le 3 fun v => (hdeg_all v).le
    have hge : 3 ≤ G.induced.maxDegree :=
      (hdeg_all ⟨0, by simp [G]⟩).symm.le.trans (G.induced.degree_le_maxDegree _)
    omega
  have hopt3 : inst.opt = 3 := by
    change tmcvOpt G.induced inst.candFinset 1 = 3
    apply le_antisymm
    · obtain ⟨B, _, _, heq⟩ := exists_tmcvObj_eq_tmcvOpt G.induced inst.candFinset 1
      rw [← heq]
      by_cases hB0 : B = ∅
      · rw [hB0, tmcvObj_empty]; omega
      · have hpos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)
        have hle := tmcvObj_le_card_sdiff G.induced B
        have hsdiff : #(Finset.univ \ B) = 4 - B.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hcard4]
        omega
    · let v0 : {w : ℕ // w ∈ G.vertices} := ⟨0, by simp [G]⟩
      refine (le_tmcvOpt_iff _ _ _ _).mpr
        ⟨{v0}, fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ u, u.2⟩, by simp, ?_⟩
      have hcard3 : Fintype.card {w : {u : ℕ // u ∈ G.vertices} // w ∉ ({v0} : Finset _)} = 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton, hcard4]
      have hall : Finset.univ.erase v0 ⊆ affectedVertices G.induced {v0} := by
        intro w hw
        have hw0 : w ∉ ({v0} : Finset _) := Finset.notMem_singleton.mpr (Finset.mem_erase.mp hw).1
        refine (mem_affectedVertices_iff G.induced {v0} w).mpr ⟨hw0, ?_⟩
        rw [hcore_all w]
        exact (coreness_lt_card (deleteGraph G.induced {v0}) ⟨w, hw0⟩).trans_eq hcard3
      have hle := Finset.card_le_card hall
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcard4] at hle
      exact hle
  exact ⟨x, hdeg3, hmax3, hopt3, le_of_eq hopt3.symm⟩

end EncodedTMCV

end Papers.arxiv_2012_10036
