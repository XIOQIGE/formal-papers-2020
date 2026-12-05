module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Felix Christian Clemen, "On
   stability of the Erd\H{o}s-Rademacher Problem", arXiv:2003.12917,
   https://arxiv.org/abs/2003.12917. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques
public import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Definitions and Constructions for `arXiv:2003.12917`

Shared definitions, canonical graph invariants, structural family `ℋ`, extremal constructions
`G₁`, `G₂`, `G₃`, and the disproved Xiao–Katona conjecture `Katona1Conjecture` for *On stability
of the Erdős-Rademacher Problem* (`arXiv:2003.12917`).
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-! ### Clique Covering Number `τ_r(G)` -/

/-- A vertex finset `S` is a `K_r`-covering set in `G` if it intersects every `r`-clique of `G`. -/
def IsCliqueCoveringSet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Finset V) : Prop :=
  ∀ C : Finset V, G.IsNClique r C → ∃ v ∈ C, v ∈ S

theorem isCliqueCoveringSet_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    IsCliqueCoveringSet G r S ↔ ∀ C : Finset V, G.IsNClique r C → ∃ v ∈ C, v ∈ S :=
  Iff.rfl

theorem isCliqueCoveringSet_iff_inter_nonempty {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    IsCliqueCoveringSet G r S ↔ ∀ C : Finset V, G.IsNClique r C → (C ∩ S).Nonempty := by
  simp only [isCliqueCoveringSet_def, Finset.Nonempty, Finset.mem_inter]

theorem isCliqueCoveringSet_iff_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    IsCliqueCoveringSet G r S ↔ ∀ C ∈ G.cliqueFinset r, (C ∩ S).Nonempty := by
  simp only [isCliqueCoveringSet_iff_inter_nonempty, mem_cliqueFinset_iff]

/-- The `r`-clique covering number `τ_r(G)` is the minimum cardinality of a `K_r`-covering set. -/
noncomputable def cliqueCoveringNumber {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsCliqueCoveringSet G r S ∧ S.card = k}

theorem cliqueCoveringNumber_def {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    cliqueCoveringNumber G r =
      sInf {k : ℕ | ∃ S : Finset V, IsCliqueCoveringSet G r S ∧ S.card = k} :=
  (rfl)

theorem isCliqueCoveringSet_univ {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) : IsCliqueCoveringSet G r Finset.univ := by
  intro C hC
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hC.card_eq]; omega)
  exact ⟨v, hv, Finset.mem_univ v⟩

theorem exists_cliqueCoveringSet_card_eq {V : Type*} [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ S : Finset V, IsCliqueCoveringSet G r S ∧ S.card = cliqueCoveringNumber G r := by
  have : Fintype V := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ S : Finset V, IsCliqueCoveringSet G r S ∧ S.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, isCliqueCoveringSet_univ G hr, Finset.card_univ⟩
  exact Nat.sInf_mem hne

theorem cliqueCoveringNumber_le_card {V : Type*} (G : SimpleGraph V) {r : ℕ}
    {S : Finset V} (hS : IsCliqueCoveringSet G r S) :
    cliqueCoveringNumber G r ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem le_cliqueCoveringNumber_iff {V : Type*} [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (k : ℕ) :
    k ≤ cliqueCoveringNumber G r ↔ ∀ S : Finset V, IsCliqueCoveringSet G r S → k ≤ S.card := by
  constructor
  · intro hk S hS
    exact hk.trans (cliqueCoveringNumber_le_card G hS)
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_cliqueCoveringSet_card_eq G hr
    rw [← hcard]
    exact h S hS

theorem cliqueCoveringNumber_ge_two_iff_empty_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hne : (G.cliqueFinset (r + 1)).Nonempty) :
    2 ≤ cliqueCoveringNumber G (r + 1) ↔
      (⋂ C ∈ G.cliqueFinset (r + 1), (C : Set V)) = ∅ := by
  rw [le_cliqueCoveringNumber_iff G (by omega : 1 ≤ r + 1), Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_iInter, Finset.mem_coe, not_forall]
  constructor
  · intro h v
    by_contra! hv
    have hcov : IsCliqueCoveringSet G (r + 1) {v} := by
      rw [isCliqueCoveringSet_iff_cliqueFinset]
      intro C hC
      exact ⟨v, Finset.mem_inter.mpr ⟨hv C hC, Finset.mem_singleton_self v⟩⟩
    have hle := h {v} hcov
    rw [Finset.card_singleton] at hle
    omega
  · intro h S hcov
    by_contra! hlt
    have hcard : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      obtain ⟨C, hC⟩ := hne
      obtain ⟨v, hv⟩ := (isCliqueCoveringSet_iff_cliqueFinset G (r + 1) ∅).mp hcov C hC
      simp at hv
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨C, hC, hvC⟩ := h v
      obtain ⟨w, hw⟩ := (isCliqueCoveringSet_iff_cliqueFinset G (r + 1) {v}).mp hcov C hC
      simp only [Finset.mem_inter, Finset.mem_singleton] at hw
      exact hvC (hw.2 ▸ hw.1)

/-! ### Partitions, Class-Edges, Cross-Edges, and Missing Cross-Edges -/

theorem completeMultipartite_colorable {V : Type*} {r : ℕ} (c : V → Fin r) :
    (SimpleGraph.completeMultipartite c).Colorable r :=
  ⟨SimpleGraph.Coloring.mk c fun h ↦ h⟩

theorem card_edgeFinset_completeMultipartite_le_turanNumber {V : Type*} [Fintype V]
    {r : ℕ} (c : V → Fin r) :
    #(SimpleGraph.completeMultipartite c).edgeFinset ≤ turanNumber (Fintype.card V) r := by
  have hcf : (SimpleGraph.completeMultipartite c).CliqueFree (r + 1) := by
    intro C hC
    have hcard : (Finset.univ : Finset (Fin r)).card < C.card := by
      rw [Finset.card_univ, Fintype.card_fin, hC.card_eq]; omega
    obtain ⟨u, hu, v, hv, huv, hceq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun x _ ↦ Finset.mem_univ (c x))
    exact hC.isClique hu hv huv hceq
  exact hcf.card_edgeFinset_le

/-- The cross-edges of `G` with respect to partition `c : V → Fin r`. -/
def crossEdges {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (c u ≠ c v), fun _ _ ↦ by simp [ne_comm]⟩ e

/-- The missing cross-edges between distinct parts of `c : V → Fin r` absent in `G`. -/
def missingCrossEdges {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) : Finset (Sym2 V) :=
  (SimpleGraph.completeMultipartite c).edgeFinset \ G.edgeFinset

@[simp]
theorem mk'_mem_crossEdges_iff {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) {u v : V} :
    s(u, v) ∈ crossEdges G c ↔ G.Adj u v ∧ c u ≠ c v := by
  simp [crossEdges, SimpleGraph.mem_edgeFinset]

@[simp]
theorem mk'_mem_missingCrossEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) {u v : V} :
    s(u, v) ∈ missingCrossEdges G c ↔ c u ≠ c v ∧ ¬ G.Adj u v := by
  simp [missingCrossEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.completeMultipartite_adj]

theorem crossEdges_eq_inter {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) :
    crossEdges G c = G.edgeFinset ∩ (SimpleGraph.completeMultipartite c).edgeFinset := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [Finset.mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.completeMultipartite_adj]

theorem monoEdges_eq_sdiff {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) :
    G.monoEdges c = G.edgeFinset \ (SimpleGraph.completeMultipartite c).edgeFinset := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.completeMultipartite_adj]

theorem card_crossEdges_add_card_monoEdges {V : Type*} [Fintype V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) :
    #(crossEdges G c) + #(G.monoEdges c) = #G.edgeFinset := by
  classical
  rw [crossEdges_eq_inter, monoEdges_eq_sdiff, Finset.card_inter_add_card_sdiff]

theorem card_crossEdges_add_card_missingCrossEdges {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) :
    #(crossEdges G c) + #(missingCrossEdges G c) =
      #(SimpleGraph.completeMultipartite c).edgeFinset := by
  rw [crossEdges_eq_inter, missingCrossEdges, Finset.inter_comm,
    Finset.card_inter_add_card_sdiff]

theorem card_edgeFinset_add_card_missingCrossEdges {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) :
    #G.edgeFinset + #(missingCrossEdges G c) =
      #(SimpleGraph.completeMultipartite c).edgeFinset + #(G.monoEdges c) := by
  have h1 := card_crossEdges_add_card_monoEdges G c
  have h2 := card_crossEdges_add_card_missingCrossEdges G c
  omega

theorem two_mul_card_edgeFinset_completeMultipartite {V : Type*} [Fintype V]
    {r : ℕ} (c : V → Fin r) :
    2 * #(SimpleGraph.completeMultipartite c).edgeFinset =
      (Fintype.card V) ^ 2 - ∑ i : Fin r, (#(Finset.univ.filter (fun v ↦ c v = i))) ^ 2 := by
  classical
  let P (i : Fin r) : Finset V := Finset.univ.filter fun v ↦ c v = i
  have hdeg : ∀ v : V,
      (SimpleGraph.completeMultipartite c).degree v = Fintype.card V - #(P (c v)) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcomp : (SimpleGraph.completeMultipartite c).neighborFinset v =
        Finset.univ \ P (c v) := by
      ext w
      simp [P, SimpleGraph.mem_neighborFinset, SimpleGraph.completeMultipartite_adj, eq_comm]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hsum_deg : ∑ v : V, (SimpleGraph.completeMultipartite c).degree v =
      2 * #(SimpleGraph.completeMultipartite c).edgeFinset :=
    (SimpleGraph.completeMultipartite c).sum_degrees_eq_twice_card_edges
  have huniv_eq : (Finset.univ : Finset V) = Finset.univ.biUnion P := by
    ext v; simp [P]
  have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint P := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hpart : ∑ v : V, #(P (c v)) = ∑ i : Fin r, (#(P i)) ^ 2 := by
    calc ∑ v : V, #(P (c v))
        = ∑ v ∈ Finset.univ.biUnion P, #(P (c v)) := by rw [← huniv_eq]
      _ = ∑ i : Fin r, ∑ v ∈ P i, #(P (c v)) := Finset.sum_biUnion hdisj
      _ = ∑ i : Fin r, ∑ _v ∈ P i, #(P i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v hv ↦ by
            rw [(Finset.mem_filter.mp hv).2]
      _ = ∑ i : Fin r, (#(P i)) ^ 2 := by simp [Finset.sum_const, smul_eq_mul, sq]
  have hle : ∀ v : V, #(P (c v)) ≤ Fintype.card V := fun v ↦ by
    simpa using Finset.card_le_univ (P (c v))
  have htot : (∑ v : V, (SimpleGraph.completeMultipartite c).degree v) + ∑ v : V, #(P (c v)) =
      (Fintype.card V) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : V, ((SimpleGraph.completeMultipartite c).degree v + #(P (c v)))
        = ∑ _v : V, Fintype.card V := Finset.sum_congr rfl fun v _ ↦ by
            rw [hdeg v, Nat.sub_add_cancel (hle v)]
      _ = (Fintype.card V) ^ 2 := by simp [sq]
  rw [hsum_deg, hpart] at htot
  exact (Nat.eq_sub_of_add_eq htot).symm.symm

/-- The set of vertices incident to at least one monochromatic class-edge of `G` under `c`. -/
def classEdgeVertices {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ G.monoEdges c, v ∈ e

theorem mem_classEdgeVertices_iff {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) {v : V} :
    v ∈ classEdgeVertices G c ↔ ∃ e ∈ G.monoEdges c, v ∈ e := by
  simp [classEdgeVertices]

/-! ### `x`-Farness and Multipartite Edit Distance `D_r(G)` -/

/-- A graph `G` is `x`-far from being `r`-partite if every subgraph `G' ≤ G` with strictly more
than `e(G) - x` edges has chromatic number strictly exceeding `r` (i.e. is not `r`-colorable). -/
def IsFarFromPartite {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (x : ℝ) : Prop :=
  ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    G' ≤ G → (G.edgeFinset.card : ℝ) - x < (G'.edgeFinset.card : ℝ) → ¬ G'.Colorable r

theorem isFarFromPartite_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (x : ℝ) :
    IsFarFromPartite G r x ↔
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        G' ≤ G → (G.edgeFinset.card : ℝ) - x < (G'.edgeFinset.card : ℝ) → ¬ G'.Colorable r :=
  Iff.rfl

theorem isFarFromPartite_iff_le_partiteDist {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    IsFarFromPartite G r x ↔ x ≤ (G.partiteDist r : ℝ) := by
  classical
  constructor
  · intro hfar
    obtain ⟨c, hc⟩ := G.exists_card_monoEdges_eq_partiteDist hr
    let G' := G.deleteEdges (G.monoEdges c : Set (Sym2 V))
    have hG'le : G' ≤ G := SimpleGraph.deleteEdges_le _
    have hG'col : G'.Colorable r := G.colorable_deleteEdges_monoEdges c
    have hcard : #G'.edgeFinset + #(G.monoEdges c) = #G.edgeFinset := by
      have hset : G'.edgeFinset = G.edgeFinset \ G.monoEdges c := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp [G', SimpleGraph.mem_edgeFinset]
      rw [hset, Finset.card_sdiff_add_card_eq_card (G.monoEdges_subset_edgeFinset c)]
    have hle := hfar G' hG'le
    by_contra! hgt
    apply hle _ hG'col
    have : (#G'.edgeFinset : ℝ) = (#G.edgeFinset : ℝ) - (G.partiteDist r : ℝ) := by
      have h1 : (#G'.edgeFinset : ℝ) + (#(G.monoEdges c) : ℝ) = (#G.edgeFinset : ℝ) := by
        exact_mod_cast hcard
      rw [hc] at h1
      linarith
    linarith
  · intro hx G' _ hG'le hgt ⟨f⟩
    have hsub : G.monoEdges f ⊆ G.edgeFinset \ G'.edgeFinset := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_monoEdges] at he
      refine Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr he.1, ?_⟩
      intro hmem
      rw [SimpleGraph.mem_edgeFinset] at hmem
      exact f.valid hmem he.2
    have hcard_le : #(G.monoEdges f) ≤ #G.edgeFinset - #G'.edgeFinset := by
      have hmono : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
      rw [← Finset.card_sdiff_of_subset hmono]
      exact Finset.card_le_card hsub
    have hdist : G.partiteDist r ≤ #G.edgeFinset - #G'.edgeFinset :=
      (G.partiteDist_le_card_monoEdges f).trans hcard_le
    have hle_edge : #G'.edgeFinset ≤ #G.edgeFinset :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hG'le)
    have hdistR : (G.partiteDist r : ℝ) ≤ (#G.edgeFinset : ℝ) - (#G'.edgeFinset : ℝ) := by
      have h1 : (G.partiteDist r : ℝ) + (#G'.edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) := by
        exact_mod_cast (by omega : G.partiteDist r + #G'.edgeFinset ≤ #G.edgeFinset)
      linarith
    linarith

theorem mul_partiteDist_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    r * G.partiteDist r ≤ #G.edgeFinset := by
  classical
  let allOn (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S
  let monoOn (c : V → Fin r) (S : Finset V) : Finset (Sym2 V) :=
    (G.monoEdges c).filter fun e ↦ ∀ v ∈ e, v ∈ S
  have h_peel : ∀ (S : Finset V), ∃ c : V → Fin r, r * #(monoOn c S) ≤ #(allOn S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ ⟨0, hr⟩, ?_⟩
      have hm : monoOn (fun _ ↦ ⟨0, hr⟩) ∅ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with | _ u _ =>
        have := (Finset.mem_filter.mp he).2 u (by simp)
        simp at this
      rw [hm, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    | @insert x S hx ih =>
      obtain ⟨c, hc⟩ := ih
      let degIn (i : Fin r) : ℕ := #(S.filter fun u ↦ G.Adj x u ∧ c u = i)
      obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r)) degIn
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      let c' : V → Fin r := fun v ↦ if v = x then i0 else c v
      refine ⟨c', ?_⟩
      have htot_deg : ∑ i : Fin r, degIn i = #(S.filter (G.Adj x)) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          exact hij (hu1.2.2.symm.trans hu2.2.2)
      have hi0_mul : r * degIn i0 ≤ #(S.filter (G.Adj x)) := by
        calc r * degIn i0 = ∑ _i : Fin r, degIn i0 := by simp
          _ ≤ ∑ i : Fin r, degIn i := Finset.sum_le_sum fun i hi ↦ hi0 i hi
          _ = #(S.filter (G.Adj x)) := htot_deg
      let Ex_all := (S.filter (G.Adj x)).image (fun u ↦ s(x, u))
      let Ex_mono := (S.filter fun u ↦ G.Adj x u ∧ c u = i0).image (fun u ↦ s(x, u))
      have hinj : Function.Injective (fun u ↦ s(x, u)) := by
        intro a b hab
        simp only [Sym2.eq_iff] at hab
        rcases hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have h_all_eq : allOn (insert x S) = allOn S ∪ Ex_all := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [allOn, Ex_all, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          SimpleGraph.mem_edgeFinset, Sym2.mem_iff, Finset.mem_insert, Sym2.eq_iff]
        constructor
        · rintro ⟨huv, hmem⟩
          have hu : u = x ∨ u ∈ S := hmem u (Or.inl rfl)
          have hv : v = x ∨ v ∈ S := hmem v (Or.inr rfl)
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact False.elim (G.loopless.irrefl _ huv)
          · exact Or.inr ⟨v, ⟨hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨u, ⟨hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨huv, fun w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
        · rintro (⟨huv, hmem⟩ | ⟨w, ⟨hw, hxw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact ⟨huv, fun y hy ↦ Or.inr (hmem y hy)⟩
          · exact ⟨hxw, fun y hy ↦ hy.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (h ▸ hw))⟩
          · exact ⟨hxw.symm, fun y hy ↦ hy.elim (fun h ↦ Or.inr (h ▸ hw)) (fun h ↦ Or.inl h)⟩
      have h_all_disj : Disjoint (allOn S) Ex_all := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Ex_all, Finset.mem_image, Finset.mem_filter] at he2
        obtain ⟨u, _, rfl⟩ := he2
        exact hx ((Finset.mem_filter.mp he1).2 x (by simp))
      have h_mono_eq : monoOn c' (insert x S) = monoOn c S ∪ Ex_mono := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [monoOn, Ex_mono, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          SimpleGraph.mem_monoEdges, Sym2.mem_iff, Finset.mem_insert, Sym2.eq_iff]
        constructor
        · rintro ⟨⟨huv, hceq⟩, hmem⟩
          rcases hmem u (Or.inl rfl) with hux | hu <;>
            rcases hmem v (Or.inr rfl) with hvx | hv
          · exact False.elim (G.loopless.irrefl x (by rwa [hux, hvx] at huv))
          · have hvne : v ≠ x := fun h ↦ hx (h ▸ hv)
            have hce : c' u = i0 := by simp [c', hux]
            have hcv : c' v = c v := by simp [c', hvne]
            exact Or.inr ⟨v, ⟨hv, hux ▸ huv, hcv ▸ hceq.symm.trans hce⟩, Or.inl ⟨hux.symm, rfl⟩⟩
          · have hune : u ≠ x := fun h ↦ hx (h ▸ hu)
            have hce : c' v = i0 := by simp [c', hvx]
            have hcu : c' u = c u := by simp [c', hune]
            exact Or.inr ⟨u, ⟨hu, hvx ▸ huv.symm, hcu ▸ hceq.trans hce⟩, Or.inr ⟨hvx.symm, rfl⟩⟩
          · have hune : u ≠ x := fun h ↦ hx (h ▸ hu)
            have hvne : v ≠ x := fun h ↦ hx (h ▸ hv)
            have hcu : c' u = c u := by simp [c', hune]
            have hcv : c' v = c v := by simp [c', hvne]
            exact Or.inl ⟨⟨huv, hcu ▸ hcv ▸ hceq⟩,
              fun w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
        · rintro (⟨⟨huv, hceq⟩, hmem⟩ | ⟨w, ⟨hw, hxw, hcw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · have hu : u ∈ S := hmem u (Or.inl rfl)
            have hv : v ∈ S := hmem v (Or.inr rfl)
            have hux : u ≠ x := fun h ↦ hx (h ▸ hu)
            have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
            exact ⟨⟨huv, by simp [c', hux, hvx, hceq]⟩,
              fun y hy ↦ Or.inr (hmem y hy)⟩
          · have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
            exact ⟨⟨hxw, by simp [c', hwx, hcw]⟩,
              fun y hy ↦ hy.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (h ▸ hw))⟩
          · have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
            exact ⟨⟨hxw.symm, by simp [c', hwx, hcw]⟩,
              fun y hy ↦ hy.elim (fun h ↦ Or.inr (h ▸ hw)) (fun h ↦ Or.inl h)⟩
      have h_mono_disj : Disjoint (monoOn c S) Ex_mono := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Ex_mono, Finset.mem_image, Finset.mem_filter] at he2
        obtain ⟨u, _, rfl⟩ := he2
        exact hx ((Finset.mem_filter.mp he1).2 x (by simp))
      rw [h_all_eq, Finset.card_union_of_disjoint h_all_disj,
        h_mono_eq, Finset.card_union_of_disjoint h_mono_disj]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, Nat.mul_add]
      exact Nat.add_le_add hc hi0_mul
  obtain ⟨c, hc⟩ := h_peel Finset.univ
  have h1 : monoOn c Finset.univ = G.monoEdges c := by
    ext e; simp [monoOn]
  have h2 : allOn Finset.univ = G.edgeFinset := by
    ext e; simp [allOn]
  rw [h1, h2] at hc
  exact (Nat.mul_le_mul_left r (G.partiteDist_le_card_monoEdges c)).trans hc

/-! ### Structural Family `ℋ` -/

/-- Structural characterization of `H ∈ ℋ` (`Katona.tex:190-200`, `204`) with partition
`c : V → Fin r`. -/
structure IsInFamilyH {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Fin r) (s t : ℕ) : Prop where
  edge_card : #H.edgeFinset = turanNumber (Fintype.card V) r + t
  classEdges_card : #(H.monoEdges c) = s
  classEdges_matching : ∀ e₁ ∈ H.monoEdges c, ∀ e₂ ∈ H.monoEdges c,
    e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset
  missingCrossEdges_le : #(missingCrossEdges H c) ≤ s - t
  missing_incident_classEdge : ∀ u v : V, s(u, v) ∈ missingCrossEdges H c →
    u ∈ classEdgeVertices H c ∨ v ∈ classEdgeVertices H c
  missing_both_incident_if_mixed :
    (¬ ∃ i : Fin r, ∀ u v : V, s(u, v) ∈ H.monoEdges c → c u = i) →
    ∀ u v : V, s(u, v) ∈ missingCrossEdges H c →
      u ∈ classEdgeVertices H c ∧ v ∈ classEdgeVertices H c

/-- Membership in the structural family `ℋ` (`Katona.tex:190-200`, `204`). -/
def FamilyH {V : Type*} [Fintype V] [DecidableEq V] (r s t : ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∃ c : V → Fin r, IsInFamilyH H c s t

theorem familyH_def {V : Type*} [Fintype V] [DecidableEq V] (r s t : ℕ)
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    FamilyH r s t H ↔ ∃ c : V → Fin r, IsInFamilyH H c s t :=
  Iff.rfl

/-! ### Constructions `G₁`, `G₂`, `G₃` and Conjecture `Katona1` -/

/-- The cross-edge deletion count `α := s - t - a² - 1_{2 ∤ n} a` (`Katona.tex:134, 152`). -/
@[expose] def alphaOffset (n s t a : ℕ) : ℤ :=
  (s : ℤ) - t - (a : ℤ) ^ 2 - if n % 2 = 1 then (a : ℤ) else 0

theorem alphaOffset_def (n s t a : ℕ) :
    alphaOffset n s t a =
      (s : ℤ) - t - (a : ℤ) ^ 2 - if n % 2 = 1 then (a : ℤ) else 0 :=
  rfl

/-- **Construction 1** (`Katona.tex:129-140`): graph `G₁` on `Fin n` with `|A| = ⌈n/2⌉ + a`,
`|B| = ⌊n/2⌋ - a`, `s - 1` matching edges `{2k, 2k+1}` in `A`, 1 edge `{|A|, |A|+1}` in `B`,
and `α` deleted cross-edges `{|A|, 2k}`. -/
@[expose] def graphG1 (n s t a : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      (if i.1 < (n + 1) / 2 + a then
        if j.1 < (n + 1) / 2 + a then i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < s - 1
        else
          ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧ i.1 % 2 = 0)
      else
        if j.1 < (n + 1) / 2 + a then
          ¬ (i.1 = (n + 1) / 2 + a ∧ j.1 < 2 * (alphaOffset n s t a).toNat ∧ j.1 % 2 = 0)
        else
          (i.1 = (n + 1) / 2 + a ∧ j.1 = (n + 1) / 2 + a + 1) ∨
            (i.1 = (n + 1) / 2 + a + 1 ∧ j.1 = (n + 1) / 2 + a))
  symm := ⟨fun i j ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    by_cases hi : i.1 < (n + 1) / 2 + a <;> by_cases hj : j.1 < (n + 1) / 2 + a <;>
      simp only [hi, hj, ↓reduceIte] at h ⊢
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact h
    · exact h
    · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelGraphG1Adj (n s t a : ℕ) : DecidableRel (graphG1 n s t a).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Formula `\eqref{constr1}` (`Katona.tex:138`) for `T_3(G₁)` as a function of `a`. -/
@[expose] def constr1Formula (n s t a : ℕ) : ℤ :=
  ((s : ℤ) - 1) * ((n / 2 : ℕ) - a) + (((n + 1) / 2 : ℕ) + a) - 2 * alphaOffset n s t a

theorem constr1Formula_def (n s t a : ℕ) :
    constr1Formula n s t a =
      ((s : ℤ) - 1) * ((n / 2 : ℕ) - a) + (((n + 1) / 2 : ℕ) + a) - 2 * alphaOffset n s t a :=
  rfl

/-- Minimum triangle count over all admissible `a ≥ 0` in Construction 1 (`Katona.tex:138-140`). -/
def minG1Triangles (n s t : ℕ) : ℤ :=
  let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
  if h : S.Nonempty then (S.image (constr1Formula n s t)).min' (Finset.image_nonempty.mpr h) else 0

theorem minG1Triangles_def (n s t : ℕ) :
    minG1Triangles n s t =
      let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
      if h : S.Nonempty then
        (S.image (constr1Formula n s t)).min' (Finset.image_nonempty.mpr h)
      else 0 :=
  (rfl)

theorem minG1Triangles_le {n s t a : ℕ} (ha : 0 ≤ alphaOffset n s t a) :
    minG1Triangles n s t ≤ constr1Formula n s t a := by
  have ha_le : a < s + 1 := by
    have h1 : (a : ℤ) ^ 2 ≤ (s : ℤ) - t - if n % 2 = 1 then (a : ℤ) else 0 := by
      have := ha; rw [alphaOffset_def] at this; linarith
    have h2 : (a : ℤ) ^ 2 ≤ (s : ℤ) := by
      split_ifs at h1 <;> nlinarith
    have h3 : a * a ≤ s := by exact_mod_cast (by nlinarith : (a : ℤ) * a ≤ s)
    have h4 : a ≤ a * a := Nat.le_mul_self a
    omega
  let S := (Finset.range (s + 1)).filter fun k ↦ 0 ≤ alphaOffset n s t k
  have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_le, ha⟩
  have hne : S.Nonempty := ⟨a, hmem⟩
  change (if h : S.Nonempty then _ else 0) ≤ _
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- **Construction 2** (`Katona.tex:142-156`): graph `G₂` on `Fin n` with `|A| = ⌈n/2⌉ + a`,
`|B| = ⌊n/2⌋ - a`, `s` matching edges `{2k, 2k+1}` in `A`, no edges in `B`, and `α` deleted
cross-edges `{|A|, 2k}`. -/
@[expose] def graphG2 (n s t a : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      (if i.1 < (n + 1) / 2 + a then
        if j.1 < (n + 1) / 2 + a then i.1 / 2 = j.1 / 2 ∧ i.1 / 2 < s
        else
          ¬ (j.1 = (n + 1) / 2 + a ∧ i.1 < 2 * (alphaOffset n s t a).toNat ∧ i.1 % 2 = 0)
      else
        if j.1 < (n + 1) / 2 + a then
          ¬ (i.1 = (n + 1) / 2 + a ∧ j.1 < 2 * (alphaOffset n s t a).toNat ∧ j.1 % 2 = 0)
        else False)
  symm := ⟨fun i j ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    by_cases hi : i.1 < (n + 1) / 2 + a <;> by_cases hj : j.1 < (n + 1) / 2 + a <;>
      simp only [hi, hj, ↓reduceIte] at h ⊢
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact h
    · exact h⟩
  loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelGraphG2Adj (n s t a : ℕ) : DecidableRel (graphG2 n s t a).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Formula `\eqref{constr2}` (`Katona.tex:155`) for `T_3(G₂)` as a function of `a`. -/
@[expose] def constr2Formula (n s t a : ℕ) : ℤ :=
  (s : ℤ) * ((n / 2 : ℕ) - a) - alphaOffset n s t a

theorem constr2Formula_def (n s t a : ℕ) :
    constr2Formula n s t a = (s : ℤ) * ((n / 2 : ℕ) - a) - alphaOffset n s t a :=
  rfl

/-- Minimum triangle count over all admissible `a ≥ 0` in Construction 2 (`Katona.tex:155-157`). -/
def minG2Triangles (n s t : ℕ) : ℤ :=
  let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
  if h : S.Nonempty then (S.image (constr2Formula n s t)).min' (Finset.image_nonempty.mpr h) else 0

theorem minG2Triangles_def (n s t : ℕ) :
    minG2Triangles n s t =
      let S := (Finset.range (s + 1)).filter fun a ↦ 0 ≤ alphaOffset n s t a
      if h : S.Nonempty then
        (S.image (constr2Formula n s t)).min' (Finset.image_nonempty.mpr h)
      else 0 :=
  (rfl)

theorem minG2Triangles_le {n s t a : ℕ} (ha : 0 ≤ alphaOffset n s t a) :
    minG2Triangles n s t ≤ constr2Formula n s t a := by
  have ha_le : a < s + 1 := by
    have h1 : (a : ℤ) ^ 2 ≤ (s : ℤ) - t - if n % 2 = 1 then (a : ℤ) else 0 := by
      have := ha; rw [alphaOffset_def] at this; linarith
    have h2 : (a : ℤ) ^ 2 ≤ (s : ℤ) := by
      split_ifs at h1 <;> nlinarith
    have h3 : a * a ≤ s := by exact_mod_cast (by nlinarith : (a : ℤ) * a ≤ s)
    have h4 : a ≤ a * a := Nat.le_mul_self a
    omega
  let S := (Finset.range (s + 1)).filter fun k ↦ 0 ≤ alphaOffset n s t k
  have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_le, ha⟩
  have hne : S.Nonempty := ⟨a, hmem⟩
  change (if h : S.Nonempty then _ else 0) ≤ _
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- **Construction 3** (`Katona.tex:177-181`): graph `G₃` on `Fin n` obtained from `turanGraph n r`
by deleting the cross-edge `{0, 1}` (between `V₀` and `V₁`) and adding class-edges `{0, r}` in
`V₀` and `{1, r + 1}` in `V₁`. -/
@[expose] def graphG3 (n r : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      (((turanGraph n r).Adj i j ∧ ¬ ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0))) ∨
        ((i.1 = 0 ∧ j.1 = r) ∨ (i.1 = r ∧ j.1 = 0)) ∨
        ((i.1 = 1 ∧ j.1 = r + 1) ∨ (i.1 = r + 1 ∧ j.1 = 1)))
  symm := ⟨fun i j ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hadj, hcross⟩ | h | h
    · exact Or.inl ⟨hadj.symm, fun h' ↦ hcross (by tauto)⟩
    · exact Or.inr (Or.inl (by tauto))
    · exact Or.inr (Or.inr (by tauto))⟩
  loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelGraphG3Adj (n r : ℕ) : DecidableRel (graphG3 n r).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The part sizes of `turanGraph n r`, ordered `|V₀| ≥ |V₁| ≥ ⋯ ≥ |V_{r-1}|`. -/
@[expose] def turanPartSize (n r i : ℕ) : ℕ :=
  n / r + if i < n % r then 1 else 0

theorem turanPartSize_def (n r i : ℕ) :
    turanPartSize n r i = n / r + if i < n % r then 1 else 0 :=
  rfl

/-- Exact clique count `( |V₀| + |V₁| - 2 ) * ∏_{i = 2}^{r - 1} |Vᵢ|` of `G₃`
(`Katona.tex:180, 316-320`). -/
@[expose] def g3CliqueFormula (n r : ℕ) : ℕ :=
  (turanPartSize n r 0 + turanPartSize n r 1 - 2) *
    ∏ i ∈ (Finset.range r).filter (2 ≤ ·), turanPartSize n r i

theorem g3CliqueFormula_def (n r : ℕ) :
    g3CliqueFormula n r =
      (turanPartSize n r 0 + turanPartSize n r 1 - 2) *
        ∏ i ∈ (Finset.range r).filter (2 ≤ ·), turanPartSize n r i :=
  rfl

/-- **Conjecture 1** (Xiao–Katona, `Katona.tex:120-127`, ), refuted in
`TriangleConstruction.lean`. -/
def Katona1Conjecture : Prop :=
  ∀ t s : ℕ, 0 < t → t < s → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      #G.edgeFinset = n ^ 2 / 4 + t →
      s ≤ cliqueCoveringNumber G 3 →
      ((s : ℤ) - 1) * ((n + 1) / 2 : ℕ) + (n / 2 : ℕ) - 2 * ((s : ℤ) - t) ≤
        (#(G.cliqueFinset 3) : ℤ)

theorem katona1Conjecture_def :
    Katona1Conjecture ↔
      ∀ t s : ℕ, 0 < t → t < s → ∃ N : ℕ, ∀ n ≥ N,
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n →
          #G.edgeFinset = n ^ 2 / 4 + t →
          s ≤ cliqueCoveringNumber G 3 →
          ((s : ℤ) - 1) * ((n + 1) / 2 : ℕ) + (n / 2 : ℕ) - 2 * ((s : ℤ) - t) ≤
            (#(G.cliqueFinset 3) : ℤ) :=
  Iff.rfl

end Papers.arxiv_2003_12917
