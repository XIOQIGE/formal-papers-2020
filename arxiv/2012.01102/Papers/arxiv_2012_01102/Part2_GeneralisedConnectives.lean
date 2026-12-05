module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Prelims
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Section 9: Graphs as Generalised Connectives

Formalization of Section 9 of Acclavio, Horne, and Straßburger (2022),
*An Analytic Propositional Proof System on Graphs*, comparing connectives-as-graphs in `GS`
against multiplicative generalised connectives-as-partitions in `MLLgen`:

1. Set partitions of `Fin n`, bipartite incidence multigraphs, orthogonality, and the
   equivalence with simple-graph treehood plus distinct block intersections;
2. The Girard / Danos–Regnier 4-ary dual connectives `G₄` and `Ḡ₄`;
3. Connectives-as-partitions and the sequent system `MLLgen`;
4. Unprovability of the six `G₄` implication patterns in `MLLgen`;
5. Provability of all twelve `P₄` implication patterns in `GS`, showing non-equivalence of
   `MLLgen` and `GS`;
6. Symmetry groups of `G₄`, `Ḡ₄`, and `P₄`, orbit counts (`3` vs `12`), self-duality of `P₄`
   up to permutation, and the packaging problem for `Ḡ₄ ⅋ G₄` in `MLLgen`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Set partitions, bipartite incidence multigraphs, and orthogonality -/

/-- Set partitions of `{0, …, n - 1}` represented as `Finpartition Finset.univ`. -/
public abbrev SetPartitionFin (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- The unique block of a partition `p : SetPartitionFin n` containing `i : Fin n`. -/
@[expose] public def SetPartitionFin.partOf {n : ℕ} (p : SetPartitionFin n) (i : Fin n) :
    p.parts :=
  ⟨p.part i, p.part_mem.mpr (Finset.mem_univ i)⟩

public theorem SetPartitionFin.partOf_def {n : ℕ} (p : SetPartitionFin n) (i : Fin n) :
    p.partOf i = ⟨p.part i, p.part_mem.mpr (Finset.mem_univ i)⟩ := rfl

@[simp] public theorem SetPartitionFin.mem_partOf_self {n : ℕ} (p : SetPartitionFin n)
    (i : Fin n) : i ∈ (p.partOf i).1 :=
  p.mem_part_self.mpr (Finset.mem_univ i)

public theorem SetPartitionFin.partOf_eq_iff {n : ℕ} (p : SetPartitionFin n) (i : Fin n)
    (B : p.parts) : p.partOf i = B ↔ i ∈ B.1 := by
  rw [Subtype.ext_iff, SetPartitionFin.partOf_def]
  exact p.part_eq_iff_mem B.2

/-- Endpoints `(partOf p i, partOf q i)` of the edge labeled `i : Fin n` in the bipartite
incidence multigraph of `p, q : SetPartitionFin n`. -/
@[expose] public def incidenceEdge {n : ℕ} (p q : SetPartitionFin n) (i : Fin n) :
    p.parts × q.parts :=
  (p.partOf i, q.partOf i)

public theorem incidenceEdge_def {n : ℕ} (p q : SetPartitionFin n) (i : Fin n) :
    incidenceEdge p q i = (p.partOf i, q.partOf i) := rfl

/-- Step predicate for an edge `i : Fin n` joining `u` and `v` in the bipartite incidence
multigraph of `p` and `q`. -/
@[expose] public def IncidenceStep {n : ℕ} (p q : SetPartitionFin n)
    (u v : p.parts ⊕ q.parts) (i : Fin n) : Prop :=
  (u = Sum.inl (p.partOf i) ∧ v = Sum.inr (q.partOf i)) ∨
  (u = Sum.inr (q.partOf i) ∧ v = Sum.inl (p.partOf i))

public theorem IncidenceStep_def {n : ℕ} (p q : SetPartitionFin n)
    (u v : p.parts ⊕ q.parts) (i : Fin n) :
    IncidenceStep p q u v i =
      ((u = Sum.inl (p.partOf i) ∧ v = Sum.inr (q.partOf i)) ∨
       (u = Sum.inr (q.partOf i) ∧ v = Sum.inl (p.partOf i))) := rfl

@[simp] public theorem incidenceStep_iff {n : ℕ} (p q : SetPartitionFin n)
    (u v : p.parts ⊕ q.parts) (i : Fin n) :
    IncidenceStep p q u v i ↔
      (u = Sum.inl (p.partOf i) ∧ v = Sum.inr (q.partOf i)) ∨
      (u = Sum.inr (q.partOf i) ∧ v = Sum.inl (p.partOf i)) := Iff.rfl

/-- Walks in the bipartite incidence multigraph of `p` and `q`, tracking edge labels in `Fin n`. -/
public inductive IncidenceWalk {n : ℕ} (p q : SetPartitionFin n) :
    p.parts ⊕ q.parts → p.parts ⊕ q.parts → Type
  | nil {u : p.parts ⊕ q.parts} : IncidenceWalk p q u u
  | cons {u v w : p.parts ⊕ q.parts} (i : Fin n) (h : IncidenceStep p q u v i) :
      IncidenceWalk p q v w → IncidenceWalk p q u w

/-- The list of edge labels traversed by a multigraph walk. -/
@[expose] public def IncidenceWalk.edges {n : ℕ} {p q : SetPartitionFin n} :
    {u v : p.parts ⊕ q.parts} → IncidenceWalk p q u v → List (Fin n)
  | _, _, .nil => []
  | _, _, .cons i _ w => i :: w.edges

@[simp] public theorem IncidenceWalk.edges_nil {n : ℕ} {p q : SetPartitionFin n}
    {u : p.parts ⊕ q.parts} : (IncidenceWalk.nil (p := p) (q := q) (u := u)).edges = [] := rfl

@[simp] public theorem IncidenceWalk.edges_cons {n : ℕ} {p q : SetPartitionFin n}
    {u v w : p.parts ⊕ q.parts} (i : Fin n) (h : IncidenceStep p q u v i)
    (r : IncidenceWalk p q v w) : (IncidenceWalk.cons i h r).edges = i :: r.edges := rfl

/-- Underlying simple bipartite incidence graph of `p` and `q` on `p.parts ⊕ q.parts`. -/
@[expose] public def incidenceGraph {n : ℕ} (p q : SetPartitionFin n) :
    SimpleGraph (p.parts ⊕ q.parts) where
  Adj u v := ∃ i : Fin n, IncidenceStep p q u v i
  symm := ⟨by
    rintro u v ⟨i, h | h⟩
    · exact ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨i, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inr_ne_inl (h1.symm.trans h2)⟩

@[simp] public theorem incidenceGraph_adj {n : ℕ} (p q : SetPartitionFin n)
    (u v : p.parts ⊕ q.parts) :
    (incidenceGraph p q).Adj u v ↔ ∃ i : Fin n, IncidenceStep p q u v i := Iff.rfl

/-- Connectedness of the bipartite incidence multigraph of `p` and `q`. -/
@[expose] public def IncidenceMultigraphConnected {n : ℕ} (p q : SetPartitionFin n) : Prop :=
  Nonempty (p.parts ⊕ q.parts) ∧
    ∀ u v : p.parts ⊕ q.parts, Nonempty (IncidenceWalk p q u v)

/-- Acyclicity of the bipartite incidence multigraph of `p` and `q`: every closed trail
(closed walk with pairwise distinct edge labels) is empty. -/
@[expose] public def IncidenceMultigraphAcyclic {n : ℕ} (p q : SetPartitionFin n) : Prop :=
  ∀ (u : p.parts ⊕ q.parts) (w : IncidenceWalk p q u u), w.edges.Nodup → w.edges = []

/-- Two partitions `p, q : SetPartitionFin n` are orthogonal iff their bipartite incidence
multigraph is connected and acyclic. -/
@[expose] public def AreOrthogonalPartitions {n : ℕ} (p q : SetPartitionFin n) : Prop :=
  IncidenceMultigraphConnected p q ∧ IncidenceMultigraphAcyclic p q

public theorem AreOrthogonalPartitions_def {n : ℕ} (p q : SetPartitionFin n) :
    AreOrthogonalPartitions p q =
      (IncidenceMultigraphConnected p q ∧ IncidenceMultigraphAcyclic p q) := rfl

@[simp] public theorem areOrthogonalPartitions_iff {n : ℕ} (p q : SetPartitionFin n) :
    AreOrthogonalPartitions p q ↔
      IncidenceMultigraphConnected p q ∧ IncidenceMultigraphAcyclic p q := Iff.rfl

/-- Two sets of partitions `P, Q` are orthogonal iff every `p ∈ P` is orthogonal to every
`q ∈ Q`. -/
@[expose] public def AreOrthogonalPartitionSets {n : ℕ}
    (P Q : Set (SetPartitionFin n)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, AreOrthogonalPartitions p q

public theorem AreOrthogonalPartitionSets_def {n : ℕ} (P Q : Set (SetPartitionFin n)) :
    AreOrthogonalPartitionSets P Q = (∀ p ∈ P, ∀ q ∈ Q, AreOrthogonalPartitions p q) := rfl

@[simp] public theorem areOrthogonalPartitionSets_iff {n : ℕ} (P Q : Set (SetPartitionFin n)) :
    AreOrthogonalPartitionSets P Q ↔ ∀ p ∈ P, ∀ q ∈ Q, AreOrthogonalPartitions p q := Iff.rfl

private def IncidenceWalk.toSimpleWalk {n : ℕ} {p q : SetPartitionFin n} :
    {u v : p.parts ⊕ q.parts} → IncidenceWalk p q u v → (incidenceGraph p q).Walk u v
  | _, _, .nil => .nil
  | _, _, .cons i h w => .cons ⟨i, h⟩ w.toSimpleWalk

private theorem IncidenceWalk.toSimpleWalk_edges {n : ℕ} {p q : SetPartitionFin n}
    {u v : p.parts ⊕ q.parts} (w : IncidenceWalk p q u v) :
    w.toSimpleWalk.edges =
      w.edges.map (fun i ↦ s(Sum.inl (p.partOf i), Sum.inr (q.partOf i))) := by
  induction w with
  | nil => rfl
  | cons i h r ih =>
    have hadj : (incidenceGraph p q).Adj _ _ := ⟨i, h⟩
    change (SimpleGraph.Walk.cons hadj r.toSimpleWalk).edges =
      s(Sum.inl (p.partOf i), Sum.inr (q.partOf i)) ::
        r.edges.map (fun i ↦ s(Sum.inl (p.partOf i), Sum.inr (q.partOf i)))
    rw [SimpleGraph.Walk.edges_cons, ih]
    congr 1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

private noncomputable def simpleWalkToIncidenceWalk {n : ℕ} {p q : SetPartitionFin n} :
    {u v : p.parts ⊕ q.parts} → (incidenceGraph p q).Walk u v → IncidenceWalk p q u v
  | _, _, .nil => .nil
  | _, _, .cons h w =>
      .cons (Classical.choose h) (Classical.choose_spec h) (simpleWalkToIncidenceWalk w)

private theorem simpleWalkToIncidenceWalk_edges_map {n : ℕ} {p q : SetPartitionFin n}
    {u v : p.parts ⊕ q.parts} (w : (incidenceGraph p q).Walk u v) :
    (simpleWalkToIncidenceWalk w).edges.map
        (fun i ↦ s(Sum.inl (p.partOf i), Sum.inr (q.partOf i))) = w.edges := by
  induction w with
  | nil => rfl
  | cons h r ih =>
    simp only [simpleWalkToIncidenceWalk, IncidenceWalk.edges_cons, List.map_cons,
      SimpleGraph.Walk.edges_cons, ih]
    congr 1
    rcases Classical.choose_spec h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (congrArg₂ (fun a b ↦ s(a, b)) h1 h2).symm
    · exact ((congrArg₂ (fun a b ↦ s(a, b)) h1 h2).trans Sym2.eq_swap).symm

private theorem incidenceMultigraphConnected_iff {n : ℕ} (p q : SetPartitionFin n) :
    IncidenceMultigraphConnected p q ↔ (incidenceGraph p q).Connected :=
  ⟨fun ⟨_, hw⟩ ↦ ⟨fun u v ↦ (hw u v).elim fun w ↦ ⟨w.toSimpleWalk⟩⟩,
   fun hc ↦ ⟨hc.nonempty, fun u v ↦ (hc u v).elim fun w ↦ ⟨simpleWalkToIncidenceWalk w⟩⟩⟩

private theorem sym2_inl_inr_inj {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : s(Sum.inl a₁, Sum.inr b₁) = s(Sum.inl a₂, Sum.inr b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
  · exact False.elim (Sum.inl_ne_inr h1)

private theorem incidenceMultigraphAcyclic_iff {n : ℕ} (p q : SetPartitionFin n) :
    IncidenceMultigraphAcyclic p q ↔
      (incidenceGraph p q).IsAcyclic ∧ Function.Injective (incidenceEdge p q) := by
  constructor
  · intro hAc
    refine ⟨?_, ?_⟩
    · intro u c hc
      let w := simpleWalkToIncidenceWalk c
      have hmap := simpleWalkToIncidenceWalk_edges_map c
      have hnd : w.edges.Nodup := List.Nodup.of_map _ (hmap ▸ hc.edges_nodup)
      have hce : c.edges = [] := by rw [← hmap, hAc u w hnd]; rfl
      have hlen : c.length = 0 := by simpa using congrArg List.length hce
      exact hc.three_le_length.not_gt (by omega)
    · intro i j hij
      by_contra hne
      have hp : p.partOf i = p.partOf j := congrArg Prod.fst hij
      have hq : q.partOf i = q.partOf j := congrArg Prod.snd hij
      let w : IncidenceWalk p q (Sum.inl (p.partOf i)) (Sum.inl (p.partOf i)) :=
        .cons i (Or.inl ⟨rfl, rfl⟩)
          (.cons j (Or.inr ⟨congrArg Sum.inr hq, congrArg Sum.inl hp⟩) .nil)
      have hnd : w.edges.Nodup := by
        change ([i, j] : List (Fin n)).Nodup
        simp [hne]
      have hnil : ([i, j] : List (Fin n)) = [] := hAc _ w hnd
      exact List.cons_ne_nil _ _ hnil
  · rintro ⟨hAc, hInj⟩ u w hnd
    have hmap_inj : Function.Injective
        (fun i : Fin n ↦ s(Sum.inl (p.partOf i), Sum.inr (q.partOf i))) := by
      intro i j hij
      have ⟨hp, hq⟩ := sym2_inl_inr_inj hij
      exact hInj (Prod.ext hp hq)
    have htrail : w.toSimpleWalk.IsTrail := ⟨w.toSimpleWalk_edges ▸ hnd.map hmap_inj⟩
    have hpath : w.toSimpleWalk.IsPath := (hAc.isPath_iff_isTrail w.toSimpleWalk).mpr htrail
    have hnil_simple : w.toSimpleWalk = .nil := by
      cases hw : w.toSimpleWalk with
      | nil => rfl
      | cons hadj r =>
        have hnd' := hpath.support_nodup
        rw [hw] at hnd'
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd'
        exact False.elim (hnd'.1 r.end_mem_support)
    have hlen : w.toSimpleWalk.edges = [] := by rw [hnil_simple]; rfl
    rw [w.toSimpleWalk_edges] at hlen
    exact List.map_eq_nil_iff.mp hlen

/-- Characterization of orthogonal set partitions: the bipartite incidence multigraph is
connected and acyclic iff the underlying simple incidence graph is a tree and no two distinct
elements share the same `(p-block, q-block)` pair. -/
public theorem areOrthogonalPartitions_iff_isTree_and_injective {n : ℕ}
    (p q : SetPartitionFin n) :
    AreOrthogonalPartitions p q ↔
      (incidenceGraph p q).IsTree ∧ Function.Injective (incidenceEdge p q) := by
  rw [areOrthogonalPartitions_iff, incidenceMultigraphConnected_iff,
    incidenceMultigraphAcyclic_iff]
  exact ⟨fun ⟨hc, ha, hi⟩ ↦ ⟨⟨hc, ha⟩, hi⟩, fun ⟨ht, hi⟩ ↦ ⟨ht.1, ht.2, hi⟩⟩

private theorem card_incidenceGraph_edgeSet_of_injective {n : ℕ} (p q : SetPartitionFin n)
    (hInj : Function.Injective (incidenceEdge p q)) :
    Nat.card (incidenceGraph p q).edgeSet = n := by
  let f : Fin n ≃ (incidenceGraph p q).edgeSet :=
    Equiv.ofBijective
      (fun i ↦ ⟨s(Sum.inl (p.partOf i), Sum.inr (q.partOf i)), ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩)
      ⟨fun i j h ↦ by
        have ⟨hp, hq⟩ := sym2_inl_inr_inj (congrArg Subtype.val h)
        exact hInj (Prod.ext hp hq),
       fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨i, Subtype.ext (congrArg₂ (fun a b ↦ s(a, b)) h1.symm h2.symm)⟩
          · exact ⟨i, Subtype.ext (Sym2.eq_swap.trans
              (congrArg₂ (fun a b ↦ s(a, b)) h1.symm h2.symm))⟩⟩
  rw [← Nat.card_congr f, Nat.card_fin]

/-- Orthogonality of `p, q : SetPartitionFin n` implies `|p| + |q| = n + 1`. -/
public theorem AreOrthogonalPartitions.card_add_card {n : ℕ} {p q : SetPartitionFin n}
    (h : AreOrthogonalPartitions p q) :
    p.parts.card + q.parts.card = n + 1 := by
  rw [areOrthogonalPartitions_iff_isTree_and_injective] at h
  rcases h with ⟨ht, hInj⟩
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [card_incidenceGraph_edgeSet_of_injective p q hInj] at hcard
  have hv : Nat.card (p.parts ⊕ q.parts) = p.parts.card + q.parts.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

/-- Finite criterion for orthogonality: connectedness, edge injectivity, and `|p| + |q| = n + 1`. -/
public theorem areOrthogonalPartitions_iff_connected_card_injective {n : ℕ}
    (p q : SetPartitionFin n) :
    AreOrthogonalPartitions p q ↔
      (incidenceGraph p q).Connected ∧
      Function.Injective (incidenceEdge p q) ∧
      p.parts.card + q.parts.card = n + 1 := by
  rw [areOrthogonalPartitions_iff_isTree_and_injective,
    SimpleGraph.isTree_iff_connected_and_card]
  have hv : Nat.card (p.parts ⊕ q.parts) = p.parts.card + q.parts.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  constructor
  · rintro ⟨⟨hc, hcard⟩, hInj⟩
    rw [card_incidenceGraph_edgeSet_of_injective p q hInj, hv] at hcard
    exact ⟨hc, hInj, by omega⟩
  · rintro ⟨hc, hInj, hsum⟩
    refine ⟨⟨hc, ?_⟩, hInj⟩
    rw [card_incidenceGraph_edgeSet_of_injective p q hInj, hv]
    omega

/-- Orthogonality of set partitions is symmetric. -/
public theorem areOrthogonalPartitions_symm {n : ℕ} {p q : SetPartitionFin n}
    (h : AreOrthogonalPartitions p q) : AreOrthogonalPartitions q p := by
  rw [areOrthogonalPartitions_iff_connected_card_injective] at h ⊢
  rcases h with ⟨hc, hInj, hcard⟩
  refine ⟨?_, fun i j hij ↦ hInj (Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij)),
    by omega⟩
  let e : incidenceGraph p q ≃g incidenceGraph q p :=
    { toEquiv := Equiv.sumComm p.parts q.parts
      map_rel_iff' := fun {u v} ↦ by
        rcases u with a | b <;> rcases v with c | d <;>
          simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, incidenceGraph_adj,
            incidenceStep_iff, reduceCtorEq, false_and, and_false, or_false, false_or,
            Sum.inl.injEq, Sum.inr.injEq, exists_false] }
  exact e.connected_iff.mp hc

/-! ### Decidable finite orthogonality checker and Section 9 examples (`n = 3`, `G₄`, `Ḡ₄`) -/

private def finsetPartAdjB {n : ℕ} (P Q : Finset (Finset (Fin n)))
    (u v : Finset (Fin n) ⊕ Finset (Fin n)) : Bool :=
  match u, v with
  | .inl A, .inr B => decide (A ∈ P ∧ B ∈ Q ∧ (A ∩ B).Nonempty)
  | .inr B, .inl A => decide (A ∈ P ∧ B ∈ Q ∧ (A ∩ B).Nonempty)
  | _, _ => false

private def finsetPartReachB {n : ℕ} (P Q : Finset (Finset (Fin n))) :
    ℕ → Finset (Fin n) ⊕ Finset (Fin n) → Finset (Fin n) ⊕ Finset (Fin n) → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      finsetPartReachB P Q k u v ||
      (decide (∃ A ∈ P, finsetPartAdjB P Q u (.inl A) = true ∧
        finsetPartReachB P Q k (.inl A) v = true)) ||
      (decide (∃ B ∈ Q, finsetPartAdjB P Q u (.inr B) = true ∧
        finsetPartReachB P Q k (.inr B) v = true))

private theorem finsetPartReachB_sound {n : ℕ} (p q : SetPartitionFin n) (k : ℕ)
    {u v : p.parts ⊕ q.parts}
    (h : finsetPartReachB p.parts q.parts k
      (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) = true) :
    (incidenceGraph p q).Reachable u v := by
  have adj_of : ∀ (x y : p.parts ⊕ q.parts),
      finsetPartAdjB p.parts q.parts (Sum.map Subtype.val Subtype.val x)
        (Sum.map Subtype.val Subtype.val y) = true → (incidenceGraph p q).Adj x y := by
    rintro (A | B) (C | D) hadj
    · simp [finsetPartAdjB] at hadj
    · simp only [Sum.map_inl, Sum.map_inr, finsetPartAdjB, decide_eq_true_eq] at hadj
      rcases hadj with ⟨_, _, i, hi⟩
      rcases Finset.mem_inter.mp hi with ⟨hA, hD⟩
      exact ⟨i, Or.inl ⟨congrArg Sum.inl ((p.partOf_eq_iff i A).mpr hA).symm,
        congrArg Sum.inr ((q.partOf_eq_iff i D).mpr hD).symm⟩⟩
    · simp only [Sum.map_inl, Sum.map_inr, finsetPartAdjB, decide_eq_true_eq] at hadj
      rcases hadj with ⟨_, _, i, hi⟩
      rcases Finset.mem_inter.mp hi with ⟨hC, hB⟩
      exact ⟨i, Or.inr ⟨congrArg Sum.inr ((q.partOf_eq_iff i B).mpr hB).symm,
        congrArg Sum.inl ((p.partOf_eq_iff i C).mpr hC).symm⟩⟩
    · simp [finsetPartAdjB] at hadj
  induction k generalizing u with
  | zero =>
    simp only [finsetPartReachB, decide_eq_true_eq] at h
    have huv : u = v := by
      rcases u with ⟨A, hA⟩ | ⟨B, hB⟩ <;> rcases v with ⟨C, hC⟩ | ⟨D, hD⟩ <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact congrArg Sum.inr (Subtype.ext h)
    subst huv
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    simp only [finsetPartReachB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h0 | ⟨A, hA, hadj, hr⟩) | ⟨B, hB, hadj, hr⟩
    · exact ih h0
    · exact (adj_of u (.inl ⟨A, hA⟩) hadj).reachable.trans (ih hr)
    · exact (adj_of u (.inr ⟨B, hB⟩) hadj).reachable.trans (ih hr)

private theorem areOrthogonal_of_dec {n : ℕ} (p q : SetPartitionFin n) (k : ℕ)
    (hcard : p.parts.card + q.parts.card = n + 1)
    (hinj : ∀ A ∈ p.parts, ∀ B ∈ q.parts, (A ∩ B).card ≤ 1)
    (rA : Finset (Fin n)) (hrA : rA ∈ p.parts)
    (hreachP : ∀ A ∈ p.parts, finsetPartReachB p.parts q.parts k (.inl rA) (.inl A) = true)
    (hreachQ : ∀ B ∈ q.parts, finsetPartReachB p.parts q.parts k (.inl rA) (.inr B) = true) :
    AreOrthogonalPartitions p q := by
  rw [areOrthogonalPartitions_iff_connected_card_injective]
  have hInj : Function.Injective (incidenceEdge p q) := by
    intro i j hij
    have hp : (p.partOf i).1 = (p.partOf j).1 := congrArg (fun x ↦ x.1.1) hij
    have hq : (q.partOf i).1 = (q.partOf j).1 := congrArg (fun x ↦ x.2.1) hij
    have hi : i ∈ (p.partOf i).1 ∩ (q.partOf i).1 :=
      Finset.mem_inter.mpr ⟨p.mem_partOf_self i, q.mem_partOf_self i⟩
    have hj : j ∈ (p.partOf i).1 ∩ (q.partOf i).1 :=
      Finset.mem_inter.mpr ⟨hp ▸ p.mem_partOf_self j, hq ▸ q.mem_partOf_self j⟩
    exact Finset.card_le_one.mp (hinj _ (p.partOf i).2 _ (q.partOf i).2) i hi j hj
  have hreach : ∀ u : p.parts ⊕ q.parts,
      (incidenceGraph p q).Reachable (Sum.inl ⟨rA, hrA⟩) u := by
    rintro (⟨A, hA⟩ | ⟨B, hB⟩)
    · exact finsetPartReachB_sound p q k (hreachP A hA)
    · exact finsetPartReachB_sound p q k (hreachQ B hB)
  have : Nonempty (p.parts ⊕ q.parts) := ⟨Sum.inl ⟨rA, hrA⟩⟩
  exact ⟨SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v), hInj, hcard⟩

/-- Example partition `p = {{0, 2}, {1}}` on `Fin 3` (`{{1, 3}, {2}}`, L4304). -/
@[expose] public def exPartP : SetPartitionFin 3 where
  parts := {{0, 2}, {1}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0, 2}, {1}} : Finset (Finset (Fin 3))),
      ∀ Y ∈ ({{0, 2}, {1}} : Finset (Finset (Fin 3))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Example partition `q₁ = {{0}, {1}, {2}}` on `Fin 3` (L4304). -/
@[expose] public def exPartQ1 : SetPartitionFin 3 where
  parts := {{0}, {1}, {2}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))),
      ∀ Y ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Example partition `q₂ = {{0}, {1, 2}}` on `Fin 3` (L4304). -/
@[expose] public def exPartQ2 : SetPartitionFin 3 where
  parts := {{0}, {1, 2}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3))),
      ∀ Y ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 3))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Example partition `q₃ = {{0, 1, 2}}` on `Fin 3` (L4304). -/
@[expose] public def exPartQ3 : SetPartitionFin 3 where
  parts := {{0, 1, 2}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))),
      ∀ Y ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Example (L4341): `p = {{0, 2}, {1}}` and `q₂ = {{0}, {1, 2}}` are orthogonal. -/
public theorem exPart_orthogonal_q2 : AreOrthogonalPartitions exPartP exPartQ2 :=
  areOrthogonal_of_dec exPartP exPartQ2 3 (by decide) (by decide) {0, 2} (by decide)
    (by decide) (by decide)

/-- Example (L4341): `p = {{0, 2}, {1}}` and `q₁ = {{0}, {1}, {2}}` are not orthogonal. -/
public theorem exPart_not_orthogonal_q1 : ¬ AreOrthogonalPartitions exPartP exPartQ1 := by
  intro h
  have hc := h.card_add_card
  have h5 : exPartP.parts.card + exPartQ1.parts.card = 5 := by decide
  omega

/-- Example (L4341): `p = {{0, 2}, {1}}` and `q₃ = {{0, 1, 2}}` are not orthogonal. -/
public theorem exPart_not_orthogonal_q3 : ¬ AreOrthogonalPartitions exPartP exPartQ3 := by
  intro h
  have hc := h.card_add_card
  have h3 : exPartP.parts.card + exPartQ3.parts.card = 3 := by decide
  omega

/-! ### 2. Girard / Danos–Regnier 4-ary connectives `G₄` and `Ḡ₄` (`eq:girCon`) -/

/-- First partition `{{0, 1}, {2, 3}}` (`{{1, 2}, {3, 4}}`) of `G₄`. -/
@[expose] public def G4Part1 : SetPartitionFin 4 where
  parts := {{0, 1}, {2, 3}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Second partition `{{0, 3}, {1, 2}}` (`{{1, 4}, {2, 3}}`) of `G₄`. -/
@[expose] public def G4Part2 : SetPartitionFin 4 where
  parts := {{0, 3}, {1, 2}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Third 2-block matching `{{0, 2}, {1, 3}}` (`{{1, 3}, {2, 4}}`) on `Fin 4`. -/
@[expose] public def G4Part3 : SetPartitionFin 4 where
  parts := {{0, 2}, {1, 3}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Partition set describing Girard's 4-ary connective `G₄` (`eq:girCon`). -/
@[expose] public def G4Partitions : Finset (SetPartitionFin 4) := {G4Part1, G4Part2}

public theorem G4Partitions_def : G4Partitions = {G4Part1, G4Part2} := rfl

/-- First partition `{{0, 2}, {1}, {3}}` (`{{1, 3}, {2}, {4}}`) of `Ḡ₄`. -/
@[expose] public def G4DualPart1 : SetPartitionFin 4 where
  parts := {{0, 2}, {1}, {3}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{0, 2}, {1}, {3}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{0, 2}, {1}, {3}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Second partition `{{1, 3}, {0}, {2}}` (`{{2, 4}, {1}, {3}}`) of `Ḡ₄`. -/
@[expose] public def G4DualPart2 : SetPartitionFin 4 where
  parts := {{1, 3}, {0}, {2}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
    (by decide : ∀ X ∈ ({{1, 3}, {0}, {2}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{1, 3}, {0}, {2}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y) A hA B hB hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Partition set describing the dual connective `Ḡ₄` (`eq:girCon`). -/
@[expose] public def G4DualPartitions : Finset (SetPartitionFin 4) := {G4DualPart1, G4DualPart2}

public theorem G4DualPartitions_def : G4DualPartitions = {G4DualPart1, G4DualPart2} := rfl

/-- `G₄` and `Ḡ₄` are orthogonal partition sets (`eq:girCon`). -/
public theorem areOrthogonal_G4_G4Dual :
    AreOrthogonalPartitionSets (G4Partitions : Set (SetPartitionFin 4))
      (G4DualPartitions : Set (SetPartitionFin 4)) := by
  intro p hp q hq
  simp only [G4Partitions_def, G4DualPartitions_def, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact areOrthogonal_of_dec G4Part1 G4DualPart1 4 (by decide) (by decide) {0, 1} (by decide)
      (by decide) (by decide)
  · exact areOrthogonal_of_dec G4Part1 G4DualPart2 4 (by decide) (by decide) {0, 1} (by decide)
      (by decide) (by decide)
  · exact areOrthogonal_of_dec G4Part2 G4DualPart1 4 (by decide) (by decide) {0, 3} (by decide)
      (by decide) (by decide)
  · exact areOrthogonal_of_dec G4Part2 G4DualPart2 4 (by decide) (by decide) {0, 3} (by decide)
      (by decide) (by decide)

/-! ### 3. Connectives-as-partitions and system `MLLgen` -/

/-- A multiplicative generalised connective described by a nonempty finite set of partitions
admitting a nonempty orthogonal partner (`def:mult-gen-con`, L4343–4349). -/
public structure PartitionConnective : Type where
  /-- Arity `n` of the connective. -/
  arity : ℕ
  /-- Nonempty finite set of partitions of `Fin arity` describing the connective's rules. -/
  partitions : Finset (SetPartitionFin arity)
  /-- The partition set is nonempty. -/
  nonempty : partitions.Nonempty
  /-- Existence of a nonempty orthogonal set of partitions (dual connective). -/
  hasOrthogonal :
    ∃ Q : Set (SetPartitionFin arity),
      Q.Nonempty ∧ AreOrthogonalPartitionSets (partitions : Set (SetPartitionFin arity)) Q

/-- The 4-ary Girard connective `G₄` as a `PartitionConnective`. -/
@[expose] public def connG4 : PartitionConnective where
  arity := 4
  partitions := G4Partitions
  nonempty := ⟨G4Part1, by simp [G4Partitions_def]⟩
  hasOrthogonal := ⟨G4DualPartitions, ⟨G4DualPart1, by simp [G4DualPartitions_def]⟩,
    areOrthogonal_G4_G4Dual⟩

/-- The dual 4-ary Girard connective `Ḡ₄` as a `PartitionConnective`. -/
@[expose] public def connG4Dual : PartitionConnective where
  arity := 4
  partitions := G4DualPartitions
  nonempty := ⟨G4DualPart1, by simp [G4DualPartitions_def]⟩
  hasOrthogonal := ⟨G4Partitions, ⟨G4Part1, by simp [G4Partitions_def]⟩,
    fun p hp q hq ↦ areOrthogonalPartitions_symm (areOrthogonal_G4_G4Dual q hq p hp)⟩

/-- Generalised formulas over atoms, `⅋`, `⊗`, and partition connectives (`MLLgen`, L4378). -/
public inductive GenFormula : Type
  | atom (a : Atom) : GenFormula
  | par (φ ψ : GenFormula) : GenFormula
  | tens (φ ψ : GenFormula) : GenFormula
  | conn (C : PartitionConnective) (args : Fin C.arity → GenFormula) : GenFormula

/-- One-sided sequent of generalised formulas in `MLLgen`. -/
public abbrev GenSequent := Multiset GenFormula

/-- Embedding of unit-free `MLL-` formulas into `GenFormula`. -/
@[expose] public def GenFormula.ofMLL : MLLFormula → GenFormula
  | .atom a => .atom a
  | .par φ ψ => .par (GenFormula.ofMLL φ) (GenFormula.ofMLL ψ)
  | .tens φ ψ => .tens (GenFormula.ofMLL φ) (GenFormula.ofMLL ψ)

@[simp] public theorem GenFormula.ofMLL_atom (a : Atom) :
    GenFormula.ofMLL (.atom a) = .atom a := rfl
@[simp] public theorem GenFormula.ofMLL_par (φ ψ : MLLFormula) :
    GenFormula.ofMLL (.par φ ψ) = .par (GenFormula.ofMLL φ) (GenFormula.ofMLL ψ) := rfl
@[simp] public theorem GenFormula.ofMLL_tens (φ ψ : MLLFormula) :
    GenFormula.ofMLL (.tens φ ψ) = .tens (GenFormula.ofMLL φ) (GenFormula.ofMLL ψ) := rfl

/-- Linear implication `φ ⊸ ψ` in `GenFormula` when the antecedent `φ` is an `MLL-` formula. -/
@[expose] public def GenFormula.impMLL (φ : MLLFormula) (ψ : GenFormula) : GenFormula :=
  .par (GenFormula.ofMLL φ.neg) ψ

public theorem GenFormula.impMLL_def (φ : MLLFormula) (ψ : GenFormula) :
    GenFormula.impMLL φ ψ = .par (GenFormula.ofMLL φ.neg) ψ := rfl

/-- Provability in the generalised multiplicative linear logic sequent calculus `MLLgen`
(L4375–4382). -/
public inductive MLLGenProves : GenSequent → Prop
  | ax (a : Atom) : MLLGenProves {.atom a, .atom (atomDual a)}
  | tens {Γ Δ : GenSequent} {φ ψ : GenFormula} :
      MLLGenProves (φ ::ₘ Γ) → MLLGenProves (ψ ::ₘ Δ) →
      MLLGenProves (.tens φ ψ ::ₘ (Γ + Δ))
  | par {Γ : GenSequent} {φ ψ : GenFormula} :
      MLLGenProves (φ ::ₘ ψ ::ₘ Γ) → MLLGenProves (.par φ ψ ::ₘ Γ)
  | mix {Γ Δ : GenSequent} :
      MLLGenProves Γ → MLLGenProves Δ → MLLGenProves (Γ + Δ)
  | conn_rule {C : PartitionConnective} {p : SetPartitionFin C.arity}
      (hp : p ∈ C.partitions) (args : Fin C.arity → GenFormula)
      (ctx : p.parts → GenSequent) :
      (∀ B : p.parts, MLLGenProves (ctx B + B.1.val.map args)) →
      MLLGenProves (.conn C args ::ₘ ∑ B : p.parts, ctx B)

/-! ### 4. Atom-count invariants and Proposition `eq:non-provableMLLG` -/

private def GenFormula.weight (w : Atom → ℕ) : GenFormula → ℕ
  | .atom b => w b
  | .par φ ψ => φ.weight w + ψ.weight w
  | .tens φ ψ => φ.weight w + ψ.weight w
  | .conn C args => ∑ i : Fin C.arity, (args i).weight w

private def GenSequent.weight (w : Atom → ℕ) (Γ : GenSequent) : ℕ :=
  (Γ.map (GenFormula.weight w)).sum

private theorem GenSequent.weight_sum {ι : Type*} (w : Atom → ℕ) (s : Finset ι)
    (f : ι → GenSequent) :
    GenSequent.weight w (∑ i ∈ s, f i) = ∑ i ∈ s, GenSequent.weight w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GenSequent.weight]
  | insert x t hx ih =>
    simp only [Finset.sum_insert hx, GenSequent.weight, Multiset.map_add, Multiset.sum_add] at ih ⊢
    rw [ih]

private theorem finpartition_sum_univ {n : ℕ} (p : SetPartitionFin n) (f : Fin n → ℕ) :
    ∑ B : p.parts, ∑ i ∈ B.1, f i = ∑ i : Fin n, f i := by
  rw [Finset.sum_coe_sort p.parts (fun B ↦ ∑ i ∈ B, f i)]
  change ∑ B ∈ p.parts, ∑ i ∈ id B, f i = ∑ i : Fin n, f i
  rw [← Finset.sum_biUnion p.disjoint]
  exact congrArg (fun s : Finset (Fin n) ↦ ∑ i ∈ s, f i) p.biUnion_parts

private theorem MLLGenProves.weight_dual_eq (w : Atom → ℕ) {Γ : GenSequent} (h : MLLGenProves Γ) :
    GenSequent.weight w Γ = GenSequent.weight (fun a ↦ w (atomDual a)) Γ := by
  induction h with
  | ax b =>
    simp only [GenSequent.weight, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, GenFormula.weight,
      atomDual_dual]
    omega
  | tens _ _ ih₁ ih₂ =>
    simp only [GenSequent.weight, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add,
      Multiset.sum_add, GenFormula.weight] at ih₁ ih₂ ⊢
    omega
  | par _ ih =>
    simp only [GenSequent.weight, Multiset.map_cons, Multiset.sum_cons,
      GenFormula.weight] at ih ⊢
    omega
  | mix _ _ ih₁ ih₂ =>
    simp only [GenSequent.weight, Multiset.map_add, Multiset.sum_add] at ih₁ ih₂ ⊢
    omega
  | @conn_rule C p _ args ctx _ ih =>
    have hsum :
        ∑ B : p.parts, GenSequent.weight w (ctx B + B.1.val.map args) =
        ∑ B : p.parts, GenSequent.weight (fun a ↦ w (atomDual a)) (ctx B + B.1.val.map args) :=
      Finset.sum_congr rfl fun B _ ↦ ih B
    have hadd : ∀ (v : Atom → ℕ) (B : p.parts),
        GenSequent.weight v (ctx B + B.1.val.map args) =
          GenSequent.weight v (ctx B) + ∑ i ∈ B.1, (args i).weight v := by
      intro v B
      simp only [GenSequent.weight, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
      rfl
    simp only [hadd, Finset.sum_add_distrib, finpartition_sum_univ] at hsum
    simp only [GenSequent.weight, Multiset.map_cons, Multiset.sum_cons, GenFormula.weight]
    change (∑ i : Fin C.arity, (args i).weight w) + GenSequent.weight w (∑ B : p.parts, ctx B) =
      (∑ i : Fin C.arity, (args i).weight (fun a ↦ w (atomDual a))) +
      GenSequent.weight (fun a ↦ w (atomDual a)) (∑ B : p.parts, ctx B)
    rw [GenSequent.weight_sum, GenSequent.weight_sum]
    omega

/-- Number of occurrences of a literal `a : Atom` in a generalised formula. -/
@[expose] public def GenFormula.atomOcc (a : Atom) : GenFormula → ℕ
  | .atom b => if b = a then 1 else 0
  | .par φ ψ => φ.atomOcc a + ψ.atomOcc a
  | .tens φ ψ => φ.atomOcc a + ψ.atomOcc a
  | .conn C args => ∑ i : Fin C.arity, (args i).atomOcc a

@[simp] public theorem GenFormula.atomOcc_atom (a b : Atom) :
    (GenFormula.atom b).atomOcc a = if b = a then 1 else 0 := rfl
@[simp] public theorem GenFormula.atomOcc_par (a : Atom) (φ ψ : GenFormula) :
    (GenFormula.par φ ψ).atomOcc a = φ.atomOcc a + ψ.atomOcc a := rfl
@[simp] public theorem GenFormula.atomOcc_tens (a : Atom) (φ ψ : GenFormula) :
    (GenFormula.tens φ ψ).atomOcc a = φ.atomOcc a + ψ.atomOcc a := rfl
@[simp] public theorem GenFormula.atomOcc_conn (a : Atom) (C : PartitionConnective)
    (args : Fin C.arity → GenFormula) :
    (GenFormula.conn C args).atomOcc a = ∑ i : Fin C.arity, (args i).atomOcc a := rfl

/-- Number of occurrences of a literal `a : Atom` in a generalised sequent. -/
@[expose] public def GenSequent.atomOcc (a : Atom) (Γ : GenSequent) : ℕ :=
  (Γ.map (GenFormula.atomOcc a)).sum

private theorem GenFormula.atomOcc_eq_weight (a : Atom) (φ : GenFormula) :
    φ.atomOcc a = φ.weight (fun b ↦ if b = a then 1 else 0) := by
  induction φ with
  | atom _ => rfl
  | par _ _ ih₁ ih₂ => simp [atomOcc, weight, ih₁, ih₂]
  | tens _ _ ih₁ ih₂ => simp [atomOcc, weight, ih₁, ih₂]
  | conn _ _ ih => simp [atomOcc, weight, ih]

/-- Every `MLLgen`-provable sequent is balanced: each literal `a` and its dual `ā` occur equally
many times. -/
public theorem MLLGenProves.atomOcc_dual_eq {Γ : GenSequent} (h : MLLGenProves Γ) (a : Atom) :
    GenSequent.atomOcc a Γ = GenSequent.atomOcc (atomDual a) Γ := by
  have h1 : GenSequent.atomOcc a Γ = GenSequent.weight (fun b ↦ if b = a then 1 else 0) Γ := by
    simp [GenSequent.atomOcc, GenSequent.weight, GenFormula.atomOcc_eq_weight]
  have h2 : GenSequent.atomOcc (atomDual a) Γ =
      GenSequent.weight (fun b ↦ if atomDual b = a then 1 else 0) Γ := by
    have heq : (fun b ↦ if b = atomDual a then 1 else 0) =
        (fun b ↦ if atomDual b = a then 1 else 0) := by
      funext b
      by_cases hb : b = atomDual a
      · subst hb; simp
      · have hb' : atomDual b ≠ a := fun h' ↦ hb (by rw [← h', atomDual_dual])
        simp [hb, hb']
    simp [GenSequent.atomOcc, GenSequent.weight, GenFormula.atomOcc_eq_weight, heq]
  rw [h1, h2]
  exact h.weight_dual_eq (fun b ↦ if b = a then 1 else 0)

/-- Every `MLLgen`-provable sequent is nonempty. -/
public theorem MLLGenProves.nonempty {Γ : GenSequent} (h : MLLGenProves Γ) : Γ ≠ 0 := by
  induction h with
  | ax _ => simp
  | tens _ _ _ _ => simp
  | par _ _ => simp
  | mix _ _ ih₁ _ => exact fun h0 ↦ ih₁ (add_eq_zero.mp h0).1
  | conn_rule _ _ _ _ _ => simp

private def isPosWeight : Atom → ℕ | .pos _ => 1 | .neg _ => 0
private def isNegWeight : Atom → ℕ | .pos _ => 0 | .neg _ => 1

private theorem MLLGenProves.posWeight_eq_negWeight {Γ : GenSequent} (h : MLLGenProves Γ) :
    GenSequent.weight isPosWeight Γ = GenSequent.weight isNegWeight Γ := by
  have hfun : (fun a ↦ isPosWeight (atomDual a)) = isNegWeight := by
    funext a; cases a <;> rfl
  simpa [hfun] using h.weight_dual_eq isPosWeight

private theorem multiset_pair_split {α : Type*} {x y : α} {Γ Δ : Multiset α}
    (h : Γ + Δ = {x, y}) (hΓ : Γ ≠ 0) (hΔ : Δ ≠ 0) :
    (Γ = {x} ∧ Δ = {y}) ∨ (Γ = {y} ∧ Δ = {x}) := by
  have hcard : Γ.card + Δ.card = 2 := by simpa using congrArg Multiset.card h
  have hΓc : 0 < Γ.card := Multiset.card_pos.mpr hΓ
  have hΔc : 0 < Δ.card := Multiset.card_pos.mpr hΔ
  obtain ⟨u, rfl⟩ := Multiset.card_eq_one.mp (by omega : Γ.card = 1)
  obtain ⟨v, rfl⟩ := Multiset.card_eq_one.mp (by omega : Δ.card = 1)
  have hu : u ∈ ({x, y} : Multiset α) :=
    h ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self u))
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact Or.inl ⟨rfl, add_left_cancel (a := {u}) h⟩
  · exact Or.inr ⟨rfl, add_left_cancel (a := {u}) (h.trans (Multiset.pair_comm x u))⟩

private theorem multiset_sub_of_add_eq_pair {α : Type*} {x y : α} {Γ Δ : Multiset α}
    (h : Γ + Δ = {x, y}) : Γ = 0 ∨ Γ = {x} ∨ Γ = {y} ∨ Γ = {x, y} := by
  by_cases hΓ : Γ = 0
  · exact Or.inl hΓ
  · by_cases hΔ : Δ = 0
    · rw [hΔ, add_zero] at h; exact Or.inr (Or.inr (Or.inr h))
    · rcases multiset_pair_split h hΓ hΔ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))

private theorem G4Part_block_card {p : SetPartitionFin 4} (hp : p ∈ G4Partitions) (B : p.parts) :
    B.1.card = 2 := by
  simp only [G4Partitions_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;>
  · rcases B with ⟨B, hB⟩
    simp only [G4Part1, G4Part2, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> (dsimp only; decide)

private theorem G4Part_parts_card {p : SetPartitionFin 4} (hp : p ∈ G4Partitions) :
    p.parts.card = 2 := by
  simp only [G4Partitions_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

private theorem block_pos_weight_eq_card {n : ℕ} (B : Finset (Fin n)) (args : Fin n → GenFormula)
    (hpos : ∀ i, (args i).weight isPosWeight = 1) (hneg : ∀ i, (args i).weight isNegWeight = 0) :
    GenSequent.weight isPosWeight (B.val.map args) = B.card ∧
    GenSequent.weight isNegWeight (B.val.map args) = 0 := by
  constructor
  · simp only [GenSequent.weight, Multiset.map_map]
    change ∑ i ∈ B, (args i).weight isPosWeight = B.card
    simp [hpos]
  · simp only [GenSequent.weight, Multiset.map_map]
    change ∑ i ∈ B, (args i).weight isNegWeight = 0
    simp [hneg]

private theorem not_mllGenProves_G4_triple (a b c d x y z w : AtomVar) :
    ¬ MLLGenProves
      {GenFormula.conn connG4 ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)],
       .atom (.neg x),
       .tens (.atom (.neg y)) (.par (.atom (.neg z)) (.atom (.neg w)))} := by
  let g4 := GenFormula.conn connG4
    ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)]
  let nx := GenFormula.atom (.neg x)
  let t := GenFormula.tens (.atom (.neg y)) (.par (.atom (.neg z)) (.atom (.neg w)))
  intro h
  generalize heq : ({g4, nx, t} : GenSequent) = Γ₀ at h
  cases h with
  | ax u =>
    have hcard := congrArg Multiset.card heq
    simp at hcard
  | @par Γ φ ψ _ =>
    have hmem : GenFormula.par φ ψ ∈ ({g4, nx, t} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp [g4, nx, t] at hmem
  | @mix Γ Δ h₁ h₂ =>
    have hg4_mem : g4 ∈ Γ + Δ := by rw [← heq]; simp
    have kill : ∀ {M : GenSequent}, MLLGenProves M → M ≤ {nx, t} → False := by
      intro M hM hsub
      have hbal := hM.posWeight_eq_negWeight
      obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hsub
      have hle : GenSequent.weight isPosWeight M ≤ GenSequent.weight isPosWeight {nx, t} := by
        rw [hR]; simp only [GenSequent.weight, Multiset.map_add, Multiset.sum_add]; omega
      have h0 : GenSequent.weight isPosWeight {nx, t} = 0 := by
        simp [GenSequent.weight, GenFormula.weight, isPosWeight, nx, t]
      obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hM.nonempty
      have hf_in : f ∈ ({nx, t} : GenSequent) := Multiset.mem_of_le hsub hf
      have hf_neg : f.weight isNegWeight ≤ GenSequent.weight isNegWeight M :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hf)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf_in
      rcases hf_in with rfl | rfl <;> simp [GenFormula.weight, isNegWeight, nx, t] at hf_neg <;>
        omega
    rcases Multiset.mem_add.mp hg4_mem with hg4 | hg4
    · obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hg4
      have h1 : Γ' + Δ = {nx, t} := (Multiset.cons_inj_right g4).mp (by
        simpa [Multiset.cons_add] using heq.symm)
      exact kill h₂ (h1 ▸ Multiset.le_add_left Δ Γ')
    · obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hg4
      have h1 : Γ + Δ' = {nx, t} := (Multiset.cons_inj_right g4).mp (by
        simpa [Multiset.add_cons] using heq.symm)
      exact kill h₁ (h1 ▸ Multiset.le_add_right Γ Δ')
  | @tens Γ Δ φ ψ h₁ h₂ =>
    have hmem : GenFormula.tens φ ψ ∈ ({g4, nx, t} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, g4, nx, t,
      reduceCtorEq, false_or] at hmem
    injection hmem with hφ hψ
    subst hφ; subst hψ
    have hctx : Γ + Δ = {g4, nx} := by
      have h1 : t ::ₘ (Γ + Δ) = t ::ₘ {g4, nx} := by
        calc t ::ₘ (Γ + Δ) = {g4, nx, t} := heq.symm
          _ = t ::ₘ {g4, nx} := by
            change g4 ::ₘ nx ::ₘ t ::ₘ 0 = t ::ₘ g4 ::ₘ nx ::ₘ 0
            rw [Multiset.cons_swap nx t, Multiset.cons_swap g4 t]
      exact (Multiset.cons_inj_right t).mp h1
    have hpos1 := h₁.posWeight_eq_negWeight
    have hpos2 := h₂.posWeight_eq_negWeight
    rcases multiset_sub_of_add_eq_pair hctx with rfl | rfl | rfl | rfl
    · have hΔ : Δ = {g4, nx} := by simpa using hctx
      subst hΔ
      simp [GenSequent.weight, GenFormula.weight, isPosWeight, isNegWeight, g4, nx, connG4,
        Fin.sum_univ_four] at hpos2
    · simp [GenSequent.weight, GenFormula.weight, isPosWeight, isNegWeight, g4, connG4,
        Fin.sum_univ_four] at hpos1
    · have hΔ : Δ = {g4} :=
        add_left_cancel (a := {nx}) (hctx.trans (Multiset.pair_comm g4 nx))
      subst hΔ
      simp [GenSequent.weight, GenFormula.weight, isPosWeight, isNegWeight, g4, connG4,
        Fin.sum_univ_four] at hpos2
    · simp [GenSequent.weight, GenFormula.weight, isPosWeight, isNegWeight, g4, nx, connG4,
        Fin.sum_univ_four] at hpos1
  | @conn_rule C p hp args ctx hprems =>
    have hmem : GenFormula.conn C args ∈ ({g4, nx, t} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, g4, nx, t,
      reduceCtorEq, or_false] at hmem
    have hC : C = connG4 := (GenFormula.conn.injEq .. ▸ hmem).1
    subst hC
    have hargs : args = ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)] :=
      eq_of_heq (GenFormula.conn.injEq .. ▸ hmem).2
    subst hargs
    have hctx : ∑ B : p.parts, ctx B = {nx, t} := (Multiset.cons_inj_right g4).mp heq.symm
    obtain ⟨B₁, hB₁⟩ := p.parts_nonempty (by decide)
    let B : p.parts := ⟨B₁, hB₁⟩
    have hB_wt := block_pos_weight_eq_card B.1
      ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)]
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    have hB2 : B.1.card = 2 := G4Part_block_card hp B
    have hbal := (hprems B).posWeight_eq_negWeight
    have hsplit : ctx B + ∑ B' ∈ Finset.univ.erase B, ctx B' = {nx, t} := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ B), hctx]
    rcases multiset_sub_of_add_eq_pair hsplit with hB | hB | hB | hB <;>
      · rw [hB] at hbal
        simp only [GenSequent.weight, Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons,
          Multiset.map_zero, Multiset.sum_zero, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton, GenFormula.weight, isPosWeight,
          isNegWeight, nx, t] at hbal
        simp only [GenSequent.weight] at hB_wt
        omega

/-- Master unprovability lemma for Proposition `eq:non-provableMLLG`: for any positive atoms
`a, b, c, d` and any negated atoms `x̄, ȳ, z̄, w̄`, neither the 2-formula sequent
`G₄(a,b,c,d), x̄ ⅋ (ȳ ⊗ (z̄ ⅋ w̄))` nor the corresponding implication formula is provable in
`MLLgen`. -/
public theorem not_mllGenProves_G4_pattern (a b c d x y z w : AtomVar) :
    ¬ MLLGenProves
        {GenFormula.conn connG4 ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)],
         .par (.atom (.neg x)) (.tens (.atom (.neg y)) (.par (.atom (.neg z)) (.atom (.neg w))))} ∧
    ¬ MLLGenProves
        {GenFormula.impMLL
          (.tens (.atom (.pos x)) (.par (.atom (.pos y)) (.tens (.atom (.pos z)) (.atom (.pos w)))))
          (GenFormula.conn connG4
            ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)])} := by
  let g4 := GenFormula.conn connG4
    ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)]
  let nx := GenFormula.atom (.neg x)
  let t := GenFormula.tens (.atom (.neg y)) (.par (.atom (.neg z)) (.atom (.neg w)))
  have hseq : ¬ MLLGenProves {g4, .par nx t} := by
    intro h
    generalize heq : ({g4, .par nx t} : GenSequent) = Γ₀ at h
    cases h with
    | ax u =>
      have hmem : g4 ∈ ({.atom u, .atom (atomDual u)} : GenSequent) := by rw [← heq]; simp
      simp [g4] at hmem
    | @tens _ _ φ ψ _ _ =>
      have hmem : GenFormula.tens φ ψ ∈ ({g4, .par nx t} : GenSequent) := by
        rw [heq]; exact Multiset.mem_cons_self _ _
      simp [g4] at hmem
    | @par Γ φ ψ hprem =>
      have hmem : GenFormula.par φ ψ ∈ ({g4, .par nx t} : GenSequent) := by
        rw [heq]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, g4,
        reduceCtorEq, false_or] at hmem
      injection hmem with hφ hψ
      subst hφ; subst hψ
      have hΓ : Γ = {g4} := (Multiset.cons_inj_right _).mp (heq.symm.trans (Multiset.pair_comm _ _))
      subst hΓ
      have htri : (nx ::ₘ t ::ₘ {g4} : GenSequent) = {g4, nx, t} := by
        change nx ::ₘ t ::ₘ g4 ::ₘ 0 = g4 ::ₘ nx ::ₘ t ::ₘ 0
        rw [Multiset.cons_swap t g4, Multiset.cons_swap nx g4]
      exact not_mllGenProves_G4_triple a b c d x y z w (htri ▸ hprem)
    | mix h₁ h₂ =>
      rcases multiset_pair_split heq.symm h₁.nonempty h₂.nonempty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hbal := h₁.posWeight_eq_negWeight
        simp [GenSequent.weight, GenFormula.weight, isPosWeight, isNegWeight, g4, connG4,
          Fin.sum_univ_four] at hbal
      · have hbal := h₂.posWeight_eq_negWeight
        simp [GenSequent.weight, GenFormula.weight, isPosWeight, isNegWeight, g4, connG4,
          Fin.sum_univ_four] at hbal
    | @conn_rule C p hp args ctx hprems =>
      have hmem : GenFormula.conn C args ∈ ({g4, .par nx t} : GenSequent) := by
        rw [heq]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, g4,
        reduceCtorEq, or_false] at hmem
      have hC : C = connG4 := (GenFormula.conn.injEq .. ▸ hmem).1
      subst hC
      have hargs : args = ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)] :=
        eq_of_heq (GenFormula.conn.injEq .. ▸ hmem).2
      subst hargs
      have hctx : ∑ B : p.parts, ctx B = {.par nx t} := (Multiset.cons_inj_right g4).mp heq.symm
      have hcard_ctx : ∑ B : p.parts, (ctx B).card = 1 := by
        simpa [Multiset.card_sum] using congrArg Multiset.card hctx
      have hex0 : ∃ B : p.parts, ctx B = 0 := by
        by_contra hall
        push Not at hall
        have hle : ∑ _B : p.parts, 1 ≤ ∑ B : p.parts, (ctx B).card :=
          Finset.sum_le_sum fun B _ ↦ Nat.succ_le_of_lt (Multiset.card_pos.mpr (hall B))
        have h2 : ∑ _B : p.parts, 1 = 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
          exact G4Part_parts_card hp
        omega
      obtain ⟨B, hB0⟩ := hex0
      have hbal := (hprems B).posWeight_eq_negWeight
      rw [hB0, zero_add] at hbal
      have hB_wt := block_pos_weight_eq_card B.1
        ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)]
        (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
      have hB2 : B.1.card = 2 := G4Part_block_card hp B
      omega
  refine ⟨hseq, ?_⟩
  intro himp
  change MLLGenProves {GenFormula.par (.par nx t) g4} at himp
  generalize heq : ({GenFormula.par (.par nx t) g4} : GenSequent) = Γ₀ at himp
  cases himp with
  | ax _ =>
    have hcard := congrArg Multiset.card heq; simp at hcard
  | @tens _ _ φ ψ _ _ =>
    have hmem : GenFormula.tens φ ψ ∈ ({GenFormula.par (.par nx t) g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @conn_rule C _ _ args _ _ =>
    have hmem : GenFormula.conn C args ∈ ({GenFormula.par (.par nx t) g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | mix h₁ h₂ =>
    have hcard := congrArg Multiset.card heq
    have h1 := Multiset.card_pos.mpr h₁.nonempty
    have h2 := Multiset.card_pos.mpr h₂.nonempty
    simp at hcard; omega
  | @par Γ φ ψ hprem =>
    have hmem : GenFormula.par φ ψ ∈ ({GenFormula.par (.par nx t) g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_singleton] at hmem
    injection hmem with hφ hψ
    subst hφ; subst hψ
    have hΓ : Γ = 0 := (Multiset.cons_inj_right _).mp heq.symm
    subst hΓ
    exact hseq (Multiset.pair_comm _ _ ▸ hprem)

/-- The six `MLL-` antecedents appearing in Propositions `eq:non-provableMLLG` and
`eq:provableGS`. -/
@[expose] public def patternAntecedent (x y z w : Atom) : MLLFormula :=
  .tens (.atom x) (.par (.atom y) (.tens (.atom z) (.atom w)))

/-- Proposition `eq:non-provableMLLG` (L4399–4454): none of the six `G₄` implication formulas
or their equivalent two-formula sequents are provable in `MLLgen`. -/
public theorem prop_non_provableMLLG :
    let g4 := GenFormula.conn connG4 ![.atom litA, .atom litB, .atom litC, .atom litD]
    (¬ MLLGenProves {g4, GenFormula.ofMLL (patternAntecedent litC litD litA litB).neg} ∧
     ¬ MLLGenProves {GenFormula.impMLL (patternAntecedent litC litD litA litB) g4}) ∧
    (¬ MLLGenProves {g4, GenFormula.ofMLL (patternAntecedent litD litC litA litB).neg} ∧
     ¬ MLLGenProves {GenFormula.impMLL (patternAntecedent litD litC litA litB) g4}) ∧
    (¬ MLLGenProves {g4, GenFormula.ofMLL (patternAntecedent litA litC litB litD).neg} ∧
     ¬ MLLGenProves {GenFormula.impMLL (patternAntecedent litA litC litB litD) g4}) ∧
    (¬ MLLGenProves {g4, GenFormula.ofMLL (patternAntecedent litC litA litB litD).neg} ∧
     ¬ MLLGenProves {GenFormula.impMLL (patternAntecedent litC litA litB litD) g4}) ∧
    (¬ MLLGenProves {g4, GenFormula.ofMLL (patternAntecedent litA litD litB litC).neg} ∧
     ¬ MLLGenProves {GenFormula.impMLL (patternAntecedent litA litD litB litC) g4}) ∧
    (¬ MLLGenProves {g4, GenFormula.ofMLL (patternAntecedent litD litA litB litC).neg} ∧
     ¬ MLLGenProves {GenFormula.impMLL (patternAntecedent litD litA litB litC) g4}) :=
  ⟨not_mllGenProves_G4_pattern varA varB varC varD varC varD varA varB,
   not_mllGenProves_G4_pattern varA varB varC varD varD varC varA varB,
   not_mllGenProves_G4_pattern varA varB varC varD varA varC varB varD,
   not_mllGenProves_G4_pattern varA varB varC varD varC varA varB varD,
   not_mllGenProves_G4_pattern varA varB varC varD varA varD varB varC,
   not_mllGenProves_G4_pattern varA varB varC varD varD varA varB varC⟩

/-! ### 5. Proposition `eq:provableGS` and non-equivalence of `MLLgen` and `GS` -/

/-- Reversal permutation `(0 3)(1 2)` on `Fin 4`. -/
@[expose] public def fin4RevPerm : Equiv.Perm (Fin 4) where
  toFun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  invFun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Graph automorphism reversing `pathGraph 4`. -/
@[expose] public def path4RevIso : SimpleGraph.pathGraph 4 ≃g SimpleGraph.pathGraph 4 where
  toEquiv := fin4RevPerm
  map_rel_iff' := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj, fin4RevPerm]

/-- Reversal isomorphism `P₄[v₁, v₂, v₃, v₄] ≃ P₄[v₄, v₃, v₂, v₁]`. -/
@[expose] public def P4Graph_reverse_iso (v₁ v₂ v₃ v₄ : Atom) :
    GraphIso (P4Graph v₁ v₂ v₃ v₄) (P4Graph v₄ v₃ v₂ v₁) :=
  SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr path4RevIso fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => LabeledGraph.Iso.refl _

private theorem derives_GS_aidr (a : Atom) :
    Derives GS unitGraph (parGraph (atomGraph (atomDual a)) (atomGraph a)) :=
  OpenDerives.of_step (r := aidr) (by simp [GS_eq]) ⟨a, rfl, rfl⟩

private theorem derives_GS_ssdr (B : Graph) (S : Set (Fin B.card)) (A : Graph)
    (hS : S.Nonempty) (hA : 0 < A.card) :
    Derives GS (contextPlug B S A) (parGraph B A) :=
  OpenDerives.of_step (r := ssdr) (by simp [GS_eq]) ⟨B, S, A, hS, hA, rfl, rfl⟩

private theorem derives_GS_switch (A B C : Graph) (hA : 0 < A.card) (hC : 0 < C.card) :
    Derives GS (tensGraph (parGraph A B) C) (parGraph A (tensGraph B C)) := by
  let S : Set (Fin (tensGraph B C).card) := {v | (finSumFinEquiv.symm v).isRight}
  have hS : S.Nonempty := ⟨finSumFinEquiv (.inr ⟨0, hC⟩), by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inr ⟨0, hC⟩))).isRight = true
    rw [Equiv.symm_apply_apply]; rfl⟩
  let eVert : ((Fin A.card ⊕ Fin B.card) ⊕ Fin C.card) ≃ ((Fin B.card ⊕ Fin C.card) ⊕ Fin A.card) :=
    { toFun
        | .inl (.inl a) => .inr a
        | .inl (.inr b) => .inl (.inl b)
        | .inr c => .inl (.inr c)
      invFun
        | .inl (.inl b) => .inl (.inr b)
        | .inl (.inr c) => .inr c
        | .inr a => .inl (.inl a)
      left_inv | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
      right_inv | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl }
  let e1 := (FinVertexLabeledGraph.tensIso (parGraph A B) C).trans
    (LabeledGraph.Iso.tensCongr (FinVertexLabeledGraph.parIso A B) (LabeledGraph.Iso.refl _))
  let e2 : ((A.toLabeledGraph.par B.toLabeledGraph).tens C.toLabeledGraph).Iso
      ((B.toLabeledGraph.tens C.toLabeledGraph).plug {x | x.isRight} A.toLabeledGraph) :=
    LabeledGraph.Iso.ofEquiv eVert
      (fun {u v} ↦ by
        rcases u with (a | b) | c <;> rcases v with (a' | b') | c' <;>
          simp [eVert, LabeledGraph.tens_graph, LabeledGraph.par_graph,
            LabeledGraph.plug_adj_inl_inl, LabeledGraph.plug_adj_inl_inr,
            LabeledGraph.plug_adj_inr_inl, LabeledGraph.plug_adj_inr_inr])
      (fun u ↦ by rcases u with (_ | _) | _ <;> rfl)
  let e3 : ((B.toLabeledGraph.tens C.toLabeledGraph).plug {x | x.isRight} A.toLabeledGraph).Iso
      ((tensGraph B C).toLabeledGraph.plug S A.toLabeledGraph) :=
    LabeledGraph.Iso.plugCongr (FinVertexLabeledGraph.tensIso B C).symm (LabeledGraph.Iso.refl _)
      (fun x ↦ by
        change x.isRight = true ↔
          (finSumFinEquiv.symm ((FinVertexLabeledGraph.tensIso B C).symm x)).isRight = true
        rw [FinVertexLabeledGraph.tensIso_symm_apply, Equiv.symm_apply_apply])
  let e : (tensGraph (parGraph A B) C).Iso (contextPlug (tensGraph B C) S A) :=
    e1.trans (e2.trans (e3.trans (FinVertexLabeledGraph.plugIso (tensGraph B C) S A).symm))
  exact ((OpenDerives.of_iso e).trans (derives_GS_ssdr (tensGraph B C) S A hS hA)).trans
    (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parComm)

private theorem derives_GS_plug_P4 (v₁ v₂ v₃ v₄ : Atom) :
    Derives GS
      (parGraph (tensGraph (atomGraph v₁) (atomGraph v₂)) (atomGraph v₄))
      (parGraph (P4Graph v₁ v₂ v₃ v₄) (atomGraph (atomDual v₃))) := by
  let C := parGraph (tensGraph (atomGraph v₁) (atomGraph v₂)) (atomGraph v₄)
  let eC := (FinVertexLabeledGraph.parIso (tensGraph (atomGraph v₁) (atomGraph v₂))
    (atomGraph v₄)).trans
      (LabeledGraph.Iso.parCongr (FinVertexLabeledGraph.tensIso _ _) (LabeledGraph.Iso.refl _))
  let RC : Set ((Fin (atomGraph v₁).card ⊕ Fin (atomGraph v₂).card) ⊕ Fin (atomGraph v₄).card) :=
    {x | match x with | .inl (.inr _) | .inr _ => True | _ => False}
  let R : Set (Fin C.card) := {v | eC v ∈ RC}
  let P := P4Graph v₁ v₂ v₃ v₄
  let F : Fin 4 → Graph := ![atomGraph v₁, atomGraph v₂, atomGraph v₃, atomGraph v₄]
  let eP := FinVertexLabeledGraph.composeIso (pathGraph 4) F
  let SP : Set ((i : Fin 4) × Fin (F i).card) := {x | x.1 = 1 ∨ x.1 = 3}
  let S : Set (Fin P.card) := {v | eP v ∈ SP}
  have hS : S.Nonempty := ⟨eP.symm ⟨1, (0 : Fin 1)⟩, by
    change eP (eP.symm ⟨1, (0 : Fin 1)⟩) ∈ SP
    rw [eP.apply_symm_apply]; exact Or.inl rfl⟩
  let eVert : (((Fin (atomGraph v₁).card ⊕ Fin (atomGraph v₂).card) ⊕ Fin (atomGraph v₄).card) ⊕
      (Fin (atomGraph (atomDual v₃)).card ⊕ Fin (atomGraph v₃).card)) ≃
      (((i : Fin 4) × Fin (F i).card) ⊕ Fin (atomGraph (atomDual v₃)).card) :=
    { toFun
        | .inl (.inl (.inl u)) => .inl ⟨0, u⟩
        | .inl (.inl (.inr u)) => .inl ⟨1, u⟩
        | .inl (.inr u) => .inl ⟨3, u⟩
        | .inr (.inl u) => .inr u
        | .inr (.inr u) => .inl ⟨2, u⟩
      invFun
        | .inl ⟨⟨0, _⟩, u⟩ => .inl (.inl (.inl u))
        | .inl ⟨⟨1, _⟩, u⟩ => .inl (.inl (.inr u))
        | .inl ⟨⟨2, _⟩, u⟩ => .inr (.inr u)
        | .inl ⟨⟨3, _⟩, u⟩ => .inl (.inr u)
        | .inr u => .inr (.inl u)
      left_inv
        | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _)
        | .inr (.inl _) | .inr (.inr _) => rfl
      right_inv
        | .inl ⟨⟨0, _⟩, _⟩ | .inl ⟨⟨1, _⟩, _⟩ | .inl ⟨⟨2, _⟩, _⟩ | .inl ⟨⟨3, _⟩, _⟩
        | .inr _ => rfl }
  let eL := (FinVertexLabeledGraph.plugIso C R (parGraph (atomGraph (atomDual v₃))
    (atomGraph v₃))).trans
      (LabeledGraph.Iso.plugCongr (R' := RC) eC (FinVertexLabeledGraph.parIso _ _)
        (fun _ ↦ Iff.rfl))
  have hF : ∀ (i : Fin 4) (u v : Fin (F i).card),
      ¬ (F i).toLabeledGraph.graph.Adj u v := fun i u v h ↦ by
    have hcard : (F i).card = 1 := by fin_cases i <;> exact FinVertexLabeledGraph.single_card _
    have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
    exact (F i).toLabeledGraph.graph.loopless.irrefl u (huv ▸ h)
  have hAdj : ∀ (x y : (k : Fin 4) × Fin (F k).card),
      (LabeledGraph.compose (pathGraph 4) (fun k ↦ (F k).toLabeledGraph)).graph.Adj x y ↔
      (pathGraph 4).Adj x.1 y.1 := by
    intro ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | hne
    · rw [LabeledGraph.compose_adj_mk_same]
      exact ⟨fun h ↦ False.elim (hF i a b h),
        fun h ↦ False.elim ((pathGraph 4).loopless.irrefl i h)⟩
    · exact LabeledGraph.compose_adj_mk_of_ne hne
  let eMid : ((((atomGraph v₁).toLabeledGraph.tens (atomGraph v₂).toLabeledGraph).par
          (atomGraph v₄).toLabeledGraph).plug RC
        ((atomGraph (atomDual v₃)).toLabeledGraph.par (atomGraph v₃).toLabeledGraph)).Iso
      ((LabeledGraph.compose (pathGraph 4) (fun i ↦ (F i).toLabeledGraph)).plug SP
        (atomGraph (atomDual v₃)).toLabeledGraph) :=
    LabeledGraph.Iso.ofEquiv eVert
      (fun {x y} ↦ by
        rcases x with ((a | a) | a) | (a | a) <;> rcases y with ((b | b) | b) | (b | b) <;>
          (change ((LabeledGraph.compose (pathGraph 4) (fun i ↦ (F i).toLabeledGraph)).plug SP
              (atomGraph (atomDual v₃)).toLabeledGraph).graph.Adj
              (eVert.toFun _) (eVert.toFun _) ↔ _
           dsimp only [eVert]
           simp only [LabeledGraph.plug_adj_inl_inl, LabeledGraph.plug_adj_inl_inr,
             LabeledGraph.plug_adj_inr_inl, LabeledGraph.plug_adj_inr_inr,
             LabeledGraph.par_adj_inl, LabeledGraph.par_adj_inr,
             LabeledGraph.not_par_adj_inl_inr, LabeledGraph.not_par_adj_inr_inl,
             LabeledGraph.tens_adj_inl, LabeledGraph.tens_adj_inr, LabeledGraph.tens_adj_inl_inr,
             LabeledGraph.tens_adj_inr_inl, Set.mem_ofPred_eq, RC, SP, hAdj]
           first
           | done
           | (simp only [Fin.isValue, SimpleGraph.irrefl, FinVertexLabeledGraph.single_graph,
               false_iff]; exact fun h ↦ h)
           | simp [SimpleGraph.pathGraph_adj]))
      (fun x ↦ by rcases x with ((_ | _) | _) | (_ | _) <;> rfl)
  let eR := (LabeledGraph.Iso.plugCongr (R := SP) (R' := S) eP.symm
      (LabeledGraph.Iso.refl (atomGraph (atomDual v₃)).toLabeledGraph)
      (fun x ↦ by change x ∈ SP ↔ eP (eP.symm x) ∈ SP; rw [eP.apply_symm_apply])).trans
      (FinVertexLabeledGraph.plugIso P S (atomGraph (atomDual v₃))).symm
  exact ((((OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmpty C R).symm).trans
    (OpenDerives.plug C R (derives_GS_aidr v₃))).trans
      (OpenDerives.of_iso (eL.trans (eMid.trans eR)))).trans
        (derives_GS_ssdr P S (atomGraph (atomDual v₃)) hS (by simp)))

private theorem dualGraph_atomGraph (a : Atom) :
    dualGraph (atomGraph a) = atomGraph (atomDual a) := by
  change FinVertexLabeledGraph.mk 1 ((FinVertexLabeledGraph.single a).toLabeledGraph.dual atomDual)
      = FinVertexLabeledGraph.mk 1 (FinVertexLabeledGraph.single (atomDual a)).toLabeledGraph
  congr 1
  change LabeledGraph.mk ((FinVertexLabeledGraph.single a).graphᶜ) (fun _ ↦ atomDual a) =
    LabeledGraph.mk (FinVertexLabeledGraph.single (atomDual a)).graph (fun _ ↦ atomDual a)
  congr 1; ext u v
  have hcard : (FinVertexLabeledGraph.single a).card = 1 := FinVertexLabeledGraph.single_card a
  have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
  subst huv
  exact ⟨fun h ↦ False.elim ((FinVertexLabeledGraph.single a).graphᶜ.loopless.irrefl u h),
    fun h ↦ False.elim ((FinVertexLabeledGraph.single (atomDual a)).graph.loopless.irrefl u h)⟩

/-- Master provability theorem for Proposition `eq:provableGS`: for any atoms `v₁, v₂, v₃, v₄`,
`v₃ ⊗ (v₄ ⅋ (v₁ ⊗ v₂)) ⊸ P₄[v₁, v₂, v₃, v₄]` is provable in `GS`. -/
public theorem proves_GS_imp_P4 (v₁ v₂ v₃ v₄ : Atom) :
    Proves GS (impGraph (tensGraph (atomGraph v₃)
      (parGraph (atomGraph v₄) (tensGraph (atomGraph v₁) (atomGraph v₂))))
      (P4Graph v₁ v₂ v₃ v₄)) := by
  let A1 := atomGraph v₁; let nA1 := atomGraph (atomDual v₁)
  let A2 := atomGraph v₂; let nA2 := atomGraph (atomDual v₂)
  let A3 := atomGraph v₃; let nA3 := atomGraph (atomDual v₃)
  let A4 := atomGraph v₄; let nA4 := atomGraph (atomDual v₄)
  have h12 : Proves GS (parGraph (parGraph nA1 nA2) (tensGraph A1 A2)) := by
    have d0 : Derives GS unitGraph (tensGraph unitGraph unitGraph) :=
      OpenDerives.of_iso (FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm
    have d1 := OpenDerives.tens (derives_GS_aidr v₁) (derives_GS_aidr v₂)
    have d2 := derives_GS_switch nA1 A1 (parGraph nA2 A2) (by simp [nA1]) (by simp [nA2, A2])
    have d3 : Derives GS (tensGraph A1 (parGraph nA2 A2)) (parGraph nA2 (tensGraph A1 A2)) :=
      ((OpenDerives.of_iso FinVertexLabeledGraph.Iso.tensComm).trans
        (derives_GS_switch nA2 A2 A1 (by simp [nA2]) (by simp [A1]))).trans
        (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _)
          FinVertexLabeledGraph.Iso.tensComm))
    exact (((d0.trans d1).trans d2).trans
      (OpenDerives.par (OpenDerives.refl GS nA1) d3)).trans
      (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm)
  have h124 : Proves GS
      (parGraph (parGraph (tensGraph A1 A2) A4) (tensGraph nA4 (parGraph nA1 nA2))) := by
    have d0 : Derives GS unitGraph (tensGraph unitGraph unitGraph) :=
      OpenDerives.of_iso (FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm
    have d1 := OpenDerives.tens
      (h12.trans (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parComm))
      ((derives_GS_aidr v₄).trans (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parComm))
    have d2 := derives_GS_switch (tensGraph A1 A2) (parGraph nA1 nA2) (parGraph A4 nA4)
      (by simp [A1, A2]) (by simp [A4, nA4])
    have d3 : Derives GS (tensGraph (parGraph nA1 nA2) (parGraph A4 nA4))
        (parGraph A4 (tensGraph nA4 (parGraph nA1 nA2))) :=
      (OpenDerives.of_iso FinVertexLabeledGraph.Iso.tensComm).trans
        (derives_GS_switch A4 nA4 (parGraph nA1 nA2) (by simp [A4]) (by simp [nA1, nA2]))
    exact (((d0.trans d1).trans d2).trans
      (OpenDerives.par (OpenDerives.refl GS _) d3)).trans
      (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parAssoc.symm)
  have hfinal : Proves GS
      (parGraph (parGraph (P4Graph v₁ v₂ v₃ v₄) nA3) (tensGraph nA4 (parGraph nA1 nA2))) :=
    h124.trans (OpenDerives.par (derives_GS_plug_P4 v₁ v₂ v₃ v₄) (OpenDerives.refl GS _))
  let eReorg : (parGraph (parGraph (P4Graph v₁ v₂ v₃ v₄) nA3)
      (tensGraph nA4 (parGraph nA1 nA2))).Iso
      (parGraph (parGraph nA3 (tensGraph nA4 (parGraph nA1 nA2))) (P4Graph v₁ v₂ v₃ v₄)) :=
    FinVertexLabeledGraph.Iso.parAssoc.trans FinVertexLabeledGraph.Iso.parComm
  have hDual : dualGraph (tensGraph A3 (parGraph A4 (tensGraph A1 A2))) =
      parGraph nA3 (tensGraph nA4 (parGraph nA1 nA2)) := by
    change ((A3.tens (A4.par (A1.tens A2))).dual atomDual) = _
    rw [FinVertexLabeledGraph.dual_tens, FinVertexLabeledGraph.dual_par,
      FinVertexLabeledGraph.dual_tens]
    change parGraph (dualGraph (atomGraph v₃))
      (tensGraph (dualGraph (atomGraph v₄))
        (parGraph (dualGraph (atomGraph v₁)) (dualGraph (atomGraph v₂)))) = _
    rw [dualGraph_atomGraph v₁, dualGraph_atomGraph v₂,
      dualGraph_atomGraph v₃, dualGraph_atomGraph v₄]
  have hImp : impGraph (tensGraph A3 (parGraph A4 (tensGraph A1 A2))) (P4Graph v₁ v₂ v₃ v₄) =
      parGraph (parGraph nA3 (tensGraph nA4 (parGraph nA1 nA2))) (P4Graph v₁ v₂ v₃ v₄) := by
    change parGraph (dualGraph (tensGraph A3 (parGraph A4 (tensGraph A1 A2)))) _ = _; rw [hDual]
  exact hImp ▸ OpenProves.of_iso eReorg hfinal

private theorem proves_GS_imp_P4_swap12 (v₁ v₂ v₃ v₄ : Atom) :
    Proves GS (impGraph (tensGraph (atomGraph v₃)
      (parGraph (atomGraph v₄) (tensGraph (atomGraph v₂) (atomGraph v₁))))
      (P4Graph v₁ v₂ v₃ v₄)) :=
  (proves_GS_imp_P4 v₁ v₂ v₃ v₄).of_iso (FinVertexLabeledGraph.Iso.parCongr
    (FinVertexLabeledGraph.Iso.dual atomDual (FinVertexLabeledGraph.Iso.tensCongr
      (LabeledGraph.Iso.refl _) (FinVertexLabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _)
        FinVertexLabeledGraph.Iso.tensComm))) (LabeledGraph.Iso.refl _))

private theorem proves_GS_imp_P4_rev (v₁ v₂ v₃ v₄ : Atom) :
    Proves GS (impGraph (tensGraph (atomGraph v₃)
      (parGraph (atomGraph v₄) (tensGraph (atomGraph v₁) (atomGraph v₂))))
      (P4Graph v₄ v₃ v₂ v₁)) :=
  (proves_GS_imp_P4 v₁ v₂ v₃ v₄).of_iso
    (FinVertexLabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) (P4Graph_reverse_iso v₁ v₂ v₃ v₄))

private theorem proves_GS_imp_P4_rev_swap12 (v₁ v₂ v₃ v₄ : Atom) :
    Proves GS (impGraph (tensGraph (atomGraph v₃)
      (parGraph (atomGraph v₄) (tensGraph (atomGraph v₂) (atomGraph v₁))))
      (P4Graph v₄ v₃ v₂ v₁)) :=
  (proves_GS_imp_P4_swap12 v₁ v₂ v₃ v₄).of_iso
    (FinVertexLabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) (P4Graph_reverse_iso v₁ v₂ v₃ v₄))

/-- Antecedent graph `x ⊗ (y ⅋ (z ⊗ w))` matching `patternAntecedent x y z w`. -/
@[expose] public def patternAntGraph (x y z w : Atom) : Graph :=
  tensGraph (atomGraph x) (parGraph (atomGraph y) (tensGraph (atomGraph z) (atomGraph w)))

/-- Proposition `eq:provableGS` (L4456–4545): all twelve `P₄` implication graphs are provable
in `GS`. -/
public theorem prop_provableGS :
    Proves GS (impGraph (patternAntGraph litC litD litA litB) (P4Graph litA litB litC litD)) ∧
    Proves GS (impGraph (patternAntGraph litC litD litA litB) (P4Graph litB litA litC litD)) ∧
    Proves GS (impGraph (patternAntGraph litD litC litA litB) (P4Graph litB litA litD litC)) ∧
    Proves GS (impGraph (patternAntGraph litD litC litA litB) (P4Graph litA litB litD litC)) ∧
    Proves GS (impGraph (patternAntGraph litA litC litB litD) (P4Graph litC litA litD litB)) ∧
    Proves GS (impGraph (patternAntGraph litA litC litB litD) (P4Graph litC litA litB litD)) ∧
    Proves GS (impGraph (patternAntGraph litC litA litB litD) (P4Graph litA litC litB litD)) ∧
    Proves GS (impGraph (patternAntGraph litC litA litB litD) (P4Graph litA litC litD litB)) ∧
    Proves GS (impGraph (patternAntGraph litA litD litB litC) (P4Graph litC litB litA litD)) ∧
    Proves GS (impGraph (patternAntGraph litA litD litB litC) (P4Graph litB litC litA litD)) ∧
    Proves GS (impGraph (patternAntGraph litD litA litB litC) (P4Graph litA litD litC litB)) ∧
    Proves GS (impGraph (patternAntGraph litD litA litB litC) (P4Graph litA litD litB litC)) :=
  ⟨proves_GS_imp_P4 litA litB litC litD, proves_GS_imp_P4_swap12 litB litA litC litD,
   proves_GS_imp_P4_swap12 litB litA litD litC, proves_GS_imp_P4 litA litB litD litC,
   proves_GS_imp_P4_rev litB litD litA litC, proves_GS_imp_P4_rev_swap12 litD litB litA litC,
   proves_GS_imp_P4_rev_swap12 litD litB litC litA, proves_GS_imp_P4_rev litB litD litC litA,
   proves_GS_imp_P4_swap12 litC litB litA litD, proves_GS_imp_P4 litB litC litA litD,
   proves_GS_imp_P4_rev litB litC litD litA, proves_GS_imp_P4_rev_swap12 litC litB litD litA⟩

/-- The six antecedent formulas from `eq:non-provableMLLG` indexed by `Fin 6`. -/
@[expose] public def sixMLLGPatterns : Fin 6 → MLLFormula
  | 0 => patternAntecedent litC litD litA litB
  | 1 => patternAntecedent litD litC litA litB
  | 2 => patternAntecedent litA litC litB litD
  | 3 => patternAntecedent litC litA litB litD
  | 4 => patternAntecedent litA litD litB litC
  | 5 => patternAntecedent litD litA litB litC

/-- The six corresponding antecedent graphs from `eq:provableGS` indexed by `Fin 6`. -/
@[expose] public def sixGSPatternGraphs : Fin 6 → Graph
  | 0 => patternAntGraph litC litD litA litB
  | 1 => patternAntGraph litD litC litA litB
  | 2 => patternAntGraph litA litC litB litD
  | 3 => patternAntGraph litC litA litB litD
  | 4 => patternAntGraph litA litD litB litC
  | 5 => patternAntGraph litD litA litB litC

private theorem fin4_perm_cases_one (τ : Equiv.Perm (Fin 4)) (h1 : τ 0 = 1 ∨ τ 1 = 1) :
    (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ 3 = 3) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2 ∧ τ 3 = 3) ∨
    (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 3 ∧ τ 3 = 2) ∨ (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 3 ∧ τ 3 = 2) ∨
    (τ 0 = 1 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 2) ∨ (τ 0 = 3 ∧ τ 1 = 1 ∧ τ 2 = 0 ∧ τ 3 = 2) ∨
    (τ 0 = 3 ∧ τ 1 = 1 ∧ τ 2 = 2 ∧ τ 3 = 0) ∨ (τ 0 = 1 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 0) ∨
    (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0 ∧ τ 3 = 3) ∨ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 ∧ τ 3 = 3) ∨
    (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 3 ∧ τ 3 = 0) ∨ (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 3 ∧ τ 3 = 0) := by
  have h01 : τ 0 ≠ τ 1 := fun h ↦ absurd (τ.injective h) (by decide)
  have h02 : τ 0 ≠ τ 2 := fun h ↦ absurd (τ.injective h) (by decide)
  have h03 : τ 0 ≠ τ 3 := fun h ↦ absurd (τ.injective h) (by decide)
  have h12 : τ 1 ≠ τ 2 := fun h ↦ absurd (τ.injective h) (by decide)
  have h13 : τ 1 ≠ τ 3 := fun h ↦ absurd (τ.injective h) (by decide)
  have h23 : τ 2 ≠ τ 3 := fun h ↦ absurd (τ.injective h) (by decide)
  generalize τ 0 = i0 at h1 h01 h02 h03 ⊢
  generalize τ 1 = i1 at h1 h01 h12 h13 ⊢
  generalize τ 2 = i2 at h02 h12 h23 ⊢
  generalize τ 3 = i3 at h03 h13 h23 ⊢
  rcases h1 with rfl | rfl
  · fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> simp_all
  · fin_cases i0 <;> fin_cases i2 <;> fin_cases i3 <;> simp_all

/-- Non-equivalence of `MLLgen` and `GS` (L4549–4555): for every permutation `σ` of `Fin 4`
translating `G₄(a,b,c,d)` to `P₄[σ(a), σ(b), σ(c), σ(d)]`, one of the six patterns in
`eq:non-provableMLLG` is unprovable in `MLLgen` while its `P₄ ∘ σ` translation is provable in
`GS`. -/
public theorem not_equiv_MLLgen_GS (σ : Equiv.Perm (Fin 4)) :
    let L : Fin 4 → Atom := ![litA, litB, litC, litD]
    let g4 := GenFormula.conn connG4 ![.atom litA, .atom litB, .atom litC, .atom litD]
    ∃ k : Fin 6,
      ¬ MLLGenProves {GenFormula.impMLL (sixMLLGPatterns k) g4} ∧
      Proves GS
        (impGraph (sixGSPatternGraphs k) (P4Graph (L (σ 0)) (L (σ 1)) (L (σ 2)) (L (σ 3)))) := by
  intro L g4
  have hUnp : ∀ k : Fin 6, ¬ MLLGenProves {GenFormula.impMLL (sixMLLGPatterns k) g4} := by
    intro k; fin_cases k
    · exact prop_non_provableMLLG.1.2
    · exact prop_non_provableMLLG.2.1.2
    · exact prop_non_provableMLLG.2.2.1.2
    · exact prop_non_provableMLLG.2.2.2.1.2
    · exact prop_non_provableMLLG.2.2.2.2.1.2
    · exact prop_non_provableMLLG.2.2.2.2.2.2
  have hMain : ∀ τ : Equiv.Perm (Fin 4), (τ 0 = 1 ∨ τ 1 = 1) →
      ∃ k : Fin 6,
        Proves GS
          (impGraph (sixGSPatternGraphs k) (P4Graph (L (τ 0)) (L (τ 1)) (L (τ 2)) (L (τ 3)))) := by
    intro τ h1
    rcases fin4_perm_cases_one τ h1 with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
      rw [h0, h1, h2, h3]
    · exact ⟨0, proves_GS_imp_P4 litA litB litC litD⟩
    · exact ⟨0, proves_GS_imp_P4_swap12 litB litA litC litD⟩
    · exact ⟨1, proves_GS_imp_P4_swap12 litB litA litD litC⟩
    · exact ⟨1, proves_GS_imp_P4 litA litB litD litC⟩
    · exact ⟨2, proves_GS_imp_P4 litB litD litA litC⟩
    · exact ⟨2, proves_GS_imp_P4_swap12 litD litB litA litC⟩
    · exact ⟨3, proves_GS_imp_P4_swap12 litD litB litC litA⟩
    · exact ⟨3, proves_GS_imp_P4 litB litD litC litA⟩
    · exact ⟨4, proves_GS_imp_P4_swap12 litC litB litA litD⟩
    · exact ⟨4, proves_GS_imp_P4 litB litC litA litD⟩
    · exact ⟨5, proves_GS_imp_P4 litB litC litD litA⟩
    · exact ⟨5, proves_GS_imp_P4_swap12 litC litB litD litA⟩
  by_cases h1 : σ 0 = 1 ∨ σ 1 = 1
  · obtain ⟨k, hk⟩ := hMain σ h1
    exact ⟨k, hUnp k, hk⟩
  · have h23 : σ 2 = 1 ∨ σ 3 = 1 := by
      have hpre := σ.apply_symm_apply 1
      generalize hk : σ.symm 1 = m at hpre
      fin_cases m <;> simp_all
    let τ : Equiv.Perm (Fin 4) := fin4RevPerm.trans σ
    have hτ1 : τ 0 = 1 ∨ τ 1 = 1 := by
      change σ 3 = 1 ∨ σ 2 = 1
      exact h23.symm
    obtain ⟨k, hk⟩ := hMain τ hτ1
    refine ⟨k, hUnp k, ?_⟩
    exact hk.of_iso (FinVertexLabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _)
      (P4Graph_reverse_iso (L (σ 3)) (L (σ 2)) (L (σ 1)) (L (σ 0))))

end

end Papers.arxiv_2012_01102
