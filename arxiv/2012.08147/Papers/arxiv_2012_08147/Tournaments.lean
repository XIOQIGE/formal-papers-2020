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

public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.SinkSequence
public import PaperLib.Combinatorics.Digraph.Tournament
public import Papers.arxiv_2012_08147.CompetitionGraph

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Score Sequences, Multipartite-vs-Tournament Cardinality, and Tournaments with Sinks

This module formalizes the foundational tournament score-sequence, multipartite-versus-tournament
cardinality, graph edge-deletion complement, and sink-elimination portions of Section 5
("Tournaments") of `arXiv:2012.08147v1` (Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun Yoon,
*On competition indices and periods of multipartite tournaments*):

1. **Score sequences, $k$-partite vs. ordinary tournaments, and edge-deletion complements**:
   monotone vertex labelings `IsScoreSequence`, canonical sorted outdegree lists `scoreSequence`,
   the cardinality comparison `Fintype.card ι ≤ Fintype.card V` and equality characterization
   between $k$-partite tournaments and ordinary tournaments, and `topMinusCopy` ($K_n - H$) for
   deleting an embedded copy of a simple graph from `⊤`.
2. **Uniqueness of sinks, acyclic sink elimination index, and tournaments with sinks**:
   uniqueness of sinks in arbitrary tournaments (`subsingleton_isSink_of_isTournament`), the
   characterization `D.IsAcyclic ↔ D.sinkElimIndex = Fintype.card V - 1` on finite tournaments of
   order at least `3` (and at least `1`), sharp bounds and realizability for `D.sinkElimIndex` on
   tournaments of order $n \ge 2$ with a sink, explicit clique-union-isolated formulas for $C^m(D)$
   across $1 \le m < \zeta(D)$ and $m \ge \zeta(D)$, and the evaluations $\mathrm{cperiod}(D) = 1$
   and $\mathrm{cindex}(D) = \zeta(D)$.

The complete step competition graph classification for sinkless tournaments (Theorem 5.1 of
`arXiv:2012.08147v1`, repairing Ahn 1999) is placed in the companion module
`Papers.arxiv_2012_08147.TournamentStepGraphs`.

## Main declarations

- `Papers.arxiv_2012_08147.IsScoreSequence`, `Papers.arxiv_2012_08147.scoreSequence`,
  `Papers.arxiv_2012_08147.exists_isScoreSequence`,
  `Papers.arxiv_2012_08147.card_parts_le_card_of_isMultipartiteTournament`,
  `Papers.arxiv_2012_08147.isMultipartiteTournament_iff_isTournament_of_card_eq`,
  `Papers.arxiv_2012_08147.isMultipartiteTournament_card_eq_iff_bijective`,
  `Papers.arxiv_2012_08147.exists_isMultipartiteTournament_card_eq_iff_isTournament`,
  `Papers.arxiv_2012_08147.topMinusCopy`
- `Papers.arxiv_2012_08147.subsingleton_isSink_of_isTournament`,
  `Papers.arxiv_2012_08147.isAcyclic_iff_sinkElimIndex_eq_card_sub_one`
- `Papers.arxiv_2012_08147.sinkElimIndex_bounds_of_isTournament_of_exists_isSink`,
  `Papers.arxiv_2012_08147.exists_isTournament_sinkElimIndex_eq`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_cliqueOn_of_lt_sinkElimIndex`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_cliqueOn_of_sinkElimIndex_le`,
  `Papers.arxiv_2012_08147.cperiod_eq_one_of_isTournament_of_exists_isSink`,
  `Papers.arxiv_2012_08147.cindex_eq_sinkElimIndex_of_isTournament_of_exists_isSink`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 5:
  - Lines 980–988: `IsScoreSequence`, `scoreSequence`, `exists_isScoreSequence`,
    `card_parts_le_card_of_isMultipartiteTournament`,
    `isMultipartiteTournament_iff_isTournament_of_card_eq`,
    `isMultipartiteTournament_card_eq_iff_bijective`,
    `exists_isMultipartiteTournament_card_eq_iff_isTournament`.
  - Lines 989–1014: `topMinusCopy` (used in
    `Papers.arxiv_2012_08147.TournamentStepGraphs`).
  - Lines 1019–1027: `subsingleton_isSink_of_isTournament`.
  - Lines 1029–1031: `isAcyclic_iff_sinkElimIndex_eq_card_sub_one`.
  - Lines 1035–1094:
    `sinkElimIndex_bounds_of_isTournament_of_exists_isSink`,
    `exists_isTournament_sinkElimIndex_eq`,
    `stepCompetitionGraph_eq_cliqueOn_of_lt_sinkElimIndex`,
    `stepCompetitionGraph_eq_cliqueOn_of_sinkElimIndex_le`,
    `cperiod_eq_one_of_isTournament_of_exists_isSink`,
    `cindex_eq_sinkElimIndex_of_isTournament_of_exists_isSink`.

## Source discrepancy

None in the propositions and theorems proved in this module; see
`Papers.arxiv_2012_08147.TournamentStepGraphs` for the two source discrepancy in Theorem 5.1
(, Ahn 1999).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2012_08147

/-! ### Score Sequences, Multipartite-vs-Tournament Cardinality, and `topMinusCopy` -/

section ScoreAndMultipartite

variable {V : Type*}

section FiniteScores

variable [Fintype V]

/-- A bijection `e : Fin n ≃ V` is a score-sequence labeling of a finite digraph `D` if the vertex
outdegrees `i ↦ D.outDegree (e i)` are nondecreasing. -/
def IsScoreSequence {n : ℕ} (D : Digraph V) (e : Fin n ≃ V) : Prop :=
  Monotone fun i : Fin n ↦ D.outDegree (e i)

/-- Definitional unfolding of `IsScoreSequence`. -/
lemma isScoreSequence_def {n : ℕ} (D : Digraph V) (e : Fin n ≃ V) :
    IsScoreSequence D e = Monotone fun i : Fin n ↦ D.outDegree (e i) :=
  rfl

/-- Characterization of `IsScoreSequence` as monotonicity of `i ↦ D.outDegree (e i)`. -/
@[simp, grind =]
theorem isScoreSequence_iff {n : ℕ} {D : Digraph V} {e : Fin n ≃ V} :
    IsScoreSequence D e ↔ Monotone fun i : Fin n ↦ D.outDegree (e i) :=
  .rfl

/-- The sorted score sequence of a finite digraph `D`, represented as the sorted list of outdegrees
across all vertices of `V`. -/
noncomputable def scoreSequence (D : Digraph V) : List ℕ :=
  ((Finset.univ : Finset V).val.map fun v ↦ D.outDegree v).sort (· ≤ ·)

/-- Definitional unfolding of `scoreSequence`. -/
lemma scoreSequence_def (D : Digraph V) :
    scoreSequence D = ((Finset.univ : Finset V).val.map fun v ↦ D.outDegree v).sort (· ≤ ·) :=
  rfl

/-- The length of `scoreSequence D` equals `Fintype.card V`. -/
@[simp]
theorem length_scoreSequence (D : Digraph V) :
    (scoreSequence D).length = Fintype.card V := by
  simp [scoreSequence_def]

/-- The score sequence `scoreSequence D` is sorted in nondecreasing order. -/
theorem pairwise_le_scoreSequence (D : Digraph V) :
    (scoreSequence D).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- Every finite digraph `D` admits a score-sequence vertex labeling
`e : Fin (Fintype.card V) ≃ V` with `IsScoreSequence D e`. -/
theorem exists_isScoreSequence (D : Digraph V) :
    ∃ e : Fin (Fintype.card V) ≃ V, IsScoreSequence D e := by
  classical
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort fun i ↦ D.outDegree (e₀ i)
  refine ⟨σ.trans e₀, ?_⟩
  rw [isScoreSequence_iff]
  exact Tuple.monotone_sort fun i ↦ D.outDegree (e₀ i)

/-- Under any score-sequence labeling `e : Fin n ≃ V`, `List.ofFn (fun i ↦ D.outDegree (e i))`
equals `scoreSequence D`. -/
theorem ofFn_outDegree_eq_scoreSequence {n : ℕ} {D : Digraph V} {e : Fin n ≃ V}
    (he : IsScoreSequence D e) :
    List.ofFn (fun i ↦ D.outDegree (e i)) = scoreSequence D := by
  have hp₁ : (List.ofFn fun i ↦ D.outDegree (e i)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ he hij.le
  refine List.Perm.eq_of_pairwise' hp₁ (pairwise_le_scoreSequence D) ?_
  rw [← Multiset.coe_eq_coe]
  calc
    (List.ofFn (fun i ↦ D.outDegree (e i)) : Multiset ℕ)
        = (Finset.univ : Finset (Fin n)).val.map (fun i ↦ D.outDegree (e i)) :=
          (Fin.univ_val_map fun i ↦ D.outDegree (e i)).symm
    _ = ((Finset.univ : Finset (Fin n)).map e.toEmbedding).val.map (fun v ↦ D.outDegree v) := by
          rw [Finset.map_val, Multiset.map_map]
          rfl
    _ = (Finset.univ : Finset V).val.map (fun v ↦ D.outDegree v) := by
          rw [Finset.map_univ_equiv]
    _ = (scoreSequence D : Multiset ℕ) := (Multiset.sort_eq _ _).symm

/-- Any two score-sequence labelings of the same finite digraph assign identical outdegrees at every
index `i : Fin n`. -/
theorem outDegree_eq_of_isScoreSequence {n : ℕ} {D : Digraph V} {e₁ e₂ : Fin n ≃ V}
    (he₁ : IsScoreSequence D e₁) (he₂ : IsScoreSequence D e₂) (i : Fin n) :
    D.outDegree (e₁ i) = D.outDegree (e₂ i) := by
  have hlist :
      List.ofFn (fun j ↦ D.outDegree (e₁ j)) = List.ofFn (fun j ↦ D.outDegree (e₂ j)) :=
    (ofFn_outDegree_eq_scoreSequence he₁).trans (ofFn_outDegree_eq_scoreSequence he₂).symm
  simpa using congrArg (fun l : List ℕ ↦ l[i.1]?) hlist

end FiniteScores

section MultipartiteVsTournament

variable [Fintype V] {ι : Type*} [Fintype ι]

/-- In any finite $k$-partite tournament `D` with part assignment `part : V → ι`, the number of
parts is positive and at most the number of vertices:
`1 ≤ Fintype.card ι ∧ Fintype.card ι ≤ Fintype.card V`. -/
theorem card_parts_le_card_of_isMultipartiteTournament {D : Digraph V} {part : V → ι}
    (hD : D.IsMultipartiteTournament part) :
    1 ≤ Fintype.card ι ∧ Fintype.card ι ≤ Fintype.card V := by
  have hnt := hD.nontrivial
  exact ⟨Nat.one_le_of_lt Fintype.one_lt_card, Fintype.card_le_of_surjective part hD.surjective⟩

/-- For a $k$-partite tournament `D` with `part : V → ι`, `Fintype.card ι = Fintype.card V` holds
if and only if `part` is bijective. -/
theorem isMultipartiteTournament_card_eq_iff_bijective {D : Digraph V} {part : V → ι}
    (hD : D.IsMultipartiteTournament part) :
    Fintype.card ι = Fintype.card V ↔ Function.Bijective part := by
  constructor
  · intro hcard
    exact (Fintype.bijective_iff_surjective_and_card part).mpr ⟨hD.surjective, hcard.symm⟩
  · intro hbij
    exact (Fintype.card_of_bijective hbij).symm

/-- When `Fintype.card ι = Fintype.card V`, if `D` is a multipartite tournament with part map
`part : V → ι`, then `D` is an ordinary tournament; conversely, if `2 ≤ Fintype.card V` and `D` is
a tournament, then `D` is a multipartite tournament for every bijection `part : V → ι`. -/
theorem isMultipartiteTournament_iff_isTournament_of_card_eq {D : Digraph V} {part : V → ι}
    (hcard : Fintype.card ι = Fintype.card V) (hbij : Function.Bijective part)
    (hn : 2 ≤ Fintype.card V) :
    D.IsMultipartiteTournament part ↔ D.IsTournament := by
  have hntV : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hntι : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [Digraph.isMultipartiteTournament_iff, Digraph.isTournament_iff_isLoopless_and_forall_ne]
  constructor
  · rintro ⟨hor, hadj, -, -⟩
    refine ⟨hor.isLoopless, fun u v hne ↦ ?_⟩
    have hne_part : part u ≠ part v := hbij.1.ne hne
    exact ⟨hor.not_adj_symm, fun hn ↦ ((hadj).mpr hne_part).resolve_right hn⟩
  · rintro ⟨hloop, hdich⟩
    have hor : D.IsOriented := Digraph.isOriented_iff.mpr fun u v huv hvu ↦
      (hdich (hloop.ne_of_adj huv)).mp huv hvu
    refine ⟨hor, fun u v ↦ ?_, hbij.2, hntι⟩
    rw [hbij.1.ne_iff]
    exact ⟨fun h ↦ h.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm,
      fun hne ↦ by
        by_cases huv : D.Adj u v
        exacts [.inl huv, .inr ((hdich hne.symm).mpr huv)]⟩

/-- On a finite vertex type with `2 ≤ Fintype.card V` and an index type `ι` of cardinality
`Fintype.card ι = Fintype.card V`, `D` admits a `part : V → ι` making it a multipartite tournament
if and only if `D` is a tournament. -/
theorem exists_isMultipartiteTournament_card_eq_iff_isTournament {D : Digraph V}
    (hcard : Fintype.card ι = Fintype.card V) (hn : 2 ≤ Fintype.card V) :
    (∃ part : V → ι, D.IsMultipartiteTournament part) ↔ D.IsTournament := by
  constructor
  · rintro ⟨part, hD⟩
    have hbij : Function.Bijective part :=
      (isMultipartiteTournament_card_eq_iff_bijective hD).mp hcard
    exact (isMultipartiteTournament_iff_isTournament_of_card_eq hcard hbij hn).mp hD
  · intro hD
    let e : V ≃ ι := Fintype.equivOfCardEq hcard.symm
    exact ⟨e, (isMultipartiteTournament_iff_isTournament_of_card_eq hcard e.bijective hn).mpr hD⟩

/-- Conversely, for any multipartite tournament `D` with `part : V → ι`, `D` is a tournament if and
only if `Fintype.card ι = Fintype.card V`. -/
theorem isTournament_iff_card_parts_eq_of_isMultipartiteTournament {D : Digraph V} {part : V → ι}
    (hD : D.IsMultipartiteTournament part) :
    D.IsTournament ↔ Fintype.card ι = Fintype.card V := by
  have hntV : Nontrivial V := hD.nontrivial_vertices
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr hntV
  constructor
  · intro hT
    apply (isMultipartiteTournament_card_eq_iff_bijective hD).mpr
    refine ⟨fun u v heq ↦ ?_, hD.surjective⟩
    by_contra hne
    rcases hT.adj_or_adj hne with huv | hvu
    · exact hD.not_adj_of_part_eq heq huv
    · exact hD.not_adj_of_part_eq heq.symm hvu
  · intro hcard
    have hbij := (isMultipartiteTournament_card_eq_iff_bijective hD).mp hcard
    exact (isMultipartiteTournament_iff_isTournament_of_card_eq hcard hbij hn).mp hD

end MultipartiteVsTournament

section TopMinusCopy

variable {W : Type*}

/-- The simple graph $K_V - f(H_0)$ obtained from the complete graph `⊤ : SimpleGraph V` by
deleting the edges of the image of `H₀ : SimpleGraph W` along an injection `f : W ↪ V`, i.e.
`(H₀.map f)ᶜ`. -/
def topMinusCopy (H₀ : SimpleGraph W) (f : W ↪ V) : SimpleGraph V :=
  (H₀.map f)ᶜ

/-- Definitional unfolding of `topMinusCopy`. -/
lemma topMinusCopy_def (H₀ : SimpleGraph W) (f : W ↪ V) :
    topMinusCopy H₀ f = (H₀.map f)ᶜ :=
  rfl

/-- Adjacency characterization for `topMinusCopy H₀ f`: distinct vertices `u ≠ v` are adjacent if
and only if `{u, v}` is not an edge of `H₀` pushed forward along `f`. -/
@[simp, grind =]
theorem topMinusCopy_adj (H₀ : SimpleGraph W) (f : W ↪ V) (u v : V) :
    (topMinusCopy H₀ f).Adj u v ↔
      u ≠ v ∧ ¬ ∃ a b : W, H₀.Adj a b ∧ f a = u ∧ f b = v := by
  simp [topMinusCopy_def, SimpleGraph.compl_adj]

end TopMinusCopy

end ScoreAndMultipartite

/-! ### Uniqueness of Sinks, Acyclic Tournaments, and Tournaments with Sinks -/

section TournamentsWithSinks

variable {V : Type*}

/-- In any tournament `D` (possibly infinite), there is at most one sink:
`{v : V | D.IsSink v}.Subsingleton`. -/
theorem subsingleton_isSink_of_isTournament {D : Digraph V} (hD : D.IsTournament) :
    {v : V | D.IsSink v}.Subsingleton := by
  intro x hx y hy
  by_contra hne
  exact (hD.adj_or_adj hne).elim (hx.not_adj y) (hy.not_adj x)

/-- Every sink set `D.sinkLayer i` of a tournament `D` contains at most one vertex. -/
theorem subsingleton_sinkLayer_of_isTournament {D : Digraph V} (hD : D.IsTournament) (i : ℕ) :
    (D.sinkLayer i).Subsingleton := by
  intro x hx y hy
  obtain ⟨hx_mem, hx_sink⟩ := Digraph.mem_sinkLayer_iff_isSink_induce.mp hx
  obtain ⟨hy_mem, hy_sink⟩ := Digraph.mem_sinkLayer_iff_isSink_induce.mp hy
  exact congrArg Subtype.val
    (subsingleton_isSink_of_isTournament (hD.induce (D.sinkStageVerts i)) hx_sink hy_sink)

private lemma not_isStepPrey_of_notMem_sinkStageVerts {D : Digraph V} {k m : ℕ} (hkm : k ≤ m)
    {u w : V} (hu : u ∉ D.sinkStageVerts k) :
    ¬ IsStepPrey D m u w := by
  rw [Digraph.sinkStageVerts_eq_compl_iUnion, Set.mem_compl_iff, not_not] at hu
  obtain ⟨j, hj, huj⟩ := Set.mem_iUnion₂.mp hu
  rintro hprey
  obtain ⟨p, hp⟩ := isStepPrey_iff.mp hprey
  have hle := Digraph.arrowWalk_length_le_of_mem_sinkLayer huj p
  omega

section FiniteSinkHelpers

variable [Finite V]

private lemma ncard_sinkLayer_eq_one_of_lt_sinkElimIndex {D : Digraph V} (hD : D.IsTournament)
    {i : ℕ} (hi : i < D.sinkElimIndex) :
    (D.sinkLayer i).ncard = 1 := by
  obtain ⟨v, hv⟩ :=
    Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hi)
  have heq : D.sinkLayer i = {v} :=
    Set.Subset.antisymm (fun x hx ↦ subsingleton_sinkLayer_of_isTournament hD i hx hv)
      (Set.singleton_subset_iff.mpr hv)
  rw [heq, Set.ncard_singleton]

private lemma exists_unique_mem_sinkLayer_of_lt_sinkElimIndex {D : Digraph V} (hD : D.IsTournament)
    {i : ℕ} (hi : i < D.sinkElimIndex) :
    ∃ x : V, D.sinkLayer i = {x} := by
  obtain ⟨x, hx⟩ :=
    Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hi)
  exact ⟨x, Set.Subset.antisymm (fun y hy ↦ subsingleton_sinkLayer_of_isTournament hD i hy hx)
    (Set.singleton_subset_iff.mpr hx)⟩

private lemma isStepPrey_sink_of_mem_sinkStageVerts {D : Digraph V} (hD : D.IsTournament)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ D.sinkElimIndex) {x₀ : V} (hx₀ : D.IsSink x₀) :
    ∀ u ∈ D.sinkStageVerts k, IsStepPrey D k u x₀ := by
  intro u hu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm_lt : m < D.sinkElimIndex := Nat.lt_of_succ_le hk₂
  obtain ⟨v_m, hvm_eq⟩ := exists_unique_mem_sinkLayer_of_lt_sinkElimIndex hD hm_lt
  have hvm_mem : v_m ∈ D.sinkLayer m := hvm_eq.symm ▸ Set.mem_singleton v_m
  have hu_sdiff : u ∈ D.sinkStageVerts m \ D.sinkLayer m := by
    rwa [← Digraph.sinkStageVerts_succ]
  have hu_ne : u ≠ v_m := fun heq ↦ hu_sdiff.2 (heq ▸ hvm_mem)
  have hu_adj : D.Adj u v_m := (hD.adj_or_adj hu_ne).resolve_right fun hvmu ↦
    (Digraph.mem_sinkLayer_iff.mp hvm_mem).2 u hu_sdiff.1 hvmu
  obtain ⟨w, hw_mem, p, hp_len⟩ :=
    Digraph.exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hvm_mem (le_rfl : m ≤ m)
  rw [Nat.sub_self] at hw_mem
  have hw_sink : D.IsSink w := Digraph.mem_sinkLayer_zero_iff.mp hw_mem
  have hwx : w = x₀ := subsingleton_isSink_of_isTournament hD hw_sink hx₀
  subst hwx
  exact isStepPrey_succ_iff.mpr ⟨v_m, hu_adj, isStepPrey_iff.mpr ⟨p, hp_len⟩⟩

private lemma exists_isStepPrey_sinkStageVerts_of_sinkLayer_eq_empty {D : Digraph V}
    (hempty : D.sinkLayer D.sinkElimIndex = ∅) (k : ℕ) {u : V}
    (hu : u ∈ D.sinkStageVerts D.sinkElimIndex) :
    ∃ z ∈ D.sinkStageVerts D.sinkElimIndex, IsStepPrey D k u z := by
  induction k generalizing u with
  | zero => exact ⟨u, hu, isStepPrey_zero_iff.mpr rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, huy⟩ :=
      Digraph.exists_adj_sinkStageVerts_of_sinkLayer_sinkElimIndex_eq_empty hempty hu
    obtain ⟨z, hz, hyz⟩ := ih hy
    exact ⟨z, hz, isStepPrey_succ_iff.mpr ⟨y, huy, hyz⟩⟩

/-- Step competition graph before stabilization: for a finite tournament `D` with a sink and any
`m` satisfying `1 ≤ m < D.sinkElimIndex`, `stepCompetitionGraph D m` is the clique on
`D.sinkStageVerts (m - 1) \ D.sinkLayer (m - 1)` (= `D.sinkStageVerts m` = `(⋃ i < m, D.sinkLayer
i)ᶜ`)
with all vertices of `⋃ i < m, D.sinkLayer i` isolated. -/
theorem stepCompetitionGraph_eq_cliqueOn_of_lt_sinkElimIndex {D : Digraph V}
    (hD : D.IsTournament) (hsink : ∃ x : V, D.IsSink x) {m : ℕ} (hm₁ : 1 ≤ m)
    (hm₂ : m < D.sinkElimIndex) :
    stepCompetitionGraph D m = cliqueOn (D.sinkStageVerts (m - 1) \ D.sinkLayer (m - 1)) ∧
      stepCompetitionGraph D m = cliqueOn ((⋃ i < m, D.sinkLayer i)ᶜ) := by
  obtain ⟨x₀, hx₀⟩ := hsink
  have hstage : D.sinkStageVerts (m - 1) \ D.sinkLayer (m - 1) = D.sinkStageVerts m := by
    have hm_succ : m - 1 + 1 = m := by omega
    rw [← Digraph.sinkStageVerts_succ, hm_succ]
  have heq_m : stepCompetitionGraph D m = cliqueOn (D.sinkStageVerts m) := by
    ext u v
    rw [stepCompetitionGraph_adj, cliqueOn_adj]
    refine and_congr_right fun _ ↦ ⟨fun ⟨w, huw, hvw⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
    · exact ⟨Classical.not_not.mp fun hnu ↦ not_isStepPrey_of_notMem_sinkStageVerts le_rfl hnu huw,
        Classical.not_not.mp fun hnv ↦ not_isStepPrey_of_notMem_sinkStageVerts le_rfl hnv hvw⟩
    · exact ⟨x₀, isStepPrey_sink_of_mem_sinkStageVerts hD hm₁ hm₂.le hx₀ u hu,
        isStepPrey_sink_of_mem_sinkStageVerts hD hm₁ hm₂.le hx₀ v hv⟩
  refine ⟨hstage ▸ heq_m, ?_⟩
  rw [heq_m, Digraph.sinkStageVerts_eq_compl_iUnion]

end FiniteSinkHelpers

section FintypeTournamentSinks

variable [Fintype V]

private lemma ncard_sinkStageVerts_eq_card_sub {D : Digraph V} (hD : D.IsTournament)
    {i : ℕ} (hi : i ≤ D.sinkElimIndex) :
    (D.sinkStageVerts i).ncard = Fintype.card V - i := by
  induction i with
  | zero =>
    rw [Digraph.sinkStageVerts_zero, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.sub_zero]
  | succ j ih =>
    have hj : j < D.sinkElimIndex := Nat.lt_of_succ_le hi
    have hsub : D.sinkLayer j ⊆ D.sinkStageVerts j := Digraph.sinkLayer_subset_sinkStageVerts D j
    have hadd :
        (D.sinkStageVerts (j + 1)).ncard + (D.sinkLayer j).ncard = (D.sinkStageVerts j).ncard := by
      rw [Digraph.sinkStageVerts_succ]
      exact Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [ncard_sinkLayer_eq_one_of_lt_sinkElimIndex hD hj, ih hj.le] at hadd
    omega

/-- On a finite nonempty vertex type, a tournament `D` is acyclic if and only if its sink
elimination index equals `Fintype.card V - 1`. -/
theorem isAcyclic_iff_sinkElimIndex_eq_card_sub_one_of_nonempty [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) :
    D.IsAcyclic ↔ D.sinkElimIndex = Fintype.card V - 1 := by
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard_zeta :
      (D.sinkStageVerts D.sinkElimIndex).ncard = Fintype.card V - D.sinkElimIndex :=
    ncard_sinkStageVerts_eq_card_sub hD le_rfl
  have hle_zeta : D.sinkElimIndex ≤ Fintype.card V - 1 := Digraph.sinkElimIndex_le_card_sub_one D
  constructor
  · intro hacyc
    obtain ⟨heq, hne⟩ :=
      Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc
    have hsub : (D.sinkStageVerts D.sinkElimIndex).Subsingleton :=
      heq ▸ subsingleton_sinkLayer_of_isTournament hD D.sinkElimIndex
    have hncard_le : (D.sinkStageVerts D.sinkElimIndex).ncard ≤ 1 := by
      obtain ⟨v, hv⟩ := hne
      have hsing : D.sinkStageVerts D.sinkElimIndex = {v} :=
        Set.Subset.antisymm (fun x hx ↦ hsub hx (heq ▸ hv))
          (Set.singleton_subset_iff.mpr (heq ▸ hv))
      rw [hsing, Set.ncard_singleton]
    omega
  · intro hzeta
    have hncard_one : (D.sinkStageVerts D.sinkElimIndex).ncard = 1 := by omega
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hncard_one
    have hv_mem : v ∈ D.sinkStageVerts D.sinkElimIndex := hv_eq.symm ▸ Set.mem_singleton v
    have hv_sink : v ∈ D.sinkLayer D.sinkElimIndex := by
      rw [Digraph.mem_sinkLayer_iff]
      refine ⟨hv_mem, fun w hw hadj ↦ ?_⟩
      have hwv : w = v := Set.mem_singleton_iff.mp (hv_eq ▸ hw)
      exact hD.isLoopless.not_adj_self v (hwv ▸ hadj)
    have hset_eq : D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex :=
      Set.Subset.antisymm (Digraph.sinkLayer_subset_sinkStageVerts D _)
        (hv_eq.symm ▸ Set.singleton_subset_iff.mpr hv_sink)
    exact Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mpr
      ⟨hset_eq, ⟨v, hv_sink⟩⟩

/-- For a tournament `D` of order `3 ≤ Fintype.card V`, `D` is acyclic if and only if
`D.sinkElimIndex = Fintype.card V - 1`. -/
theorem isAcyclic_iff_sinkElimIndex_eq_card_sub_one {D : Digraph V} (hD : D.IsTournament)
    (hn : 3 ≤ Fintype.card V) :
    D.IsAcyclic ↔ D.sinkElimIndex = Fintype.card V - 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact isAcyclic_iff_sinkElimIndex_eq_card_sub_one_of_nonempty hD

/-- For a tournament `D` of order `2 ≤ Fintype.card V` possessing a sink, its sink elimination
index satisfies `1 ≤ D.sinkElimIndex ≤ Fintype.card V - 1` and
`D.sinkElimIndex ≠ Fintype.card V - 2`. -/
theorem sinkElimIndex_bounds_of_isTournament_of_exists_isSink {D : Digraph V}
    (hD : D.IsTournament) (hn : 2 ≤ Fintype.card V) (hsink : ∃ x : V, D.IsSink x) :
    1 ≤ D.sinkElimIndex ∧
      D.sinkElimIndex ≤ Fintype.card V - 1 ∧
      D.sinkElimIndex ≠ Fintype.card V - 2 := by
  obtain ⟨x₀, hx₀⟩ := hsink
  have hx₀_mem : x₀ ∈ D.sinkLayer 0 := Digraph.mem_sinkLayer_zero_iff.mpr hx₀
  have hne0 : D.sinkLayer 0 ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x₀, hx₀_mem⟩
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y₀, hy₀_ne⟩ := exists_ne x₀
  have hneq_univ : D.sinkLayer 0 ≠ D.sinkStageVerts 0 := by
    intro heq
    have hy₀_mem : y₀ ∈ D.sinkLayer 0 := heq.symm ▸ Set.mem_univ y₀
    have hy₀_sink : D.IsSink y₀ := Digraph.mem_sinkLayer_zero_iff.mp hy₀_mem
    exact hy₀_ne (subsingleton_isSink_of_isTournament hD hy₀_sink hx₀)
  have hpos : 1 ≤ D.sinkElimIndex :=
    Nat.succ_le_of_lt ((Digraph.pos_sinkElimIndex_iff D).mpr ⟨hneq_univ, hne0⟩)
  refine ⟨hpos, Digraph.sinkElimIndex_le_card_sub_one D, fun hEq ↦ ?_⟩
  have hcard2 : (D.sinkStageVerts D.sinkElimIndex).ncard = 2 := by
    rw [ncard_sinkStageVerts_eq_card_sub hD le_rfl]
    omega
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Set.ncard_eq_two.mp hcard2
  have ha_mem : a ∈ D.sinkStageVerts D.sinkElimIndex := hab_eq.symm ▸ Set.mem_insert a {b}
  have hb_mem : b ∈ D.sinkStageVerts D.sinkElimIndex :=
    hab_eq.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  rcases D.sinkElimIndex_spec with hall | hempty
  · have ha_sink : a ∈ D.sinkLayer D.sinkElimIndex := hall.symm ▸ ha_mem
    have hb_sink : b ∈ D.sinkLayer D.sinkElimIndex := hall.symm ▸ hb_mem
    exact hab_ne (subsingleton_sinkLayer_of_isTournament hD _ ha_sink hb_sink)
  · rcases hD.adj_or_adj hab_ne with hab_adj | hba_adj
    · have hb_sink : b ∈ D.sinkLayer D.sinkElimIndex := by
        rw [Digraph.mem_sinkLayer_iff]
        refine ⟨hb_mem, fun w hw hbw ↦ ?_⟩
        rw [hab_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact hD.isOriented.not_adj_symm hab_adj hbw
        · exact hD.isLoopless.not_adj_self w hbw
      rw [hempty] at hb_sink
      exact hb_sink
    · have ha_sink : a ∈ D.sinkLayer D.sinkElimIndex := by
        rw [Digraph.mem_sinkLayer_iff]
        refine ⟨ha_mem, fun w hw haw ↦ ?_⟩
        rw [hab_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact hD.isLoopless.not_adj_self w haw
        · exact hD.isOriented.not_adj_symm hba_adj haw
      rw [hempty] at ha_sink
      exact ha_sink

/-- Stabilized step competition graph: for a tournament `D` of order `2 ≤ Fintype.card V`
with a sink and any `m ≥ D.sinkElimIndex`, `stepCompetitionGraph D m` is the clique on
`D.sinkStageVerts D.sinkElimIndex` (= `(⋃ i < D.sinkElimIndex, D.sinkLayer i)ᶜ`) with all vertices
of `⋃ i < D.sinkElimIndex, D.sinkLayer i` isolated. -/
theorem stepCompetitionGraph_eq_cliqueOn_of_sinkElimIndex_le {D : Digraph V}
    (hD : D.IsTournament) (hn : 2 ≤ Fintype.card V) (hsink : ∃ x : V, D.IsSink x) {m : ℕ}
    (hm : D.sinkElimIndex ≤ m) :
    stepCompetitionGraph D m = cliqueOn (D.sinkStageVerts D.sinkElimIndex) ∧
      stepCompetitionGraph D m = cliqueOn ((⋃ i < D.sinkElimIndex, D.sinkLayer i)ᶜ) := by
  obtain ⟨hzeta_ge, hzeta_le, _⟩ :=
    sinkElimIndex_bounds_of_isTournament_of_exists_isSink hD hn hsink
  obtain ⟨x₀, hx₀⟩ := hsink
  have heq : stepCompetitionGraph D m = cliqueOn (D.sinkStageVerts D.sinkElimIndex) := by
    by_cases htop : D.sinkElimIndex = Fintype.card V - 1
    · have hcard1 : (D.sinkStageVerts D.sinkElimIndex).ncard = 1 := by
        rw [ncard_sinkStageVerts_eq_card_sub hD le_rfl]
        omega
      obtain ⟨v₀, hv₀_eq⟩ := Set.ncard_eq_one.mp hcard1
      have hsub : (D.sinkStageVerts D.sinkElimIndex).Subsingleton := by
        rw [hv₀_eq]
        exact Set.subsingleton_singleton
      have hcliq_bot : cliqueOn (D.sinkStageVerts D.sinkElimIndex) = ⊥ :=
        cliqueOn_eq_bot_iff.mpr hsub
      rw [hcliq_bot]
      ext u v
      simp only [stepCompetitionGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
      intro hne w huw hvw
      have hu_mem : u ∈ D.sinkStageVerts D.sinkElimIndex :=
        Classical.not_not.mp fun hnu ↦ not_isStepPrey_of_notMem_sinkStageVerts hm hnu huw
      have hv_mem : v ∈ D.sinkStageVerts D.sinkElimIndex :=
        Classical.not_not.mp fun hnv ↦ not_isStepPrey_of_notMem_sinkStageVerts hm hnv hvw
      exact hne (hsub hu_mem hv_mem)
    · have hnot_acyc : ¬ D.IsAcyclic := by
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        exact fun hacyc ↦
          htop ((isAcyclic_iff_sinkElimIndex_eq_card_sub_one_of_nonempty hD).mp hacyc)
      have hempty : D.sinkLayer D.sinkElimIndex = ∅ := by
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        exact Digraph.sinkLayer_sinkElimIndex_eq_empty_iff_not_isAcyclic.mpr hnot_acyc
      ext u v
      rw [stepCompetitionGraph_adj, cliqueOn_adj]
      refine and_congr_right fun _ ↦ ⟨fun ⟨w, huw, hvw⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · exact ⟨Classical.not_not.mp fun hnu ↦ not_isStepPrey_of_notMem_sinkStageVerts hm hnu huw,
          Classical.not_not.mp fun hnv ↦ not_isStepPrey_of_notMem_sinkStageVerts hm hnv hvw⟩
      · have hsplit : m = (m - D.sinkElimIndex) + D.sinkElimIndex := by omega
        obtain ⟨z₁, hz₁_mem, huz₁⟩ :=
          exists_isStepPrey_sinkStageVerts_of_sinkLayer_eq_empty hempty (m - D.sinkElimIndex) hu
        obtain ⟨z₂, hz₂_mem, hvz₂⟩ :=
          exists_isStepPrey_sinkStageVerts_of_sinkLayer_eq_empty hempty (m - D.sinkElimIndex) hv
        exact ⟨x₀,
          hsplit ▸ isStepPrey_add_iff.mpr ⟨z₁, huz₁,
            isStepPrey_sink_of_mem_sinkStageVerts hD hzeta_ge le_rfl hx₀ z₁ hz₁_mem⟩,
          hsplit ▸ isStepPrey_add_iff.mpr ⟨z₂, hvz₂,
            isStepPrey_sink_of_mem_sinkStageVerts hD hzeta_ge le_rfl hx₀ z₂ hz₂_mem⟩⟩
  exact ⟨heq, heq.trans (congrArg cliqueOn (Digraph.sinkStageVerts_eq_compl_iUnion D _))⟩

/-- Every tournament `D` of order `2 ≤ Fintype.card V` possessing a sink has competition period
`cperiod D = 1`. -/
theorem cperiod_eq_one_of_isTournament_of_exists_isSink {D : Digraph V}
    (hD : D.IsTournament) (hn : 2 ≤ Fintype.card V) (hsink : ∃ x : V, D.IsSink x) :
    cperiod D = 1 :=
  cperiod_eq_one_of_eventually_const (M := D.sinkElimIndex)
    (G := cliqueOn (D.sinkStageVerts D.sinkElimIndex)) fun _ hm ↦
      (stepCompetitionGraph_eq_cliqueOn_of_sinkElimIndex_le hD hn hsink hm).1

/-- Every tournament `D` of order `2 ≤ Fintype.card V` possessing a sink satisfies
`cindex D = D.sinkElimIndex`. -/
theorem cindex_eq_sinkElimIndex_of_isTournament_of_exists_isSink {D : Digraph V}
    (hD : D.IsTournament) (hn : 2 ≤ Fintype.card V) (hsink : ∃ x : V, D.IsSink x) :
    cindex D = D.sinkElimIndex := by
  obtain ⟨hzeta_ge, hzeta_le, _⟩ :=
    sinkElimIndex_bounds_of_isTournament_of_exists_isSink hD hn hsink
  have hconst : ∀ m ≥ D.sinkElimIndex,
      stepCompetitionGraph D m = cliqueOn (D.sinkStageVerts D.sinkElimIndex) :=
    fun _ hm ↦ (stepCompetitionGraph_eq_cliqueOn_of_sinkElimIndex_le hD hn hsink hm).1
  rcases eq_or_lt_of_le hzeta_ge with hzeta1 | hzeta_gt1
  · have hle1 : cindex D ≤ D.sinkElimIndex := cindex_le_of_eventually_const hzeta_ge hconst
    have hge1 : 1 ≤ cindex D := one_le_cindex D
    omega
  · refine cindex_eq_of_eventually_const (by omega : 2 ≤ D.sinkElimIndex) hconst ?_
    have hm_lt : D.sinkElimIndex - 1 < D.sinkElimIndex := by omega
    have hm_ge1 : 1 ≤ D.sinkElimIndex - 1 := by omega
    have hprev := (stepCompetitionGraph_eq_cliqueOn_of_lt_sinkElimIndex hD hsink hm_ge1 hm_lt).1
    have hstage_prev :
        D.sinkStageVerts (D.sinkElimIndex - 1 - 1) \ D.sinkLayer (D.sinkElimIndex - 1 - 1) =
          D.sinkStageVerts (D.sinkElimIndex - 1) := by
      have hsucc : D.sinkElimIndex - 1 - 1 + 1 = D.sinkElimIndex - 1 := by omega
      rw [← Digraph.sinkStageVerts_succ, hsucc]
    rw [hprev, hstage_prev]
    intro heq
    obtain ⟨v_prev, hv_prev_eq⟩ := exists_unique_mem_sinkLayer_of_lt_sinkElimIndex hD hm_lt
    have hv_prev_mem : v_prev ∈ D.sinkLayer (D.sinkElimIndex - 1) :=
      hv_prev_eq.symm ▸ Set.mem_singleton v_prev
    have hv_prev_stage : v_prev ∈ D.sinkStageVerts (D.sinkElimIndex - 1) :=
      Digraph.sinkLayer_subset_sinkStageVerts D _ hv_prev_mem
    have hv_prev_not : v_prev ∉ D.sinkStageVerts D.sinkElimIndex := by
      have hsucc : D.sinkElimIndex - 1 + 1 = D.sinkElimIndex := by omega
      rw [← hsucc, Digraph.sinkStageVerts_succ]
      exact fun h ↦ h.2 hv_prev_mem
    have hcard_zeta :
        (D.sinkStageVerts D.sinkElimIndex).ncard = Fintype.card V - D.sinkElimIndex :=
      ncard_sinkStageVerts_eq_card_sub hD le_rfl
    have hpos_zeta : 0 < (D.sinkStageVerts D.sinkElimIndex).ncard := by omega
    obtain ⟨u₀, hu₀_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos_zeta
    have hu₀_prev : u₀ ∈ D.sinkStageVerts (D.sinkElimIndex - 1) :=
      D.sinkStageVerts_antitone hm_lt.le hu₀_mem
    have huv_ne : u₀ ≠ v_prev := fun hEq ↦ hv_prev_not (hEq ▸ hu₀_mem)
    have hadj : (cliqueOn (D.sinkStageVerts (D.sinkElimIndex - 1))).Adj u₀ v_prev :=
      ⟨huv_ne, hu₀_prev, hv_prev_stage⟩
    rw [heq, cliqueOn_adj] at hadj
    exact hv_prev_not hadj.2.2

end FintypeTournamentSinks

private lemma sinkStage_witness_of_lt {n i : ℕ} (hi₁ : 1 ≤ i) (hi_le : i + 3 ≤ n) :
    let D' : Digraph (Fin n) :=
      ⟨fun u v ↦
        if (u.1 = n - 1 ∧ v.1 = i) ∨ (u.1 = i ∧ v.1 = n - 1) then
          u.1 = i ∧ v.1 = n - 1
        else
          v.1 < u.1⟩
    ∀ j : ℕ, j ≤ i →
      D'.sinkStageVerts j = {v : Fin n | j ≤ v.1} ∧
        (∀ hj : j < i, D'.sinkLayer j = {⟨j, by omega⟩}) := by
  intro D' j
  have hx₀ : D'.IsSink ⟨0, by omega⟩ := fun w hw ↦ by
    dsimp only [D'] at hw
    split_ifs at hw with hp <;> omega
  induction j with
  | zero =>
    intro _
    have hV0 : D'.sinkStageVerts 0 = {v : Fin n | 0 ≤ v.1} := by ext v; simp
    refine ⟨hV0, fun _ ↦ ?_⟩
    ext v
    simp only [Digraph.mem_sinkLayer_zero_iff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ hx₀⟩
    by_contra hv_ne
    have hv_pos : 0 < v.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv_ne)
    have hadj0 : D'.Adj v ⟨0, by omega⟩ := by
      dsimp only [D']
      have hv_lt := v.isLt
      split_ifs with hp <;> omega
    exact hv.not_adj ⟨0, by omega⟩ hadj0
  | succ j ih =>
    intro hj
    obtain ⟨hVj, hWj_imp⟩ := ih (Nat.le_of_succ_le hj)
    have hWj : D'.sinkLayer j = {⟨j, by omega⟩} := hWj_imp (Nat.lt_of_succ_le hj)
    have hVj1 : D'.sinkStageVerts (j + 1) = {v : Fin n | j + 1 ≤ v.1} := by
      rw [Digraph.sinkStageVerts_succ, hVj, hWj]
      ext v
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    refine ⟨hVj1, fun _ ↦ ?_⟩
    ext v
    rw [Digraph.mem_sinkLayer_iff, hVj1]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv_ge, hv_no⟩
      have hv_ne_imp : v.1 ≠ j + 1 → False := fun _ ↦ by
        have hv_gt : j + 1 < v.1 := by omega
        let u₁ : Fin n := ⟨j + 1, by omega⟩
        have hadj_j1 : D'.Adj v u₁ := by
          dsimp only [D']
          split_ifs with hp
          · rcases hp with ⟨_, h2⟩ | ⟨h1, _⟩
            · change j + 1 = i at h2; omega
            · omega
          · exact hv_gt
        exact hv_no u₁ le_rfl hadj_j1
      apply Fin.ext
      by_contra hv_ne
      exact hv_ne_imp hv_ne
    · rintro rfl
      refine ⟨le_rfl, fun w hw hadj ↦ ?_⟩
      dsimp only [D'] at hadj
      split_ifs at hadj with hp <;> omega

/-- Sharpness realization for sink elimination indices of tournaments with a sink: for every
`n ≥ 2` and every `i : ℕ` satisfying `1 ≤ i ≤ n - 1` and `i ≠ n - 2`, there exists a tournament
`D'` on `Fin n` possessing a sink whose sink elimination index equals `i`. -/
theorem exists_isTournament_sinkElimIndex_eq {n i : ℕ} (hn : 2 ≤ n) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ n - 1) (hi₃ : i ≠ n - 2) :
    ∃ D' : Digraph (Fin n), D'.IsTournament ∧ (∃ x : Fin n, D'.IsSink x) ∧
      D'.sinkElimIndex = i := by
  by_cases htop : i = n - 1
  · subst htop
    let D' : Digraph (Fin n) := ⟨fun u v ↦ v < u⟩
    have hT : D'.IsTournament := by
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
      exact ⟨fun v hv ↦ lt_irrefl v hv, fun u v hne ↦
        ⟨fun huv hvu ↦ lt_asymm huv hvu, fun hnot ↦ (lt_or_gt_of_ne hne).resolve_left hnot⟩⟩
    have hacyc : D'.IsAcyclic := by
      rw [Digraph.isAcyclic_iff_exists_linearOrder]
      exact ⟨(inferInstance : LinearOrder (Fin n)ᵒᵈ), fun u v huv ↦ huv⟩
    have hx₀ : D'.IsSink ⟨0, by omega⟩ := fun w hw ↦ Nat.not_lt_zero w.1 hw
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨D', hT, ⟨⟨0, by omega⟩, hx₀⟩,
      by simpa using (isAcyclic_iff_sinkElimIndex_eq_card_sub_one_of_nonempty hT).mp hacyc⟩
  · have hi_le : i + 3 ≤ n := by omega
    clear hi₃ htop hi₂
    let D' : Digraph (Fin n) :=
      ⟨fun u v ↦
        if (u.1 = n - 1 ∧ v.1 = i) ∨ (u.1 = i ∧ v.1 = n - 1) then
          u.1 = i ∧ v.1 = n - 1
        else
          v.1 < u.1⟩
    have hT : D'.IsTournament := by
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ⟨fun huv hvu ↦ ?_, fun hnot ↦ ?_⟩⟩
      · dsimp only [D'] at hv; split_ifs at hv <;> [omega; exact Nat.lt_irrefl v.1 hv]
      · dsimp only [D'] at huv hvu
        split_ifs at huv <;> split_ifs at hvu <;> omega
      · dsimp only [D'] at hnot ⊢
        have hne_val : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
        split_ifs <;> split_ifs at hnot <;> omega
    have hx₀ : D'.IsSink ⟨0, by omega⟩ := fun w hw ↦ by
      dsimp only [D'] at hw; split_ifs at hw <;> omega
    have hstage := sinkStage_witness_of_lt hi₁ hi_le
    have hVi : D'.sinkStageVerts i = {v : Fin n | i ≤ v.1} := (hstage i le_rfl).1
    have hWi : D'.sinkLayer i = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Digraph.mem_sinkLayer_iff, hVi, Set.mem_ofPred_eq] at hv
      obtain ⟨hv_ge, hv_no⟩ := hv
      by_cases hvi : v.1 = i
      · let u₁ : Fin n := ⟨n - 1, by omega⟩
        have hadj : D'.Adj v u₁ := by
          dsimp only [D']
          split_ifs with hp
          · exact ⟨hvi, rfl⟩
          · exact (hp (.inr ⟨hvi, rfl⟩)).elim
        exact hv_no u₁ (by simp [u₁]; omega) hadj
      · by_cases hvn : v.1 = n - 1
        · let u₁ : Fin n := ⟨n - 2, by omega⟩
          have hadj : D'.Adj v u₁ := by
            dsimp only [D']
            split_ifs with hp
            · rcases hp with ⟨_, h2⟩ | ⟨h1, _⟩
              · change n - 2 = i at h2; omega
              · omega
            · change n - 2 < v.1; omega
          exact hv_no u₁ (by simp [u₁]; omega) hadj
        · let u₁ : Fin n := ⟨i, by omega⟩
          have hadj : D'.Adj v u₁ := by
            dsimp only [D']; have hlt := v.isLt
            split_ifs with hp
            · rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            · change i < v.1; omega
          exact hv_no u₁ (by simp [u₁]) hadj
    have hzeta : D'.sinkElimIndex = i := by
      refine Digraph.sinkElimIndex_eq_iff.mpr ⟨.inr hWi, fun j hj ↦ ?_⟩
      obtain ⟨hVj, hWj_imp⟩ := hstage j hj.le
      rw [hWj_imp hj, hVj]
      refine ⟨fun heq ↦ ?_, Set.singleton_ne_empty _⟩
      have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ ({v : Fin n | j ≤ v.1} : Set (Fin n)) := by
        simp; omega
      rw [← heq] at hmem
      simp only [Set.mem_singleton_iff, Fin.ext_iff] at hmem
      omega
    exact ⟨D', hT, ⟨⟨0, by omega⟩, hx₀⟩, hzeta⟩

end TournamentsWithSinks

end Papers.arxiv_2012_08147
