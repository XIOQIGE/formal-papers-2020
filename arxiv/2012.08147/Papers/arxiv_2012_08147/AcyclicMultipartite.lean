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
public import Papers.arxiv_2012_08147.CompetitionGraph

/-!
# Acyclic Multipartite Tournaments: Sink Sequences, Competition Indices, and Periods

This module formalizes Section 2 of `arXiv:2012.08147v1` (Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun
Yoon, *On competition indices and periods of multipartite tournaments*), establishing the
competition period and competition index of acyclic digraphs and acyclic multipartite tournaments
via their sink elimination sequences:

1. **Sink-sequence acyclicity and walk-length spectrum**:
   Eoh–Kim–Yoon's 3-way sink-sequence characterization of acyclicity
   (`isAcyclic_tfae_sinkSequence_paper`) and the exact walk-length spectrum `Set.Iic i` from each
   sink set `D.sinkLayer i` (`sinkLayer_walk_lengths_and_acyclic`).
2. **Step competition graphs, period, and competition index of acyclic digraphs**:
   vanishing $C^m(D) = \bot$ for $m > \zeta(D)$ (`stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt`),
   competition period $\mathrm{cperiod}(D) = 1$ (`cperiod_eq_one_of_isAcyclic`), the singleton
   stage clique-plus-isolated formula $C^{\zeta(D)}(D) = \mathrm{cliqueOn}(W_{\zeta(D)})$
   (`stepCompetitionGraph_sinkElimIndex_eq_cliqueOn`), sharp upper bound
   $\mathrm{cindex}(D) \le \zeta(D) + 1$ with pigeonhole equality when $|W_{\zeta(D)}| > |W_i|$
   (`cindex_le_sinkElimIndex_add_one`, `cindex_eq_sinkElimIndex_add_one_of_ncard_lt`), and the
   bundled summary `acyclic_digraph_properties`.
3. **Sink-sequence partition characterization for acyclic multipartite tournaments**:
   positivity $\zeta(D) \ge 1$ (`one_le_sinkElimIndex_of_isMultipartiteTournament_of_isAcyclic`),
   the `SamePart` relation on vertex subsets, the necessary and sufficient partition
   characterization of `(W_0, \ldots, W_{\zeta(D)})`
   (`sinkSequence_iff_partition_isMultipartiteTournament`), the sharp part-count lower bound
   $\zeta(D) \ge k - 1$ and equality criterion
   (`card_sub_one_le_sinkElimIndex_of_isMultipartiteTournament`,
   `sinkElimIndex_eq_card_sub_one_iff_sinkLayer_eq_part`), and existence of a distance-2 sink-set
   pair in distinct parts when $k \ge 3$ (`exists_not_samePart_add_two_of_three_le_card`).
4. **Shortcut paths and competition indices of acyclic $k$-partite tournaments ($k \ge 3$)**:
   directed paths of length $s - p + q + 1$ from $W_s$ to $W_0$ across distinct-part stages $W_p$
   and $W_q$ (`exists_isPath_sinkLayer_zero_of_not_samePart`), exact descriptions of
   $C^{\zeta(D)}(D)$ and $C^{\zeta(D) - 1}(D)$, and the dichotomy
   $\mathrm{cindex}(D) \in \{\zeta(D), \zeta(D) + 1\}$ governed by $|W_{\zeta(D)}| \ge 2$
   (`acyclic_multipartiteTournament_competition`), together with concrete non-vacuity witnesses on
   `Fin 4` realizing both regimes.

## Main declarations

- `Papers.arxiv_2012_08147.isAcyclic_tfae_sinkSequence_paper`,
  `Papers.arxiv_2012_08147.sinkLayer_walk_lengths_and_acyclic`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt`,
  `Papers.arxiv_2012_08147.cperiod_eq_one_of_isAcyclic`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_sinkElimIndex_eq_cliqueOn`,
  `Papers.arxiv_2012_08147.cindex_le_sinkElimIndex_add_one`,
  `Papers.arxiv_2012_08147.cindex_eq_sinkElimIndex_add_one_of_ncard_lt`,
  `Papers.arxiv_2012_08147.acyclic_digraph_properties`
- `Papers.arxiv_2012_08147.SamePart`,
  `Papers.arxiv_2012_08147.one_le_sinkElimIndex_of_isMultipartiteTournament_of_isAcyclic`,
  `Papers.arxiv_2012_08147.sinkLayer_subset_part_of_isMultipartiteTournament`,
  `Papers.arxiv_2012_08147.adj_sinkLayer_succ_of_isMultipartiteTournament`,
  `Papers.arxiv_2012_08147.sinkSequence_iff_partition_isMultipartiteTournament`
- `Papers.arxiv_2012_08147.card_sub_one_le_sinkElimIndex_of_isMultipartiteTournament`,
  `Papers.arxiv_2012_08147.sinkElimIndex_eq_card_sub_one_iff_sinkLayer_eq_part`,
  `Papers.arxiv_2012_08147.exists_not_samePart_add_two_of_three_le_card`
- `Papers.arxiv_2012_08147.exists_isPath_sinkLayer_zero_of_not_samePart`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_sinkElimIndex_of_isMultipartiteTournament`,
  `Papers.arxiv_2012_08147.stepCompetitionGraph_sinkElimIndex_sub_one_of_three_le_card`,
  `Papers.arxiv_2012_08147.cindex_eq_of_three_le_card`,
  `Papers.arxiv_2012_08147.acyclic_multipartiteTournament_competition`
- `Papers.arxiv_2012_08147.exists_fin_four_three_partite_cindex_eq_succ`,
  `Papers.arxiv_2012_08147.exists_fin_four_three_partite_cindex_eq_self`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 2:
  -  (lines 206–213): `isAcyclic_tfae_sinkSequence_paper`.
  -  (lines 224–229): `sinkLayer_walk_lengths_and_acyclic`.
  -  (lines 231–266):
    `stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt`, `cperiod_eq_one_of_isAcyclic`,
    `stepCompetitionGraph_sinkElimIndex_eq_cliqueOn`, `cindex_le_sinkElimIndex_add_one`,
    `cindex_eq_sinkElimIndex_add_one_of_ncard_lt`, `acyclic_digraph_properties`.
  - Section 2 remark on $\zeta(D) \ge 1$ (line 268):
    `one_le_sinkElimIndex_of_isMultipartiteTournament_of_isAcyclic`.
  -  (lines 270–314):
    `sinkLayer_subset_part_of_isMultipartiteTournament`,
    `adj_sinkLayer_succ_of_isMultipartiteTournament`,
    `sinkSequence_iff_partition_isMultipartiteTournament`.
  -  (lines 316–322):
    `card_sub_one_le_sinkElimIndex_of_isMultipartiteTournament`,
    `sinkElimIndex_eq_card_sub_one_iff_sinkLayer_eq_part`.
  -  (lines 325–342):
    `exists_not_samePart_add_two_of_three_le_card`.
  -  (lines 344–360):
    `exists_isPath_sinkLayer_zero_of_not_samePart`.
  -  (lines 364–427):
    `stepCompetitionGraph_sinkElimIndex_of_isMultipartiteTournament`,
    `stepCompetitionGraph_sinkElimIndex_sub_one_of_three_le_card`,
    `cindex_eq_of_three_le_card`, `acyclic_multipartiteTournament_competition`.

## Source discrepancy

None.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2012_08147

/-! ### 1. Sink-Sequence Acyclicity and Walk-Length Spectrum -/

section WalkLengths

variable {V : Type*}

/-- **Eoh–Kim–Yoon sink-sequence characterization of acyclicity**: on a finite nonempty vertex
type, a digraph `D` is acyclic if and only if its final sink set `D.sinkLayer D.sinkElimIndex`
coincides with the final stage set `D.sinkStageVerts D.sinkElimIndex` and is nonempty, if and only
if the sink sets up to `D.sinkElimIndex` cover `Set.univ`. -/
theorem isAcyclic_tfae_sinkSequence_paper [Finite V] [Nonempty V] (D : Digraph V) :
    List.TFAE
      [D.IsAcyclic,
        D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex ∧
          (D.sinkLayer D.sinkElimIndex).Nonempty,
        (⋃ i ≤ D.sinkElimIndex, D.sinkLayer i) = Set.univ] :=
  D.isAcyclic_tfae_sinkSequence

/-- **Walk-length spectrum from sink sets**: in a finite digraph `D` with `1 ≤ D.sinkElimIndex`,
every stage `i < D.sinkElimIndex` is nonempty (`(D.sinkLayer i).Nonempty`) and for every
`v ∈ D.sinkLayer i` the set of lengths of directed walks starting at `v` is `{0, …, i}`
(`Set.Iic i`); moreover, if `D` is acyclic, the same holds at `i = D.sinkElimIndex`. -/
theorem sinkLayer_walk_lengths_and_acyclic [Finite V] {D : Digraph V}
    (hzeta : 1 ≤ D.sinkElimIndex) :
    (∀ i < D.sinkElimIndex, (D.sinkLayer i).Nonempty ∧ ∀ v ∈ D.sinkLayer i,
      {m : ℕ | ∃ w : V, IsStepPrey D m v w} = Set.Iic i) ∧
    (D.IsAcyclic → (D.sinkLayer D.sinkElimIndex).Nonempty ∧ ∀ v ∈ D.sinkLayer D.sinkElimIndex,
      {m : ℕ | ∃ w : V, IsStepPrey D m v w} = Set.Iic D.sinkElimIndex) := by
  have hW0 : (D.sinkLayer 0).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hzeta)
  have : Nonempty V := hW0.nonempty
  refine ⟨fun i hi ↦ ⟨Set.nonempty_iff_ne_empty.mpr
      (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hi), fun v hv ↦ ?_⟩,
    fun hacyc ↦ ⟨(Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc).2,
      fun v hv ↦ ?_⟩⟩
  · simpa only [isStepPrey_iff] using Digraph.mem_sinkLayer_walk_lengths hv
  · simpa only [isStepPrey_iff] using Digraph.mem_sinkLayer_walk_lengths hv

/-! ### 2. Step Competition Graphs, Period, and Competition Index of Acyclic Digraphs -/

/-- In a finite acyclic digraph `D`, no vertex has an `m`-step prey for `m > D.sinkElimIndex`. -/
theorem not_isStepPrey_of_isAcyclic_of_lt [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {m : ℕ} (hm : D.sinkElimIndex < m) (u w : V) :
    ¬ IsStepPrey D m u w := by
  rintro ⟨p, rfl⟩
  exact Nat.not_le_of_gt hm (hacyc.arrowWalk_length_le_sinkElimIndex p)

/-- In any digraph `D`, a vertex `u ∈ D.sinkLayer j` has no `m`-step prey for `m > j`. -/
theorem not_isStepPrey_of_mem_sinkLayer_of_lt {D : Digraph V} {j m : ℕ} {u : V}
    (hu : u ∈ D.sinkLayer j) (hm : j < m) (w : V) :
    ¬ IsStepPrey D m u w := by
  rintro ⟨p, rfl⟩
  exact Nat.not_le_of_gt hm (Digraph.arrowWalk_length_le_of_mem_sinkLayer hu p)

/-- In a finite acyclic digraph `D`, `stepCompetitionGraph D m` is the empty graph `⊥` for every
`m > D.sinkElimIndex`. -/
theorem stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {m : ℕ} (hm : D.sinkElimIndex < m) :
    stepCompetitionGraph D m = ⊥ := by
  ext u v
  simp only [stepCompetitionGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
  intro _ w huw _
  exact not_isStepPrey_of_isAcyclic_of_lt hacyc hm u w huw

/-- Every finite acyclic digraph has competition period `1`. -/
theorem cperiod_eq_one_of_isAcyclic [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    cperiod D = 1 :=
  cperiod_eq_one_of_stepCompetitionGraph_eq_bot (M := D.sinkElimIndex + 1)
    (Nat.succ_pos _) (stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt hacyc (Nat.lt_succ_self _))

/-- If `i < D.sinkElimIndex` and `(D.sinkLayer i).ncard = 1` in a finite acyclic digraph `D`, then
`stepCompetitionGraph D D.sinkElimIndex` is the clique on `D.sinkLayer D.sinkElimIndex` together
with isolated vertices on `V \ D.sinkLayer D.sinkElimIndex`. -/
theorem stepCompetitionGraph_sinkElimIndex_eq_cliqueOn [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {i : ℕ} (hi : i < D.sinkElimIndex) (hcard : (D.sinkLayer i).ncard = 1) :
    stepCompetitionGraph D D.sinkElimIndex = cliqueOn (D.sinkLayer D.sinkElimIndex) := by
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hcard
  have hw_mem : w ∈ D.sinkLayer i := hw_eq ▸ Set.mem_singleton w
  obtain ⟨z, -, qw, hqw⟩ :=
    Digraph.exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hw_mem (le_rfl : i ≤ i)
  have hprey_of_mem : ∀ u ∈ D.sinkLayer D.sinkElimIndex, IsStepPrey D D.sinkElimIndex u z := by
    intro u hu
    obtain ⟨w', hw', pu, hpu⟩ :=
      Digraph.exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hu
        (by omega : D.sinkElimIndex - i ≤ D.sinkElimIndex)
    have hsub : D.sinkElimIndex - (D.sinkElimIndex - i) = i := by omega
    have hw_eq' : w' = w := by
      rw [hsub, hw_eq, Set.mem_singleton_iff] at hw'
      exact hw'
    subst hw_eq'
    refine ⟨pu.comp qw, ?_⟩
    have hlen : (pu.comp qw).length = pu.length + qw.length :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u w' pu z qw
    omega
  ext u v
  simp only [stepCompetitionGraph_adj, cliqueOn_adj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hux, hvx⟩
    obtain ⟨ju, hju, hu_mem⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer u
    obtain ⟨jv, hjv, hv_mem⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    have hju_eq : ju = D.sinkElimIndex := by
      by_contra hne
      exact not_isStepPrey_of_mem_sinkLayer_of_lt hu_mem (by omega) x hux
    have hjv_eq : jv = D.sinkElimIndex := by
      by_contra hne
      exact not_isStepPrey_of_mem_sinkLayer_of_lt hv_mem (by omega) x hvx
    exact ⟨hju_eq ▸ hu_mem, hjv_eq ▸ hv_mem⟩
  · rintro ⟨hu, hv⟩
    exact ⟨z, hprey_of_mem u hu, hprey_of_mem v hv⟩

/-- In any finite acyclic digraph `D`, `cindex D ≤ D.sinkElimIndex + 1`. -/
theorem cindex_le_sinkElimIndex_add_one [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    cindex D ≤ D.sinkElimIndex + 1 :=
  cindex_le_of_eventually_const (Nat.succ_pos _) fun _ hm ↦
    stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt hacyc (by omega)

/-- In a finite acyclic digraph `D`, if `(D.sinkLayer i).ncard < (D.sinkLayer
D.sinkElimIndex).ncard`
for some `i < D.sinkElimIndex`, then `cindex D = D.sinkElimIndex + 1`. -/
theorem cindex_eq_sinkElimIndex_add_one_of_ncard_lt [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {i : ℕ} (hi : i < D.sinkElimIndex)
    (hncard : (D.sinkLayer i).ncard < (D.sinkLayer D.sinkElimIndex).ncard) :
    cindex D = D.sinkElimIndex + 1 := by
  classical
  refine cindex_eq_of_eventually_const (M := D.sinkElimIndex + 1) (G := ⊥) (by omega)
    (fun _ hm ↦ stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt hacyc (by omega)) ?_
  simp only [Nat.add_sub_cancel]
  intro hbot
  let S := (Set.toFinite (D.sinkLayer D.sinkElimIndex)).toFinset
  let T := (Set.toFinite (D.sinkLayer i)).toFinset
  have hcard_lt : T.card < S.card := by
    rwa [← Set.ncard_eq_toFinset_card (D.sinkLayer i) (Set.toFinite _),
      ← Set.ncard_eq_toFinset_card (D.sinkLayer D.sinkElimIndex) (Set.toFinite _)]
  have hex_i : ∀ u : S, ∃ w ∈ T, IsStepPrey D (D.sinkElimIndex - i) u.1 w := by
    intro u
    have hu : u.1 ∈ D.sinkLayer D.sinkElimIndex := (Set.Finite.mem_toFinset _).mp u.2
    obtain ⟨w, hw, p, hp⟩ :=
      Digraph.exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hu
        (by omega : D.sinkElimIndex - i ≤ D.sinkElimIndex)
    have hsub : D.sinkElimIndex - (D.sinkElimIndex - i) = i := by omega
    rw [hsub] at hw
    exact ⟨w, (Set.Finite.mem_toFinset _).mpr hw, p, hp⟩
  let f : S → V := fun u ↦ Classical.choose (hex_i u)
  have hf_mem : ∀ u ∈ (Finset.univ : Finset S), f u ∈ T :=
    fun u _ ↦ (Classical.choose_spec (hex_i u)).1
  have hf_prey : ∀ u : S, IsStepPrey D (D.sinkElimIndex - i) u.1 (f u) :=
    fun u ↦ (Classical.choose_spec (hex_i u)).2
  have hcard_univ : T.card < (Finset.univ : Finset S).card := by
    simpa [Finset.card_univ, Fintype.card_coe] using hcard_lt
  obtain ⟨u₁, -, u₂, -, hne_sub, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_univ
    hf_mem
  have hne : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hne_sub
  have hfw_mem : f u₁ ∈ D.sinkLayer i :=
    (Set.Finite.mem_toFinset _).mp (hf_mem u₁ (Finset.mem_univ u₁))
  obtain ⟨z, -, q, hq⟩ :=
    Digraph.exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hfw_mem (le_rfl : i ≤ i)
  have hprey₁ : IsStepPrey D D.sinkElimIndex u₁.1 z := by
    have hsum : (D.sinkElimIndex - i) + i = D.sinkElimIndex := by omega
    rw [← hsum, isStepPrey_add_iff]
    exact ⟨f u₁, hf_prey u₁, q, hq⟩
  have hprey₂ : IsStepPrey D D.sinkElimIndex u₂.1 z := by
    have hsum : (D.sinkElimIndex - i) + i = D.sinkElimIndex := by omega
    rw [← hsum, isStepPrey_add_iff]
    exact ⟨f u₁, hfeq ▸ hf_prey u₂, q, hq⟩
  have hadj : (stepCompetitionGraph D D.sinkElimIndex).Adj u₁.1 u₂.1 := ⟨hne, z, hprey₁, hprey₂⟩
  rw [hbot] at hadj
  exact hadj

/-- **Competition properties of finite acyclic digraphs**: for any finite acyclic digraph `D`:
(i) `stepCompetitionGraph D m = ⊥` for all `m > D.sinkElimIndex`;
(ii) `cperiod D = 1`;
(iii) if `(D.sinkLayer i).ncard = 1` for some `i < D.sinkElimIndex`, then
`stepCompetitionGraph D D.sinkElimIndex = cliqueOn (D.sinkLayer D.sinkElimIndex)`;
(iv) `cindex D ≤ D.sinkElimIndex + 1`, with equality whenever
`(D.sinkLayer i).ncard < (D.sinkLayer D.sinkElimIndex).ncard` for some `i < D.sinkElimIndex`. -/
theorem acyclic_digraph_properties [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    (∀ m > D.sinkElimIndex, stepCompetitionGraph D m = ⊥) ∧
    cperiod D = 1 ∧
    ((∃ i < D.sinkElimIndex, (D.sinkLayer i).ncard = 1) →
      stepCompetitionGraph D D.sinkElimIndex = cliqueOn (D.sinkLayer D.sinkElimIndex)) ∧
    (cindex D ≤ D.sinkElimIndex + 1 ∧
      ((∃ i < D.sinkElimIndex, (D.sinkLayer i).ncard < (D.sinkLayer D.sinkElimIndex).ncard) →
        cindex D = D.sinkElimIndex + 1)) :=
  ⟨fun _ hm ↦ stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt hacyc hm,
    cperiod_eq_one_of_isAcyclic hacyc,
    fun ⟨_, hi, hcard⟩ ↦ stepCompetitionGraph_sinkElimIndex_eq_cliqueOn hacyc hi hcard,
    cindex_le_sinkElimIndex_add_one hacyc,
    fun ⟨_, hi, hlt⟩ ↦ cindex_eq_sinkElimIndex_add_one_of_ncard_lt hacyc hi hlt⟩

end WalkLengths

/-! ### 3. Sink-Sequence Partition Characterization for Acyclic Multipartite Tournaments -/

section MultipartiteSinkSequence

variable {V ι : Type*}

/-- Two vertex subsets `S, T : Set V` lie in a common partite set under `part : V → ι` if there
exists a part index `s : ι` such that both `S` and `T` are contained in `part ⁻¹' {s}`. -/
def SamePart (part : V → ι) (S T : Set V) : Prop :=
  ∃ s : ι, S ⊆ part ⁻¹' {s} ∧ T ⊆ part ⁻¹' {s}

/-- Definitional unfolding of `SamePart`. -/
lemma samePart_def (part : V → ι) (S T : Set V) :
    SamePart part S T = ∃ s : ι, S ⊆ part ⁻¹' {s} ∧ T ⊆ part ⁻¹' {s} :=
  rfl

/-- Characterization of `SamePart` via containment in a single fiber `part ⁻¹' {s}`. -/
@[simp, grind =]
theorem samePart_iff {part : V → ι} {S T : Set V} :
    SamePart part S T ↔ ∃ s : ι, S ⊆ part ⁻¹' {s} ∧ T ⊆ part ⁻¹' {s} :=
  .rfl

/-- Symmetry of `SamePart`. -/
theorem SamePart.symm {part : V → ι} {S T : Set V} (h : SamePart part S T) :
    SamePart part T S :=
  let ⟨s, hS, hT⟩ := h; ⟨s, hT, hS⟩

/-- Every finite acyclic multipartite tournament has sink elimination index at least `1`. -/
theorem one_le_sinkElimIndex_of_isMultipartiteTournament_of_isAcyclic [Finite V] {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) :
    1 ≤ D.sinkElimIndex := by
  have : Nonempty V := hmp.nonempty
  obtain ⟨s, hs⟩ := hacyc.exists_isSink
  obtain ⟨w, hw⟩ := hmp.exists_ne_part s
  have hws : D.Adj w s := (hmp.isSink_iff_forall_adj.mp hs) w hw
  have hnw : ¬ D.IsSink w := fun hsw ↦ hsw.not_adj s hws
  have hne_univ : D.sinkLayer 0 ≠ D.sinkStageVerts 0 := by
    intro heq
    have hw0 : w ∈ D.sinkLayer 0 := heq.symm ▸ Set.mem_univ w
    exact hnw (Digraph.mem_sinkLayer_zero_iff.mp hw0)
  have hne_empty : D.sinkLayer 0 ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨s, Digraph.mem_sinkLayer_zero_iff.mpr hs⟩
  exact (Digraph.pos_sinkElimIndex_iff D).mpr ⟨hne_univ, hne_empty⟩

/-- In any multipartite tournament `D` (not necessarily acyclic), every sink set `D.sinkLayer i` is
contained in a single partite set `part ⁻¹' {s}`. -/
theorem sinkLayer_subset_part_of_isMultipartiteTournament {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (i : ℕ) :
    ∃ s : ι, D.sinkLayer i ⊆ part ⁻¹' {s} := by
  rcases (D.sinkLayer i).eq_empty_or_nonempty with hempty | ⟨u, hu⟩
  · obtain ⟨s⟩ := hmp.nontrivial.to_nonempty
    exact ⟨s, hempty ▸ Set.empty_subset _⟩
  · refine ⟨part u, fun v hv ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_contra hne
    rcases hmp.adj_or_adj_of_ne_part hne with hv_u | hu_v
    · exact Digraph.adj_notMem_sinkStageVerts_of_mem_sinkLayer hv hv_u
        (Digraph.sinkLayer_subset_sinkStageVerts D i hu)
    · exact Digraph.adj_notMem_sinkStageVerts_of_mem_sinkLayer hu hu_v
        (Digraph.sinkLayer_subset_sinkStageVerts D i hv)

/-- In a multipartite tournament `D`, if an arc goes from `u ∈ D.sinkLayer j` to `v ∈ D.sinkLayer
i`,
then `i < j` and `D.sinkLayer i`, `D.sinkLayer j` do not lie in a common partite set. -/
theorem lt_and_not_samePart_of_adj_sinkLayer {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {i j : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer j) (hv : v ∈ D.sinkLayer i) (huv : D.Adj u v) :
    i < j ∧ ¬ SamePart part (D.sinkLayer i) (D.sinkLayer j) := by
  obtain ⟨k, hkj, hvk⟩ := Digraph.exists_lt_mem_sinkLayer_of_mem_sinkLayer_of_adj hu huv
  have hik : i = k := by
    by_contra hne
    exact Set.disjoint_left.mp (D.pairwise_disjoint_sinkLayer hne) hv hvk
  refine ⟨hik ▸ hkj, ?_⟩
  rintro ⟨s, hsi, hsj⟩
  have hpu : part u = s := hsj hu
  have hpv : part v = s := hsi hv
  exact hmp.ne_part_of_adj huv (hpu.trans hpv.symm)

/-- In a multipartite tournament `D`, if `D.sinkLayer (i + 1)` is nonempty, then `D.sinkLayer i` and
`D.sinkLayer (i + 1)` lie in distinct partite sets and every vertex in `D.sinkLayer (i + 1)` has an
arc to every vertex in `D.sinkLayer i`. -/
theorem adj_sinkLayer_succ_of_isMultipartiteTournament {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) {i : ℕ} (hne : (D.sinkLayer (i + 1)).Nonempty) :
    ¬ SamePart part (D.sinkLayer i) (D.sinkLayer (i + 1)) ∧
      ∀ u ∈ D.sinkLayer (i + 1), ∀ v ∈ D.sinkLayer i, D.Adj u v := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨v₀, hv₀, huv₀⟩ := Digraph.exists_adj_mem_sinkLayer_of_mem_sinkLayer_succ hu₀
  have hnot_same : ¬ SamePart part (D.sinkLayer i) (D.sinkLayer (i + 1)) :=
    (lt_and_not_samePart_of_adj_sinkLayer hmp hu₀ hv₀ huv₀).2
  obtain ⟨si, hsi⟩ := sinkLayer_subset_part_of_isMultipartiteTournament hmp i
  obtain ⟨sj, hsj⟩ := sinkLayer_subset_part_of_isMultipartiteTournament hmp (i + 1)
  refine ⟨hnot_same, fun u hu v hv ↦ ?_⟩
  have hpu : part u = sj := hsj hu
  have hpv : part v = si := hsi hv
  have hp_ne : part u ≠ part v := by
    rw [hpu, hpv]
    intro heq
    exact hnot_same ⟨si, hsi, heq ▸ hsj⟩
  rcases hmp.adj_or_adj_of_ne_part hp_ne with huv | hvu
  · exact huv
  · have hlt := (lt_and_not_samePart_of_adj_sinkLayer hmp hv hu hvu).1
    omega

/-- In a finite acyclic multipartite tournament `D`, for every `i < D.sinkElimIndex` and every
`u ∈ D.sinkLayer (i + 1)`, `v ∈ D.sinkLayer i`, `(u, v)` is a directed arc of `D` and `D.sinkLayer
i`,
`D.sinkLayer (i + 1)` lie in distinct partite sets. -/
theorem adj_sinkLayer_succ_of_lt_sinkElimIndex [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) {i : ℕ}
    (hi : i < D.sinkElimIndex) :
    ¬ SamePart part (D.sinkLayer i) (D.sinkLayer (i + 1)) ∧
      ∀ u ∈ D.sinkLayer (i + 1), ∀ v ∈ D.sinkLayer i, D.Adj u v := by
  have : Nonempty V := hmp.nonempty
  have hne : (D.sinkLayer (i + 1)).Nonempty := by
    rcases Nat.lt_or_eq_of_le (by omega : i + 1 ≤ D.sinkElimIndex) with hlt | heq
    · exact Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hlt)
    · rw [heq]
      exact (Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc).2
  exact adj_sinkLayer_succ_of_isMultipartiteTournament hmp hne

/-- **Necessary and sufficient partition characterization of the sink sequence of an acyclic
multipartite tournament**: for a finite acyclic multipartite tournament `D` with part map
`part : V → ι`, a tuple `W : Fin (z + 1) → Set V` coincides with the sink sequence
`(W_0, …, W_{\zeta(D)})` (meaning `z = D.sinkElimIndex` and `W i = D.sinkLayer i.1` for all `i`)
if and only if `W` is a partition of `V` into nonempty pairwise disjoint sets covering `Set.univ`
such that:
(i) every `W i` is contained in a single partite set;
(ii) whenever an arc goes from `W j` to `W i`, `i < j` and `W i`, `W j` lie in distinct partite
sets;
(iii) for every `i < z`, there is an arc from each vertex in `W (i + 1)` to each vertex in
`W i`. -/
theorem sinkSequence_iff_partition_isMultipartiteTournament [Finite V] {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) {z : ℕ}
    (W : Fin (z + 1) → Set V) :
    (z = D.sinkElimIndex ∧ ∀ i : Fin (z + 1), W i = D.sinkLayer i.1) ↔
      (∀ i : Fin (z + 1), (W i).Nonempty) ∧
      Pairwise (fun a b : Fin (z + 1) ↦ Disjoint (W a) (W b)) ∧
      (⋃ i : Fin (z + 1), W i) = Set.univ ∧
      (∀ i : Fin (z + 1), ∃ s : ι, W i ⊆ part ⁻¹' {s}) ∧
      (∀ i j : Fin (z + 1), (∃ u ∈ W j, ∃ v ∈ W i, D.Adj u v) →
        i < j ∧ ¬ SamePart part (W i) (W j)) ∧
      (∀ (i : ℕ) (hi : i < z),
        ∀ u ∈ W ⟨i + 1, Nat.succ_lt_succ hi⟩,
          ∀ v ∈ W ⟨i, Nat.lt_succ_of_lt hi⟩, D.Adj u v) := by
  have : Nonempty V := hmp.nonempty
  constructor
  · rintro ⟨rfl, hW⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hW i]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hlt | heq
      · exact Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hlt)
      · rw [heq]
        exact (Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc).2
    · intro a b hab
      rw [hW a, hW b]
      exact D.pairwise_disjoint_sinkLayer (Fin.val_ne_of_ne hab)
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨k, hk, hvk⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
      refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
      rw [hW]
      exact hvk
    · intro i
      rw [hW i]
      exact sinkLayer_subset_part_of_isMultipartiteTournament hmp i.1
    · rintro i j ⟨u, hu, v, hv, huv⟩
      rw [hW j] at hu
      rw [hW i] at hv
      rw [hW i, hW j]
      have hres := lt_and_not_samePart_of_adj_sinkLayer hmp hu hv huv
      exact ⟨Fin.lt_def.mpr hres.1, hres.2⟩
    · intro i hi u hu v hv
      rw [hW] at hu hv
      exact (adj_sinkLayer_succ_of_lt_sinkElimIndex hmp hacyc hi).2 u hu v hv
  · rintro ⟨hne, hdisj, huniv, _, hadj_lt, hsucc⟩
    have hstage_sink : ∀ (k : ℕ) (hk : k ≤ z),
        D.sinkStageVerts k = (⋃ (j : Fin (z + 1)) (_ : k ≤ j.1), W j) ∧
          D.sinkLayer k = W ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k hk
      induction k with
      | zero =>
        have hstage0 : D.sinkStageVerts 0 = ⋃ (j : Fin (z + 1)) (_ : 0 ≤ j.1), W j := by
          simp [huniv]
        refine ⟨hstage0, ?_⟩
        ext v
        rw [Digraph.mem_sinkLayer_zero_iff, Digraph.isSink_iff]
        constructor
        · intro hvsink
          have hv_univ : v ∈ ⋃ j : Fin (z + 1), W j := huniv.symm ▸ Set.mem_univ v
          obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp hv_univ
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · have hjeq : j = ⟨0, Nat.succ_pos z⟩ := Fin.ext hj0
            exact hjeq ▸ hvj
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjpos)
            have hmlt : m < z := by omega
            obtain ⟨w, hw⟩ := hne ⟨m, Nat.lt_succ_of_lt hmlt⟩
            have hj_eq : j = ⟨m + 1, Nat.succ_lt_succ hmlt⟩ := Fin.ext hm
            have hvw : D.Adj v w := hsucc m hmlt v (hj_eq ▸ hvj) w hw
            exact (hvsink w hvw).elim
        · intro hv0 w hvw
          have hw_univ : w ∈ ⋃ j : Fin (z + 1), W j := huniv.symm ▸ Set.mem_univ w
          obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hw_univ
          have hlt := (hadj_lt j ⟨0, Nat.succ_pos z⟩ ⟨v, hv0, w, hwj, hvw⟩).1
          exact Nat.not_lt_zero j.1 hlt
      | succ k ih =>
        obtain ⟨hstage_k, hsink_k⟩ := ih (Nat.le_of_succ_le hk)
        have hstage_succ :
            D.sinkStageVerts (k + 1) = ⋃ (j : Fin (z + 1)) (_ : k + 1 ≤ j.1), W j := by
          rw [Digraph.sinkStageVerts_succ, hstage_k, hsink_k]
          ext v
          simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨⟨j, hkj, hvj⟩, hnotk⟩
            refine ⟨j, ?_, hvj⟩
            rcases eq_or_lt_of_le hkj with heq | hlt
            · have hjeq : j = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := Fin.ext heq.symm
              exact (hnotk (hjeq ▸ hvj)).elim
            · exact hlt
          · rintro ⟨j, hk1j, hvj⟩
            refine ⟨⟨j, Nat.le_of_succ_le hk1j, hvj⟩, fun hvk ↦ ?_⟩
            have hj_ne : j ≠ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := by
              intro heq
              have hval : j.1 = k := congrArg Fin.val heq
              omega
            exact Set.disjoint_left.mp (hdisj hj_ne) hvj hvk
        refine ⟨hstage_succ, ?_⟩
        ext v
        rw [Digraph.mem_sinkLayer_iff, hstage_succ]
        constructor
        · rintro ⟨hv_st, hv_no⟩
          obtain ⟨j, hk1j, hvj⟩ := Set.mem_iUnion₂.mp hv_st
          rcases eq_or_lt_of_le hk1j with heq | hlt
          · have hjeq : j = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq.symm
            exact hjeq ▸ hvj
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
            have hmlt : m < z := by omega
            have hk1m : k + 1 ≤ m := by omega
            obtain ⟨w, hw⟩ := hne ⟨m, Nat.lt_succ_of_lt hmlt⟩
            have hj_eq : j = ⟨m + 1, Nat.succ_lt_succ hmlt⟩ := Fin.ext hm
            have hvw : D.Adj v w := hsucc m hmlt v (hj_eq ▸ hvj) w hw
            have hw_st : w ∈ ⋃ (r : Fin (z + 1)) (_ : k + 1 ≤ r.1), W r :=
              Set.mem_iUnion₂.mpr ⟨⟨m, Nat.lt_succ_of_lt hmlt⟩, hk1m, hw⟩
            exact (hv_no w hw_st hvw).elim
        · intro hvk1
          refine ⟨Set.mem_iUnion₂.mpr ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, le_rfl, hvk1⟩, ?_⟩
          intro w hw_st hvw
          obtain ⟨j, hk1j, hwj⟩ := Set.mem_iUnion₂.mp hw_st
          have hlt := (hadj_lt j ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨v, hvk1, w, hwj, hvw⟩).1
          exact Nat.not_lt_of_ge hk1j hlt
    have hz_eq : D.sinkElimIndex = z := by
      rw [Digraph.sinkElimIndex_eq_iff]
      refine ⟨.inl ?_, fun j hj ↦ ?_⟩
      · obtain ⟨hstage_z, hsink_z⟩ := hstage_sink z le_rfl
        rw [hsink_z, hstage_z]
        ext v
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun hv ↦ ⟨⟨z, Nat.lt_succ_self z⟩, le_rfl, hv⟩, fun ⟨r, hzr, hvr⟩ ↦ by
          have hreq : r = ⟨z, Nat.lt_succ_self z⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ r.2) hzr)
          exact hreq ▸ hvr⟩
      · obtain ⟨hstage_j, hsink_j⟩ := hstage_sink j (Nat.le_of_lt hj)
        refine ⟨fun heq ↦ ?_, ?_⟩
        · obtain ⟨u, hu⟩ := hne ⟨z, Nat.lt_succ_self z⟩
          have hu_st : u ∈ D.sinkStageVerts j := by
            rw [hstage_j]
            exact Set.mem_iUnion₂.mpr ⟨⟨z, Nat.lt_succ_self z⟩, Nat.le_of_lt hj, hu⟩
          have hu_j : u ∈ W ⟨j, Nat.lt_succ_of_lt hj⟩ := hsink_j ▸ heq ▸ hu_st
          have hne_fin : (⟨z, Nat.lt_succ_self z⟩ : Fin (z + 1)) ≠ ⟨j, Nat.lt_succ_of_lt hj⟩ :=
            Fin.ne_of_val_ne (Nat.ne_of_gt hj)
          exact Set.disjoint_left.mp (hdisj hne_fin) hu hu_j
        · rw [hsink_j]
          exact Set.nonempty_iff_ne_empty.mp (hne ⟨j, Nat.lt_succ_of_lt hj⟩)
    exact ⟨hz_eq.symm, fun i ↦ (hstage_sink i.1 (Nat.le_of_lt_succ i.2)).2.symm⟩

/-! ### 4. Part-Count Lower Bound and Three-Part Alternation Obstruction -/

/-- **Part-count lower bound on the sink elimination index**: for a finite acyclic `k`-partite
tournament `D` with part map `part : V → ι`, `Nat.card ι - 1 ≤ D.sinkElimIndex`. -/
theorem card_sub_one_le_sinkElimIndex_of_isMultipartiteTournament [Finite V] {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) :
    Nat.card ι - 1 ≤ D.sinkElimIndex := by
  classical
  have : Finite ι := Finite.of_surjective part hmp.surjective
  have : Fintype ι := Fintype.ofFinite ι
  have hpart : ∀ i : Fin (D.sinkElimIndex + 1), ∃ s : ι, D.sinkLayer i.1 ⊆ part ⁻¹' {s} :=
    fun i ↦ sinkLayer_subset_part_of_isMultipartiteTournament hmp i.1
  let f : Fin (D.sinkElimIndex + 1) → ι := fun i ↦ Classical.choose (hpart i)
  have hf_surj : Function.Surjective f := by
    intro s
    obtain ⟨v, hv⟩ := hmp.surjective s
    obtain ⟨k, hk, hvk⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
    have hsub := Classical.choose_spec (hpart ⟨k, Nat.lt_succ_of_le hk⟩) hvk
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hsub
    exact hsub.symm.trans hv
  have hcard_le : Fintype.card ι ≤ Fintype.card (Fin (D.sinkElimIndex + 1)) :=
    Fintype.card_le_of_surjective f hf_surj
  rw [Fintype.card_fin] at hcard_le
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Equality criterion for `D.sinkElimIndex = Nat.card ι - 1`**: in a finite acyclic
multipartite tournament `D` with part map `part : V → ι`, `D.sinkElimIndex = Nat.card ι - 1` holds
if and only if every sink set `D.sinkLayer i` (`i ≤ D.sinkElimIndex`) equals a full partite set
`part ⁻¹' {s}`. -/
theorem sinkElimIndex_eq_card_sub_one_iff_sinkLayer_eq_part [Finite V] {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) :
    D.sinkElimIndex = Nat.card ι - 1 ↔
      ∀ i ≤ D.sinkElimIndex, ∃ s : ι, D.sinkLayer i = part ⁻¹' {s} := by
  classical
  have : Nonempty V := hmp.nonempty
  have : Finite ι := Finite.of_surjective part hmp.surjective
  have : Fintype ι := Fintype.ofFinite ι
  have hcard_pos : 2 ≤ Fintype.card ι := @Fintype.one_lt_card ι _ hmp.nontrivial
  rw [Nat.card_eq_fintype_card]
  have hpart : ∀ i : Fin (D.sinkElimIndex + 1), ∃ s : ι, D.sinkLayer i.1 ⊆ part ⁻¹' {s} :=
    fun i ↦ sinkLayer_subset_part_of_isMultipartiteTournament hmp i.1
  let f : Fin (D.sinkElimIndex + 1) → ι := fun i ↦ Classical.choose (hpart i)
  have hf_sub : ∀ i : Fin (D.sinkElimIndex + 1), D.sinkLayer i.1 ⊆ part ⁻¹' {f i} :=
    fun i ↦ Classical.choose_spec (hpart i)
  have hf_surj : Function.Surjective f := by
    intro s
    obtain ⟨v, hv⟩ := hmp.surjective s
    obtain ⟨k, hk, hvk⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
    have hsub : part v = f ⟨k, Nat.lt_succ_of_le hk⟩ := hf_sub ⟨k, Nat.lt_succ_of_le hk⟩ hvk
    exact hsub.symm.trans hv
  constructor
  · intro heq i hi
    have hcard_eq : Fintype.card (Fin (D.sinkElimIndex + 1)) = Fintype.card ι := by
      rw [Fintype.card_fin]
      omega
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩
    refine ⟨f ⟨i, Nat.lt_succ_of_le hi⟩,
      Set.Subset.antisymm (hf_sub ⟨i, Nat.lt_succ_of_le hi⟩) fun v hv ↦ ?_⟩
    obtain ⟨k, hk, hvk⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    have hfk : part v = f ⟨k, Nat.lt_succ_of_le hk⟩ := hf_sub ⟨k, Nat.lt_succ_of_le hk⟩ hvk
    have hfi : part v = f ⟨i, Nat.lt_succ_of_le hi⟩ := hv
    have hinj : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (D.sinkElimIndex + 1)) =
        ⟨i, Nat.lt_succ_of_le hi⟩ :=
      hf_bij.1 (hfk.symm.trans hfi)
    have hki : k = i := congrArg Fin.val hinj
    exact hki ▸ hvk
  · intro hall
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      obtain ⟨sa, hsa⟩ := hall a.1 (Nat.le_of_lt_succ a.2)
      have ha_ne : (D.sinkLayer a.1).Nonempty := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a.2) with hlt | heq
        · exact Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hlt)
        · rw [heq]
          exact (Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc).2
      have hb_ne : (D.sinkLayer b.1).Nonempty := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b.2) with hlt | heq
        · exact Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hlt)
        · rw [heq]
          exact (Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc).2
      obtain ⟨va, hva⟩ := ha_ne
      obtain ⟨vb, hvb⟩ := hb_ne
      have hpva_sa : part va = sa := by
        have hm : va ∈ part ⁻¹' {sa} := hsa ▸ hva
        exact hm
      have hpva_fa : part va = f a := hf_sub a hva
      have hsa_fa : sa = f a := hpva_sa.symm.trans hpva_fa
      have hpvb_fb : part vb = f b := hf_sub b hvb
      have hvb_a : vb ∈ D.sinkLayer a.1 := by
        rw [hsa, Set.mem_preimage, Set.mem_singleton_iff, hsa_fa, hab]
        exact hpvb_fb
      exact Set.disjoint_left.mp (D.pairwise_disjoint_sinkLayer (Fin.val_ne_of_ne hne)) hvb_a hvb
    have hcard_eq : Fintype.card (Fin (D.sinkElimIndex + 1)) = Fintype.card ι :=
      Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
    rw [Fintype.card_fin] at hcard_eq
    omega

/-- In a finite acyclic `k`-partite tournament with `3 ≤ Nat.card ι`, `2 ≤ D.sinkElimIndex`. -/
theorem two_le_sinkElimIndex_of_three_le_card [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) (hk : 3 ≤ Nat.card ι) :
    2 ≤ D.sinkElimIndex := by
  have hle := card_sub_one_le_sinkElimIndex_of_isMultipartiteTournament hmp hacyc
  omega

/-- **Distance-2 distinct-part theorem**: in a finite acyclic `k`-partite tournament `D` with
`3 ≤ Nat.card ι`, there exists `i` with `i + 2 ≤ D.sinkElimIndex` such that `D.sinkLayer i` and
`D.sinkLayer (i + 2)` lie in different partite sets. -/
theorem exists_not_samePart_add_two_of_three_le_card [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) (hk : 3 ≤ Nat.card ι) :
    ∃ i : ℕ, i + 2 ≤ D.sinkElimIndex ∧ ¬ SamePart part (D.sinkLayer i) (D.sinkLayer (i + 2)) := by
  classical
  have : Nonempty V := hmp.nonempty
  have : Finite ι := Finite.of_surjective part hmp.surjective
  have : Fintype ι := Fintype.ofFinite ι
  have hzeta2 : 2 ≤ D.sinkElimIndex := two_le_sinkElimIndex_of_three_le_card hmp hacyc hk
  by_contra hall
  push Not at hall
  obtain ⟨s₀, hs₀⟩ := sinkLayer_subset_part_of_isMultipartiteTournament hmp 0
  obtain ⟨s₁, hs₁⟩ := sinkLayer_subset_part_of_isMultipartiteTournament hmp 1
  have htwo_parts : ∀ m ≤ D.sinkElimIndex,
      D.sinkLayer m ⊆ part ⁻¹' ({s₀, s₁} : Set ι) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | k
      · exact fun v hv ↦ Set.mem_preimage.mpr (Set.mem_insert_iff.mpr (.inl (hs₀ hv)))
      · exact fun v hv ↦ Set.mem_preimage.mpr (Set.mem_insert_iff.mpr (.inr (hs₁ hv)))
      · obtain ⟨t, htk, htk2⟩ := hall k (by omega)
        have hk_ne : (D.sinkLayer k).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr
            (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex (by omega))
        obtain ⟨u, hu⟩ := hk_ne
        have htu : part u = t := htk hu
        have hu_mem : part u ∈ ({s₀, s₁} : Set ι) := ih k (by omega) (by omega) hu
        have ht_mem : t ∈ ({s₀, s₁} : Set ι) := htu ▸ hu_mem
        exact fun v hv ↦ Set.mem_preimage.mpr ((htk2 hv : part v = t) ▸ ht_mem)
  have huniv_sub : (Set.univ : Set ι) ⊆ ({s₀, s₁} : Set ι) := by
    intro s _
    obtain ⟨v, rfl⟩ := hmp.surjective s
    obtain ⟨m, hm, hvm⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    exact htwo_parts m hm hvm
  have hcard_le : (Set.univ : Set ι).ncard ≤ ({s₀, s₁} : Set ι).ncard :=
    Set.ncard_le_ncard huniv_sub (Set.toFinite _)
  have hpair_le : ({s₀, s₁} : Set ι).ncard ≤ 2 := by
    have h1 := Set.ncard_insert_le s₀ {s₁}
    rw [Set.ncard_singleton] at h1
    exact h1
  rw [Set.ncard_univ] at hcard_le
  omega

/-! ### 5. Directed Shortcut Paths and Competition Index of Acyclic $k$-Partite Tournaments -/

/-- In a finite acyclic multipartite tournament `D`, for any `j ≤ i ≤ D.sinkElimIndex` and any
`u ∈ D.sinkLayer i`, `v ∈ D.sinkLayer j` with `j < i` (or `u = v` when `j = i`), there exists a
directed walk (hence simple path) from `u` to `v` of length `i - j`. -/
private lemma exists_arrowWalk_between_sinkLayers [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) {i j : ℕ}
    (hij : j ≤ i) (hi : i ≤ D.sinkElimIndex) {u v : V}
    (hu : u ∈ D.sinkLayer i) (hv : v ∈ D.sinkLayer j) (heq_or_lt : i = j → u = v) :
    ∃ P : TauCeti.ArrowWalk D.AdjHom u v, P.length = i - j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing u with
  | zero =>
    have huv : u = v := heq_or_lt rfl
    subst huv
    exact ⟨.nil u, by simp⟩
  | succ d ih =>
    rcases d with _ | d'
    · have hadj : D.Adj u v :=
        (adj_sinkLayer_succ_of_lt_sinkElimIndex hmp hacyc (by omega : j < D.sinkElimIndex)).2 u
          (by simpa [Nat.add_comm] using hu) v hv
      exact ⟨(TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩, by simp⟩
    · have hlt_mid : j + (d' + 1) < D.sinkElimIndex := by omega
      have hmid_ne : (D.sinkLayer (j + (d' + 1))).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hlt_mid)
      obtain ⟨w, hw⟩ := hmid_ne
      have huw : D.Adj u w :=
        (adj_sinkLayer_succ_of_lt_sinkElimIndex hmp hacyc hlt_mid).2 u
          (by simpa [Nat.add_assoc] using hu) w hw
      obtain ⟨Q, hQ⟩ := ih (Nat.le_add_right j (d' + 1)) (by omega) hw (fun h ↦ by omega)
      refine ⟨((TauCeti.ArrowWalk.nil u).cons ⟨huw⟩).comp Q, ?_⟩
      have hlen : (((TauCeti.ArrowWalk.nil u).cons ⟨huw⟩).comp Q).length = 1 + Q.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u w _ v Q
      omega

/-- **Shortcut directed-path lemma**: in a finite acyclic multipartite tournament `D` with part
map `part : V → ι`, for every `s ≤ D.sinkElimIndex`, if there exist `q < p ≤ s` such that
`D.sinkLayer p` and `D.sinkLayer q` do not lie in a common partite set, then for every
`u ∈ D.sinkLayer s` and `x ∈ D.sinkLayer 0` there exists a simple directed path from `u` to `x` of
length `s - p + q + 1`. -/
theorem exists_isPath_sinkLayer_zero_of_not_samePart [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) {s p q : ℕ}
    (hs : s ≤ D.sinkElimIndex) (hqp : q < p) (hps : p ≤ s)
    (hdiff : ¬ SamePart part (D.sinkLayer p) (D.sinkLayer q))
    {u x : V} (hu : u ∈ D.sinkLayer s) (hx : x ∈ D.sinkLayer 0) :
    ∃ R : TauCeti.ArrowWalk D.AdjHom u x, R.IsPath ∧ R.length = s - p + q + 1 := by
  classical
  have hp_ne : (D.sinkLayer p).Nonempty := by
    rcases eq_or_lt_of_le hps with rfl | hlt
    · exact ⟨u, hu⟩
    · exact Set.nonempty_iff_ne_empty.mpr
        (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex (lt_of_lt_of_le hlt hs))
  have hq_ne : (D.sinkLayer q).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr
      (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex (lt_of_lt_of_le hqp (hps.trans hs)))
  let v : V := if p = s then u else Classical.choose hp_ne
  have hv : v ∈ D.sinkLayer p := by
    dsimp only [v]
    split_ifs with hps_eq
    · exact hps_eq ▸ hu
    · exact Classical.choose_spec hp_ne
  have hv_eq : s = p → u = v := by
    intro hsp
    simp [v, hsp]
  let w : V := if q = 0 then x else Classical.choose hq_ne
  have hw : w ∈ D.sinkLayer q := by
    dsimp only [w]
    split_ifs with hq0
    · exact hq0 ▸ hx
    · exact Classical.choose_spec hq_ne
  have hw_eq : q = 0 → w = x := by
    intro hq0
    simp [w, hq0]
  obtain ⟨P, hP⟩ := exists_arrowWalk_between_sinkLayers hmp hacyc hps hs hu hv hv_eq
  obtain ⟨Q, hQ⟩ := exists_arrowWalk_between_sinkLayers hmp hacyc (Nat.zero_le q)
    (le_of_lt (lt_of_lt_of_le hqp (hps.trans hs))) hw hx hw_eq
  obtain ⟨sp, hsp_sub⟩ := sinkLayer_subset_part_of_isMultipartiteTournament hmp p
  obtain ⟨sq, hsq_sub⟩ := sinkLayer_subset_part_of_isMultipartiteTournament hmp q
  have hpv : part v = sp := hsp_sub hv
  have hpw : part w = sq := hsq_sub hw
  have hp_ne_w : part v ≠ part w := by
    rw [hpv, hpw]
    intro heq
    exact hdiff ⟨sp, hsp_sub, heq ▸ hsq_sub⟩
  have hvw : D.Adj v w := by
    rcases hmp.adj_or_adj_of_ne_part hp_ne_w with hvw | hwv
    · exact hvw
    · have hlt := (lt_and_not_samePart_of_adj_sinkLayer hmp hw hv hwv).1
      omega
  let R : TauCeti.ArrowWalk D.AdjHom u x := (P.cons ⟨hvw⟩).comp Q
  refine ⟨R, hacyc.isPath_arrowWalk R, ?_⟩
  have hlen1 : (P.cons ⟨hvw⟩).length = P.length + 1 := rfl
  have hlen2 : R.length = (P.cons ⟨hvw⟩).length + Q.length :=
    @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u w (P.cons ⟨hvw⟩) x Q
  omega

/-- **Final-stage competition graph of an acyclic multipartite tournament**: for any finite
acyclic multipartite tournament `D`, `stepCompetitionGraph D D.sinkElimIndex` is the clique on
`D.sinkLayer D.sinkElimIndex` together with isolated vertices on `V \ D.sinkLayer D.sinkElimIndex`.
-/
theorem stepCompetitionGraph_sinkElimIndex_of_isMultipartiteTournament [Finite V] {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) :
    stepCompetitionGraph D D.sinkElimIndex = cliqueOn (D.sinkLayer D.sinkElimIndex) := by
  have hzeta : 1 ≤ D.sinkElimIndex :=
    one_le_sinkElimIndex_of_isMultipartiteTournament_of_isAcyclic hmp hacyc
  have hW0 : (D.sinkLayer 0).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex hzeta)
  obtain ⟨z, hz⟩ := hW0
  have hdiff01 : ¬ SamePart part (D.sinkLayer 1) (D.sinkLayer 0) :=
    fun h ↦ (adj_sinkLayer_succ_of_lt_sinkElimIndex hmp hacyc hzeta).1 h.symm
  have hprey : ∀ u ∈ D.sinkLayer D.sinkElimIndex, IsStepPrey D D.sinkElimIndex u z := by
    intro u hu
    obtain ⟨R, -, hR⟩ := exists_isPath_sinkLayer_zero_of_not_samePart hmp hacyc le_rfl
      Nat.zero_lt_one hzeta hdiff01 hu hz
    exact ⟨R, by omega⟩
  ext u v
  simp only [stepCompetitionGraph_adj, cliqueOn_adj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hux, hvx⟩
    obtain ⟨ju, hju, hu_mem⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer u
    obtain ⟨jv, hjv, hv_mem⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    have hju_eq : ju = D.sinkElimIndex := by
      by_contra hne
      exact not_isStepPrey_of_mem_sinkLayer_of_lt hu_mem (by omega) x hux
    have hjv_eq : jv = D.sinkElimIndex := by
      by_contra hne
      exact not_isStepPrey_of_mem_sinkLayer_of_lt hv_mem (by omega) x hvx
    exact ⟨hju_eq ▸ hu_mem, hjv_eq ▸ hv_mem⟩
  · rintro ⟨hu, hv⟩
    exact ⟨z, hprey u hu, hprey v hv⟩

/-- **Penultimate-stage competition graph of an acyclic `k`-partite tournament (`k ≥ 3`)**: if
`3 ≤ Nat.card ι`, then `stepCompetitionGraph D (D.sinkElimIndex - 1)` is the clique on
`D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1)` with all vertices in
`⋃ i ≤ D.sinkElimIndex - 2, D.sinkLayer i` isolated. -/
theorem stepCompetitionGraph_sinkElimIndex_sub_one_of_three_le_card [Finite V] {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic)
    (hk : 3 ≤ Nat.card ι) :
    stepCompetitionGraph D (D.sinkElimIndex - 1) =
      cliqueOn (D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1)) := by
  have hzeta2 : 2 ≤ D.sinkElimIndex := two_le_sinkElimIndex_of_three_le_card hmp hacyc hk
  have hW0 : (D.sinkLayer 0).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex (by omega))
  obtain ⟨z, hz⟩ := hW0
  have hdiff01 : ¬ SamePart part (D.sinkLayer 1) (D.sinkLayer 0) :=
    fun h ↦ (adj_sinkLayer_succ_of_lt_sinkElimIndex hmp hacyc (by omega)).1 h.symm
  obtain ⟨i₀, hi₀_le, hdiff_i₀⟩ := exists_not_samePart_add_two_of_three_le_card hmp hacyc hk
  have hprey_top : ∀ u ∈ D.sinkLayer D.sinkElimIndex, IsStepPrey D (D.sinkElimIndex - 1) u z := by
    intro u hu
    obtain ⟨R, -, hR⟩ := exists_isPath_sinkLayer_zero_of_not_samePart hmp hacyc le_rfl
      (by omega : i₀ < i₀ + 2) hi₀_le (fun h ↦ hdiff_i₀ h.symm) hu hz
    exact ⟨R, by omega⟩
  have hprey_pen :
      ∀ u ∈ D.sinkLayer (D.sinkElimIndex - 1), IsStepPrey D (D.sinkElimIndex - 1) u z := by
    intro u hu
    obtain ⟨R, -, hR⟩ := exists_isPath_sinkLayer_zero_of_not_samePart hmp hacyc
      (by omega) Nat.zero_lt_one (by omega) hdiff01 hu hz
    exact ⟨R, by omega⟩
  have hprey_union :
      ∀ u ∈ D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1),
        IsStepPrey D (D.sinkElimIndex - 1) u z := by
    rintro u (hu | hu)
    · exact hprey_top u hu
    · exact hprey_pen u hu
  ext u v
  simp only [stepCompetitionGraph_adj, cliqueOn_adj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hux, hvx⟩
    obtain ⟨ju, hju, hu_mem⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer u
    obtain ⟨jv, hjv, hv_mem⟩ := hacyc.exists_le_sinkElimIndex_mem_sinkLayer v
    have hju_ge : D.sinkElimIndex - 1 ≤ ju := by
      by_contra hlt
      exact not_isStepPrey_of_mem_sinkLayer_of_lt hu_mem (by omega) x hux
    have hjv_ge : D.sinkElimIndex - 1 ≤ jv := by
      by_contra hlt
      exact not_isStepPrey_of_mem_sinkLayer_of_lt hv_mem (by omega) x hvx
    have hu_un : u ∈ D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1) := by
      rcases eq_or_lt_of_le hju with rfl | hlt
      · exact .inl hu_mem
      · have heq : ju = D.sinkElimIndex - 1 := by omega
        exact .inr (heq ▸ hu_mem)
    have hv_un : v ∈ D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1) := by
      rcases eq_or_lt_of_le hjv with rfl | hlt
      · exact .inl hv_mem
      · have heq : jv = D.sinkElimIndex - 1 := by omega
        exact .inr (heq ▸ hv_mem)
    exact ⟨hu_un, hv_un⟩
  · rintro ⟨hu, hv⟩
    exact ⟨z, hprey_union u hu, hprey_union v hv⟩

/-- **Competition index dichotomy for acyclic `k`-partite tournaments (`k ≥ 3`)**: if
`3 ≤ Nat.card ι`, then `cindex D = D.sinkElimIndex + 1` when
`2 ≤ (D.sinkLayer D.sinkElimIndex).ncard`, and `cindex D = D.sinkElimIndex` otherwise. -/
theorem cindex_eq_of_three_le_card [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) (hk : 3 ≤ Nat.card ι) :
    (2 ≤ (D.sinkLayer D.sinkElimIndex).ncard → cindex D = D.sinkElimIndex + 1) ∧
    (¬ 2 ≤ (D.sinkLayer D.sinkElimIndex).ncard → cindex D = D.sinkElimIndex) := by
  have : Nonempty V := hmp.nonempty
  have hzeta2 : 2 ≤ D.sinkElimIndex := two_le_sinkElimIndex_of_three_le_card hmp hacyc hk
  have htop := stepCompetitionGraph_sinkElimIndex_of_isMultipartiteTournament hmp hacyc
  have hpen := stepCompetitionGraph_sinkElimIndex_sub_one_of_three_le_card hmp hacyc hk
  constructor
  · intro h2
    refine cindex_eq_of_eventually_const (M := D.sinkElimIndex + 1) (G := ⊥) (by omega)
      (fun _ hm ↦ stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt hacyc (by omega)) ?_
    rw [Nat.add_sub_cancel, htop]
    exact cliqueOn_ne_bot_iff_ncard.mpr h2
  · intro hlt2
    have hbot_top : stepCompetitionGraph D D.sinkElimIndex = ⊥ := by
      rw [htop]
      by_contra hne_bot
      exact hlt2 (cliqueOn_ne_bot_iff_ncard.mp hne_bot)
    refine cindex_eq_of_eventually_const (M := D.sinkElimIndex) (G := ⊥) hzeta2
      (fun m hm ↦ by
        rcases eq_or_lt_of_le hm with rfl | hgt
        · exact hbot_top
        · exact stepCompetitionGraph_eq_bot_of_isAcyclic_of_lt hacyc hgt) ?_
    rw [hpen]
    apply cliqueOn_ne_bot_iff_ncard.mpr
    obtain ⟨u, hu⟩ := (Digraph.isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc).2
    have hpen_ne : (D.sinkLayer (D.sinkElimIndex - 1)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (Digraph.sinkLayer_ne_empty_of_lt_sinkElimIndex (by omega))
    obtain ⟨v, hv⟩ := hpen_ne
    have huv : u ≠ v := by
      intro heq
      exact Set.disjoint_left.mp
        (D.pairwise_disjoint_sinkLayer (by omega : D.sinkElimIndex ≠ D.sinkElimIndex - 1))
        hu (heq ▸ hv)
    have hsub : ({u, v} : Set V) ⊆
        D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1) := by
      rintro x (rfl | rfl)
      · exact .inl hu
      · exact .inr hv
    have hpair_card : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
    calc
      2 = ({u, v} : Set V).ncard := hpair_card.symm
      _ ≤ (D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Main competition theorem for acyclic `k`-partite tournaments (`k ≥ 3`)**: in a finite
acyclic `k`-partite tournament `D` with `3 ≤ Nat.card ι`:
(i) `stepCompetitionGraph D D.sinkElimIndex = cliqueOn (D.sinkLayer D.sinkElimIndex)`;
(ii) `stepCompetitionGraph D (D.sinkElimIndex - 1) =
cliqueOn (D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1))`;
(iii) `cindex D = D.sinkElimIndex + 1` if `2 ≤ (D.sinkLayer D.sinkElimIndex).ncard`, and
`cindex D = D.sinkElimIndex` otherwise. -/
theorem acyclic_multipartiteTournament_competition [Finite V] {part : V → ι} {D : Digraph V}
    (hmp : D.IsMultipartiteTournament part) (hacyc : D.IsAcyclic) (hk : 3 ≤ Nat.card ι) :
    stepCompetitionGraph D D.sinkElimIndex = cliqueOn (D.sinkLayer D.sinkElimIndex) ∧
    stepCompetitionGraph D (D.sinkElimIndex - 1) =
      cliqueOn (D.sinkLayer D.sinkElimIndex ∪ D.sinkLayer (D.sinkElimIndex - 1)) ∧
    ((2 ≤ (D.sinkLayer D.sinkElimIndex).ncard → cindex D = D.sinkElimIndex + 1) ∧
      (¬ 2 ≤ (D.sinkLayer D.sinkElimIndex).ncard → cindex D = D.sinkElimIndex)) :=
  ⟨stepCompetitionGraph_sinkElimIndex_of_isMultipartiteTournament hmp hacyc,
    stepCompetitionGraph_sinkElimIndex_sub_one_of_three_le_card hmp hacyc hk,
    cindex_eq_of_three_le_card hmp hacyc hk⟩

end MultipartiteSinkSequence

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete acyclic `3`-partite tournament on `Fin 4` with `ζ(D) = 2`, `|W_2| = 2`,
`cperiod D = 1`, and `cindex D = 3 = ζ(D) + 1`, witnessing the `|W_{ζ(D)}| ≥ 2` branch of
`acyclic_multipartiteTournament_competition` and the sharp equality branch of
`acyclic_digraph_properties`. -/
theorem exists_fin_four_three_partite_cindex_eq_succ :
    ∃ (part : Fin 4 → Fin 3) (D : Digraph (Fin 4)),
      D.IsMultipartiteTournament part ∧ D.IsAcyclic ∧ 3 ≤ Nat.card (Fin 3) ∧
      D.sinkElimIndex = 2 ∧ 2 ≤ (D.sinkLayer D.sinkElimIndex).ncard ∧
      cperiod D = 1 ∧ cindex D = 3 := by
  let part : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (part u).1 < (part v).1⟩
  have hmp : D.IsMultipartiteTournament part := by
    refine ⟨?_, ?_, ?_, inferInstance⟩
    · rw [Digraph.isOriented_iff]
      intro u v huv hvu
      exact Nat.lt_asymm huv hvu
    · intro u v
      simp only [D, ne_eq, Fin.ext_iff]
      omega
    · intro i
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hacyc : D.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [D, part]⟩
  have hk : 3 ≤ Nat.card (Fin 3) := by simp
  have hV0 : D.sinkStageVerts 0 = Set.univ := rfl
  have hW0 : D.sinkLayer 0 = {3} := by
    ext x; fin_cases x <;>
      simp only [Digraph.mem_sinkLayer_zero_iff, Digraph.isSink_iff, Set.mem_singleton_iff, D,
        part] <;> decide
  have hV1 : D.sinkStageVerts 1 = {0, 1, 2} := by
    rw [Digraph.sinkStageVerts_succ, hV0, hW0]
    ext x; fin_cases x <;> simp
  have hW1 : D.sinkLayer 1 = {2} := by
    ext x; fin_cases x <;>
      simp only [Digraph.mem_sinkLayer_iff, hV1, Set.mem_insert_iff, Set.mem_singleton_iff, D,
        part] <;> decide
  have hV2 : D.sinkStageVerts 2 = {0, 1} := by
    rw [Digraph.sinkStageVerts_succ, hV1, hW1]
    ext x; fin_cases x <;> simp
  have hW2 : D.sinkLayer 2 = {0, 1} := by
    ext x; fin_cases x <;>
      simp only [Digraph.mem_sinkLayer_iff, hV2, Set.mem_insert_iff, Set.mem_singleton_iff, D,
        part] <;> decide
  have hzeta : D.sinkElimIndex = 2 := by
    refine Digraph.sinkElimIndex_eq_iff.mpr ⟨.inl (hW2.trans hV2.symm), fun j hj ↦ ?_⟩
    interval_cases j
    · rw [hW0, hV0]
      exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0, Set.singleton_ne_empty 3⟩
    · rw [hW1, hV1]
      exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0, Set.singleton_ne_empty 2⟩
  have hncard2 : 2 ≤ (D.sinkLayer D.sinkElimIndex).ncard := by
    rw [hzeta, hW2, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hcper : cperiod D = 1 := cperiod_eq_one_of_isAcyclic hacyc
  have hcind : cindex D = 3 := by
    have hc := (cindex_eq_of_three_le_card hmp hacyc hk).1 hncard2
    omega
  exact ⟨part, D, hmp, hacyc, hk, hzeta, hncard2, hcper, hcind⟩

/-- Concrete acyclic `3`-partite tournament on `Fin 4` with `ζ(D) = 2`, `|W_2| = 1`,
`cperiod D = 1`, and `cindex D = 2 = ζ(D)`, witnessing the `|W_{ζ(D)}| = 1` branch of
`acyclic_multipartiteTournament_competition`. -/
theorem exists_fin_four_three_partite_cindex_eq_self :
    ∃ (part : Fin 4 → Fin 3) (D : Digraph (Fin 4)),
      D.IsMultipartiteTournament part ∧ D.IsAcyclic ∧ 3 ≤ Nat.card (Fin 3) ∧
      D.sinkElimIndex = 2 ∧ (D.sinkLayer D.sinkElimIndex).ncard = 1 ∧
      cperiod D = 1 ∧ cindex D = 2 := by
  let part : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (part u).1 < (part v).1⟩
  have hmp : D.IsMultipartiteTournament part := by
    refine ⟨?_, ?_, ?_, inferInstance⟩
    · rw [Digraph.isOriented_iff]
      intro u v huv hvu
      exact Nat.lt_asymm huv hvu
    · intro u v
      simp only [D, ne_eq, Fin.ext_iff]
      omega
    · intro i
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hacyc : D.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [D, part]⟩
  have hk : 3 ≤ Nat.card (Fin 3) := by simp
  have hV0 : D.sinkStageVerts 0 = Set.univ := rfl
  have hW0 : D.sinkLayer 0 = {2, 3} := by
    ext x; fin_cases x <;>
      simp only [Digraph.mem_sinkLayer_zero_iff, Digraph.isSink_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, D, part] <;> decide
  have hV1 : D.sinkStageVerts 1 = {0, 1} := by
    rw [Digraph.sinkStageVerts_succ, hV0, hW0]
    ext x; fin_cases x <;> simp
  have hW1 : D.sinkLayer 1 = {1} := by
    ext x; fin_cases x <;>
      simp only [Digraph.mem_sinkLayer_iff, hV1, Set.mem_insert_iff, Set.mem_singleton_iff, D,
        part] <;> decide
  have hV2 : D.sinkStageVerts 2 = {0} := by
    rw [Digraph.sinkStageVerts_succ, hV1, hW1]
    ext x; fin_cases x <;> simp
  have hW2 : D.sinkLayer 2 = {0} := by
    ext x; fin_cases x <;>
      simp only [Digraph.mem_sinkLayer_iff, hV2, Set.mem_singleton_iff, D, part] <;> decide
  have hzeta : D.sinkElimIndex = 2 := by
    refine Digraph.sinkElimIndex_eq_iff.mpr ⟨.inl (hW2.trans hV2.symm), fun j hj ↦ ?_⟩
    interval_cases j
    · rw [hW0, hV0]
      exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0,
        Set.insert_nonempty 2 {3} |>.ne_empty⟩
    · rw [hW1, hV1]
      exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0, Set.singleton_ne_empty 1⟩
  have hncard1 : (D.sinkLayer D.sinkElimIndex).ncard = 1 := by
    rw [hzeta, hW2, Set.ncard_singleton]
  have hcper : cperiod D = 1 := cperiod_eq_one_of_isAcyclic hacyc
  have hcind : cindex D = 2 := by
    have hc := (cindex_eq_of_three_le_card hmp hacyc hk).2 (by omega)
    omega
  exact ⟨part, D, hmp, hacyc, hk, hzeta, hncard1, hcper, hcind⟩

end Witnesses

end Papers.arxiv_2012_08147
