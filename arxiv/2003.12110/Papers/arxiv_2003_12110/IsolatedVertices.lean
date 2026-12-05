module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Michael Hamann, Sebastian
   Schlag, Dorothea Wagner, "Advanced Flow-Based Multilevel Hypergraph Partitioning",
   arXiv:2003.12110, https://arxiv.org/abs/2003.12110. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12110.LawlerNetwork
import Mathlib.Data.List.Nodup

/-!
# Isolated Vertices and Incremental Subset-Sum DP (`arXiv:2003.12110`, Section 3.3)

This module formalizes the isolated-vertex reassignment theory and incremental subset-sum dynamic
program with range merging from Section 3.3 (`main.tex:308-329`) of Gottesbüren, Hamann, Schlag,
and Wagner, *Advanced Flow-Based Multilevel Hypergraph Partitioning* (`arXiv:2003.12110`).

## Main definitions

- `IsIsolated H S T v`: a non-terminal vertex `v ∈ H.verts \ (S ∪ T)` all of whose incident
  hyperedges contain pins in both `S` and `T` (`main.tex:309`).
- `subsetSumStep` and `subsetSumDP`: incremental subset-sum DP table update (`main.tex:316-319`).
- `SummableRange`, `IsCanonicalRanges`, `insertIntoRanges`: canonical disjoint non-adjacent
  interval representation of summable weights and range-merging insertion (`main.tex:320-323`).

## Main results

- `isIsolated_mono_terminals`: isolated vertices remain isolated as terminal sets grow
  monotonically (`main.tex:315`).
- `cutEdges_reassign_isolated` and `cutVal_reassign_isolated`: moving any subset of isolated
  vertices between sides of an `(S, T)`-terminal cut leaves both the cut hyperedge set and cut
  weight unchanged (`main.tex:310-311`).
- `isolated_zero_flow_and_not_reachable`: in every maximum Lawler flow, an isolated vertex `v`
  carries zero flow on all incident external edges and satisfies `vert v ∉ S_r` and
  `vert v ∉ T_r` (`main.tex:310`).
- `mem_subsetSumDP_iff`: exact correctness of the incremental subset-sum DP (`main.tex:316-319`).
- `isCanonicalRanges_insertIntoRanges`, `rangeListMem_insertIntoRanges_iff`, and
  `range_intersects_Icc_iff`: correctness of interval-range merging and constant-time per-range
  balance checking (`main.tex:320-323`).
-/

public section

namespace Papers.arxiv_2003_12110

open Finset

/-! ### Isolated Vertices: Cut Invariance, Persistence, and Lawler Non-Reachability -/

section IsolatedVertices

universe u v

variable {V : Type u} {E : Type v}

/-- A vertex `v ∉ S ∪ T` is *isolated* (`main.tex:309`) if `v ∈ H.verts` and every hyperedge
incident to `v` has pins in both `S` and `T`. -/
def IsIsolated (H : MultiHypergraph V E) (S T : Finset V) (v : V) : Prop :=
  v ∈ H.verts ∧ v ∉ S ∧ v ∉ T ∧
    ∀ e ∈ H.edges, v ∈ H.inc e → (∃ s ∈ H.inc e, s ∈ S) ∧ (∃ t ∈ H.inc e, t ∈ T)

/-- Characterization of `IsIsolated`. -/
lemma isIsolated_iff (H : MultiHypergraph V E) (S T : Finset V) (v : V) :
    IsIsolated H S T v ↔
      v ∈ H.verts ∧ v ∉ S ∧ v ∉ T ∧
        ∀ e ∈ H.edges, v ∈ H.inc e → (∃ s ∈ H.inc e, s ∈ S) ∧ (∃ t ∈ H.inc e, t ∈ T) := by rfl

/-- **Persistence of isolated vertices (`main.tex:315`)**: if terminal sets grow monotonically
(`S ⊆ S'`, `T ⊆ T'`), any isolated vertex not added to `S' ∪ T'` remains isolated. -/
theorem isIsolated_mono_terminals {H : MultiHypergraph V E} {S T S' T' : Finset V} {v : V}
    (hiso : IsIsolated H S T v) (hS : S ⊆ S') (hT : T ⊆ T') (hvS' : v ∉ S') (hvT' : v ∉ T') :
    IsIsolated H S' T' v := by
  refine ⟨hiso.1, hvS', hvT', fun e he hv ↦ ?_⟩
  obtain ⟨⟨s, hsInc, hsS⟩, ⟨t, htInc, htT⟩⟩ := hiso.2.2.2 e he hv
  exact ⟨⟨s, hsInc, hS hsS⟩, ⟨t, htInc, hT htT⟩⟩

/-- **Cut invariance under reassigning isolated vertices (`main.tex:310-311`)**:
for any `(S, T)`-terminal cut `A`, any set `I` of isolated vertices, and any subset `I' ⊆ I`,
reassigning `I` so that `I'` lies on the source side and `I \ I'` on the target side yields an
`(S, T)`-terminal cut with the exact same cut hyperedges. -/
theorem cutEdges_reassign_isolated [DecidableEq V] {H : MultiHypergraph V E} {S T A I I' : Finset V}
    (hA : H.IsTerminalCut S T A) (hI : ∀ v ∈ I, IsIsolated H S T v) (hI' : I' ⊆ I) :
    H.IsTerminalCut S T ((A \ I) ∪ I') ∧
      H.cutEdges ((A \ I) ∪ I') = H.cutEdges A := by
  have hAdm' : H.IsTerminalCut S T ((A \ I) ∪ I') := by
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hA.1)
        (fun v hv ↦ (hI v (hI' hv)).1),
      fun s hs ↦ Finset.mem_union_left I'
        (Finset.mem_sdiff.mpr ⟨hA.2.1 hs, fun hsI ↦ (hI s hsI).2.1 hs⟩),
      Finset.disjoint_union_left.mpr
        ⟨hA.2.2.mono_left Finset.sdiff_subset,
          Finset.disjoint_left.mpr fun v hvI' hvT ↦ (hI v (hI' hvI')).2.2.1 hvT⟩⟩
  refine ⟨hAdm', ?_⟩
  ext e
  by_cases hhit : ∃ v ∈ I, v ∈ H.inc e
  · obtain ⟨v, hvI, hve⟩ := hhit
    constructor <;> intro hcut
    · have he := (MultiHypergraph.mem_cutEdges_iff.mp hcut).1
      obtain ⟨⟨s, hsInc, hsS⟩, ⟨t, htInc, htT⟩⟩ := (hI v hvI).2.2.2 e he hve
      exact MultiHypergraph.mem_cutEdges_iff.mpr
        ⟨he, ⟨s, hsInc, hA.2.1 hsS⟩, ⟨t, htInc, Finset.disjoint_right.mp hA.2.2 htT⟩⟩
    · have he := (MultiHypergraph.mem_cutEdges_iff.mp hcut).1
      obtain ⟨⟨s, hsInc, hsS⟩, ⟨t, htInc, htT⟩⟩ := (hI v hvI).2.2.2 e he hve
      exact MultiHypergraph.mem_cutEdges_iff.mpr
        ⟨he, ⟨s, hsInc, hAdm'.2.1 hsS⟩, ⟨t, htInc, Finset.disjoint_right.mp hAdm'.2.2 htT⟩⟩
  · push Not at hhit
    have hmem : ∀ u ∈ H.inc e, (u ∈ (A \ I) ∪ I' ↔ u ∈ A) := fun u hu ↦ by
      have huI : u ∉ I := fun h ↦ hhit u h hu
      have huI' : u ∉ I' := fun h ↦ huI (hI' h)
      simp [huI, huI']
    simp only [MultiHypergraph.mem_cutEdges_iff]
    constructor
    · rintro ⟨he, ⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩⟩
      exact ⟨he, ⟨u, hu, (hmem u hu).mp hu'⟩, ⟨w, hw, fun h ↦ hw' ((hmem w hw).mpr h)⟩⟩
    · rintro ⟨he, ⟨u, hu, huA⟩, ⟨w, hw, hwA⟩⟩
      exact ⟨he, ⟨u, hu, (hmem u hu).mpr huA⟩, ⟨w, hw, fun h ↦ hwA ((hmem w hw).mp h)⟩⟩

/-- Reassigning isolated vertices leaves the weighted cut value unchanged (`main.tex:310-311`). -/
theorem cutVal_reassign_isolated [DecidableEq V] {K : Type*} [AddCommMonoid K]
    {H : MultiHypergraph V E} (ω : E → K) {S T A I I' : Finset V}
    (hA : H.IsTerminalCut S T A) (hI : ∀ v ∈ I, IsIsolated H S T v) (hI' : I' ⊆ I) :
    H.cutVal ω ((A \ I) ∪ I') = H.cutVal ω A := by
  simp only [MultiHypergraph.cutVal_def, (cutEdges_reassign_isolated hA hI hI').2]

section LawlerIsolated

variable [DecidableEq V] [DecidableEq E]

private lemma positiveReachable_step_last {W : Type*} {Q : W → W → Type*} {K : Type*}
    [Zero K] [LT K] {c : TauCeti.Assignment Q K} {x y : W}
    (hxy : TauCeti.PositiveReachable c x y) (hne : x ≠ y) :
    ∃ (z : W) (a : Q z y), TauCeti.PositiveReachable c x z ∧ 0 < c a := by
  rw [TauCeti.positiveReachable_iff_reflTransGen] at hxy
  rcases Relation.ReflTransGen.cases_tail hxy with rfl | ⟨z, hxz, a, ha⟩
  · exact absurd rfl hne
  · exact ⟨z, a, TauCeti.positiveReachable_iff_reflTransGen.mpr hxz, ha⟩

private lemma positiveReachable_step_first {W : Type*} {Q : W → W → Type*} {K : Type*}
    [Zero K] [LT K] {c : TauCeti.Assignment Q K} {x y : W}
    (hxy : TauCeti.PositiveReachable c x y) (hne : x ≠ y) :
    ∃ (z : W) (a : Q x z), 0 < c a ∧ TauCeti.PositiveReachable c z y := by
  rw [TauCeti.positiveReachable_iff_reflTransGen] at hxy
  rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨z, ⟨a, ha⟩, hzy⟩
  · exact absurd rfl hne
  · exact ⟨z, a, ha, TauCeti.positiveReachable_iff_reflTransGen.mpr hzy⟩

/-- **Isolated vertices carry zero flow and lie outside `S_r ∪ T_r` (`main.tex:310`)**:
for any maximum `S`-`T` flow `f` in the Lawler network of `(H, ω)` (with disjoint `S, T`), if
`v : H.verts` is isolated for `(S, T)`, then:
1. `f` assigns flow `0` to every external edge incident to `v`;
2. `vert v ∉ sourceReachable f`; and
3. `vert v ∉ targetReachable f`. -/
theorem isolated_zero_flow_and_not_reachable {H : MultiHypergraph V E} {ω : E → ℕ}
    {S T : Finset V} (hST : Disjoint S T)
    {f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)}
    (hf : f.IsMaximum) {v : H.verts} (hiso : IsIsolated H S T v.1) :
    (∀ (e : H.edges) (hv : v.1 ∈ H.inc e.1),
        f.toFun (.extIn v e hv) = 0 ∧ f.toFun (.extOut e v hv) = 0) ∧
      LawlerNode.vert v ∉ sourceReachable f ∧
      LawlerNode.vert v ∉ targetReachable f := by
  have hDisjL : Disjoint (lawlerVertSet H S) (lawlerVertSet H T) := disjoint_lawlerVertSet H hST
  have hSrTr := disjoint_sourceReachable_targetReachable_of_isMaximum hDisjL hf
  have hin_sr : ∀ (e : H.edges), v.1 ∈ H.inc e.1 → LawlerNode.inNode e ∈ sourceReachable f := by
    intro e hv
    obtain ⟨⟨s, hsInc, hsS⟩, _⟩ := hiso.2.2.2 e.1 e.2 hv
    let s' : H.verts := ⟨s, H.inc_subset_verts e.2 hsInc⟩
    refine (mem_sourceReachable_iff f).mpr
      ⟨.vert s', vert_mem_lawlerVertSet_iff.mpr hsS, ?_⟩
    exact TauCeti.PositiveReachable.single (Sum.inl (.extIn s' e hsInc))
      (lawlerFlow_resCap_extIn_pos f s' e hsInc)
  have hout_tr : ∀ (e : H.edges), v.1 ∈ H.inc e.1 → LawlerNode.outNode e ∈ targetReachable f := by
    intro e hv
    obtain ⟨_, ⟨t, htInc, htT⟩⟩ := hiso.2.2.2 e.1 e.2 hv
    let t' : H.verts := ⟨t, H.inc_subset_verts e.2 htInc⟩
    refine (mem_targetReachable_iff f).mpr
      ⟨.vert t', vert_mem_lawlerVertSet_iff.mpr htT, ?_⟩
    exact TauCeti.PositiveReachable.single (Sum.inl (.extOut e t' htInc))
      (lawlerFlow_resCap_extOut_pos f e t' htInc)
  have hconserve :
      (∑ e : H.edges, if hv : v.1 ∈ H.inc e.1 then f.toFun (.extOut e v hv) else 0) =
        ∑ e : H.edges, if hv : v.1 ∈ H.inc e.1 then f.toFun (.extIn v e hv) else 0 := by
    have hc := f.conserve (.vert v)
      (by simp [hiso.2.1]) (by simp [hiso.2.2.1])
    rw [excessAt_vert] at hc
    exact sub_eq_zero.mp hc
  have hno_both_pos : ∀ (e₁ e₂ : H.edges) (hv₁ : v.1 ∈ H.inc e₁.1) (hv₂ : v.1 ∈ H.inc e₂.1),
      0 < f.toFun (.extIn v e₁ hv₁) → 0 < f.toFun (.extOut e₂ v hv₂) → False := by
    intro e₁ e₂ hv₁ hv₂ hpos₁ hpos₂
    have hstep₁ : TauCeti.PositiveReachable
        (TauCeti.residualCapacity 0 (lawlerCap H ω) f.toFun) (.inNode e₁) (.vert v) :=
      TauCeti.PositiveReachable.single (Sum.inr (.extIn v e₁ hv₁)) (by simpa using hpos₁)
    have hstep₂ : TauCeti.PositiveReachable
        (TauCeti.residualCapacity 0 (lawlerCap H ω) f.toFun) (.vert v) (.outNode e₂) :=
      TauCeti.PositiveReachable.single (Sum.inr (.extOut e₂ v hv₂)) (by simpa using hpos₂)
    have hvSr : LawlerNode.vert v ∈ sourceReachable f :=
      mem_sourceReachable_of_positiveReachable f (hin_sr e₁ hv₁) hstep₁
    have hvTr : LawlerNode.vert v ∈ targetReachable f :=
      mem_targetReachable_of_positiveReachable f (hout_tr e₂ hv₂) hstep₂
    exact Finset.disjoint_left.mp hSrTr hvSr hvTr
  have hzero : ∀ (e : H.edges) (hv : v.1 ∈ H.inc e.1),
      f.toFun (.extIn v e hv) = 0 ∧ f.toFun (.extOut e v hv) = 0 := by
    intro e hv
    have hin_zero : f.toFun (.extIn v e hv) = 0 := by
      by_contra hne
      have hpos₁ : 0 < f.toFun (.extIn v e hv) :=
        lt_of_le_of_ne (f.nonneg _) (Ne.symm hne)
      have hsum_pos : 0 < ∑ e' : H.edges,
          if hv' : v.1 ∈ H.inc e'.1 then f.toFun (.extIn v e' hv') else 0 := by
        have hle := Finset.single_le_sum
          (f := fun e' : H.edges ↦
            if hv' : v.1 ∈ H.inc e'.1 then f.toFun (.extIn v e' hv') else 0)
          (fun e' _ ↦ by
            split_ifs with hv'
            · exact f.nonneg _
            · exact le_rfl)
          (Finset.mem_univ e)
        simp only [hv, ↓reduceDIte] at hle
        exact hpos₁.trans_le hle
      rw [← hconserve] at hsum_pos
      have hex : ∃ e₂ ∈ (Finset.univ : Finset H.edges),
          0 < (if hv₂ : v.1 ∈ H.inc e₂.1 then f.toFun (.extOut e₂ v hv₂) else 0) := by
        by_contra hall
        push Not at hall
        have hle0 : (∑ e' : H.edges,
            if hv' : v.1 ∈ H.inc e'.1 then f.toFun (.extOut e' v hv') else 0) ≤ 0 :=
          Finset.sum_nonpos hall
        omega
      obtain ⟨e₂, _, hpos₂⟩ := hex
      split_ifs at hpos₂ with hv₂
      · exact hno_both_pos e e₂ hv hv₂ hpos₁ hpos₂
      · omega
    have hout_zero : f.toFun (.extOut e v hv) = 0 := by
      by_contra hne
      have hpos₂ : 0 < f.toFun (.extOut e v hv) :=
        lt_of_le_of_ne (f.nonneg _) (Ne.symm hne)
      have hsum_pos : 0 < ∑ e' : H.edges,
          if hv' : v.1 ∈ H.inc e'.1 then f.toFun (.extOut e' v hv') else 0 := by
        have hle := Finset.single_le_sum
          (f := fun e' : H.edges ↦
            if hv' : v.1 ∈ H.inc e'.1 then f.toFun (.extOut e' v hv') else 0)
          (fun e' _ ↦ by
            split_ifs with hv'
            · exact f.nonneg _
            · exact le_rfl)
          (Finset.mem_univ e)
        simp only [hv, ↓reduceDIte] at hle
        exact hpos₂.trans_le hle
      rw [hconserve] at hsum_pos
      have hex : ∃ e₁ ∈ (Finset.univ : Finset H.edges),
          0 < (if hv₁ : v.1 ∈ H.inc e₁.1 then f.toFun (.extIn v e₁ hv₁) else 0) := by
        by_contra hall
        push Not at hall
        have hle0 : (∑ e' : H.edges,
            if hv' : v.1 ∈ H.inc e'.1 then f.toFun (.extIn v e' hv') else 0) ≤ 0 :=
          Finset.sum_nonpos hall
        omega
      obtain ⟨e₁, _, hpos₁⟩ := hex
      split_ifs at hpos₁ with hv₁
      · exact hno_both_pos e₁ e hv₁ hv hpos₁ hpos₂
      · omega
    exact ⟨hin_zero, hout_zero⟩
  refine ⟨hzero, ?_, ?_⟩
  · intro hvSr
    obtain ⟨s, hs, hsv⟩ := (mem_sourceReachable_iff f).mp hvSr
    have hne : s ≠ .vert v := fun h ↦ hiso.2.1 (vert_mem_lawlerVertSet_iff.mp (h ▸ hs))
    obtain ⟨z, r, hsz, hrpos⟩ := positiveReachable_step_last hsv hne
    have hzSr : z ∈ sourceReachable f := (mem_sourceReachable_iff f).mpr ⟨s, hs, hsz⟩
    rcases r with a | a
    · cases a with
      | extOut e _ hv =>
        exact Finset.disjoint_left.mp hSrTr hzSr (hout_tr e hv)
    · cases a with
      | extIn _ e hv =>
        simp only [TauCeti.residualCapacity_inr, Pi.zero_apply, sub_zero] at hrpos
        rw [(hzero e hv).1] at hrpos
        omega
  · intro hvTr
    obtain ⟨t, ht, hvt⟩ := (mem_targetReachable_iff f).mp hvTr
    have hne : .vert v ≠ t := fun h ↦ hiso.2.2.1 (vert_mem_lawlerVertSet_iff.mp (h.symm ▸ ht))
    obtain ⟨z, r, hrpos, hzt⟩ := positiveReachable_step_first hvt hne
    have hzTr : z ∈ targetReachable f := (mem_targetReachable_iff f).mpr ⟨t, ht, hzt⟩
    rcases r with a | a
    · cases a with
      | extIn _ e hv =>
        exact Finset.disjoint_left.mp hSrTr (hin_sr e hv) hzTr
    · cases a with
      | extOut e _ hv =>
        simp only [TauCeti.residualCapacity_inr, Pi.zero_apply, sub_zero] at hrpos
        rw [(hzero e hv).2] at hrpos
        omega

end LawlerIsolated

end IsolatedVertices

/-! ### Section 3.3 (`L316-323`): Incremental Subset-Sum DP and Range Merging -/

section SubsetSumDP

variable {V : Type*}

/-- One incremental DP update inserting a new vertex weight `w` into the lookup table of summable
weights (`main.tex:319`). -/
def subsetSumStep (table : Finset ℕ) (w : ℕ) : Finset ℕ :=
  table ∪ table.image (· + w)

/-- Incremental subset-sum DP table over a list of isolated vertices (`main.tex:316-319`). -/
def subsetSumDP (φ : V → ℕ) : List V → Finset ℕ
  | [] => {0}
  | v :: vs => subsetSumStep (subsetSumDP φ vs) (φ v)

/-- Membership characterization of `subsetSumStep`. -/
lemma mem_subsetSumStep_iff {table : Finset ℕ} {w x : ℕ} :
    x ∈ subsetSumStep table w ↔ x ∈ table ∨ ∃ y ∈ table, y + w = x := by
  simp [subsetSumStep]

/-- **Correctness of the incremental subset-sum DP (`main.tex:316-319`)**:
for any duplicate-free list `L` of vertices, `x ∈ subsetSumDP φ L` if and only if `x` is the
weight `setWeight φ K` of some subset `K ⊆ L.toFinset`. -/
theorem mem_subsetSumDP_iff [DecidableEq V] (φ : V → ℕ) {L : List V} (hL : L.Nodup) (x : ℕ) :
    x ∈ subsetSumDP φ L ↔ ∃ K : Finset V, K ⊆ L.toFinset ∧ setWeight φ K = x := by
  induction L generalizing x with
  | nil =>
    simp only [subsetSumDP, Finset.mem_singleton, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, setWeight_empty φ⟩
    · rintro ⟨K, rfl, rfl⟩; exact setWeight_empty φ
  | cons v vs ih =>
    obtain ⟨hv_not_vs, hvs_nodup⟩ := List.nodup_cons.mp hL
    have hv_not_fin : v ∉ vs.toFinset := by simpa using hv_not_vs
    rw [subsetSumDP, mem_subsetSumStep_iff, ih hvs_nodup]
    constructor
    · rintro (⟨K, hK, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨K, hK.trans (by simp), rfl⟩
      · obtain ⟨K, hK, rfl⟩ := (ih hvs_nodup y).mp hy
        have hvK : v ∉ K := fun h ↦ hv_not_fin (hK h)
        refine ⟨insert v K, ?_, ?_⟩
        · simp only [List.toFinset_cons]
          exact Finset.insert_subset_insert v hK
        · rw [setWeight_insert φ hvK, add_comm]
    · rintro ⟨K, hK, rfl⟩
      by_cases hvK : v ∈ K
      · right
        refine ⟨setWeight φ (K.erase v), ?_, ?_⟩
        · rw [ih hvs_nodup]
          refine ⟨K.erase v, fun u hu ↦ ?_, rfl⟩
          have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
          have hu_in := hK (Finset.mem_erase.mp hu).2
          simp only [List.toFinset_cons, Finset.mem_insert] at hu_in
          exact hu_in.resolve_left hu_ne
        · exact setWeight_erase_add φ hvK
      · left
        refine ⟨K, fun u hu ↦ ?_, rfl⟩
        have hu_in := hK hu
        simp only [List.toFinset_cons, Finset.mem_insert] at hu_in
        exact hu_in.resolve_left fun h ↦ hvK (h ▸ hu)

/-- A closed contiguous integer range `[lo, hi]` representing consecutive summable entries in the
DP table (`main.tex:320-323`). -/
@[ext]
structure SummableRange where
  /-- Lower endpoint of the summable range. -/
  lo : ℕ
  /-- Upper endpoint of the summable range. -/
  hi : ℕ
  /-- Well-formedness: `lo ≤ hi`. -/
  le : lo ≤ hi

/-- Membership of `x` in a `SummableRange`. -/
def SummableRange.mem (r : SummableRange) (x : ℕ) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

/-- Characterization of `SummableRange.mem`. -/
lemma SummableRange.mem_iff (r : SummableRange) (x : ℕ) :
    r.mem x ↔ r.lo ≤ x ∧ x ≤ r.hi := by rfl

/-- Membership of `x` in a list of `SummableRange`s. -/
def rangeListMem (rs : List SummableRange) (x : ℕ) : Prop :=
  ∃ r ∈ rs, r.mem x

/-- A list of `SummableRange`s is *canonical* if its intervals are strictly ordered and separated by
a gap of at least one non-summable integer (`r₁.hi + 1 < r₂.lo`), so consecutive ranges are always
merged (`main.tex:320-323`). -/
def IsCanonicalRanges : List SummableRange → Prop
  | [] => True
  | [_] => True
  | r₁ :: r₂ :: rest => r₁.hi + 1 < r₂.lo ∧ IsCanonicalRanges (r₂ :: rest)

/-- The empty list of ranges is canonical. -/
@[simp]
lemma isCanonicalRanges_nil : IsCanonicalRanges [] := trivial

/-- Any singleton list of ranges is canonical. -/
@[simp]
lemma isCanonicalRanges_singleton (r : SummableRange) : IsCanonicalRanges [r] := trivial

/-- Constructor characterization for `IsCanonicalRanges` on lists of length at least 2. -/
lemma isCanonicalRanges_cons_cons (r₁ r₂ : SummableRange) (rest : List SummableRange) :
    IsCanonicalRanges (r₁ :: r₂ :: rest) ↔ r₁.hi + 1 < r₂.lo ∧ IsCanonicalRanges (r₂ :: rest) := by
  rfl

private lemma isCanonicalRanges_tail {r : SummableRange} {rs : List SummableRange}
    (h : IsCanonicalRanges (r :: rs)) : IsCanonicalRanges rs := by
  cases rs with
  | nil => trivial
  | cons _ _ => exact h.2

private lemma isCanonicalRanges_lt_all {r : SummableRange} {rs : List SummableRange}
    (h : IsCanonicalRanges (r :: rs)) :
    ∀ r' ∈ rs, r.hi + 1 < r'.lo := by
  induction rs generalizing r with
  | nil => intro _ hmem; cases hmem
  | cons r₂ rest ih =>
    intro r' hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · have h1 := h.1
      have h2 := ih h.2 r' hmem'
      have hle := r₂.le
      omega

/-- Inserting a newly summable integer `x` into a canonical list of summable ranges, extending or
merging with adjacent ranges at `x - 1` and `x + 1` (`main.tex:322-323`). -/
def insertIntoRanges (x : ℕ) : List SummableRange → List SummableRange
  | [] => [⟨x, x, le_rfl⟩]
  | r :: rest =>
    if h1 : x + 1 < r.lo then
      ⟨x, x, le_rfl⟩ :: r :: rest
    else if h2 : x < r.lo then
      ⟨x, r.hi, by have := r.le; omega⟩ :: rest
    else if h3 : x ≤ r.hi then
      r :: rest
    else if h4 : x = r.hi + 1 then
      match rest with
      | [] => [⟨r.lo, x, by have := r.le; omega⟩]
      | r₂ :: rest₂ =>
        if h5 : x + 1 = r₂.lo then
          ⟨r.lo, r₂.hi, by have := r.le; have := r₂.le; omega⟩ :: rest₂
        else
          ⟨r.lo, x, by have := r.le; omega⟩ :: r₂ :: rest₂
    else
      r :: insertIntoRanges x rest

/-- **Adjacent-range merge rule (`main.tex:322-323`)**: inserting the bridging integer
`x = r₁.hi + 1` when `x + 1 = r₂.lo` merges `r₁` and `r₂` into the single range `[r₁.lo, r₂.hi]`. -/
theorem insertIntoRanges_merge (x : ℕ) (r₁ r₂ : SummableRange) (rest : List SummableRange)
    (h1 : x = r₁.hi + 1) (h2 : x + 1 = r₂.lo) :
    insertIntoRanges x (r₁ :: r₂ :: rest) =
      ⟨r₁.lo, r₂.hi, by have := r₁.le; have := r₂.le; omega⟩ :: rest := by
  have hle1 := r₁.le
  unfold insertIntoRanges
  dsimp only
  split_ifs <;> first | rfl | omega

private lemma insertIntoRanges_head_lo (x : ℕ) (rs : List SummableRange)
    {r' : SummableRange} {rest' : List SummableRange}
    (heq : insertIntoRanges x rs = r' :: rest') :
    (rs = [] ∧ r'.lo = x) ∨
      ∃ r₀ rest₀, rs = r₀ :: rest₀ ∧ min x r₀.lo ≤ r'.lo := by
  cases rs with
  | nil =>
    simp only [insertIntoRanges, List.cons.injEq] at heq
    left
    exact ⟨rfl, by rw [← heq.1]⟩
  | cons r₀ rest₀ =>
    right
    refine ⟨r₀, rest₀, rfl, ?_⟩
    simp only [insertIntoRanges] at heq
    split_ifs at heq with h1 h2 h3 h4
    · cases heq; exact min_le_left _ _
    · cases heq; exact min_le_left _ _
    · cases heq; exact min_le_right _ _
    · cases rest₀ with
      | nil => cases heq; exact min_le_right _ _
      | cons r₂ rest₂ =>
        dsimp only at heq
        split_ifs at heq with h5 <;> (cases heq; exact min_le_right _ _)
    · cases heq; exact min_le_right _ _

/-- **Range-merging invariant (`main.tex:322-323`)**: inserting `x` preserves canonicity (disjoint,
sorted, non-adjacent intervals). -/
theorem isCanonicalRanges_insertIntoRanges (x : ℕ) {rs : List SummableRange}
    (hcan : IsCanonicalRanges rs) :
    IsCanonicalRanges (insertIntoRanges x rs) := by
  induction rs with
  | nil => trivial
  | cons r rest ih =>
    simp only [insertIntoRanges]
    split_ifs with h1 h2 h3 h4
    · exact ⟨h1, hcan⟩
    · cases rest with
      | nil => trivial
      | cons r₂ rest₂ => exact ⟨hcan.1, hcan.2⟩
    · exact hcan
    · cases rest with
      | nil => trivial
      | cons r₂ rest₂ =>
        dsimp only
        split_ifs with h5
        · cases rest₂ with
          | nil => trivial
          | cons r₃ rest₃ => exact ⟨hcan.2.1, hcan.2.2⟩
        · have hgap : r.hi + 1 < r₂.lo := hcan.1
          exact ⟨by dsimp only; omega, hcan.2⟩
    · have hrec := ih (isCanonicalRanges_tail hcan)
      cases hEq : insertIntoRanges x rest with
      | nil => trivial
      | cons r' rest' =>
        rw [hEq] at hrec
        refine ⟨?_, hrec⟩
        rcases insertIntoRanges_head_lo x rest hEq with ⟨rfl, hlo⟩ | ⟨r₂, rest₂, rfl, hlo⟩
        · omega
        · have hgap : r.hi + 1 < r₂.lo := hcan.1
          omega

/-- **Exact set preservation under range-merging insertion (`main.tex:322-323`)**:
`insertIntoRanges x rs` represents the exact union `{x} ∪ rs`. -/
theorem rangeListMem_insertIntoRanges_iff (x : ℕ) {rs : List SummableRange}
    (hcan : IsCanonicalRanges rs) (y : ℕ) :
    rangeListMem (insertIntoRanges x rs) y ↔ y = x ∨ rangeListMem rs y := by
  induction rs with
  | nil =>
    simp [insertIntoRanges, rangeListMem, SummableRange.mem]
    omega
  | cons r rest ih =>
    simp only [insertIntoRanges]
    split_ifs with h1 h2 h3 h4
    · simp only [rangeListMem, List.mem_cons, exists_eq_or_imp, SummableRange.mem]
      constructor
      · rintro (⟨hlo, hhi⟩ | h)
        · left; omega
        · right; exact h
      · rintro (rfl | h)
        · left; exact ⟨le_rfl, le_rfl⟩
        · right; exact h
    · have hrlo : r.lo = x + 1 := by omega
      simp only [rangeListMem, List.mem_cons, exists_eq_or_imp, SummableRange.mem]
      constructor
      · rintro (⟨hlo, hhi⟩ | h)
        · by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr (Or.inl ⟨by omega, hhi⟩)
        · exact Or.inr (Or.inr h)
      · rintro (rfl | ⟨hlo, hhi⟩ | h)
        · exact Or.inl ⟨le_rfl, by have := r.le; omega⟩
        · exact Or.inl ⟨by omega, hhi⟩
        · exact Or.inr h
    · simp only [rangeListMem, List.mem_cons, exists_eq_or_imp, SummableRange.mem]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl ⟨by omega, h3⟩
        · exact h
    · cases rest with
      | nil =>
        simp only [rangeListMem, List.mem_singleton, exists_eq_left, SummableRange.mem]
        constructor
        · rintro ⟨hlo, hhi⟩
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hlo, by omega⟩
        · rintro (rfl | ⟨hlo, hhi⟩)
          · exact ⟨by have := r.le; omega, le_rfl⟩
          · exact ⟨hlo, by omega⟩
      | cons r₂ rest₂ =>
        dsimp only
        split_ifs with h5
        · simp only [rangeListMem, List.mem_cons, exists_eq_or_imp, SummableRange.mem]
          constructor
          · rintro (⟨hlo, hhi⟩ | h)
            · by_cases hyr : y ≤ r.hi
              · exact Or.inr (Or.inl ⟨hlo, hyr⟩)
              · by_cases hyx : y = x
                · exact Or.inl hyx
                · exact Or.inr (Or.inr (Or.inl ⟨by omega, hhi⟩))
            · exact Or.inr (Or.inr (Or.inr h))
          · rintro (rfl | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | h)
            · exact Or.inl ⟨by have := r.le; omega, by have := r₂.le; omega⟩
            · exact Or.inl ⟨hlo, by have := r₂.le; omega⟩
            · exact Or.inl ⟨by have := r.le; omega, hhi⟩
            · exact Or.inr h
        · simp only [rangeListMem, List.mem_cons, exists_eq_or_imp, SummableRange.mem]
          constructor
          · rintro (⟨hlo, hhi⟩ | h)
            · by_cases hyx : y = x
              · exact Or.inl hyx
              · exact Or.inr (Or.inl ⟨hlo, by omega⟩)
            · exact Or.inr (Or.inr h)
          · rintro (rfl | ⟨hlo, hhi⟩ | h)
            · exact Or.inl ⟨by have := r.le; omega, le_rfl⟩
            · exact Or.inl ⟨hlo, by omega⟩
            · exact Or.inr h
    · have hrec := ih (isCanonicalRanges_tail hcan)
      simp only [rangeListMem, List.mem_cons, exists_eq_or_imp] at hrec ⊢
      rw [hrec]
      tauto

/-- **Constant-time per-range balance check (`main.tex:321`)**: a contiguous range `[lo, hi]`
contains an integer in `[A, B]` (with `A ≤ B`) if and only if `lo ≤ B` and `A ≤ hi`. -/
theorem range_intersects_Icc_iff (r : SummableRange) {A B : ℕ} (hAB : A ≤ B) :
    (∃ x : ℕ, r.mem x ∧ A ≤ x ∧ x ≤ B) ↔ r.lo ≤ B ∧ A ≤ r.hi := by
  constructor
  · rintro ⟨x, ⟨hlo, hhi⟩, hA, hB⟩
    exact ⟨hlo.trans hB, hA.trans hhi⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max r.lo A, ⟨le_max_left _ _, ?_⟩, le_max_right _ _, ?_⟩
    · exact max_le r.le h2
    · exact max_le h1 hAB

end SubsetSumDP

end Papers.arxiv_2003_12110
