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

public import Papers.arxiv_2012_08147.CompetitionGraph
public import Papers.arxiv_2012_08147.DirectedCyclePumping

/-!
# Multipartite Tournaments with Sinks and Directed Cycles (Section 3)

This module completes Section 3 of `arXiv:2012.08147v1` (Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun
Yoon, *On competition indices and periods of multipartite tournaments*):

1. **Nonemptiness of all step competition graphs**:
   `stepCompetitionGraph_ne_bot_of_isSink_of_not_isAcyclic` shows that if a multipartite
   tournament `D` has a sink and a directed cycle, then `stepCompetitionGraph D m ≠ ⊥` for every
   `m ≥ 1`.
2. **Vertex dichotomy**:
   `IsVertexTypeOne`, `IsVertexTypeTwo`, and
   `isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer` prove that every vertex
   `w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i` in a finite multipartite tournament with a directed
   cycle is of Type 1 or Type 2.
3. **Competition-period bound `cperiod D ≤ 3`**:
   `cperiod_le_two_of_forall_isVertexTypeTwo`,
   `cperiod_le_three_of_exists_isSink_of_not_isAcyclic`,
   `cperiod_le_two_of_card_parts_le_two_of_not_isAcyclic`, and
   `cperiod_le_two_of_isBipartiteTournament_of_not_isAcyclic`.
4. **Non-vacuity / intended-domain witnesses**:
   concrete finite multipartite tournaments with a sink and a directed cycle realizing
   `cperiod D = 3` (`exists_multipartite_isSink_not_isAcyclic_cperiod_eq_three` on `Fin 4`),
   `cperiod D = 2` (`exists_bipartite_isSink_not_isAcyclic_cperiod_eq_two` on `Fin 5`), and
   the mixed Type 1 + Type 2 regime `cperiod D = 1`
   (`exists_multipartite_both_vertexTypes_cperiod_eq_one` on `Fin 6`).

## Main declarations

- `Papers.arxiv_2012_08147.stepCompetitionGraph_ne_bot_of_isSink_of_not_isAcyclic`
- `Papers.arxiv_2012_08147.IsVertexTypeOne`, `Papers.arxiv_2012_08147.IsVertexTypeTwo`
- `Papers.arxiv_2012_08147.isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer`
- `Papers.arxiv_2012_08147.cperiod_le_two_of_forall_isVertexTypeTwo`
- `Papers.arxiv_2012_08147.cperiod_le_three_of_exists_isSink_of_not_isAcyclic`
- `Papers.arxiv_2012_08147.cperiod_le_two_of_card_parts_le_two_of_not_isAcyclic`
- `Papers.arxiv_2012_08147.cperiod_le_two_of_isBipartiteTournament_of_not_isAcyclic`
- `Papers.arxiv_2012_08147.exists_multipartite_isSink_not_isAcyclic_cperiod_eq_three`
- `Papers.arxiv_2012_08147.exists_bipartite_isSink_not_isAcyclic_cperiod_eq_two`
- `Papers.arxiv_2012_08147.exists_multipartite_both_vertexTypes_cperiod_eq_one`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 3:
  -  (lines 441–455):
    `stepCompetitionGraph_ne_bot_of_isSink_of_not_isAcyclic`.
  -  (lines 750–797):
    `isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer`.
  - Lines 799–802: `IsVertexTypeOne`, `IsVertexTypeTwo`.
  -  (lines 804–873):
    `cperiod_le_three_of_exists_isSink_of_not_isAcyclic`,
    `cperiod_le_two_of_card_parts_le_two_of_not_isAcyclic`,
    `cperiod_le_two_of_isBipartiteTournament_of_not_isAcyclic`.

## Source discrepancy

None.
-/

@[expose] public section

open Function Relation

namespace Papers.arxiv_2012_08147

/-! ### Nonemptiness of Step Competition Graphs -/

section Nonemptiness

variable {V : Type*}

private lemma three_le_of_indexedCycle_of_isOriented {D : Digraph V} (hor : D.IsOriented) {t : ℕ}
    (ht : 0 < t) (C : D.IndexedCycle t) : 3 ≤ t := by
  have h2 : 2 ≤ t := hor.isLoopless.two_le_of_indexedCycle ht C
  by_contra hlt
  have ht2 : t = 2 := by omega
  subst ht2
  exact hor.not_adj_symm (C.adj_step 0) (C.adj_step 1)

private lemma exists_indexedCycle_of_not_isAcyclic {D : Digraph V} (hor : D.IsOriented)
    (hcyc : ¬ D.IsAcyclic) :
    ∃ t : ℕ, 3 ≤ t ∧ Nonempty (D.IndexedCycle t) := by
  rw [Digraph.isAcyclic_iff_not_exists_isCycle] at hcyc
  push Not at hcyc
  obtain ⟨v, c, hc⟩ := hcyc
  have hpos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  obtain ⟨C⟩ := (Digraph.exists_isCycle_length_eq_iff_nonempty_indexedCycle hpos).mp ⟨v, c, hc, rfl⟩
  exact ⟨c.length, three_le_of_indexedCycle_of_isOriented hor hpos C, ⟨C⟩⟩

private lemma indexedCycle_adj_succ {D : Digraph V} {t : ℕ} (C : D.IndexedCycle t)
    {a b : ℕ} (ha : a < t) (hb : b < t) (hab : (a + 1) % t = b) :
    D.Adj (C.vertex ⟨a, ha⟩) (C.vertex ⟨b, hb⟩) := by
  have hstep := C.adj_step ⟨a, ha⟩
  rwa [show (⟨(a + 1) % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = ⟨b, hb⟩ from Fin.ext hab] at hstep

private def finPredIter {t : ℕ} (ht : 0 < t) : ℕ → Fin t → Fin t
  | 0, i => i
  | k + 1, i => finPredIter ht k ⟨(i.val + (t - 1)) % t, Nat.mod_lt _ ht⟩

private lemma finPredIter_injective {t : ℕ} (ht : 0 < t) (k : ℕ) :
    Injective (finPredIter ht k) := by
  induction k with
  | zero => exact injective_id
  | succ k ih =>
    refine ih.comp fun i j hij ↦ ?_
    have hval : (i.val + (t - 1)) % t = (j.val + (t - 1)) % t := congrArg Fin.val hij
    have h1 := congrArg (fun x ↦ (x + 1) % t) hval
    rw [Nat.mod_add_mod, Nat.mod_add_mod,
      show i.val + (t - 1) + 1 = i.val + t by omega,
      show j.val + (t - 1) + 1 = j.val + t by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
    exact Fin.ext h1

private lemma isStepPrey_finPredIter {D : Digraph V} {t : ℕ} (ht : 0 < t)
    (C : D.IndexedCycle t) (k : ℕ) (i : Fin t) :
    IsStepPrey D k (C.vertex (finPredIter ht k i)) (C.vertex i) := by
  induction k generalizing i with
  | zero => simp [finPredIter]
  | succ k ih =>
    rw [isStepPrey_succ_right_iff]
    let prev : Fin t := ⟨(i.val + (t - 1)) % t, Nat.mod_lt _ ht⟩
    refine ⟨C.vertex prev, ih prev, indexedCycle_adj_succ C prev.isLt i.isLt ?_⟩
    dsimp [prev]
    rw [Nat.mod_add_mod, show i.val + (t - 1) + 1 = i.val + t by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Nonemptiness of step competition graphs: if a multipartite tournament `D` has a sink and is
not acyclic, then `stepCompetitionGraph D m ≠ ⊥` for every positive integer `m ≥ 1`. -/
theorem stepCompetitionGraph_ne_bot_of_isSink_of_not_isAcyclic {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hsink : ∃ x : V, D.IsSink x)
    (hcyc : ¬ D.IsAcyclic) {m : ℕ} (hm : 1 ≤ m) :
    stepCompetitionGraph D m ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hsink
  obtain ⟨t, ht3, ⟨C⟩⟩ := exists_indexedCycle_of_not_isAcyclic hmp.isOriented hcyc
  have ht0 : 0 < t := by omega
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  let ilast : Fin t := ⟨t - 1, by omega⟩
  have h01 : part (C.vertex i0) ≠ part (C.vertex i1) :=
    hmp.ne_part_of_adj (indexedCycle_adj_succ C (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)))
  have hlast0 : part (C.vertex ilast) ≠ part (C.vertex i0) :=
    hmp.ne_part_of_adj (indexedCycle_adj_succ C (by omega) (by omega)
      (by rw [show t - 1 + 1 = t by omega, Nat.mod_self]))
  have hex2 : ∃ a b : Fin t, a ≠ b ∧ part (C.vertex a) ≠ part x ∧ part (C.vertex b) ≠ part x := by
    by_cases hx0 : part (C.vertex i0) = part x
    · refine ⟨i1, ilast, ?_, fun h1 ↦ h01 (hx0.trans h1.symm),
        fun hl ↦ hlast0 (hl.trans hx0.symm)⟩
      intro heq
      have hval : (1 : ℕ) = t - 1 := congrArg Fin.val heq
      omega
    · by_cases hx1 : part (C.vertex i1) = part x
      · let i2 : Fin t := ⟨2, by omega⟩
        have h12 : part (C.vertex i1) ≠ part (C.vertex i2) :=
          hmp.ne_part_of_adj (indexedCycle_adj_succ C (by omega) (by omega)
            (Nat.mod_eq_of_lt (by omega)))
        exact ⟨i0, i2, fun heq ↦ by have := congrArg Fin.val heq; dsimp [i0, i2] at this; omega,
          hx0, fun h2 ↦ h12 (hx1.trans h2.symm)⟩
      · exact ⟨i0, i1, fun heq ↦ by have := congrArg Fin.val heq; dsimp [i0, i1] at this; omega,
          hx0, hx1⟩
  obtain ⟨a, b, hab, hpa, hpb⟩ := hex2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  let ua := C.vertex (finPredIter ht0 k a)
  let ub := C.vertex (finPredIter ht0 k b)
  have huab : ua ≠ ub := fun heq ↦ hab (finPredIter_injective ht0 k (C.injective heq))
  have hadja : D.Adj (C.vertex a) x := (hmp.isSink_iff_forall_adj.mp hx) (C.vertex a) hpa
  have hadjb : D.Adj (C.vertex b) x := (hmp.isSink_iff_forall_adj.mp hx) (C.vertex b) hpb
  have hadj_comp : (stepCompetitionGraph D (k + 1)).Adj ua ub :=
    ⟨huab, x, isStepPrey_succ_right_iff.mpr ⟨C.vertex a, isStepPrey_finPredIter ht0 C k a, hadja⟩,
      isStepPrey_succ_right_iff.mpr ⟨C.vertex b, isStepPrey_finPredIter ht0 C k b, hadjb⟩⟩
  intro hbot
  rw [hbot] at hadj_comp
  exact hadj_comp

end Nonemptiness

/-! ### Vertex Type Dichotomy -/

section VertexTypes

variable {V : Type*}

/-- A vertex `w` in a finite digraph `D` is of *Type 1* if `w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer
i`
and for every `u ∈ D.sinkStageVerts D.sinkElimIndex`, there exists a `(u, w)`-directed walk of
Type 1 in `D`. -/
def IsVertexTypeOne [Finite V] (D : Digraph V) (w : V) : Prop :=
  (w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) ∧
    ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
      ∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeOne D p

/-- Definitional unfolding of `IsVertexTypeOne`. -/
lemma isVertexTypeOne_def [Finite V] (D : Digraph V) (w : V) :
    IsVertexTypeOne D w =
      ((w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) ∧
        ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
          ∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeOne D p) :=
  rfl

/-- A vertex `w` in a finite digraph `D` is of *Type 2* if `w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer
i`
and for every `u ∈ D.sinkStageVerts D.sinkElimIndex`, there exists a `(u, w)`-directed walk of
Type 2 in `D`. -/
def IsVertexTypeTwo [Finite V] (D : Digraph V) (w : V) : Prop :=
  (w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) ∧
    ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
      ∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeTwo D p

/-- Definitional unfolding of `IsVertexTypeTwo`. -/
lemma isVertexTypeTwo_def [Finite V] (D : Digraph V) (w : V) :
    IsVertexTypeTwo D w =
      ((w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) ∧
        ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
          ∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeTwo D p) :=
  rfl

private lemma exists_arrowWalk_in_stage_of_sinkLayer_eq_empty {D : Digraph V} {k : ℕ}
    (hempty : D.sinkLayer k = ∅) :
    ∀ (m : ℕ) {u : V}, u ∈ D.sinkStageVerts k →
      ∃ v ∈ D.sinkStageVerts k, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = m
  | 0, u, hu => ⟨u, hu, TauCeti.ArrowWalk.nil u, rfl⟩
  | m + 1, u, hu => by
    have hnot : u ∉ D.sinkLayer k := by rw [hempty]; exact Set.notMem_empty u
    rw [Digraph.mem_sinkLayer_iff] at hnot
    push Not at hnot
    obtain ⟨u', hu', hadj⟩ := hnot hu
    obtain ⟨v, hv, p, hp⟩ := exists_arrowWalk_in_stage_of_sinkLayer_eq_empty hempty m hu'
    refine ⟨v, hv, TauCeti.ArrowWalk.comp ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩) p, ?_⟩
    rw [arrowWalk_length_comp, hp]
    change 1 + m = m + 1; omega

/-- **Vertex dichotomy theorem**: in a finite multipartite tournament `D` with a directed cycle
(`¬ D.IsAcyclic`), every vertex `w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i` is either of Type 1
(`IsVertexTypeOne D w`) or of Type 2 (`IsVertexTypeTwo D w`). -/
theorem isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer [Finite V] {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hcyc : ¬ D.IsAcyclic)
    {w : V} (hw : w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) :
    IsVertexTypeOne D w ∨ IsVertexTypeTwo D w := by
  classical
  obtain ⟨i_w, -, hwi⟩ := Set.mem_iUnion₂.mp hw
  have hempty : D.sinkLayer D.sinkElimIndex = ∅ :=
    D.sinkElimIndex_spec.resolve_left
      (Digraph.sinkLayer_ne_sinkStageVerts_of_not_isAcyclic hcyc D.sinkElimIndex)
  have hstar : ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
      (∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeOne D p) ∨
      (∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeTwo D p) := by
    intro u hu
    obtain ⟨v_end, -, Qu, hQu_len⟩ :=
      exists_arrowWalk_in_stage_of_sinkLayer_eq_empty hempty (Set.univ : Set V).ncard hu
    rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp hQu_len.symm.le with ht1 | ht2
    · obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hc01, hc12, hc20, -⟩ := ht1
      have hp01 : part c₀ ≠ part c₁ := hmp.ne_part_of_adj hc01
      by_cases hwc0 : part c₀ ≠ part w
      · have hadj := adj_of_three_cycle_of_mem_sinkLayer hmp hc01 hc12 hc20 hwi (.inl rfl) hwc0
        obtain ⟨u_to_c, _, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v_end Qu c₀ hc₀
        let c₃ := cycle3Walk hc01 hc12 hc20
        obtain ⟨mc0, mc1, mc2⟩ := cycle3Walk_mem hc01 hc12 hc20
        let p : TauCeti.ArrowWalk D.AdjHom u w :=
          TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp u_to_c c₃) ⟨hadj⟩
        have hin : ∀ {x : V}, x ∈ c₃.vertices → x ∈ p.vertices := fun hx ↦
          mem_cons_left _ ⟨hadj⟩ (mem_comp_right u_to_c c₃ hx)
        exact .inl ⟨p, (isWalkTypeOne_iff_of_isOriented hmp.isOriented).mpr
          ⟨c₀, hin mc0, c₁, hin mc1, c₂, hin mc2, hc01, hc12, hc20⟩⟩
      · push Not at hwc0
        have hadj := adj_of_three_cycle_of_mem_sinkLayer hmp hc01 hc12 hc20 hwi
          (.inr (.inl rfl)) (hwc0 ▸ hp01.symm)
        obtain ⟨u_to_c, _, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v_end Qu c₁ hc₁
        let c₃ := cycle3Walk hc12 hc20 hc01
        obtain ⟨mc1, mc2, mc0⟩ := cycle3Walk_mem hc12 hc20 hc01
        let p : TauCeti.ArrowWalk D.AdjHom u w :=
          TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp u_to_c c₃) ⟨hadj⟩
        have hin : ∀ {x : V}, x ∈ c₃.vertices → x ∈ p.vertices := fun hx ↦
          mem_cons_left _ ⟨hadj⟩ (mem_comp_right u_to_c c₃ hx)
        exact .inl ⟨p, (isWalkTypeOne_iff_of_isOriented hmp.isOriented).mpr
          ⟨c₀, hin mc0, c₁, hin mc1, c₂, hin mc2, hc01, hc12, hc20⟩⟩
    · obtain ⟨h₀, hh₀, h₁, hh₁, h₂, -, h₃, -, h4⟩ := ht2
      obtain ⟨-, -, hh01, hh12, hh23, hh30, -, -⟩ :=
        (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
      have hp01 : part h₀ ≠ part h₁ := hmp.ne_part_of_adj hh01
      by_cases hwh0 : part h₀ ≠ part w
      · have hadj := adj_of_four_cycle_of_mem_sinkLayer hmp hh01 hh12 hh23 hh30 hwi (.inl rfl) hwh0
        obtain ⟨u_to_h, _, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v_end Qu h₀ hh₀
        let c₄ := cycle4Walk hh01 hh12 hh23 hh30
        obtain ⟨mh0, mh1, mh2, mh3⟩ := cycle4Walk_mem hh01 hh12 hh23 hh30
        let p : TauCeti.ArrowWalk D.AdjHom u w :=
          TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp u_to_h c₄) ⟨hadj⟩
        have hin : ∀ {x : V}, x ∈ c₄.vertices → x ∈ p.vertices := fun hx ↦
          mem_cons_left _ ⟨hadj⟩ (mem_comp_right u_to_h c₄ hx)
        exact .inr ⟨p, ⟨h₀, hin mh0, h₁, hin mh1, h₂, hin mh2, h₃, hin mh3, h4⟩⟩
      · push Not at hwh0
        have hadj := adj_of_four_cycle_of_mem_sinkLayer hmp hh01 hh12 hh23 hh30 hwi
          (.inr (.inl rfl)) (hwh0 ▸ hp01.symm)
        obtain ⟨u_to_h, _, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u v_end Qu h₁ hh₁
        let c₄ := cycle4Walk hh12 hh23 hh30 hh01
        obtain ⟨mh1, mh2, mh3, mh0⟩ := cycle4Walk_mem hh12 hh23 hh30 hh01
        let p : TauCeti.ArrowWalk D.AdjHom u w :=
          TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp u_to_h c₄) ⟨hadj⟩
        have hin : ∀ {x : V}, x ∈ c₄.vertices → x ∈ p.vertices := fun hx ↦
          mem_cons_left _ ⟨hadj⟩ (mem_comp_right u_to_h c₄ hx)
        exact .inr ⟨p, ⟨h₀, hin mh0, h₁, hin mh1, h₂, hin mh2, h₃, hin mh3, h4⟩⟩
  by_cases hall1 : ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
      ∃ p : TauCeti.ArrowWalk D.AdjHom u w, IsWalkTypeOne D p
  · exact .inl ⟨hw, hall1⟩
  · push Not at hall1
    obtain ⟨v, hv_stage, hno1_v⟩ := hall1
    obtain ⟨Zv, hZv2⟩ := (hstar v hv_stage).resolve_left fun ⟨p, hp⟩ ↦ hno1_v p hp
    obtain ⟨h₀, hh₀, h₁, -, h₂, -, h₃, -, h4⟩ := hZv2
    obtain ⟨-, -, hh01, hh12, hh23, hh30, -, -⟩ :=
      (isFourHole_iff_of_isMultipartiteTournament hmp).mp h4
    refine .inr ⟨hw, fun u hu_stage ↦ ?_⟩
    rcases hstar u hu_stage with ⟨Zu, hZu1⟩ | ⟨Zu, hZu2⟩
    · obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hc01, hc12, hc20, -⟩ := hZu1
      obtain ⟨x, b, d, hx_which, hxb, hbd, hdx, hx0, _⟩ :=
        exists_mem_three_cycle_not_in_two_parts hmp hc01 hc12 hc20 (part h₀) (part h₁)
      have hx_mem : x ∈ Zu.vertices := by rcases hx_which with rfl | rfl | rfl <;> assumption
      rcases hmp.adj_or_adj_of_ne_part hx0 with hxh0 | hh0x
      · obtain ⟨u_to_x, _, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u w Zu x hx_mem
        obtain ⟨_, h0_to_w, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v w Zv h₀ hh₀
        let c₄ := cycle4Walk hh01 hh12 hh23 hh30
        obtain ⟨mh0, mh1, mh2, mh3⟩ := cycle4Walk_mem hh01 hh12 hh23 hh30
        let u_to_h : TauCeti.ArrowWalk D.AdjHom u h₀ := TauCeti.ArrowWalk.cons u_to_x ⟨hxh0⟩
        let p : TauCeti.ArrowWalk D.AdjHom u w :=
          TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp u_to_h c₄) h0_to_w
        have hin : ∀ {z : V}, z ∈ c₄.vertices → z ∈ p.vertices := fun hz ↦
          mem_comp_left _ h0_to_w (mem_comp_right u_to_h c₄ hz)
        exact ⟨p, ⟨h₀, hin mh0, h₁, hin mh1, h₂, hin mh2, h₃, hin mh3, h4⟩⟩
      · exfalso
        obtain ⟨v_to_h, _, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v w Zv h₀ hh₀
        obtain ⟨_, x_to_w, _⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u w Zu x hx_mem
        let c₃ := cycle3Walk hxb hbd hdx
        obtain ⟨mcx, mcb, mcd⟩ := cycle3Walk_mem hxb hbd hdx
        let v_to_x : TauCeti.ArrowWalk D.AdjHom v x := TauCeti.ArrowWalk.cons v_to_h ⟨hh0x⟩
        let p_bad : TauCeti.ArrowWalk D.AdjHom v w :=
          TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.comp v_to_x c₃) x_to_w
        have hin : ∀ {z : V}, z ∈ c₃.vertices → z ∈ p_bad.vertices := fun hz ↦
          mem_comp_left _ x_to_w (mem_comp_right v_to_x c₃ hz)
        exact hno1_v p_bad ((isWalkTypeOne_iff_of_isOriented hmp.isOriented).mpr
          ⟨x, hin mcx, b, hin mcb, d, hin mcd, hxb, hbd, hdx⟩)
    · exact ⟨Zu, hZu2⟩

end VertexTypes

/-! ### Competition Period Bounds -/

section CompetitionPeriodBounds

variable {V : Type*}

private lemma not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer [Finite V] {D : Digraph V}
    {m : ℕ} (hm : D.sinkElimIndex ≤ m) {u v : V}
    (hu : u ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) :
    ¬ (stepCompetitionGraph D m).Adj u v := by
  rintro ⟨-, w, ⟨p, rfl⟩, -⟩
  obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.mp hu
  have hle := Digraph.arrowWalk_length_le_of_mem_sinkLayer hui p
  omega

private lemma stepCompetitionGraph_adj_of_mem_stage_common_prey {D : Digraph V} {k : ℕ}
    (hempty : D.sinkLayer k = ∅) {u₁ u₂ w : V} (hu₁2 : u₁ ≠ u₂)
    (hw : w ∈ D.sinkStageVerts k) {ℓ : ℕ}
    (Z₁ : TauCeti.ArrowWalk D.AdjHom u₁ w) (hZ₁ : Z₁.length = ℓ)
    (Z₂ : TauCeti.ArrowWalk D.AdjHom u₂ w) (hZ₂ : Z₂.length = ℓ)
    {m : ℕ} (hm : ℓ ≤ m) :
    (stepCompetitionGraph D m).Adj u₁ u₂ := by
  obtain ⟨w_end, -, p_ext, hp_ext⟩ :=
    exists_arrowWalk_in_stage_of_sinkLayer_eq_empty hempty (m - ℓ) hw
  refine ⟨hu₁2, w_end, ⟨TauCeti.ArrowWalk.comp Z₁ p_ext, ?_⟩,
    ⟨TauCeti.ArrowWalk.comp Z₂ p_ext, ?_⟩⟩
  · rw [arrowWalk_length_comp, hZ₁, hp_ext]; omega
  · rw [arrowWalk_length_comp, hZ₂, hp_ext]; omega

private lemma exists_periodic_or_eventual_adj_of_only_type_one [Finite V] {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hempty : D.sinkLayer D.sinkElimIndex = ∅)
    (honly1 : ∀ w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i, IsVertexTypeOne D w)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ D.sinkStageVerts D.sinkElimIndex)
    (hu₂ : u₂ ∈ D.sinkStageVerts D.sinkElimIndex) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M,
      ((stepCompetitionGraph D m).Adj u₁ u₂ ↔ (stepCompetitionGraph D (m + 3)).Adj u₁ u₂) := by
  classical
  have hprop : ∀ m₀ ≥ (Set.univ : Set V).ncard, (stepCompetitionGraph D m₀).Adj u₁ u₂ →
      ∃ K : ℕ, 1 ≤ K ∧ ∀ t ≥ K, (stepCompetitionGraph D (m₀ + 3 * t)).Adj u₁ u₂ := by
    rintro m₀ hm₀ ⟨hne, w, ⟨Z₁, hZ₁⟩, ⟨Z₂, hZ₂⟩⟩
    rcases (Digraph.biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸
      Set.mem_univ w with hw_sink | hw_stage
    · have hw1 := honly1 w hw_sink
      obtain ⟨Z₃, hZ₃⟩ := hw1.2 u₁ hu₁
      obtain ⟨Z₄, hZ₄⟩ := hw1.2 u₂ hu₂
      rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (hZ₁ ▸ hm₀) with h11 | h12
      · rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (hZ₂ ▸ hm₀) with h21 | h22
        · refine ⟨1, le_rfl, fun t _ ↦ ?_⟩
          obtain ⟨q₁, hq₁⟩ := exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne h11 t
          obtain ⟨q₂, hq₂⟩ := exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne h21 t
          exact ⟨hne, w, ⟨q₁, by rw [hq₁, hZ₁]⟩, ⟨q₂, by rw [hq₂, hZ₂]⟩⟩
        · obtain ⟨N₂, hN₂1, hN₂⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp hZ₄ h22
          refine ⟨N₂ + 1, by omega, fun t ht ↦ ?_⟩
          obtain ⟨q₁, hq₁⟩ := exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne h11 t
          obtain ⟨q₂, hq₂⟩ := hN₂ w hw_sink (m₀ + 3 * t) (by omega)
          exact ⟨hne, w, ⟨q₁, by rw [hq₁, hZ₁]⟩, ⟨q₂, hq₂⟩⟩
      · rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (hZ₂ ▸ hm₀) with h21 | h22
        · obtain ⟨N₁, hN₁1, hN₁⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp hZ₃ h12
          refine ⟨N₁ + 1, by omega, fun t ht ↦ ?_⟩
          obtain ⟨q₁, hq₁⟩ := hN₁ w hw_sink (m₀ + 3 * t) (by omega)
          obtain ⟨q₂, hq₂⟩ := exists_arrowWalk_length_add_three_mul_of_isWalkTypeOne h21 t
          exact ⟨hne, w, ⟨q₁, hq₁⟩, ⟨q₂, by rw [hq₂, hZ₂]⟩⟩
        · obtain ⟨N₁, hN₁1, hN₁⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp hZ₃ h12
          obtain ⟨N₂, hN₂1, hN₂⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp hZ₄ h22
          refine ⟨max N₁ N₂ + 1, by omega, fun t ht ↦ ?_⟩
          have hge1 : N₁ ≤ m₀ + 3 * t := by have := le_max_left N₁ N₂; omega
          have hge2 : N₂ ≤ m₀ + 3 * t := by have := le_max_right N₁ N₂; omega
          obtain ⟨q₁, hq₁⟩ := hN₁ w hw_sink (m₀ + 3 * t) hge1
          obtain ⟨q₂, hq₂⟩ := hN₂ w hw_sink (m₀ + 3 * t) hge2
          exact ⟨hne, w, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    · exact ⟨1, le_rfl, fun t _ ↦
        stepCompetitionGraph_adj_of_mem_stage_common_prey hempty hne hw_stage
          Z₁ hZ₁ Z₂ hZ₂ (by omega)⟩
  have hres : ∀ r < 3, ∃ Mr : ℕ, 1 ≤ Mr ∧ ∀ m ≥ Mr, m % 3 = r →
      ((stepCompetitionGraph D m).Adj u₁ u₂ ↔ (stepCompetitionGraph D (m + 3)).Adj u₁ u₂) := by
    intro r _
    by_cases hex :
        ∃ m₀ ≥ (Set.univ : Set V).ncard, m₀ % 3 = r ∧ (stepCompetitionGraph D m₀).Adj u₁ u₂
    · obtain ⟨m₀, hm₀, hm₀_mod, hadj₀⟩ := hex
      obtain ⟨K, hK1, hK⟩ := hprop m₀ hm₀ hadj₀
      refine ⟨m₀ + 3 * K + 1, by omega, fun m hm hm_mod ↦ ?_⟩
      have ht1 : m = m₀ + 3 * ((m - m₀) / 3) := by omega
      have ht2 : m + 3 = m₀ + 3 * ((m - m₀) / 3 + 1) := by omega
      exact iff_of_true (ht1 ▸ hK ((m - m₀) / 3) (by omega))
        (ht2 ▸ hK ((m - m₀) / 3 + 1) (by omega))
    · push Not at hex
      refine ⟨(Set.univ : Set V).ncard + 1, by omega, fun m hm hm_mod ↦ ?_⟩
      exact iff_of_false (hex m (by omega) hm_mod) (hex (m + 3) (by omega) (by omega))
  obtain ⟨M₀, hM₀1, hM₀⟩ := hres 0 (by decide)
  obtain ⟨M₁, hM₁1, hM₁⟩ := hres 1 (by decide)
  obtain ⟨M₂, hM₂1, hM₂⟩ := hres 2 (by decide)
  refine ⟨max M₀ (max M₁ M₂), by omega, fun m hm ↦ ?_⟩
  have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm12 : max M₁ M₂ ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm12
  have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) hm12
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact hM₀ m hm0 h0
  · exact hM₁ m hm1 h1
  · exact hM₂ m hm2 h2

private lemma exists_periodic_adj_of_only_type_two [Finite V] {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hempty : D.sinkLayer D.sinkElimIndex = ∅)
    (honly2 : ∀ w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i, IsVertexTypeTwo D w)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ D.sinkStageVerts D.sinkElimIndex)
    (hu₂ : u₂ ∈ D.sinkStageVerts D.sinkElimIndex) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M,
      ((stepCompetitionGraph D m).Adj u₁ u₂ ↔ (stepCompetitionGraph D (m + 2)).Adj u₁ u₂) := by
  classical
  have hprop : ∀ m₀ ≥ (Set.univ : Set V).ncard, (stepCompetitionGraph D m₀).Adj u₁ u₂ →
      ∃ K : ℕ, 1 ≤ K ∧ ∀ t ≥ K, (stepCompetitionGraph D (m₀ + 2 * t)).Adj u₁ u₂ := by
    rintro m₀ hm₀ ⟨hne, w, ⟨Z₁, hZ₁⟩, ⟨Z₂, hZ₂⟩⟩
    rcases (Digraph.biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸
      Set.mem_univ w with hw_sink | hw_stage
    · have hw2 := honly2 w hw_sink
      obtain ⟨Z₃, hZ₃⟩ := hw2.2 u₁ hu₁
      obtain ⟨Z₄, hZ₄⟩ := hw2.2 u₂ hu₂
      rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (hZ₁ ▸ hm₀) with h11 | h12
      · rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (hZ₂ ▸ hm₀) with h21 | h22
        · obtain ⟨N₁, hN₁1, hN₁⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp h11 hZ₃
          obtain ⟨N₂, hN₂1, hN₂⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp h21 hZ₄
          refine ⟨max N₁ N₂ + 1, by omega, fun t ht ↦ ?_⟩
          have hge1 : N₁ ≤ m₀ + 2 * t := by have := le_max_left N₁ N₂; omega
          have hge2 : N₂ ≤ m₀ + 2 * t := by have := le_max_right N₁ N₂; omega
          obtain ⟨q₁, hq₁⟩ := hN₁ w hw_sink (m₀ + 2 * t) hge1
          obtain ⟨q₂, hq₂⟩ := hN₂ w hw_sink (m₀ + 2 * t) hge2
          exact ⟨hne, w, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
        · obtain ⟨N₁, hN₁1, hN₁⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp h11 hZ₃
          obtain ⟨N₂, hN₂1, hN₂⟩ :=
            exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo hmp h22 (.inl hw_sink)
          refine ⟨max N₁ N₂ + 1, by omega, fun t ht ↦ ?_⟩
          have hge1 : N₁ ≤ m₀ + 2 * t := by have := le_max_left N₁ N₂; omega
          have hge2 : N₂ ≤ t := by have := le_max_right N₁ N₂; omega
          obtain ⟨q₁, hq₁⟩ := hN₁ w hw_sink (m₀ + 2 * t) hge1
          obtain ⟨q₂, hq₂⟩ := hN₂ t hge2
          exact ⟨hne, w, ⟨q₁, hq₁⟩, ⟨q₂, by rw [hq₂, hZ₂]⟩⟩
      · rcases isWalkTypeOne_or_isWalkTypeTwo_of_length_ge_ncard hmp (hZ₂ ▸ hm₀) with h21 | h22
        · obtain ⟨N₁, hN₁1, hN₁⟩ :=
            exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo hmp h12 (.inl hw_sink)
          obtain ⟨N₂, hN₂1, hN₂⟩ :=
            exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp h21 hZ₄
          refine ⟨max N₁ N₂ + 1, by omega, fun t ht ↦ ?_⟩
          have hge1 : N₁ ≤ t := by have := le_max_left N₁ N₂; omega
          have hge2 : N₂ ≤ m₀ + 2 * t := by have := le_max_right N₁ N₂; omega
          obtain ⟨q₁, hq₁⟩ := hN₁ t hge1
          obtain ⟨q₂, hq₂⟩ := hN₂ w hw_sink (m₀ + 2 * t) hge2
          exact ⟨hne, w, ⟨q₁, by rw [hq₁, hZ₁]⟩, ⟨q₂, hq₂⟩⟩
        · obtain ⟨N₁, hN₁1, hN₁⟩ :=
            exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo hmp h12 (.inl hw_sink)
          obtain ⟨N₂, hN₂1, hN₂⟩ :=
            exists_arrowWalk_length_add_two_mul_of_isWalkTypeTwo hmp h22 (.inl hw_sink)
          refine ⟨max N₁ N₂ + 1, by omega, fun t ht ↦ ?_⟩
          have hge1 : N₁ ≤ t := by have := le_max_left N₁ N₂; omega
          have hge2 : N₂ ≤ t := by have := le_max_right N₁ N₂; omega
          obtain ⟨q₁, hq₁⟩ := hN₁ t hge1
          obtain ⟨q₂, hq₂⟩ := hN₂ t hge2
          exact ⟨hne, w, ⟨q₁, by rw [hq₁, hZ₁]⟩, ⟨q₂, by rw [hq₂, hZ₂]⟩⟩
    · exact ⟨1, le_rfl, fun t _ ↦
        stepCompetitionGraph_adj_of_mem_stage_common_prey hempty hne hw_stage
          Z₁ hZ₁ Z₂ hZ₂ (by omega)⟩
  have hres : ∀ r < 2, ∃ Mr : ℕ, 1 ≤ Mr ∧ ∀ m ≥ Mr, m % 2 = r →
      ((stepCompetitionGraph D m).Adj u₁ u₂ ↔ (stepCompetitionGraph D (m + 2)).Adj u₁ u₂) := by
    intro r _
    by_cases hex :
        ∃ m₀ ≥ (Set.univ : Set V).ncard, m₀ % 2 = r ∧ (stepCompetitionGraph D m₀).Adj u₁ u₂
    · obtain ⟨m₀, hm₀, hm₀_mod, hadj₀⟩ := hex
      obtain ⟨K, hK1, hK⟩ := hprop m₀ hm₀ hadj₀
      refine ⟨m₀ + 2 * K + 1, by omega, fun m hm hm_mod ↦ ?_⟩
      have ht1 : m = m₀ + 2 * ((m - m₀) / 2) := by omega
      have ht2 : m + 2 = m₀ + 2 * ((m - m₀) / 2 + 1) := by omega
      exact iff_of_true (ht1 ▸ hK ((m - m₀) / 2) (by omega))
        (ht2 ▸ hK ((m - m₀) / 2 + 1) (by omega))
    · push Not at hex
      refine ⟨(Set.univ : Set V).ncard + 1, by omega, fun m hm hm_mod ↦ ?_⟩
      exact iff_of_false (hex m (by omega) hm_mod) (hex (m + 2) (by omega) (by omega))
  obtain ⟨M₀, hM₀1, hM₀⟩ := hres 0 (by decide)
  obtain ⟨M₁, hM₁1, hM₁⟩ := hres 1 (by decide)
  refine ⟨max M₀ M₁, by omega, fun m hm ↦ ?_⟩
  have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : M₁ ≤ m := le_trans (le_max_right _ _) hm
  by_cases h0 : m % 2 = 0
  · exact hM₀ m hm0 h0
  · exact hM₁ m hm1 (by omega)

private lemma exists_global_period_of_pairwise_stage [Finite V] {D : Digraph V} {p : ℕ}
    (hpair : ∀ u₁ ∈ D.sinkStageVerts D.sinkElimIndex, ∀ u₂ ∈ D.sinkStageVerts D.sinkElimIndex,
      ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M,
        ((stepCompetitionGraph D m).Adj u₁ u₂ ↔ (stepCompetitionGraph D (m + p)).Adj u₁ u₂)) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ i : ℕ, stepCompetitionGraph D (N + i) = stepCompetitionGraph D (N + p + i) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let M_fn : V × V → ℕ := fun uv ↦
    if huv : uv.1 ∈ D.sinkStageVerts D.sinkElimIndex ∧ uv.2 ∈ D.sinkStageVerts D.sinkElimIndex
    then (hpair uv.1 huv.1 uv.2 huv.2).choose else 1
  let N := max D.sinkElimIndex (Finset.univ.sup M_fn) + 1
  refine ⟨N, by omega, fun i ↦ ?_⟩
  have hm_zeta : D.sinkElimIndex ≤ N + i := by
    have := le_max_left D.sinkElimIndex (Finset.univ.sup M_fn); dsimp [N]; omega
  ext u₁ u₂
  rw [show N + p + i = (N + i) + p by omega]
  rcases (Digraph.biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸
    Set.mem_univ u₁ with hu₁_sink | hu₁_stage
  · exact iff_of_false (not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer hm_zeta hu₁_sink)
      (not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer (by omega) hu₁_sink)
  · rcases (Digraph.biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸
      Set.mem_univ u₂ with hu₂_sink | hu₂_stage
    · exact iff_of_false
        (fun h ↦ not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer hm_zeta hu₂_sink h.symm)
        (fun h ↦ not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer (by omega) hu₂_sink h.symm)
    · have hle : M_fn (u₁, u₂) ≤ Finset.univ.sup M_fn := Finset.le_sup (Finset.mem_univ (u₁, u₂))
      have hM : M_fn (u₁, u₂) = (hpair u₁ hu₁_stage u₂ hu₂_stage).choose :=
        dite_eq_left ⟨hu₁_stage, hu₂_stage⟩
      have hsup : Finset.univ.sup M_fn ≤ N + i := by
        have := le_max_right D.sinkElimIndex (Finset.univ.sup M_fn); dsimp [N]; omega
      exact (hpair u₁ hu₁_stage u₂ hu₂_stage).choose_spec.2 (N + i) (by omega)

private lemma cperiod_eq_one_of_exists_isVertexTypeOne_of_exists_isVertexTypeTwo [Finite V]
    {ι : Type*} {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    {v₀ : V} (hv₀ : v₀ ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i)
    (h1 : ∃ w₁, IsVertexTypeOne D w₁) (h2 : ∃ w₂, IsVertexTypeTwo D w₂) :
    cperiod D = 1 := by
  classical
  obtain ⟨w₁, hw₁⟩ := h1
  obtain ⟨w₂, hw₂⟩ := h2
  have hper_u : ∀ u ∈ D.sinkStageVerts D.sinkElimIndex,
      ∃ Nu : ℕ, 1 ≤ Nu ∧ ∀ ℓ ≥ Nu, ∃ q : TauCeti.ArrowWalk D.AdjHom u v₀, q.length = ℓ := by
    intro u hu
    obtain ⟨Q₁, hQ₁⟩ := hw₁.2 u hu
    obtain ⟨Q₂, hQ₂⟩ := hw₂.2 u hu
    obtain ⟨Nu, hNu1, hNu⟩ :=
      exists_uniform_arrowWalk_length_of_isWalkTypeOne_and_isWalkTypeTwo hmp hQ₁ hQ₂
    exact ⟨Nu, hNu1, hNu v₀ hv₀⟩
  have _ : Fintype V := Fintype.ofFinite V
  let f : V → ℕ := fun u ↦
    if hu : u ∈ D.sinkStageVerts D.sinkElimIndex then (hper_u u hu).choose else 1
  let N := max D.sinkElimIndex (Finset.univ.sup f) + 1
  refine cperiod_eq_one_of_eventually_const (M := N)
    (G := cliqueOn (D.sinkStageVerts D.sinkElimIndex)) fun m hm ↦ ?_
  have hm_zeta : D.sinkElimIndex ≤ m := by
    have := le_max_left D.sinkElimIndex (Finset.univ.sup f); dsimp [N] at hm; omega
  ext u₁ u₂
  rcases (Digraph.biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸
    Set.mem_univ u₁ with hu₁_sink | hu₁_stage
  · have hnot_stage : u₁ ∉ D.sinkStageVerts D.sinkElimIndex := by
      rw [Digraph.sinkStageVerts_eq_compl_iUnion]; exact fun h ↦ h hu₁_sink
    refine iff_of_false (not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer hm_zeta hu₁_sink) ?_
    rintro ⟨-, h1, -⟩; exact hnot_stage h1
  · rcases (Digraph.biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸
      Set.mem_univ u₂ with hu₂_sink | hu₂_stage
    · have hnot_stage : u₂ ∉ D.sinkStageVerts D.sinkElimIndex := by
        rw [Digraph.sinkStageVerts_eq_compl_iUnion]; exact fun h ↦ h hu₂_sink
      refine iff_of_false
        (fun h ↦ not_stepCompetitionGraph_adj_of_mem_biUnion_sinkLayer hm_zeta hu₂_sink h.symm) ?_
      rintro ⟨-, -, h2⟩; exact hnot_stage h2
    · by_cases hne : u₁ = u₂
      · subst hne
        exact iff_of_false ((stepCompetitionGraph D m).loopless.irrefl u₁)
          ((cliqueOn (D.sinkStageVerts D.sinkElimIndex)).loopless.irrefl u₁)
      · refine iff_of_true ?_ ⟨hne, hu₁_stage, hu₂_stage⟩
        have hsup : Finset.univ.sup f ≤ m := by
          have := le_max_right D.sinkElimIndex (Finset.univ.sup f); dsimp [N] at hm; omega
        have h1le : (hper_u u₁ hu₁_stage).choose ≤ m := by
          have hle := Finset.le_sup (f := f) (Finset.mem_univ u₁)
          have hfeq : f u₁ = (hper_u u₁ hu₁_stage).choose := dite_eq_left hu₁_stage
          omega
        have h2le : (hper_u u₂ hu₂_stage).choose ≤ m := by
          have hle := Finset.le_sup (f := f) (Finset.mem_univ u₂)
          have hfeq : f u₂ = (hper_u u₂ hu₂_stage).choose := dite_eq_left hu₂_stage
          omega
        obtain ⟨q₁, hq₁⟩ := (hper_u u₁ hu₁_stage).choose_spec.2 m h1le
        obtain ⟨q₂, hq₂⟩ := (hper_u u₂ hu₂_stage).choose_spec.2 m h2le
        exact ⟨hne, v₀, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩

/-- If a finite multipartite tournament `D` has a directed cycle and every vertex in
`⋃ i < D.sinkElimIndex, D.sinkLayer i` is of Type 2, then `cperiod D ≤ 2`. -/
theorem cperiod_le_two_of_forall_isVertexTypeTwo [Finite V] {ι : Type*} {part : V → ι}
    {D : Digraph V} (hmp : D.IsMultipartiteTournament part) (hcyc : ¬ D.IsAcyclic)
    (honly2 : ∀ w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i, IsVertexTypeTwo D w) :
    cperiod D ≤ 2 := by
  have hempty : D.sinkLayer D.sinkElimIndex = ∅ :=
    D.sinkElimIndex_spec.resolve_left
      (Digraph.sinkLayer_ne_sinkStageVerts_of_not_isAcyclic hcyc D.sinkElimIndex)
  obtain ⟨N, _, hper⟩ := exists_global_period_of_pairwise_stage fun _ hu₁ _ hu₂ ↦
    exists_periodic_adj_of_only_type_two hmp hempty honly2 hu₁ hu₂
  exact cperiod_le_of_eventually_periodic (by decide) hper

/-- **Main competition-period bound for multipartite tournaments with a sink and a directed cycle**:
if a finite multipartite tournament `D` has a sink and a directed cycle (`¬ D.IsAcyclic`), then
`cperiod D ≤ 3`. -/
theorem cperiod_le_three_of_exists_isSink_of_not_isAcyclic [Finite V] {ι : Type*}
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hsink : ∃ v : V, D.IsSink v) (hcyc : ¬ D.IsAcyclic) :
    cperiod D ≤ 3 := by
  classical
  have hempty : D.sinkLayer D.sinkElimIndex = ∅ :=
    D.sinkElimIndex_spec.resolve_left
      (Digraph.sinkLayer_ne_sinkStageVerts_of_not_isAcyclic hcyc D.sinkElimIndex)
  obtain ⟨v_sink, hv_sink⟩ := hsink
  have hv_sink0 : v_sink ∈ D.sinkLayer 0 := Digraph.mem_sinkLayer_zero_iff.mpr hv_sink
  have hzeta_pos : 0 < D.sinkElimIndex := by
    by_contra h0
    have hzero : D.sinkElimIndex = 0 := by omega
    rw [hzero] at hempty
    exact Set.notMem_empty v_sink (hempty ▸ hv_sink0)
  have hv_in_U : v_sink ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i :=
    Set.mem_iUnion₂.mpr ⟨0, hzeta_pos, hv_sink0⟩
  by_cases hboth : (∃ w₁, IsVertexTypeOne D w₁) ∧ (∃ w₂, IsVertexTypeTwo D w₂)
  · have hp1 := cperiod_eq_one_of_exists_isVertexTypeOne_of_exists_isVertexTypeTwo hmp hv_in_U
      hboth.1 hboth.2
    omega
  · by_cases hex2 : ∃ w₂, IsVertexTypeTwo D w₂
    · have hno1 : ¬ ∃ w₁, IsVertexTypeOne D w₁ := fun hex1 ↦ hboth ⟨hex1, hex2⟩
      have honly2 : ∀ w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i, IsVertexTypeTwo D w :=
        fun w hw ↦
          (isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer hmp hcyc hw).resolve_left
            fun hw1 ↦ hno1 ⟨w, hw1⟩
      exact le_trans (cperiod_le_two_of_forall_isVertexTypeTwo hmp hcyc honly2) (by decide)
    · have honly1 : ∀ w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i, IsVertexTypeOne D w :=
        fun w hw ↦
          (isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer hmp hcyc hw).resolve_right
            fun hw2 ↦ hex2 ⟨w, hw2⟩
      obtain ⟨N, _, hper⟩ := exists_global_period_of_pairwise_stage fun _ hu₁ _ hu₂ ↦
        exists_periodic_or_eventual_adj_of_only_type_one hmp hempty honly1 hu₁ hu₂
      exact cperiod_le_of_eventually_periodic (by decide) hper

/-- **Bipartite competition-period bound**: if a finite multipartite tournament `D` has at most `2`
parts (`Fintype.card ι ≤ 2`) and a directed cycle (`¬ D.IsAcyclic`), then `cperiod D ≤ 2`. -/
theorem cperiod_le_two_of_card_parts_le_two_of_not_isAcyclic [Finite V] {ι : Type*} [Fintype ι]
    {part : V → ι} {D : Digraph V} (hmp : D.IsMultipartiteTournament part)
    (hcard : Fintype.card ι ≤ 2) (hcyc : ¬ D.IsAcyclic) :
    cperiod D ≤ 2 := by
  classical
  have hno_t1 : ∀ {u w : V} (p : TauCeti.ArrowWalk D.AdjHom u w), ¬ IsWalkTypeOne D p := by
    rintro u w p ⟨v₀, -, v₁, -, v₂, -, h01, h12, h20, -⟩
    have hp01 : part v₀ ≠ part v₁ := hmp.ne_part_of_adj h01
    have hp12 : part v₁ ≠ part v₂ := hmp.ne_part_of_adj h12
    have hp20 : part v₂ ≠ part v₀ := hmp.ne_part_of_adj h20
    have hnodup : [part v₀, part v₁, part v₂].Nodup := by
      simp [hp01, hp12, hp20.symm]
    have h3 : 3 ≤ Fintype.card ι := by
      calc 3 = [part v₀, part v₁, part v₂].length := rfl
        _ = [part v₀, part v₁, part v₂].toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ Fintype.card ι := Finset.card_le_univ _
    omega
  have honly2 : ∀ w ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i, IsVertexTypeTwo D w := fun w hw ↦ by
    rcases isVertexTypeOne_or_isVertexTypeTwo_of_mem_biUnion_sinkLayer hmp hcyc hw with h1 | h2
    · exfalso
      have hc_ex : ∃ (v₀ : V) (c : TauCeti.ArrowWalk D.AdjHom v₀ v₀), c.IsCycle := by
        by_contra hnone
        exact hcyc (Digraph.isAcyclic_iff_not_exists_isCycle.mpr hnone)
      obtain ⟨v₀, c, hc⟩ := hc_ex
      have hv0_stage : v₀ ∈ D.sinkStageVerts D.sinkElimIndex :=
        Digraph.mem_sinkStageVerts_of_mem_isCycle hc D.sinkElimIndex
          (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v₀ v₀ c)
      obtain ⟨p, hp⟩ := h1.2 v₀ hv0_stage
      exact hno_t1 p hp
    · exact h2
  exact cperiod_le_two_of_forall_isVertexTypeTwo hmp hcyc honly2

/-- **Bipartite tournament competition-period bound**: if `D` is a finite bipartite tournament
(`D.IsBipartiteTournament U W`) with a directed cycle (`¬ D.IsAcyclic`), then `cperiod D ≤ 2`
(whether or not `D` has a sink, and in particular when `D` has a sink). -/
theorem cperiod_le_two_of_isBipartiteTournament_of_not_isAcyclic [Finite V] {U W : Set V}
    {D : Digraph V} (hbp : D.IsBipartiteTournament U W) (hcyc : ¬ D.IsAcyclic) :
    cperiod D ≤ 2 :=
  cperiod_le_two_of_card_parts_le_two_of_not_isAcyclic hbp.isMultipartiteTournament
    (by decide : Fintype.card Bool ≤ 2) hcyc

end CompetitionPeriodBounds

/-! ### Non-Vacuity / Intended-Domain Witnesses -/

section NonVacuityWitnesses

private lemma fin_isMultipartiteTournament {V ι : Type*} {part : V → ι} {D : Digraph V}
    (hor : ∀ u v : V, D.Adj u v → D.Adj v u → False)
    (hadj : ∀ u v : V, (D.Adj u v ∨ D.Adj v u) ↔ part u ≠ part v)
    (hsurj : Surjective part) (hnt : Nontrivial ι) :
    D.IsMultipartiteTournament part :=
  { isOriented := (Digraph.isOriented_iff (D := D)).mpr hor
    adj_or_adj_iff := hadj
    surjective := hsurj
    nontrivial := hnt }

private lemma fin4_cperiod3_stepPrey :
    let D : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        ((u = 1 ∨ u = 2) ∧ v = 3)⟩
    (∀ k (u x : Fin 4), x ≠ 3 →
      (IsStepPrey D k u x ↔ u ≠ 3 ∧ (u.val + k) % 3 = x.val)) ∧
    (∀ m (u : Fin 4), 1 ≤ m →
      (IsStepPrey D m u 3 ↔
        u ≠ 3 ∧ ((u.val + m) % 3 = 2 ∨ (u.val + m) % 3 = 0))) := by
  intro D
  have hprey_le2 : ∀ k (u x : Fin 4), x ≠ 3 →
      (IsStepPrey D k u x ↔ u ≠ 3 ∧ (u.val + k) % 3 = x.val) := by
    intro k
    induction k with
    | zero =>
      intro u x hx
      simp only [isStepPrey_zero_iff, Nat.add_zero]
      constructor
      · rintro rfl
        have hlt : u.val < 3 := by fin_cases u <;> simp at hx ⊢
        exact ⟨hx, Nat.mod_eq_of_lt hlt⟩
      · rintro ⟨hu, hmod⟩; apply Fin.ext
        have hlt : u.val < 3 := by fin_cases u <;> simp at hu ⊢
        rwa [Nat.mod_eq_of_lt hlt] at hmod
    | succ k ih =>
      intro u x hx
      rw [isStepPrey_succ_iff]
      constructor
      · rintro ⟨v, huv, hvx⟩
        have hv3 : v ≠ 3 := by
          intro rfl
          cases k with
          | zero => rw [isStepPrey_zero_iff] at hvx; exact hx hvx.symm
          | succ k' =>
            rw [isStepPrey_succ_iff] at hvx
            obtain ⟨w, h3w, -⟩ := hvx
            fin_cases w <;> simp [D] at h3w
        obtain ⟨-, hvm⟩ := (ih v x hx).mp hvx
        have hu3 : u ≠ 3 := by
          intro h; subst h; fin_cases v <;> simp [D] at huv
        refine ⟨hu3, ?_⟩
        have huv_eq : (u.val + 1) % 3 = v.val := by
          fin_cases u <;> fin_cases v <;> simp [D] at huv <;> first | contradiction | decide
        have hk' : u.val + (k + 1) = (u.val + 1) + k := by omega
        rw [hk', Nat.add_mod (u.val + 1) k 3, huv_eq, Nat.add_mod_mod, hvm]
      · rintro ⟨hu3, hmod⟩
        have hv_ex : ∃ v : Fin 4, v ≠ 3 ∧ D.Adj u v ∧ (v.val + k) % 3 = x.val := by
          fin_cases u
          · exact ⟨1, by decide, by simp [D], by
              change (1 + k) % 3 = x.val; change (0 + (k + 1)) % 3 = x.val at hmod
              rwa [Nat.zero_add, Nat.add_comm k 1] at hmod⟩
          · exact ⟨2, by decide, by simp [D], by
              change (2 + k) % 3 = x.val; change (1 + (k + 1)) % 3 = x.val at hmod
              rwa [show 1 + (k + 1) = 2 + k by omega] at hmod⟩
          · refine ⟨0, by decide, by simp [D], ?_⟩
            change (0 + k) % 3 = x.val; change (2 + (k + 1)) % 3 = x.val at hmod
            rwa [show 2 + (k + 1) = 3 + k by omega, Nat.add_mod 3 k 3,
              show 3 % 3 = 0 by decide, Nat.zero_add, Nat.mod_mod_of_dvd _ (dvd_refl 3),
              ← Nat.zero_add k] at hmod
          · exact absurd rfl hu3
        obtain ⟨v, hv3, huv, hvm⟩ := hv_ex
        exact ⟨v, huv, (ih v x hx).mpr ⟨hv3, hvm⟩⟩
  refine ⟨hprey_le2, fun m u hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, isStepPrey_succ_right_iff]
  constructor
  · rintro ⟨v, huv, hv3⟩
    have hv_ne3 : v ≠ 3 := by fin_cases v <;> simp [D] at hv3 <;> decide
    obtain ⟨hu3, hmod⟩ := (hprey_le2 k u v hv_ne3).mp huv
    refine ⟨hu3, ?_⟩
    change (u.val + k) % 3 = v.val at hmod
    have hm_eq : u.val + (k + 1) = u.val + k + 1 := by omega
    have hdiv3 : 3 ∣ 3 := dvd_refl 3
    rw [hm_eq, Nat.add_mod (u.val + k) 1 3, ← Nat.mod_mod_of_dvd (u.val + k) hdiv3, hmod]
    fin_cases v <;> simp [D] at hv3 <;> decide
  · rintro ⟨hu3, hmod⟩
    rcases hmod with h2 | h0
    · have hk1 : (u.val + k) % 3 = 1 := by omega
      exact ⟨1, (hprey_le2 k u 1 (by decide)).mpr ⟨hu3, hk1⟩, by simp [D]⟩
    · have hk2 : (u.val + k) % 3 = 2 := by omega
      exact ⟨2, (hprey_le2 k u 2 (by decide)).mpr ⟨hu3, hk2⟩, by simp [D]⟩

/-- **Tightness / non-vacuity witness for `cperiod D = 3`**: on `Fin 4`, the `3`-partite tournament
(`part = ![0, 1, 2, 0]`) with directed `3`-cycle `0 → 1 → 2 → 0` and arcs `1 → 3`, `2 → 3` has
sink `3`, a directed cycle, and exact competition period `cperiod D = 3`. -/
theorem exists_multipartite_isSink_not_isAcyclic_cperiod_eq_three :
    ∃ (part : Fin 4 → Fin 3) (D : Digraph (Fin 4)),
      D.IsMultipartiteTournament part ∧ (∃ v : Fin 4, D.IsSink v) ∧ ¬ D.IsAcyclic ∧
      cperiod D = 3 := by
  let part : Fin 4 → Fin 3 := ![0, 1, 2, 0]
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      ((u = 1 ∨ u = 2) ∧ v = 3)⟩
  have hD : D.IsMultipartiteTournament part :=
    fin_isMultipartiteTournament
      (fun u v huv hvu ↦ by fin_cases u <;> fin_cases v <;> simp [D] at huv hvu)
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [D, part])
      (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
      ⟨0, 1, by decide⟩
  have hsink : ∃ v : Fin 4, D.IsSink v := ⟨3, fun v hv ↦ by fin_cases v <;> simp [D] at hv⟩
  have hcyc : ¬ D.IsAcyclic := fun hacyc ↦
    hacyc 0 (TransGen.head (show D.Adj 0 1 by simp [D])
      (TransGen.head (show D.Adj 1 2 by simp [D])
        (TransGen.single (show D.Adj 2 0 by simp [D]))))
  obtain ⟨hprey_le2, hprey_3⟩ := fin4_cperiod3_stepPrey
  have hcomp_iff : ∀ m (u v : Fin 4), 1 ≤ m →
      ((stepCompetitionGraph D m).Adj u v ↔
        u ≠ v ∧ u ≠ 3 ∧ v ≠ 3 ∧ (u.val + m) % 3 ≠ 1 ∧ (v.val + m) % 3 ≠ 1) := by
    intro m u v hm
    constructor
    · rintro ⟨hne, w, huw, hvw⟩
      by_cases hw3 : w = 3
      · subst hw3
        obtain ⟨hu3, hmu⟩ := (hprey_3 m u hm).mp huw
        obtain ⟨hv3, hmv⟩ := (hprey_3 m v hm).mp hvw
        refine ⟨hne, hu3, hv3, by omega, by omega⟩
      · obtain ⟨hu3, hmu⟩ := (hprey_le2 m u w hw3).mp huw
        obtain ⟨hv3, hmv⟩ := (hprey_le2 m v w hw3).mp hvw
        exfalso; apply hne; apply Fin.ext
        have hu' : u.val < 3 := by fin_cases u <;> simp_all
        have hv' : v.val < 3 := by fin_cases v <;> simp_all
        omega
    · rintro ⟨hne, hu3, hv3, hmu, hmv⟩
      refine ⟨hne, 3, (hprey_3 m u hm).mpr ⟨hu3, by omega⟩,
        (hprey_3 m v hm).mpr ⟨hv3, by omega⟩⟩
  have hper3 : ∀ i : ℕ, stepCompetitionGraph D (1 + i) = stepCompetitionGraph D (1 + 3 + i) := by
    intro i; ext u v
    rw [hcomp_iff _ _ _ (by omega), hcomp_iff _ _ _ (by omega)]
    simp only [show ∀ x : ℕ, (x + (1 + 3 + i)) % 3 = (x + (1 + i)) % 3 from fun x ↦ by omega]
  have hcidx : 1 ≤ cindex D := one_le_cindex D
  have hdiv : cperiod D ∣ 3 := cperiod_dvd_of_eventually_periodic (by decide) hper3
  have hne1 : cperiod D ≠ 1 := by
    intro h1
    have hc_eq := stepCompetitionGraph_cindex_eq D
    rw [h1] at hc_eq
    let c := cindex D
    have hc_mod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hc_mod with hr0 | hr1 | hr2
    · have h0 : (stepCompetitionGraph D c).Adj 0 2 := by
        rw [hcomp_iff _ _ _ hcidx]; refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
          (change (_ + c) % 3 ≠ 1; omega)
      have h1a := hc_eq ▸ h0; rw [hcomp_iff _ _ _ (by omega)] at h1a
      rcases h1a with ⟨-, -, -, h0m, h2m⟩; change (0 + (c + 1)) % 3 ≠ 1 at h0m
      change (2 + (c + 1)) % 3 ≠ 1 at h2m; omega
    · have h0 : (stepCompetitionGraph D c).Adj 1 2 := by
        rw [hcomp_iff _ _ _ hcidx]; refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
          (change (_ + c) % 3 ≠ 1; omega)
      have h1a := hc_eq ▸ h0; rw [hcomp_iff _ _ _ (by omega)] at h1a
      rcases h1a with ⟨-, -, -, h1m, h2m⟩; change (1 + (c + 1)) % 3 ≠ 1 at h1m
      change (2 + (c + 1)) % 3 ≠ 1 at h2m; omega
    · have h0 : (stepCompetitionGraph D c).Adj 0 1 := by
        rw [hcomp_iff _ _ _ hcidx]; refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
          (change (_ + c) % 3 ≠ 1; omega)
      have h1a := hc_eq ▸ h0; rw [hcomp_iff _ _ _ (by omega)] at h1a
      rcases h1a with ⟨-, -, -, h0m, h1m⟩; change (0 + (c + 1)) % 3 ≠ 1 at h0m
      change (1 + (c + 1)) % 3 ≠ 1 at h1m; omega
  exact ⟨part, D, hD, hsink, hcyc, ((Nat.dvd_prime Nat.prime_three).mp hdiv).resolve_left hne1⟩

/-- **Tightness / non-vacuity witness for `cperiod D = 2`**: on `Fin 5`, the bipartite tournament
with parts `{0, 2, 4}` and `{1, 3}` consisting of the directed `4`-cycle `0 → 1 → 2 → 3 → 0` and
arcs `1 → 4`, `3 → 4` has sink `4`, a directed cycle, and exact competition period
`cperiod D = 2`. -/
theorem exists_bipartite_isSink_not_isAcyclic_cperiod_eq_two :
    ∃ (part : Fin 5 → Bool) (D : Digraph (Fin 5)),
      D.IsMultipartiteTournament part ∧ (∃ v : Fin 5, D.IsSink v) ∧ ¬ D.IsAcyclic ∧
      cperiod D = 2 := by
  let part : Fin 5 → Bool := ![false, true, false, true, false]
  let D : Digraph (Fin 5) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 0) ∨ ((u = 1 ∨ u = 3) ∧ v = 4)⟩
  have hD : D.IsMultipartiteTournament part :=
    fin_isMultipartiteTournament
      (fun u v huv hvu ↦ by fin_cases u <;> fin_cases v <;> simp [D] at huv hvu)
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [D, part])
      (fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
      ⟨false, true, by decide⟩
  have hsink : ∃ v : Fin 5, D.IsSink v := ⟨4, fun v hv ↦ by fin_cases v <;> simp [D] at hv⟩
  have hcyc : ¬ D.IsAcyclic := fun hacyc ↦
    hacyc 0 (TransGen.head (show D.Adj 0 1 by simp [D])
      (TransGen.head (show D.Adj 1 2 by simp [D])
        (TransGen.head (show D.Adj 2 3 by simp [D])
          (TransGen.single (show D.Adj 3 0 by simp [D])))))
  have hprey_le3 : ∀ k (u x : Fin 5), x ≠ 4 →
      (IsStepPrey D k u x ↔ u ≠ 4 ∧ (u.val + k) % 4 = x.val) := by
    intro k
    induction k with
    | zero =>
      intro u x hx
      simp only [isStepPrey_zero_iff, Nat.add_zero]
      constructor
      · rintro rfl
        have hlt : u.val < 4 := by fin_cases u <;> simp at hx ⊢
        exact ⟨hx, Nat.mod_eq_of_lt hlt⟩
      · rintro ⟨hu, hmod⟩; apply Fin.ext
        have hlt : u.val < 4 := by fin_cases u <;> simp at hu ⊢
        rwa [Nat.mod_eq_of_lt hlt] at hmod
    | succ k ih =>
      intro u x hx
      rw [isStepPrey_succ_iff]
      constructor
      · rintro ⟨v, huv, hvx⟩
        have hv4 : v ≠ 4 := by
          intro rfl
          cases k with
          | zero => rw [isStepPrey_zero_iff] at hvx; exact hx hvx.symm
          | succ k' =>
            rw [isStepPrey_succ_iff] at hvx
            obtain ⟨w, h4w, -⟩ := hvx
            fin_cases w <;> simp [D] at h4w
        obtain ⟨-, hvm⟩ := (ih v x hx).mp hvx
        have hu4 : u ≠ 4 := by
          intro h; subst h; fin_cases v <;> simp [D] at huv
        refine ⟨hu4, ?_⟩
        have huv_eq : (u.val + 1) % 4 = v.val := by
          fin_cases u <;> fin_cases v <;> simp [D] at huv <;> first | contradiction | decide
        have hk' : u.val + (k + 1) = (u.val + 1) + k := by omega
        rw [hk', Nat.add_mod (u.val + 1) k 4, huv_eq, Nat.add_mod_mod, hvm]
      · rintro ⟨hu4, hmod⟩
        have hv_ex : ∃ v : Fin 5, v ≠ 4 ∧ D.Adj u v ∧ (v.val + k) % 4 = x.val := by
          fin_cases u
          · exact ⟨1, by decide, by simp [D], by
              change (1 + k) % 4 = x.val; change (0 + (k + 1)) % 4 = x.val at hmod
              rwa [Nat.zero_add, Nat.add_comm k 1] at hmod⟩
          · exact ⟨2, by decide, by simp [D], by
              change (2 + k) % 4 = x.val; change (1 + (k + 1)) % 4 = x.val at hmod
              rwa [show 1 + (k + 1) = 2 + k by omega] at hmod⟩
          · exact ⟨3, by decide, by simp [D], by
              change (3 + k) % 4 = x.val; change (2 + (k + 1)) % 4 = x.val at hmod
              rwa [show 2 + (k + 1) = 3 + k by omega] at hmod⟩
          · refine ⟨0, by decide, by simp [D], ?_⟩
            change (0 + k) % 4 = x.val; change (3 + (k + 1)) % 4 = x.val at hmod
            rwa [show 3 + (k + 1) = 4 + k by omega, Nat.add_mod 4 k 4,
              show 4 % 4 = 0 by decide, Nat.zero_add, Nat.mod_mod_of_dvd _ (dvd_refl 4),
              ← Nat.zero_add k] at hmod
          · exact absurd rfl hu4
        obtain ⟨v, hv4, huv, hvm⟩ := hv_ex
        exact ⟨v, huv, (ih v x hx).mpr ⟨hv4, hvm⟩⟩
  have hprey_4 : ∀ m (u : Fin 5), 1 ≤ m →
      (IsStepPrey D m u 4 ↔ u ≠ 4 ∧ (u.val + m) % 2 = 0) := by
    intro m u hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm 1 k, isStepPrey_succ_right_iff]
    constructor
    · rintro ⟨v, huv, hv4⟩
      have hv_ne4 : v ≠ 4 := by fin_cases v <;> simp [D] at hv4 <;> decide
      obtain ⟨hu4, hmod⟩ := (hprey_le3 k u v hv_ne4).mp huv
      refine ⟨hu4, ?_⟩
      change (u.val + k) % 4 = v.val at hmod
      have hm_eq : u.val + (k + 1) = u.val + k + 1 := by omega
      have hdiv2 : 2 ∣ 4 := by decide
      rw [hm_eq, Nat.add_mod (u.val + k) 1 2, ← Nat.mod_mod_of_dvd (u.val + k) hdiv2, hmod]
      fin_cases v <;> simp [D] at hv4 <;> decide
    · rintro ⟨hu4, hmod⟩
      have hk_odd : (u.val + k) % 2 = 1 := by omega
      have h13 : (u.val + k) % 4 = 1 ∨ (u.val + k) % 4 = 3 := by omega
      rcases h13 with h1 | h3
      · exact ⟨1, (hprey_le3 k u 1 (by decide)).mpr ⟨hu4, h1⟩, by simp [D]⟩
      · exact ⟨3, (hprey_le3 k u 3 (by decide)).mpr ⟨hu4, h3⟩, by simp [D]⟩
  have hcomp_iff : ∀ m (u v : Fin 5), 1 ≤ m →
      ((stepCompetitionGraph D m).Adj u v ↔
        u ≠ v ∧ u ≠ 4 ∧ v ≠ 4 ∧ (u.val + m) % 2 = 0 ∧ (v.val + m) % 2 = 0) := by
    intro m u v hm
    constructor
    · rintro ⟨hne, w, huw, hvw⟩
      by_cases hw4 : w = 4
      · subst hw4
        exact ⟨hne, ((hprey_4 m u hm).mp huw).1, ((hprey_4 m v hm).mp hvw).1,
          ((hprey_4 m u hm).mp huw).2, ((hprey_4 m v hm).mp hvw).2⟩
      · obtain ⟨hu4, hmu⟩ := (hprey_le3 m u w hw4).mp huw
        obtain ⟨hv4, hmv⟩ := (hprey_le3 m v w hw4).mp hvw
        exfalso; apply hne; apply Fin.ext
        have hu' : u.val < 4 := by fin_cases u <;> simp_all
        have hv' : v.val < 4 := by fin_cases v <;> simp_all
        omega
    · rintro ⟨hne, hu4, hv4, hmu, hmv⟩
      exact ⟨hne, 4, (hprey_4 m u hm).mpr ⟨hu4, hmu⟩, (hprey_4 m v hm).mpr ⟨hv4, hmv⟩⟩
  have hper2 : ∀ i : ℕ, stepCompetitionGraph D (1 + i) = stepCompetitionGraph D (1 + 2 + i) := by
    intro i; ext u v
    rw [hcomp_iff _ _ _ (by omega), hcomp_iff _ _ _ (by omega)]
    simp only [show ∀ x : ℕ, (x + (1 + 2 + i)) % 2 = (x + (1 + i)) % 2 from fun x ↦ by omega]
  have hcidx : 1 ≤ cindex D := one_le_cindex D
  have hdiv : cperiod D ∣ 2 := cperiod_dvd_of_eventually_periodic (by decide) hper2
  have hne1 : cperiod D ≠ 1 := by
    intro h1
    have hc_eq := stepCompetitionGraph_cindex_eq D
    rw [h1] at hc_eq
    let a : Fin 5 := if cindex D % 2 = 0 then 0 else 1
    let b : Fin 5 := if cindex D % 2 = 0 then 2 else 3
    have ha4 : a ≠ 4 := by dsimp [a]; split <;> decide
    have hb4 : b ≠ 4 := by dsimp [b]; split <;> decide
    have hab : a ≠ b := by dsimp [a, b]; split <;> decide
    have h0 : (stepCompetitionGraph D (cindex D)).Adj a b := by
      rw [hcomp_iff _ _ _ hcidx]
      refine ⟨hab, ha4, hb4, ?_, ?_⟩ <;> dsimp [a, b] <;> split <;> omega
    have h1_adj : (stepCompetitionGraph D (cindex D + 1)).Adj a b := hc_eq ▸ h0
    rw [hcomp_iff _ _ _ (by omega)] at h1_adj
    rcases h1_adj with ⟨-, -, -, hmod, -⟩
    dsimp [a] at hmod; split at hmod <;> omega
  exact ⟨part, D, hD, hsink, hcyc, ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hne1⟩

private lemma fin6_mixed_vertexTypes :
    let part : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 0]
    let D : Digraph (Fin 6) :=
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨
        (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 5)) ∨
        (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
        (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ (v = 0 ∨ v = 5))⟩
    D.IsMultipartiteTournament part ∧ (∃ v : Fin 6, D.IsSink v) ∧ ¬ D.IsAcyclic ∧
      ((5 : Fin 6) ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i) ∧
      IsVertexTypeOne D 5 ∧ IsVertexTypeTwo D 5 := by
  intro part D
  have hD : D.IsMultipartiteTournament part :=
    fin_isMultipartiteTournament
      (fun u v huv hvu ↦ by fin_cases u <;> fin_cases v <;> simp [D] at huv hvu)
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [D, part])
      (fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
      ⟨0, 1, by decide⟩
  have hsink : ∃ v : Fin 6, D.IsSink v := ⟨5, fun v hv ↦ by fin_cases v <;> simp [D] at hv⟩
  have hcyc : ¬ D.IsAcyclic := fun hacyc ↦
    hacyc 0 (TransGen.head (show D.Adj 0 1 by simp [D])
      (TransGen.head (show D.Adj 1 2 by simp [D])
        (TransGen.single (show D.Adj 2 0 by simp [D]))))
  have h01 : D.Adj 0 1 := by simp [D]
  have h12 : D.Adj 1 2 := by simp [D]
  have h20 : D.Adj 2 0 := by simp [D]
  have h13 : D.Adj 1 3 := by simp [D]
  have h34 : D.Adj 3 4 := by simp [D]
  have h40 : D.Adj 4 0 := by simp [D]
  have h25 : D.Adj 2 5 := by simp [D]
  have h45 : D.Adj 4 5 := by simp [D]
  have h15 : D.Adj 1 5 := by simp [D]
  have hsink0 : D.sinkLayer 0 = {5} := by
    ext v; rw [Digraph.mem_sinkLayer_zero_iff, Digraph.isSink_iff, Set.mem_singleton_iff]
    fin_cases v
    · exact iff_of_false (fun h ↦ h 1 h01) (by decide)
    · exact iff_of_false (fun h ↦ h 2 h12) (by decide)
    · exact iff_of_false (fun h ↦ h 0 h20) (by decide)
    · exact iff_of_false (fun h ↦ h 4 h34) (by decide)
    · exact iff_of_false (fun h ↦ h 0 h40) (by decide)
    · exact iff_of_true (fun w hw ↦ by fin_cases w <;> simp [D] at hw) rfl
  have hsink1 : D.sinkLayer 1 = ∅ := by
    ext v; rw [Digraph.mem_sinkLayer_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hv, hadj⟩
    have hv' : v ≠ 5 := by
      rw [Digraph.sinkStageVerts_eq_compl_iUnion] at hv
      intro rfl; exact hv (Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, hsink0 ▸ rfl⟩)
    have hstage_mem : ∀ x : Fin 6, x ≠ 5 → x ∈ D.sinkStageVerts 1 := fun x hx ↦ by
      rw [Digraph.sinkStageVerts_succ, hsink0, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨Set.mem_univ x, hx⟩
    fin_cases v
    · exact hadj 1 (hstage_mem 1 (by decide)) h01
    · exact hadj 2 (hstage_mem 2 (by decide)) h12
    · exact hadj 0 (hstage_mem 0 (by decide)) h20
    · exact hadj 4 (hstage_mem 4 (by decide)) h34
    · exact hadj 0 (hstage_mem 0 (by decide)) h40
    · exact hv' rfl
  have hzeta : D.sinkElimIndex = 1 :=
    D.sinkElimIndex_eq_iff.mpr ⟨.inr hsink1, fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨fun hall ↦ ?_, fun hss ↦ ?_⟩
      · have h0in : (0 : Fin 6) ∈ D.sinkStageVerts 0 := Set.mem_univ 0
        rw [← hall, hsink0] at h0in; exact absurd h0in (by decide)
      · have hmem : (5 : Fin 6) ∈ D.sinkLayer 0 := hsink0 ▸ rfl
        rw [hss] at hmem; exact Set.notMem_empty 5 hmem⟩
  have h5_in_U : (5 : Fin 6) ∈ ⋃ i < D.sinkElimIndex, D.sinkLayer i := by
    rw [hzeta]; exact Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, hsink0 ▸ rfl⟩
  have hstage : ∀ u ∈ D.sinkStageVerts D.sinkElimIndex, u ≠ 5 := fun u hu heq ↦ by
    subst heq; rw [hzeta, Digraph.sinkStageVerts_eq_compl_iUnion] at hu
    exact hu (Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, hsink0 ▸ rfl⟩)
  have h4hole : IsFourHole D 0 1 3 4 :=
    (isFourHole_iff_of_isMultipartiteTournament hD).mpr
      ⟨by decide, by decide, h01, h13, h34, h40, rfl, rfl⟩
  have ht1_5 : IsVertexTypeOne D 5 := by
    refine ⟨h5_in_U, fun u hu ↦ ?_⟩
    have hu5 := hstage u hu
    fin_cases u
    · let p : TauCeti.ArrowWalk D.AdjHom 0 5 :=
        (((TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h25⟩
      have hv : p.vertices = [0, 1, 2, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, (isWalkTypeOne_iff_of_isOriented hD.isOriented).mpr
        ⟨0, by simp [hv], 1, by simp [hv], 2, by simp [hv], h01, h12, h20⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 1 5 :=
        ((((TauCeti.ArrowWalk.nil 1).cons ⟨h12⟩).cons ⟨h20⟩).cons ⟨h01⟩).cons ⟨h15⟩
      have hv : p.vertices = [1, 2, 0, 1, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, (isWalkTypeOne_iff_of_isOriented hD.isOriented).mpr
        ⟨0, by simp [hv], 1, by simp [hv], 2, by simp [hv], h01, h12, h20⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 2 5 :=
        (((TauCeti.ArrowWalk.nil 2).cons ⟨h20⟩).cons ⟨h01⟩).cons ⟨h15⟩
      have hv : p.vertices = [2, 0, 1, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, (isWalkTypeOne_iff_of_isOriented hD.isOriented).mpr
        ⟨0, by simp [hv], 1, by simp [hv], 2, by simp [hv], h01, h12, h20⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 3 5 :=
        (((((TauCeti.ArrowWalk.nil 3).cons ⟨h34⟩).cons ⟨h40⟩).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h25⟩
      have hv : p.vertices = [3, 4, 0, 1, 2, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, (isWalkTypeOne_iff_of_isOriented hD.isOriented).mpr
        ⟨0, by simp [hv], 1, by simp [hv], 2, by simp [hv], h01, h12, h20⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 4 5 :=
        ((((TauCeti.ArrowWalk.nil 4).cons ⟨h40⟩).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h25⟩
      have hv : p.vertices = [4, 0, 1, 2, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, (isWalkTypeOne_iff_of_isOriented hD.isOriented).mpr
        ⟨0, by simp [hv], 1, by simp [hv], 2, by simp [hv], h01, h12, h20⟩⟩
    · exact absurd rfl hu5
  have ht2_5 : IsVertexTypeTwo D 5 := by
    refine ⟨h5_in_U, fun u hu ↦ ?_⟩
    have hu5 := hstage u hu
    fin_cases u
    · let p : TauCeti.ArrowWalk D.AdjHom 0 5 :=
        ((((TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h13⟩).cons ⟨h34⟩).cons ⟨h45⟩
      have hv : p.vertices = [0, 1, 3, 4, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, ⟨0, by simp [hv], 1, by simp [hv], 3, by simp [hv], 4, by simp [hv], h4hole⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 1 5 :=
        (((((TauCeti.ArrowWalk.nil 1).cons ⟨h13⟩).cons ⟨h34⟩).cons ⟨h40⟩).cons ⟨h01⟩).cons ⟨h15⟩
      have hv : p.vertices = [1, 3, 4, 0, 1, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, ⟨0, by simp [hv], 1, by simp [hv], 3, by simp [hv], 4, by simp [hv], h4hole⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 2 5 :=
        (((((TauCeti.ArrowWalk.nil 2).cons ⟨h20⟩).cons ⟨h01⟩).cons ⟨h13⟩).cons ⟨h34⟩).cons ⟨h45⟩
      have hv : p.vertices = [2, 0, 1, 3, 4, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, ⟨0, by simp [hv], 1, by simp [hv], 3, by simp [hv], 4, by simp [hv], h4hole⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 3 5 :=
        ((((((TauCeti.ArrowWalk.nil 3).cons ⟨h34⟩).cons ⟨h40⟩).cons ⟨h01⟩).cons
          ⟨h13⟩).cons ⟨h34⟩).cons ⟨h45⟩
      have hv : p.vertices = [3, 4, 0, 1, 3, 4, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, ⟨0, by simp [hv], 1, by simp [hv], 3, by simp [hv], 4, by simp [hv], h4hole⟩⟩
    · let p : TauCeti.ArrowWalk D.AdjHom 4 5 :=
        (((((TauCeti.ArrowWalk.nil 4).cons ⟨h40⟩).cons ⟨h01⟩).cons ⟨h13⟩).cons ⟨h34⟩).cons ⟨h45⟩
      have hv : p.vertices = [4, 0, 1, 3, 4, 5] := by simp [p, List.concat_eq_append]
      exact ⟨p, ⟨0, by simp [hv], 1, by simp [hv], 3, by simp [hv], 4, by simp [hv], h4hole⟩⟩
    · exact absurd rfl hu5
  exact ⟨hD, hsink, hcyc, h5_in_U, ht1_5, ht2_5⟩

/-- **Non-vacuity witness for the mixed Type 1 + Type 2 regime (`cperiod D = 1`)**:
on `Fin 6`, the `3`-partite tournament with parts `part = ![0, 1, 2, 0, 1, 0]` having directed
`3`-cycle `0 → 1 → 2 → 0`, directed `4`-hole `0 → 1 → 3 → 4 → 0` (with `part 0 = part 3 = 0` and
`part 1 = part 4 = 1`), and sink `5` (`part 5 = 0`, dominated by `1, 2, 4`) has `cperiod D = 1`
and vertices of both Type 1 and Type 2 in `⋃ i < D.sinkElimIndex, D.sinkLayer i`. -/
theorem exists_multipartite_both_vertexTypes_cperiod_eq_one :
    ∃ (part : Fin 6 → Fin 3) (D : Digraph (Fin 6)),
      D.IsMultipartiteTournament part ∧ (∃ v : Fin 6, D.IsSink v) ∧ ¬ D.IsAcyclic ∧
      (∃ w₁, IsVertexTypeOne D w₁) ∧ (∃ w₂, IsVertexTypeTwo D w₂) ∧
      cperiod D = 1 := by
  let part : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 0]
  let D : Digraph (Fin 6) :=
    ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨
      (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
      (u = 3 ∧ v = 4) ∨
      (u = 4 ∧ (v = 0 ∨ v = 5))⟩
  obtain ⟨hD, hsink, hcyc, h5_in_U, ht1_5, ht2_5⟩ := fin6_mixed_vertexTypes
  exact ⟨part, D, hD, hsink, hcyc, ⟨5, ht1_5⟩, ⟨5, ht2_5⟩,
    cperiod_eq_one_of_exists_isVertexTypeOne_of_exists_isVertexTypeTwo hD h5_in_U
      ⟨5, ht1_5⟩ ⟨5, ht2_5⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2012_08147
