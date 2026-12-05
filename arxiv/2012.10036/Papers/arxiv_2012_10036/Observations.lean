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

public import Papers.arxiv_2012_10036.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Coreness Pruning Observations (`Observations 2–3`) for `arXiv:2012.10036`

Formalizes Observations 2 and 3 (`main.tex:708-714`) from Section 4 of Dey, Maity, Medya, and
Silva, *Network Robustness via Global k-cores* (`arXiv:2012.10036`), together with a concrete
14-vertex witness showing that Observation 3 holds for single-node deletion (`b = 1`) as used in
the AHDR greedy heuristic, while permanent candidate pruning does not preserve the global TMCV
optimum for multi-node deletion (`b ≥ 2`).

## Main results

* `Papers.arxiv_2012_10036.observation_2_coreness_unchanged`: deleting `v` cannot decrease
  `C(u, G)` when `C(v, G) < C(u, G)` (Observation 2).
* `Papers.arxiv_2012_10036.observation_2_affected_le_coreness`: contrapositive of Observation 2.
* `Papers.arxiv_2012_10036.observation_3_single_node_pruning`: if every neighbor `u` of `v` has
  `C(v, G) < C(u, G)`, then `f({v}) = 0` (Observation 3 for single-node / AHDR pruning).
* `Papers.arxiv_2012_10036.observation_3_multi_node_counterexample`: 14-vertex graph where
  every neighbor of `v = 8` has higher coreness, yet `tmcvOpt G (Γ.erase v) 7 < tmcvOpt G Γ 7`.
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph

section Observations

variable {V : Type*}

/-- **Observation 2 (`main.tex:708-710`)**: deleting a node `v` cannot reduce the coreness of a
node `u` with strictly higher coreness `C(v, G) < C(u, G)`. -/
theorem observation_2_coreness_unchanged (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u v : V} (hlt : coreness G v < coreness G u) (huv : u ≠ v) :
    coreness (deleteGraph G {v}) ⟨u, Finset.notMem_singleton.mpr huv⟩ = coreness G u := by
  apply le_antisymm (coreness_deleteGraph_le G {v} ⟨u, Finset.notMem_singleton.mpr huv⟩)
  set k := coreness G u
  have hv_notMem : v ∉ kCoreVerts G k := by
    rw [mem_kCoreVerts_iff_le_coreness]
    omega
  let S : Finset {w : V // w ∉ ({v} : Finset V)} :=
    Finset.univ.filter fun w => w.1 ∈ kCoreVerts G k
  have hSsub : S ⊆ kCoreVerts (deleteGraph G {v}) k := by
    refine subset_kCoreVerts_of_minDegree fun x hx => ?_
    have hxk : x.1 ∈ kCoreVerts G k := (Finset.mem_filter.mp hx).2
    have hdeg := le_card_filter_adj_kCoreVerts G k x.1 hxk
    refine hdeg.trans (Finset.card_le_card_of_injOn (fun w =>
        if hw : w ∉ ({v} : Finset V) then ⟨w, hw⟩ else x) (fun w hw => ?_)
        (fun a ha b hb hab => ?_))
    · rcases Finset.mem_filter.mp hw with ⟨hwk, hadj⟩
      have hwv : w ∉ ({v} : Finset V) := Finset.notMem_singleton.mpr fun h => hv_notMem (h ▸ hwk)
      simp only [hwv, not_false_eq_true, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩, hadj⟩
    · have hav : a ∉ ({v} : Finset V) :=
        Finset.notMem_singleton.mpr fun h => hv_notMem (h ▸ (Finset.mem_filter.mp ha).1)
      have hbv : b ∉ ({v} : Finset V) :=
        Finset.notMem_singleton.mpr fun h => hv_notMem (h ▸ (Finset.mem_filter.mp hb).1)
      simp only [hav, hbv, not_false_eq_true, ↓reduceDIte, Subtype.mk.injEq] at hab
      exact hab
  have huS : (⟨u, Finset.notMem_singleton.mpr huv⟩ : {w : V // w ∉ ({v} : Finset V)}) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_kCoreVerts_coreness G u⟩
  exact (mem_kCoreVerts_iff_le_coreness _ _ _).mp (hSsub huS)

/-- **Observation 2 (contrapositive, `main.tex:708-710`)**: deleting `v` can affect `u` only if
`C(v, G) ≥ C(u, G)`. -/
theorem observation_2_affected_le_coreness (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u v : V} (hu : u ∈ affectedVertices G {v}) :
    coreness G u ≤ coreness G v := by
  by_contra hlt
  obtain ⟨hv, hdrop⟩ := (mem_affectedVertices_iff G {v} u).mp hu
  have huv : u ≠ v := Finset.notMem_singleton.mp hv
  have heq := observation_2_coreness_unchanged G (Nat.lt_of_not_ge hlt) huv
  omega

/-- **Observation 3 (single-node / AHDR pruning, `main.tex:712-714`)**: if every neighbor `u` of `v`
has strictly larger coreness `C(u, G) > C(v, G)`, then deleting `v` alone affects zero vertices
(`f({v}) = 0`), so `v` can be pruned from the single-step candidate set. -/
theorem observation_3_single_node_pruning (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} (h : ∀ u : V, G.Adj v u → coreness G v < coreness G u) :
    tmcvObj G {v} = 0 := by
  by_contra hne
  obtain ⟨w, hwv, hlt⟩ := (tmcvObj_pos_iff G {v}).mp (Nat.pos_of_ne_zero hne)
  have hdeg := le_card_filter_adj_kCoreVerts G (coreness G w) w (mem_kCoreVerts_coreness G w)
  have heq : ((kCoreVerts G (coreness G w)) \ {v}).filter (G.Adj w) =
      (kCoreVerts G (coreness G w)).filter (G.Adj w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hxk, _⟩, hadj⟩ => ⟨hxk, hadj⟩, fun ⟨hxk, hadj⟩ => ⟨⟨hxk, ?_⟩, hadj⟩⟩
    intro hxv
    rw [hxv] at hxk hadj
    have hcw : coreness G v < coreness G w := h w hadj.symm
    have hle : coreness G w ≤ coreness G v := (mem_kCoreVerts_iff_le_coreness G v _).mp hxk
    omega
  rw [heq] at hlt
  omega

end Observations

/-! ### Counterexample: Observation 3 Fails for Multi-Node Deletion (`b ≥ 2`) -/

section Observation3Counterexample

/-- Concrete 14-vertex graph showing that Observation 3 (`main.tex:712-714`) does not hold for
multi-node TMCV deletion (`b ≥ 2`): two disjoint `K₄` cliques `{0, 1, 2, 3}` and `{4, 5, 6, 7}`,
vertex `8` adjacent to `0` and `4`, and a 5-vertex path `9 - 10 - 11 - 12 - 13` with `9 ~ 0` and
`13 ~ 4`. -/
private def obs3CounterGraph : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel fun a b =>
    (a.1 < 4 ∧ b.1 < 4) ∨
    (4 ≤ a.1 ∧ a.1 < 8 ∧ 4 ≤ b.1 ∧ b.1 < 8) ∨
    (a.1 = 8 ∧ (b.1 = 0 ∨ b.1 = 4)) ∨
    (a.1 = 0 ∧ b.1 = 9) ∨
    (a.1 = 9 ∧ b.1 = 10) ∨ (a.1 = 10 ∧ b.1 = 11) ∨
    (a.1 = 11 ∧ b.1 = 12) ∨ (a.1 = 12 ∧ b.1 = 13) ∨
    (a.1 = 13 ∧ b.1 = 4)

private instance instDecidableRelObs3CounterGraph : DecidableRel obs3CounterGraph.Adj := by
  unfold obs3CounterGraph
  infer_instance

private lemma obs3_coreness_le_three (v : Fin 14) : coreness obs3CounterGraph v ≤ 3 := by
  by_contra hgt
  have hmem : v ∈ kCoreVerts obs3CounterGraph 4 :=
    (mem_kCoreVerts_iff_le_coreness obs3CounterGraph v 4).mpr (by omega)
  have hdeg3 : ∀ w : Fin 14, w ∉ ({0, 4} : Finset (Fin 14)) → obs3CounterGraph.degree w ≤ 3 := by
    decide
  have hsub : kCoreVerts obs3CounterGraph 4 ⊆ ({0, 4} : Finset (Fin 14)) := by
    intro w hw
    by_contra hw04
    have hdeg : 4 ≤ obs3CounterGraph.degree w := by
      have h1 := le_card_filter_adj_kCoreVerts obs3CounterGraph 4 w hw
      rw [← obs3CounterGraph.card_neighborFinset_eq_degree]
      exact h1.trans (Finset.card_le_card fun x hx =>
        (obs3CounterGraph.mem_neighborFinset w x).mpr (Finset.mem_filter.mp hx).2)
    have hle := hdeg3 w hw04
    omega
  have hdegv := le_card_filter_adj_kCoreVerts obs3CounterGraph 4 v hmem
  have hle : #((kCoreVerts obs3CounterGraph 4).filter (obs3CounterGraph.Adj v)) ≤ 2 :=
    (Finset.card_le_card fun w hw => hsub (Finset.mem_filter.mp hw).1).trans (by decide)
  omega

private lemma obs3_coreness_eq_three {v : Fin 14} (hv : v.1 < 8) :
    coreness obs3CounterGraph v = 3 := by
  apply le_antisymm (obs3_coreness_le_three v)
  rw [← mem_kCoreVerts_iff_le_coreness]
  have hK1 : ({0, 1, 2, 3} : Finset (Fin 14)) ⊆ kCoreVerts obs3CounterGraph 3 :=
    subset_kCoreVerts_of_minDegree (by decide)
  have hK2 : ({4, 5, 6, 7} : Finset (Fin 14)) ⊆ kCoreVerts obs3CounterGraph 3 :=
    subset_kCoreVerts_of_minDegree (by decide)
  have hsplit : ∀ w : Fin 14, w.1 < 8 →
      w ∈ ({0, 1, 2, 3} : Finset (Fin 14)) ∨ w ∈ ({4, 5, 6, 7} : Finset (Fin 14)) := by decide
  rcases hsplit v hv with h1 | h2
  · exact hK1 h1
  · exact hK2 h2

private lemma obs3_coreness_eq_two {v : Fin 14} (hv : 8 ≤ v.1) :
    coreness obs3CounterGraph v = 2 := by
  apply le_antisymm
  · have hdeg : ∀ w : Fin 14, 8 ≤ w.1 → obs3CounterGraph.degree w ≤ 2 := by decide
    exact (coreness_le_degree obs3CounterGraph v).trans (hdeg v hv)
  · rw [← mem_kCoreVerts_iff_le_coreness]
    have hC8 : ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) ⊆
        kCoreVerts obs3CounterGraph 2 :=
      subset_kCoreVerts_of_minDegree (by decide)
    have hmem : ∀ w : Fin 14, 8 ≤ w.1 → w ∈ ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) := by
      decide
    exact hC8 (hmem v hv)

/-- **Multi-node counterexample to Observation 3 (`main.tex:712-714`)**: in `obs3CounterGraph`,
vertex `v = 8` has coreness `2` while both of its neighbors (`0` and `4`) have coreness `3 > 2`,
yet pruning `v` from `Γ = {1, 2, 3, 5, 6, 7, 8}` strictly lowers the optimal TMCV objective at
budget `b = 7` from `7` to at most `6`. -/
theorem observation_3_multi_node_counterexample :
    ∃ (G : SimpleGraph (Fin 14)) (_ : DecidableRel G.Adj) (Γ : Finset (Fin 14)) (v : Fin 14),
      v ∈ Γ ∧
      (∀ u : Fin 14, G.Adj v u → coreness G v < coreness G u) ∧
      tmcvOpt G (Γ.erase v) 7 < tmcvOpt G Γ 7 := by
  let Γ : Finset (Fin 14) := {1, 2, 3, 5, 6, 7, 8}
  refine ⟨obs3CounterGraph, instDecidableRelObs3CounterGraph, Γ, 8, by decide, ?_, ?_⟩
  · have hc0 : coreness obs3CounterGraph 0 = 3 := obs3_coreness_eq_three (by decide)
    have hc4 : coreness obs3CounterGraph 4 = 3 := obs3_coreness_eq_three (by decide)
    have hc8 : coreness obs3CounterGraph 8 = 2 := obs3_coreness_eq_two (by decide)
    have hnb8 : ∀ u : Fin 14, obs3CounterGraph.Adj 8 u → u = 0 ∨ u = 4 := by decide
    intro u hu
    rcases hnb8 u hu with rfl | rfl <;> omega
  · have hfull : 7 ≤ tmcvOpt obs3CounterGraph Γ 7 := by
      refine (le_tmcvOpt_iff _ _ _ _).mpr ⟨Γ, Finset.Subset.refl Γ, by decide, ?_⟩
      -- Deleting `Γ = {1, 2, 3, 5, 6, 7, 8}` leaves the 7-vertex path `0 - 9 - 10 - 11 - 12 - 13 -
      -- 4`,
      -- whose 2-core is empty, so all 7 surviving vertices drop from coreness `≥ 2` to `≤ 1`.
      have hcore2_empty : kCoreVerts (deleteGraph obs3CounterGraph Γ) 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        have hno0 : ∀ x : {x : Fin 14 // x ∉ Γ}, x.1 = 0 ∨ x.1 = 4 →
            x ∉ kCoreVerts (deleteGraph obs3CounterGraph Γ) 2 := by
          have hdeg0 : #((Finset.univ.filter fun y : Fin 14 =>
              y ∉ Γ ∧ obs3CounterGraph.Adj 0 y)) ≤ 1 := by decide
          have hdeg4 : #((Finset.univ.filter fun y : Fin 14 =>
              y ∉ Γ ∧ obs3CounterGraph.Adj 4 y)) ≤ 1 := by decide
          intro x hx hmem
          have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph obs3CounterGraph Γ) 2 x hmem
          have hcard : #((kCoreVerts (deleteGraph obs3CounterGraph Γ) 2).filter
              ((deleteGraph obs3CounterGraph Γ).Adj x)) ≤
              #((Finset.univ.filter fun y : Fin 14 =>
                y ∉ Γ ∧ obs3CounterGraph.Adj x.1 y)) := by
            refine Finset.card_le_card_of_injOn Subtype.val (fun y hy => ?_)
              (fun _ _ _ _ h => Subtype.ext h)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, (Finset.mem_filter.mp hy).2⟩
          rcases hx with hx0 | hx4
          · rw [hx0] at hcard; omega
          · rw [hx4] at hcard; omega
        have hstep (a b : Fin 14)
            (hforb : ∀ y : {x : Fin 14 // x ∉ Γ}, y.1 = a →
              y ∉ kCoreVerts (deleteGraph obs3CounterGraph Γ) 2)
            (hnb : ∀ y : Fin 14, y ∉ Γ → obs3CounterGraph.Adj b y → y = a ∨
              ∀ z : Fin 14, z ∉ Γ → obs3CounterGraph.Adj b z → z = a ∨ z = y) :
            ∀ x : {x : Fin 14 // x ∉ Γ}, x.1 = b →
              x ∉ kCoreVerts (deleteGraph obs3CounterGraph Γ) 2 := by
          intro x hxb hmem
          have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph obs3CounterGraph Γ) 2 x hmem
          obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
            Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hdeg)
          rcases Finset.mem_filter.mp hy₁ with ⟨hy₁k, hadj₁⟩
          rcases Finset.mem_filter.mp hy₂ with ⟨hy₂k, hadj₂⟩
          change obs3CounterGraph.Adj x.1 y₁.1 at hadj₁
          change obs3CounterGraph.Adj x.1 y₂.1 at hadj₂
          rw [hxb] at hadj₁ hadj₂
          rcases hnb y₁.1 y₁.2 hadj₁ with h1a | h1u
          · exact hforb y₁ h1a hy₁k
          · rcases h1u y₂.1 y₂.2 hadj₂ with h2a | h21
            · exact hforb y₂ h2a hy₂k
            · exact hne (Subtype.ext h21.symm)
        have hno9 := hstep 0 9 (fun y hy => hno0 y (Or.inl hy)) (by decide)
        have hno10 := hstep 9 10 hno9 (by decide)
        have hno11 := hstep 10 11 hno10 (by decide)
        have hno12 := hstep 11 12 hno11 (by decide)
        have hno13 := hstep 12 13 hno12 (by decide)
        have hcases : ∀ w : Fin 14, w ∉ Γ →
            w = 0 ∨ w = 4 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by decide
        intro u
        rcases hcases u.1 u.2 with h | h | h | h | h | h | h
        · exact hno0 u (Or.inl h)
        · exact hno0 u (Or.inr h)
        · exact hno9 u h
        · exact hno10 u h
        · exact hno11 u h
        · exact hno12 u h
        · exact hno13 u h
      have hsurv_notMem : ∀ w : Fin 14,
          w ∈ ({0, 4, 9, 10, 11, 12, 13} : Finset (Fin 14)) → w ∉ Γ := by decide
      have hsurv_sub : ({0, 4, 9, 10, 11, 12, 13} : Finset (Fin 14)) ⊆
          affectedVertices obs3CounterGraph Γ := by
        intro w hw
        have hwΓ : w ∉ Γ := hsurv_notMem w hw
        refine (mem_affectedVertices_iff obs3CounterGraph Γ w).mpr ⟨hwΓ, ?_⟩
        have hlt2 : coreness (deleteGraph obs3CounterGraph Γ) ⟨w, hwΓ⟩ < 2 := by
          by_contra hge
          have hmem2 := (mem_kCoreVerts_iff_le_coreness _ _ 2).mpr (Nat.le_of_not_lt hge)
          rw [hcore2_empty] at hmem2
          exact Finset.notMem_empty _ hmem2
        have hge2 : 2 ≤ coreness obs3CounterGraph w := by
          by_cases h8 : w.1 < 8
          · rw [obs3_coreness_eq_three h8]; omega
          · rw [obs3_coreness_eq_two (by omega)]
        omega
      rw [tmcvObj_eq_card_affectedVertices]
      exact (show 7 ≤ #({0, 4, 9, 10, 11, 12, 13} : Finset (Fin 14)) by decide).trans
        (Finset.card_le_card hsurv_sub)
    have hpruned : tmcvOpt obs3CounterGraph (Γ.erase 8) 7 ≤ 6 := by
      obtain ⟨B, hBsub, -, heq⟩ := exists_tmcvObj_eq_tmcvOpt obs3CounterGraph (Γ.erase 8) 7
      rw [← heq]
      have hB6 : B ⊆ ({1, 2, 3, 5, 6, 7} : Finset (Fin 14)) :=
        hBsub.trans (by decide : Γ.erase 8 ⊆ {1, 2, 3, 5, 6, 7})
      have hdisjC8 : Disjoint ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14))
          ({1, 2, 3, 5, 6, 7} : Finset (Fin 14)) := by decide
      have hC_notMem : ∀ x : Fin 14, x ∈ ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) →
          x ∉ B :=
        fun x hx hxB => Finset.disjoint_left.mp hdisjC8 hx (hB6 hxB)
      -- The 8-cycle `{0, 4, 8, 9, 10, 11, 12, 13}` survives intact in `G \ B`, keeping `8..13`
      -- at coreness `2` (their original coreness), so none of `8..13` is affected.
      let C8 : Finset {x : Fin 14 // x ∉ B} :=
        Finset.univ.filter fun x => x.1 ∈ ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14))
      have hC8_deg : ∀ v ∈ ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)),
          2 ≤ #(({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)).filter
            (obs3CounterGraph.Adj v)) := by decide
      have hC8 : C8 ⊆ kCoreVerts (deleteGraph obs3CounterGraph B) 2 := by
        refine subset_kCoreVerts_of_minDegree fun x hx => ?_
        have hx8 : x.1 ∈ ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) :=
          (Finset.mem_filter.mp hx).2
        refine (hC8_deg x.1 hx8).trans (Finset.card_le_card_of_injOn
          (fun y => if hy : y ∉ B then ⟨y, hy⟩ else x) (fun y hy => ?_)
          (fun a ha b hb hab => ?_))
        · rcases Finset.mem_filter.mp hy with ⟨hy8, hadj⟩
          have hyB : y ∉ B := hC_notMem y hy8
          simp only [hyB, not_false_eq_true, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy8⟩, hadj⟩
        · have haB : a ∉ B := hC_notMem a (Finset.mem_filter.mp ha).1
          have hbB : b ∉ B := hC_notMem b (Finset.mem_filter.mp hb).1
          simp only [haB, hbB, not_false_eq_true, ↓reduceDIte, Subtype.mk.injEq] at hab
          exact hab
      have htail_ge8 : ∀ w : Fin 14,
          w ∉ (({0, 1, 2, 3} : Finset (Fin 14)) ∪ {4, 5, 6, 7}) →
            8 ≤ w.1 ∧ w ∈ ({0, 4, 8, 9, 10, 11, 12, 13} : Finset (Fin 14)) := by decide
      have haff_sub : affectedVertices obs3CounterGraph B ⊆
          ({0, 1, 2, 3} : Finset (Fin 14)) ∪ ({4, 5, 6, 7} : Finset (Fin 14)) := by
        intro w hw
        obtain ⟨hwB, hlt⟩ := (mem_affectedVertices_iff obs3CounterGraph B w).mp hw
        by_contra hnot
        obtain ⟨hwge8, hw8⟩ := htail_ge8 w hnot
        have hmem2 : (⟨w, hwB⟩ : {x : Fin 14 // x ∉ B}) ∈
            kCoreVerts (deleteGraph obs3CounterGraph B) 2 :=
          hC8 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw8⟩)
        have hge2 : 2 ≤ coreness (deleteGraph obs3CounterGraph B) ⟨w, hwB⟩ :=
          (mem_kCoreVerts_iff_le_coreness _ _ 2).mp hmem2
        have hcw := obs3_coreness_eq_two hwge8
        omega
      -- Each clique `{0, 1, 2, 3}` and `{4, 5, 6, 7}` contributes at most 3 affected vertices.
      have hclique_bound (K : Finset (Fin 14))
          (hK4 : K.card = 4)
          (hKadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → obs3CounterGraph.Adj a b)
          (hKcore : ∀ a ∈ K, coreness obs3CounterGraph a = 3) :
          #(affectedVertices obs3CounterGraph B ∩ K) ≤ 3 := by
        by_cases hdisj : Disjoint B K
        · have hsubK : (Finset.univ.filter fun x : {y : Fin 14 // y ∉ B} => x.1 ∈ K) ⊆
              kCoreVerts (deleteGraph obs3CounterGraph B) 3 := by
            refine subset_kCoreVerts_of_minDegree fun x hx => ?_
            have hxK : x.1 ∈ K := (Finset.mem_filter.mp hx).2
            have h3 : 3 ≤ #(K.erase x.1) := by
              rw [Finset.card_erase_of_mem hxK, hK4]
            refine h3.trans (Finset.card_le_card_of_injOn
              (fun y => if hy : y ∉ B then ⟨y, hy⟩ else x) (fun y hy => ?_)
              (fun a ha b hb hab => ?_))
            · rcases Finset.mem_erase.mp hy with ⟨hne, hyK⟩
              have hyB : y ∉ B := Finset.disjoint_right.mp hdisj hyK
              simp only [hyB, not_false_eq_true, ↓reduceDIte]
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK⟩,
                hKadj x.1 hxK y hyK hne.symm⟩
            · have haB : a ∉ B := Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp ha).2
              have hbB : b ∉ B := Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hb).2
              simp only [haB, hbB, not_false_eq_true, ↓reduceDIte, Subtype.mk.injEq] at hab
              exact hab
          have hempty : affectedVertices obs3CounterGraph B ∩ K = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwaff, hwK⟩
            obtain ⟨hwB, hlt⟩ := (mem_affectedVertices_iff obs3CounterGraph B w).mp hwaff
            have hmem3 := hsubK (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨w, hwB⟩, hwK⟩)
            have hge3 : 3 ≤ coreness (deleteGraph obs3CounterGraph B) ⟨w, hwB⟩ :=
              (mem_kCoreVerts_iff_le_coreness _ _ 3).mp hmem3
            have hcw := hKcore w hwK
            omega
          simp [hempty]
        · rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨z, hzB, hzK⟩ := hdisj
          have hsub : affectedVertices obs3CounterGraph B ∩ K ⊆ K.erase z := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwaff, hwK⟩
            obtain ⟨hwB, _⟩ := (mem_affectedVertices_iff obs3CounterGraph B w).mp hwaff
            exact Finset.mem_erase.mpr ⟨fun h => hwB (h ▸ hzB), hwK⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hzK, hK4] at hcard
          exact hcard
      have hK1_lt : ∀ a : Fin 14, a ∈ ({0, 1, 2, 3} : Finset (Fin 14)) → a.1 < 8 := by decide
      have hK2_lt : ∀ a : Fin 14, a ∈ ({4, 5, 6, 7} : Finset (Fin 14)) → a.1 < 8 := by decide
      have hA : #(affectedVertices obs3CounterGraph B ∩ {0, 1, 2, 3}) ≤ 3 :=
        hclique_bound {0, 1, 2, 3} (by decide) (by decide) fun a ha =>
          obs3_coreness_eq_three (hK1_lt a ha)
      have hB' : #(affectedVertices obs3CounterGraph B ∩ {4, 5, 6, 7}) ≤ 3 :=
        hclique_bound {4, 5, 6, 7} (by decide) (by decide) fun a ha =>
          obs3_coreness_eq_three (hK2_lt a ha)
      have hsplit : affectedVertices obs3CounterGraph B ⊆
          (affectedVertices obs3CounterGraph B ∩ {0, 1, 2, 3}) ∪
            (affectedVertices obs3CounterGraph B ∩ {4, 5, 6, 7}) := by
        intro w hw
        rcases Finset.mem_union.mp (haff_sub hw) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h2⟩)
      calc tmcvObj obs3CounterGraph B
          = #(affectedVertices obs3CounterGraph B) := tmcvObj_eq_card_affectedVertices _ _
        _ ≤ #((affectedVertices obs3CounterGraph B ∩ {0, 1, 2, 3}) ∪
              (affectedVertices obs3CounterGraph B ∩ {4, 5, 6, 7})) := Finset.card_le_card hsplit
        _ ≤ #(affectedVertices obs3CounterGraph B ∩ {0, 1, 2, 3}) +
              #(affectedVertices obs3CounterGraph B ∩ {4, 5, 6, 7}) := Finset.card_union_le _ _
        _ ≤ 6 := by omega
    omega

end Observation3Counterexample

end Papers.arxiv_2012_10036
