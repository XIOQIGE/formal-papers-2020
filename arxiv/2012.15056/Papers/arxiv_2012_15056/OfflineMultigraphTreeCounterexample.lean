module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15056.OfflineMultigraphTreeCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample to the Unrepaired `+ 12` Additive Term in Algorithm 4 (Theorem 3, Section 4.2)

This module constructs an explicit `4`-vertex multi-graph tree (a path `1 — 0 — 2 — 3` rooted at
`0`) with `104` unit-weighted edges and exact vertex bin bound `m = 12` on which Algorithm 4
(`alg4Run`, `main.tex:371-385`) assigns `34` distinct colors (`0, …, 33`) to edges incident to
vertex `2`, strictly exceeding `1.693 * 12 + 12 = 32.316`.

This complements the sharp `+ 23` repair proved in `OfflineMultigraphTree.lean`
(`theorem_treeBFS_harmonic12_repaired`, `theorem_offline_multigraphTree_harmonic12_repaired`).
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

/-! ### Explicit `4`-vertex multi-graph tree construction (`m = 12`) -/

private inductive CexEdge : Type
  | aSmall (k : Fin 10) (i : Fin (k.1 + 1))
  | aTiny (i : Fin 11)
  | bSmall (k : Fin 10) (j : Fin 2)
  | bTiny (j : Fin 2)
  | cZero (i : Fin 8)
  | cOne (i : Fin 8)
  deriving DecidableEq

private def cexEdgeEquiv :
    CexEdge ≃ ((k : Fin 10) × Fin (k.1 + 1)) ⊕ Fin 11 ⊕
      (Fin 10 × Fin 2) ⊕ Fin 2 ⊕ Fin 8 ⊕ Fin 8 where
  toFun
    | .aSmall k i => Sum.inl ⟨k, i⟩
    | .aTiny i => Sum.inr (Sum.inl i)
    | .bSmall k j => Sum.inr (Sum.inr (Sum.inl (k, j)))
    | .bTiny j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .cZero i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .cOne i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  invFun
    | Sum.inl ⟨k, i⟩ => .aSmall k i
    | Sum.inr (Sum.inl i) => .aTiny i
    | Sum.inr (Sum.inr (Sum.inl (k, j))) => .bSmall k j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .bTiny j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .cZero i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => .cOne i
  left_inv e := by cases e <;> rfl
  right_inv x := by
    rcases x with ⟨k, i⟩ | i | ⟨k, j⟩ | j | i | i <;> rfl

private local instance instFintypeCexEdge : Fintype CexEdge :=
  Fintype.ofEquiv _ cexEdgeEquiv.symm

private def cexGraph : Combinatorics.Multigraph (Fin 4) CexEdge where
  ends
    | .aSmall _ _ => s((0 : Fin 4), 1)
    | .aTiny _ => s((0 : Fin 4), 1)
    | .bSmall _ _ => s((0 : Fin 4), 2)
    | .bTiny _ => s((0 : Fin 4), 2)
    | .cZero _ => s((2 : Fin 4), 3)
    | .cOne _ => s((2 : Fin 4), 3)

private noncomputable def cexEps : ℝ := (1 : ℝ) / 10000

private noncomputable def cexWeight : CexEdge → ℝ
  | .aSmall k _ => (1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) + cexEps
  | .aTiny _ => (1 : ℝ) / 12 - 2 * cexEps
  | .bSmall k _ => (1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) + cexEps
  | .bTiny _ => (1 : ℝ) / 12
  | .cZero _ => (1 : ℝ) / 2 + cexEps
  | .cOne _ => (1 : ℝ) / 3 + cexEps

private def cexChildren : Fin 4 → List (Fin 4)
  | 0 => [1, 2]
  | 1 => []
  | 2 => [3]
  | 3 => []

private def cexBundleA : List CexEdge :=
  ((List.finRange 10).flatMap fun k ↦ (List.finRange (k.1 + 1)).map (CexEdge.aSmall k)) ++
    (List.finRange 11).map CexEdge.aTiny

private def cexBundleB : List CexEdge :=
  ((List.finRange 10).flatMap fun k ↦ [CexEdge.bSmall k 0, CexEdge.bSmall k 1]) ++
    [CexEdge.bTiny 0, CexEdge.bTiny 1]

private def cexBundleC : List CexEdge :=
  (List.finRange 8).map CexEdge.cZero ++ (List.finRange 8).map CexEdge.cOne

private def cexBundle : Fin 4 → Fin 4 → List CexEdge
  | 0, 1 => cexBundleA
  | 1, 0 => cexBundleA
  | 0, 2 => cexBundleB
  | 2, 0 => cexBundleB
  | 2, 3 => cexBundleC
  | 3, 2 => cexBundleC
  | _, _ => []

/-! ### Graph structure, traversal validity, weights, and `m = 12` bin packings -/

private def cexPathAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

private theorem cexGraph_adj_iff (u v : Fin 4) :
    cexGraph.Adj u v ↔ cexPathAdj u v := by
  rw [Combinatorics.Multigraph.adj_iff]
  constructor
  · rintro ⟨hne, e, he⟩
    cases e <;> simp only [cexGraph, Sym2.eq_iff] at he <;>
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [cexPathAdj]
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, CexEdge.aTiny 0, rfl⟩
    · exact ⟨by decide, CexEdge.aTiny 0, Sym2.eq_swap⟩
    · exact ⟨by decide, CexEdge.bTiny 0, rfl⟩
    · exact ⟨by decide, CexEdge.bTiny 0, Sym2.eq_swap⟩
    · exact ⟨by decide, CexEdge.cZero 0, rfl⟩
    · exact ⟨by decide, CexEdge.cZero 0, Sym2.eq_swap⟩

private def cexPathIso : cexGraph.toSimpleGraph ≃g SimpleGraph.pathGraph 4 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 3
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]
    fin_cases u <;> fin_cases v <;>
      simp [cexPathAdj, SimpleGraph.pathGraph_adj]

private theorem cexGraph_isMultigraphTree : IsMultigraphTree cexGraph := by
  refine isMultigraphTree_iff.2 ⟨?_, ?_, ?_⟩
  · rw [Combinatorics.Multigraph.isLoopless_iff]
    intro e
    cases e <;> simp [cexGraph]
  · have hadj01 : cexGraph.toSimpleGraph.Adj 0 1 := by
      rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]; simp [cexPathAdj]
    have hadj02 : cexGraph.toSimpleGraph.Adj 0 2 := by
      rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]; simp [cexPathAdj]
    have hadj23 : cexGraph.toSimpleGraph.Adj 2 3 := by
      rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]; simp [cexPathAdj]
    have hreach0 : ∀ v : Fin 4, cexGraph.toSimpleGraph.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj02.reachable
      · exact hadj02.reachable.trans hadj23.reachable
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  · have hP : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph_add_one 3
    intro v c hc
    exact hP.isAcyclic _ (hc.map (f := cexPathIso.toHom) cexPathIso.injective)

private theorem cexGraph_dist (v : Fin 4) :
    cexGraph.toSimpleGraph.dist 0 v = match v with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 := by
  have hT := cexGraph_isMultigraphTree.isTree
  have hadj01 : cexGraph.toSimpleGraph.Adj 0 1 := by
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]; simp [cexPathAdj]
  have hadj02 : cexGraph.toSimpleGraph.Adj 0 2 := by
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]; simp [cexPathAdj]
  have hadj23 : cexGraph.toSimpleGraph.Adj 2 3 := by
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff]; simp [cexPathAdj]
  fin_cases v
  · exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.2 hadj01
  · exact SimpleGraph.dist_eq_one_iff_adj.2 hadj02
  · dsimp only
    have hle : cexGraph.toSimpleGraph.dist 0 3 ≤ 2 :=
      cexGraph.toSimpleGraph.dist_le (SimpleGraph.Walk.cons hadj02
        (SimpleGraph.Walk.cons hadj23 SimpleGraph.Walk.nil))
    have hne0 : cexGraph.toSimpleGraph.dist 0 3 ≠ 0 := fun h0 ↦
      (by decide : (0 : Fin 4) ≠ 3) ((hT.connected.dist_eq_zero_iff).1 h0)
    have hne1 : cexGraph.toSimpleGraph.dist 0 3 ≠ 1 := by
      intro h1
      have hadj := SimpleGraph.dist_eq_one_iff_adj.1 h1
      rw [Combinatorics.Multigraph.toSimpleGraph_adj, cexGraph_adj_iff] at hadj
      simp [cexPathAdj] at hadj
    change cexGraph.toSimpleGraph.dist 0 3 = 2
    omega

private theorem cexGraph_isValidTreeTraversal :
    IsValidTreeTraversal cexGraph 0 cexChildren cexBundle := by
  refine isValidTreeTraversal_iff.2 ⟨?_, ?_⟩
  · intro u
    fin_cases u
    · refine ⟨by decide, fun v ↦ ?_⟩
      rw [isTreeChild_iff, cexGraph_adj_iff, cexGraph_dist, cexGraph_dist]
      fin_cases v <;> simp [cexChildren, cexPathAdj]
    · refine ⟨by decide, fun v ↦ ?_⟩
      rw [isTreeChild_iff, cexGraph_adj_iff, cexGraph_dist, cexGraph_dist]
      fin_cases v <;> simp [cexChildren, cexPathAdj]
    · refine ⟨by decide, fun v ↦ ?_⟩
      rw [isTreeChild_iff, cexGraph_adj_iff, cexGraph_dist, cexGraph_dist]
      fin_cases v <;> simp [cexChildren, cexPathAdj]
    · refine ⟨by decide, fun v ↦ ?_⟩
      rw [isTreeChild_iff, cexGraph_adj_iff, cexGraph_dist, cexGraph_dist]
      fin_cases v <;> simp [cexChildren, cexPathAdj]
  · have hndA : cexBundleA.Nodup := by
      rw [cexBundleA, List.nodup_append]
      refine ⟨?_, (List.nodup_finRange 11).map (fun _ _ h ↦ by injection h), ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ ↦ (List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl), ?_⟩
        refine (List.nodup_finRange 10).imp_of_mem fun {k₁ k₂} _ _ hne ↦ ?_
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro e h1 h2
        rcases List.mem_map.1 h1 with ⟨i₁, _, rfl⟩
        rcases List.mem_map.1 h2 with ⟨i₂, _, heq⟩
        cases heq
        exact hne rfl
      · intro a ha b hb hab
        rcases List.mem_flatMap.1 ha with ⟨k, _, hk⟩
        rcases List.mem_map.1 hk with ⟨i, _, rfl⟩
        rcases List.mem_map.1 hb with ⟨j, _, rfl⟩
        cases hab
    have hndB : cexBundleB.Nodup := by
      rw [cexBundleB, List.nodup_append]
      refine ⟨?_, by decide, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ ↦ by simp, ?_⟩
        refine (List.nodup_finRange 10).imp_of_mem fun {k₁ k₂} _ _ hne ↦ ?_
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro e h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h <;> exact hne rfl
      · intro a ha b hb hab
        rcases List.mem_flatMap.1 ha with ⟨k, _, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hb
        rcases hk with rfl | rfl <;> rcases hb with rfl | rfl <;> cases hab
    have hndC : cexBundleC.Nodup := by
      rw [cexBundleC, List.nodup_append]
      refine ⟨(List.nodup_finRange 8).map (fun _ _ h ↦ by injection h),
        (List.nodup_finRange 8).map (fun _ _ h ↦ by injection h), ?_⟩
      intro a ha b hb hab
      rcases List.mem_map.1 ha with ⟨i, _, rfl⟩
      rcases List.mem_map.1 hb with ⟨j, _, rfl⟩
      cases hab
    have hmemA : ∀ e : CexEdge, e ∈ cexBundleA ↔ cexGraph.IsLink e 0 1 := by
      intro e
      rw [Combinatorics.Multigraph.isLink_iff]
      cases e <;> simp [cexBundleA, cexGraph]
    have hmemB : ∀ e : CexEdge, e ∈ cexBundleB ↔ cexGraph.IsLink e 0 2 := by
      intro e
      rw [Combinatorics.Multigraph.isLink_iff]
      cases e with
      | bSmall k j =>
        fin_cases j <;> simp [cexBundleB, cexGraph]
      | bTiny j =>
        fin_cases j <;> simp [cexBundleB, cexGraph]
      | _ => simp [cexBundleB, cexGraph]
    have hmemC : ∀ e : CexEdge, e ∈ cexBundleC ↔ cexGraph.IsLink e 2 3 := by
      intro e
      rw [Combinatorics.Multigraph.isLink_iff]
      cases e <;> simp [cexBundleC, cexGraph]
    intro u v
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact ⟨hndA, hmemA⟩
      | exact ⟨hndA, fun e ↦ (hmemA e).trans (Combinatorics.Multigraph.isLink_comm cexGraph)⟩
      | exact ⟨hndB, hmemB⟩
      | exact ⟨hndB, fun e ↦ (hmemB e).trans (Combinatorics.Multigraph.isLink_comm cexGraph)⟩
      | exact ⟨hndC, hmemC⟩
      | exact ⟨hndC, fun e ↦ (hmemC e).trans (Combinatorics.Multigraph.isLink_comm cexGraph)⟩
      | exact ⟨List.nodup_nil, fun e ↦ by
          rw [Combinatorics.Multigraph.isLink_iff]
          cases e <;> simp [cexBundle, cexGraph]⟩

private theorem cexWeight_isUnit : IsUnitEdgeWeight cexWeight := by
  refine IsUnitEdgeWeight.of_forall fun e ↦ ?_
  cases e with
  | aSmall k _ | bSmall k _ =>
    have hk : k.1 < 10 := k.2
    have hpos : (0 : ℝ) < ((k.1 + 3 : ℕ) : ℝ) := by positivity
    have hge3 : (3 : ℝ) ≤ ((k.1 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k.1 + 3)
    have hle : (1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) ≤ (1 : ℝ) / 3 :=
      one_div_le_one_div_of_le (by norm_num) hge3
    refine IsUnitWeight.of_bounds (by unfold cexWeight cexEps; positivity) ?_
    unfold cexWeight cexEps; linarith
  | aTiny _ =>
    refine IsUnitWeight.of_bounds ?_ ?_ <;> (unfold cexWeight cexEps; norm_num)
  | bTiny _ =>
    refine IsUnitWeight.of_bounds ?_ ?_ <;> (unfold cexWeight; norm_num)
  | cZero _ =>
    refine IsUnitWeight.of_bounds ?_ ?_ <;> (unfold cexWeight cexEps; norm_num)
  | cOne _ =>
    refine IsUnitWeight.of_bounds ?_ ?_ <;> (unfold cexWeight cexEps; norm_num)

private theorem cexWeight_harmonicClass (e : CexEdge) :
    harmonicClass (cexWeight e) = match e with
      | .aSmall k _ => ⟨k.1 + 1, by omega⟩
      | .aTiny _ => 11
      | .bSmall k _ => ⟨k.1 + 1, by omega⟩
      | .bTiny _ => 11
      | .cZero _ => 0
      | .cOne _ => 1 := by
  cases e with
  | aSmall k _ | bSmall k _ =>
    have hk : k.1 < 10 := k.2
    refine harmonicClass_eq_of_bounds (by simp; omega) ?_ ?_
    · simp only [cexWeight, cexEps]
      push_cast
      have : (k.1 : ℝ) + 1 + 2 = (k.1 : ℝ) + 3 := by ring
      rw [this]
      norm_num
    · simp only [cexWeight, cexEps]
      have hpos2 : (0 : ℝ) < ((k.1 + 2 : ℕ) : ℝ) := by positivity
      have hpos3 : (0 : ℝ) < ((k.1 + 3 : ℕ) : ℝ) := by positivity
      have hprod : ((k.1 + 2 : ℕ) : ℝ) * ((k.1 + 3 : ℕ) : ℝ) ≤ 132 := by
        have h1 : (k.1 + 2) * (k.1 + 3) ≤ 11 * 12 := Nat.mul_le_mul (by omega) (by omega)
        exact_mod_cast h1
      have hdiff : (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) - (1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) =
          1 / (((k.1 + 2 : ℕ) : ℝ) * ((k.1 + 3 : ℕ) : ℝ)) := by
        field_simp
        push_cast
        ring
      have hge : (1 : ℝ) / 132 ≤ 1 / (((k.1 + 2 : ℕ) : ℝ) * ((k.1 + 3 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hpos2 hpos3) hprod
      rw [show k.1 + 1 + 1 = k.1 + 2 by omega]
      linarith
  | aTiny _ =>
    exact harmonicClass_eq_eleven_iff.2 (by unfold cexWeight cexEps; norm_num)
  | bTiny _ =>
    exact harmonicClass_eq_eleven_iff.2 (by unfold cexWeight; norm_num)
  | cZero _ =>
    exact harmonicClass_eq_of_bounds (by simp) (by unfold cexWeight cexEps; norm_num)
      (by unfold cexWeight cexEps; norm_num)
  | cOne _ =>
    exact harmonicClass_eq_of_bounds (by simp) (by unfold cexWeight cexEps; norm_num)
      (by unfold cexWeight cexEps; norm_num)

private def binW : CexEdge → ℕ
  | .aSmall k _ => k.1
  | .bSmall k j => if j.1 = 0 then k.1 else if k.1 = 0 then 11 else k.1 - 1
  | .aTiny _ => 10
  | .bTiny j => if j.1 = 0 then 10 else 11
  | _ => 0

private def binU : CexEdge → ℕ
  | .bSmall k j =>
    if k.1 = 0 then 0
    else if k.1 = 1 then if j.1 = 0 then 0 else 1
    else if k.1 ≤ 3 then 1
    else if k.1 ≤ 7 then 2
    else 3
  | .bTiny _ => 3
  | .cZero i => 4 + i.1
  | .cOne i => 4 + i.1
  | _ => 0

private theorem sum_filter_eq_of_list {ι : Type*} (s : Finset ι) (l : List ι)
    (hl : l.Nodup) (heq : ∀ x, x ∈ s ↔ x ∈ l) (f : ι → ℝ) :
    ∑ x ∈ s, f x = (l.map f).sum := by
  classical
  have hs : s = l.toFinset := by ext x; simp [heq]
  rw [hs, List.sum_toFinset _ hl]

private theorem cexGraph_hasVertexBinBound : HasVertexBinBound cexGraph cexWeight 12 := by
  have hpackW : CanPackInBins (incidentEdges cexGraph 0) cexWeight 12 := by
    refine canPackInBins_iff.2 ⟨binW, ?_, ?_⟩
    · intro e _
      cases e with
      | aSmall k _ => simp [binW]; omega
      | bSmall k j => simp only [binW]; split_ifs <;> omega
      | aTiny _ => simp [binW]
      | bTiny j => simp only [binW]; split_ifs <;> omega
      | cZero _ => simp [binW]
      | cOne _ => simp [binW]
    · intro c hc
      by_cases hc9 : c < 9
      · let k : Fin 10 := ⟨c, by omega⟩
        let k' : Fin 10 := ⟨c + 1, by omega⟩
        let l : List CexEdge :=
          (List.finRange (k.1 + 1)).map (CexEdge.aSmall k) ++
            [CexEdge.bSmall k 0, CexEdge.bSmall k' 1]
        have hl_nd : l.Nodup := by
          rw [List.nodup_append]
          refine ⟨(List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl),
            by simp [k, k'], ?_⟩
          intro a ha b hb hab
          rcases List.mem_map.1 ha with ⟨i, _, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> cases hab
        have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 0).filter (fun e ↦ binW e = c) ↔ e ∈ l := by
          intro e
          simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
            l, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          cases e with
          | aSmall k₀ i =>
            simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, CexEdge.aSmall.injEq,
              reduceCtorEq, or_false]
            constructor
            · intro h
              have hk_eq : k₀ = k := Fin.ext h
              subst hk_eq
              exact ⟨i, rfl, HEq.rfl⟩
            · rintro ⟨j, rfl, _⟩; rfl
          | bSmall k₀ j =>
            fin_cases j
            · simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, Fin.isValue,
                ↓reduceIte, reduceCtorEq, exists_false, CexEdge.bSmall.injEq, false_or,
                Fin.zero_eta, and_true, Fin.zero_ne_one, and_false, or_false]
              exact ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
            · simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, Fin.isValue,
                one_ne_zero, ↓reduceIte, reduceCtorEq, exists_false, CexEdge.bSmall.injEq, false_or,
                Fin.mk_one, and_true, (by decide : (1 : Fin 2) ≠ 0), and_false]
              constructor
              · intro h
                by_cases hk0 : k₀.1 = 0
                · simp [hk0] at h; omega
                · simp only [hk0, ↓reduceIte] at h
                  exact Fin.ext (by simp [k']; omega)
              · rintro rfl
                simp [k']
          | aTiny _ => simp [cexGraph, binW]; omega
          | bTiny j => fin_cases j <;> (simp [cexGraph, binW]; omega)
          | cZero _ => simp [cexGraph]
          | cOne _ => simp [cexGraph]
        rw [sum_filter_eq_of_list _ l hl_nd hl_eq cexWeight]
        simp only [l, List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        have hmap_const : ((List.finRange (k.1 + 1)).map
            (cexWeight ∘ CexEdge.aSmall k)).sum =
            ((k.1 + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) + cexEps) := by
          have : (List.finRange (k.1 + 1)).map (cexWeight ∘ CexEdge.aSmall k) =
              List.replicate (k.1 + 1) ((1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) + cexEps) := by
            apply List.ext_getElem
            · simp
            · intro i hi _; simp [cexWeight]
          rw [this, List.sum_replicate, nsmul_eq_mul]
        rw [hmap_const]
        simp only [cexWeight, k, k', cexEps]
        have hpos3 : (0 : ℝ) < ((c + 3 : ℕ) : ℝ) := by positivity
        have hpos4 : (0 : ℝ) < ((c + 4 : ℕ) : ℝ) := by positivity
        have hprod : ((c + 3 : ℕ) : ℝ) * ((c + 4 : ℕ) : ℝ) ≤ 132 := by
          have : (c + 3) * (c + 4) ≤ 11 * 12 := Nat.mul_le_mul (by omega) (by omega)
          exact_mod_cast this
        have hceps : ((c + 3 : ℕ) : ℝ) * ((1 : ℝ) / 10000) ≤ (11 : ℝ) / 10000 := by
          have : ((c + 3 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (by omega : c + 3 ≤ 11)
          linarith
        have hmain : ((c + 2 : ℕ) : ℝ) / ((c + 3 : ℕ) : ℝ) + (1 : ℝ) / ((c + 4 : ℕ) : ℝ) =
            1 - 1 / (((c + 3 : ℕ) : ℝ) * ((c + 4 : ℕ) : ℝ)) := by
          field_simp
          push_cast
          ring
        have hge : (1 : ℝ) / 132 ≤ 1 / (((c + 3 : ℕ) : ℝ) * ((c + 4 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hpos3 hpos4) hprod
        have halg : ((c + 1 : ℕ) : ℝ) * (1 / ((c + 3 : ℕ) : ℝ) + 1 / 10000) +
            (1 / ((c + 3 : ℕ) : ℝ) + 1 / 10000 + (1 / ((c + 1 + 3 : ℕ) : ℝ) + 1 / 10000)) =
            (((c + 2 : ℕ) : ℝ) / ((c + 3 : ℕ) : ℝ) + 1 / ((c + 4 : ℕ) : ℝ)) +
              ((c + 3 : ℕ) : ℝ) * (1 / 10000) := by
          rw [show c + 1 + 3 = c + 4 by omega]
          push_cast
          ring
        linarith
      · have hc_cases : c = 9 ∨ c = 10 ∨ c = 11 := by omega
        rcases hc_cases with rfl | rfl | rfl
        · -- Bin 9: `aSmall 9` (10 copies) + `bSmall 9 0` (1 copy)
          let l : List CexEdge :=
            (List.finRange 10).map (CexEdge.aSmall 9) ++ [CexEdge.bSmall 9 0]
          have hl_nd : l.Nodup := by
            rw [List.nodup_append]
            refine ⟨(List.nodup_finRange 10).map (fun _ _ h ↦ by cases h; rfl), by simp, ?_⟩
            intro a ha b hb hab
            rcases List.mem_map.1 ha with ⟨i, _, rfl⟩
            rw [List.mem_singleton.1 hb] at hab; cases hab
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 0).filter (fun e ↦ binW e = 9) ↔ e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
            cases e with
            | aSmall k₀ i =>
              simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, CexEdge.aSmall.injEq,
                reduceCtorEq, or_false]
              constructor
              · intro h
                have hk_eq : k₀ = 9 := Fin.ext h
                subst hk_eq
                exact ⟨i, rfl, HEq.rfl⟩
              · rintro ⟨_, rfl, _⟩; rfl
            | bSmall k₀ j =>
              fin_cases j
              · simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, Fin.isValue,
                  ↓reduceIte, reduceCtorEq, exists_false, CexEdge.bSmall.injEq,
                  false_or, Fin.zero_eta, and_true]
                exact ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
              · simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, Fin.isValue,
                  one_ne_zero, ↓reduceIte, reduceCtorEq, exists_false,
                  CexEdge.bSmall.injEq, false_or, Fin.mk_one,
                  (by decide : (1 : Fin 2) ≠ 0), and_false, iff_false]
                have := k₀.2; split_ifs <;> omega
            | aTiny _ => simp [cexGraph, binW]
            | bTiny j => fin_cases j <;> simp [cexGraph, binW]
            | cZero _ => simp [cexGraph]
            | cOne _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l hl_nd hl_eq cexWeight]
          simp [l, List.finRange, cexWeight, cexEps]; norm_num
        · -- Bin 10: `aTiny` (11 copies) + `bTiny 0` (1 copy)
          let l : List CexEdge := (List.finRange 11).map CexEdge.aTiny ++ [CexEdge.bTiny 0]
          have hl_nd : l.Nodup := by
            rw [List.nodup_append]
            refine ⟨(List.nodup_finRange 11).map (fun _ _ h ↦ by cases h; rfl), by simp, ?_⟩
            intro a ha b hb hab
            rcases List.mem_map.1 ha with ⟨i, _, rfl⟩
            rw [List.mem_singleton.1 hb] at hab; cases hab
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 0).filter (fun e ↦ binW e = 10) ↔
              e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
            cases e with
            | aSmall k₀ _ => have := k₀.2; simp [cexGraph, binW]; omega
            | bSmall k₀ j =>
              have := k₀.2
              fin_cases j
              · simp [cexGraph, binW]; omega
              · simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, Fin.isValue,
                  one_ne_zero, ↓reduceIte, reduceCtorEq, exists_false, or_self, iff_false]
                split_ifs <;> omega
            | aTiny i => simp [cexGraph, binW]
            | bTiny j => fin_cases j <;> simp [cexGraph, binW]
            | cZero _ => simp [cexGraph]
            | cOne _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l hl_nd hl_eq cexWeight]
          simp [l, List.finRange, cexWeight, cexEps]; norm_num
        · -- Bin 11: `bSmall 0 1` + `bTiny 1`
          let l : List CexEdge := [CexEdge.bSmall 0 1, CexEdge.bTiny 1]
          have hl_nd : l.Nodup := by decide
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 0).filter (fun e ↦ binW e = 11) ↔
              e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_cons, List.not_mem_nil, or_false]
            cases e with
            | aSmall k₀ _ => have := k₀.2; simp [cexGraph, binW]; omega
            | bSmall k₀ j =>
              have := k₀.2
              fin_cases j
              · simp [cexGraph, binW]; omega
              · simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binW, Fin.isValue,
                  one_ne_zero, ↓reduceIte, CexEdge.bSmall.injEq, Fin.mk_one,
                  and_true, reduceCtorEq, or_false]
                by_cases hk0 : k₀.1 = 0
                · have hk_eq : k₀ = 0 := Fin.ext hk0
                  simp [hk_eq]
                · simp only [hk0, ↓reduceIte]
                  exact ⟨fun h ↦ by omega, fun h ↦ absurd (congrArg Fin.val h) hk0⟩
            | aTiny _ => simp [cexGraph, binW]
            | bTiny j => fin_cases j <;> simp [cexGraph, binW]
            | cZero _ => simp [cexGraph]
            | cOne _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l hl_nd hl_eq cexWeight]
          simp [l, cexWeight, cexEps]; norm_num
  have hpackU : CanPackInBins (incidentEdges cexGraph 2) cexWeight 12 := by
    refine canPackInBins_iff.2 ⟨binU, ?_, ?_⟩
    · intro e _
      cases e with
      | bSmall k j => simp only [binU]; split_ifs <;> omega
      | bTiny _ => simp [binU]
      | cZero i => simp [binU]; omega
      | cOne i => simp [binU]; omega
      | _ => simp [binU]
    · intro c hc
      by_cases hc4 : c < 4
      · have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · let l : List CexEdge := [CexEdge.bSmall 0 0, CexEdge.bSmall 0 1, CexEdge.bSmall 1 0]
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 2).filter (fun e ↦ binU e = 0) ↔ e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_cons, List.not_mem_nil, or_false]
            cases e with
            | bSmall k j => fin_cases k <;> fin_cases j <;> decide
            | bTiny j => fin_cases j <;> decide
            | cZero i => fin_cases i <;> decide
            | cOne i => fin_cases i <;> decide
            | aSmall _ _ => simp [cexGraph]
            | aTiny _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l (by decide) hl_eq cexWeight]
          simp [l, cexWeight, cexEps]; norm_num
        · let l : List CexEdge :=
            [CexEdge.bSmall 1 1, CexEdge.bSmall 2 0, CexEdge.bSmall 2 1,
              CexEdge.bSmall 3 0, CexEdge.bSmall 3 1]
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 2).filter (fun e ↦ binU e = 1) ↔ e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_cons, List.not_mem_nil, or_false]
            cases e with
            | bSmall k j => fin_cases k <;> fin_cases j <;> decide
            | bTiny j => fin_cases j <;> decide
            | cZero i => fin_cases i <;> decide
            | cOne i => fin_cases i <;> decide
            | aSmall _ _ => simp [cexGraph]
            | aTiny _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l (by decide) hl_eq cexWeight]
          simp [l, cexWeight, cexEps]; norm_num
        · let l : List CexEdge :=
            [CexEdge.bSmall 4 0, CexEdge.bSmall 4 1, CexEdge.bSmall 5 0, CexEdge.bSmall 5 1,
              CexEdge.bSmall 6 0, CexEdge.bSmall 6 1, CexEdge.bSmall 7 0, CexEdge.bSmall 7 1]
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 2).filter (fun e ↦ binU e = 2) ↔ e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_cons, List.not_mem_nil, or_false]
            cases e with
            | bSmall k j => fin_cases k <;> fin_cases j <;> decide
            | bTiny j => fin_cases j <;> decide
            | cZero i => fin_cases i <;> decide
            | cOne i => fin_cases i <;> decide
            | aSmall _ _ => simp [cexGraph]
            | aTiny _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l (by decide) hl_eq cexWeight]
          simp [l, cexWeight, cexEps]; norm_num
        · let l : List CexEdge :=
            [CexEdge.bSmall 8 0, CexEdge.bSmall 8 1, CexEdge.bSmall 9 0, CexEdge.bSmall 9 1,
              CexEdge.bTiny 0, CexEdge.bTiny 1]
          have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 2).filter (fun e ↦ binU e = 3) ↔ e ∈ l := by
            intro e
            simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
              l, List.mem_cons, List.not_mem_nil, or_false]
            cases e with
            | bSmall k j => fin_cases k <;> fin_cases j <;> decide
            | bTiny j => fin_cases j <;> decide
            | cZero i => fin_cases i <;> decide
            | cOne i => fin_cases i <;> decide
            | aSmall _ _ => simp [cexGraph]
            | aTiny _ => simp [cexGraph]
          rw [sum_filter_eq_of_list _ l (by decide) hl_eq cexWeight]
          simp [l, cexWeight, cexEps]; norm_num
      · let i₀ : Fin 8 := ⟨c - 4, by omega⟩
        let l : List CexEdge := [CexEdge.cZero i₀, CexEdge.cOne i₀]
        have hl_nd : l.Nodup := by simp [l]
        have hl_eq : ∀ e, e ∈ (incidentEdges cexGraph 2).filter (fun e ↦ binU e = c) ↔ e ∈ l := by
          intro e
          simp only [Finset.mem_filter, mem_incidentEdges, Combinatorics.Multigraph.inc_iff,
            l, List.mem_cons, List.not_mem_nil, or_false]
          cases e with
          | bSmall k j =>
            simp only [cexGraph, Sym2.mem_iff, or_true, true_and, binU, reduceCtorEq, or_self,
              iff_false]
            split_ifs <;> omega
          | bTiny _ => simp [cexGraph, binU]; omega
          | cZero i =>
            simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binU, CexEdge.cZero.injEq,
              reduceCtorEq, or_false]
            exact ⟨fun h ↦ Fin.ext (by simp [i₀]; omega), fun h ↦ by subst h; simp [i₀]; omega⟩
          | cOne i =>
            simp only [cexGraph, Sym2.mem_iff, true_or, true_and, binU, reduceCtorEq,
              CexEdge.cOne.injEq, false_or]
            exact ⟨fun h ↦ Fin.ext (by simp [i₀]; omega), fun h ↦ by subst h; simp [i₀]; omega⟩
          | aSmall _ _ => simp [cexGraph]
          | aTiny _ => simp [cexGraph]
        rw [sum_filter_eq_of_list _ l hl_nd hl_eq cexWeight]
        simp [l, cexWeight, cexEps]; norm_num
  refine HasVertexBinBound.of_forall fun v ↦ ?_
  fin_cases v
  · exact hpackW
  · refine hpackW.mono_subset ?_ (fun e _ ↦ (cexWeight_isUnit.apply e).nonneg)
    intro e he
    simp only [mem_incidentEdges, Combinatorics.Multigraph.inc_iff] at he ⊢
    cases e <;> simp_all [cexGraph]
  · exact hpackU
  · refine hpackU.mono_subset ?_ (fun e _ ↦ (cexWeight_isUnit.apply e).nonneg)
    intro e he
    simp only [mem_incidentEdges, Combinatorics.Multigraph.inc_iff] at he ⊢
    cases e <;> simp_all [cexGraph]

/-! ### Exact trace of Algorithm 4 (`alg4Run`) on `cexGraph` -/

private theorem pack_same_class_fit {M : ℕ} (w : CexEdge → ℝ) (cls : CexEdge → Fin M)
    (t : Fin M) (val : ℝ) :
    ∀ (es : List CexEdge) (st : VertexPackState CexEdge M),
      (∀ e ∈ es, cls e = t ∧ w e = val) →
      st.openLoad t + (es.length : ℝ) * val ≤ 1 →
      0 ≤ val →
      st.openCol t ∈ st.used →
      (vertexPackRun w cls st es).used = st.used ∧
      (vertexPackRun w cls st es).openCol = st.openCol ∧
      (vertexPackRun w cls st es).openLoad =
        Function.update st.openLoad t (st.openLoad t + (es.length : ℝ) * val) ∧
      (∀ e ∈ es, (vertexPackRun w cls st es).colorOf e = st.openCol t) ∧
      (∀ e ∉ es, (vertexPackRun w cls st es).colorOf e = st.colorOf e)
  | [], st, _, _, _, _ => by
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    ext s
    by_cases hs : s = t <;> simp [hs]
  | e :: es, st, hcls, hfit, hnn, hmem => by
    have he := hcls e List.mem_cons_self
    have hfit1 : st.openLoad (cls e) + w e ≤ 1 := by
      rw [he.1, he.2]
      have hlen : (0 : ℝ) ≤ (es.length : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (es.length : ℝ) * val := mul_nonneg hlen hnn
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hfit
      linarith
    have hstep := vertexPackStep_of_le w cls st e hfit1
    have hused1 : insert (st.openCol (cls e)) st.used = st.used :=
      Finset.insert_eq_of_mem (he.1.symm ▸ hmem)
    rw [he.1, he.2, Finset.insert_eq_of_mem hmem] at hstep
    have hfit' : (vertexPackStep w cls st e).openLoad t + (es.length : ℝ) * val ≤ 1 := by
      rw [hstep]
      simp only [Function.update_self, List.length_cons, Nat.cast_add, Nat.cast_one] at hfit ⊢
      linarith
    have ih := pack_same_class_fit w cls t val es (vertexPackStep w cls st e)
      (fun x hx ↦ hcls x (List.mem_cons_of_mem _ hx)) hfit' hnn (by rw [hstep]; exact hmem)
    rw [vertexPackRun_cons]
    refine ⟨by rw [ih.1, hstep], by rw [ih.2.1, hstep], ?_, ?_, ?_⟩
    · rw [ih.2.2.1, hstep]
      ext s
      by_cases hs : s = t
      · subst hs; simp only [Function.update_self, List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      · simp [Function.update_of_ne hs]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hxs
      · by_cases hmem' : x ∈ es
        · rw [ih.2.2.2.1 x hmem', hstep]
        · rw [ih.2.2.2.2 x hmem', hstep]; simp
      · rw [ih.2.2.2.1 x hxs, hstep]
    · intro x hx
      have hne : x ≠ e := fun h ↦ hx (h ▸ List.mem_cons_self)
      have hnot : x ∉ es := fun h ↦ hx (List.mem_cons_of_mem _ h)
      rw [ih.2.2.2.2 x hnot, hstep]; simp [hne]

/-- **Counterexample to the unrepaired `+ 12` additive bound for Algorithm 4**
(`main.tex:338-340`, `371-385`): on `cexGraph` (`4`-vertex multi-graph tree with `m = 12`),
Algorithm 4 (`alg4Run`) assigns all `34` colors `0, …, 33` to edges incident to vertex `2`,
strictly exceeding `1.693 * 12 + 12 = 32.316`. -/
theorem theorem_offline_multigraphTree_harmonic12_counterexample :
    ∃ (V : Type) (E : Type) (_ : Fintype V) (_ : Fintype E)
      (G : Combinatorics.Multigraph V E) (r : V)
      (childrenOf : V → List V) (bundleOf : V → V → List E)
      (w : E → ℝ),
      IsMultigraphTree G ∧
      IsValidTreeTraversal G r childrenOf bundleOf ∧
      IsUnitEdgeWeight w ∧
      HasVertexBinBound G w 12 ∧
      ∃ (u : V) (e : E),
        let col := (alg4Run w childrenOf bundleOf r (Fintype.card V)).colorOf
        G.Inc e u ∧
        (1693 : ℝ) / 1000 * 12 + 12 < ((col e : ℕ) : ℝ) + 1 ∧
        (1693 : ℝ) / 1000 * 12 + 12 < (((incidentEdges G u).image col).card : ℝ) := by
  classical
  -- Evaluate the 4 BFS steps once: step 0 visits `0` (bundles A & B), step 1 visits `1`
  -- (no children), step 2 visits `2` (bundle C), step 3 visits `3` (no children).
  let cls : CexEdge → Fin 12 := fun e ↦ harmonicClass (cexWeight e)
  let st0 : VertexPackState CexEdge 12 :=
    initVertexPackState cexWeight (fun _ ↦ 0) ⟨(0 : Fin 4), [], fun t ↦ t.1⟩
  have hst0_used : st0.used = Finset.range 12 := by
    rw [initVertexPackState_used]
    ext c
    simp only [List.toFinset_nil, Finset.image_empty, Finset.empty_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  have hst0_open : st0.openCol = fun t ↦ t.1 := initVertexPackState_openCol _ _ _
  have hst0_load : st0.openLoad = fun _ ↦ 0 := by
    ext t; rw [initVertexPackState_openLoad]; simp
  let loadA : Fin 12 → ℝ := fun t ↦
    if t.1 = 0 then 0
    else if t.1 ≤ 10 then (t.1 : ℝ) * ((1 : ℝ) / ((t.1 + 2 : ℕ) : ℝ) + cexEps)
    else 11 * ((1 : ℝ) / 12 - 2 * cexEps)
  have hA_loop : ∀ (n : ℕ) (hn : n ≤ 10),
      let stA := vertexPackRun cexWeight cls st0
        (((List.finRange 10).take n).flatMap fun k ↦
          (List.finRange (k.1 + 1)).map (CexEdge.aSmall k))
      stA.used = Finset.range 12 ∧
      stA.openCol = (fun t ↦ t.1) ∧
      stA.openLoad = fun t ↦
        if 1 ≤ t.1 ∧ t.1 ≤ n then
          (t.1 : ℝ) * ((1 : ℝ) / ((t.1 + 2 : ℕ) : ℝ) + cexEps)
        else 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simpa using hst0_used, by simpa using hst0_open, ?_⟩
      ext t
      have hfalse : ¬ (1 ≤ t.1 ∧ t.1 ≤ 0) := by omega
      rw [List.take_zero, List.flatMap_nil, vertexPackRun_nil, hst0_load]
      simp only [hfalse, ↓reduceIte]
    | succ n ih =>
      intro hn
      have htake : (List.finRange 10).take (n + 1) =
          (List.finRange 10).take n ++ [⟨n, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rcases ih (by omega) with ⟨hused, hopen, hload⟩
      dsimp only
      rw [htake, List.flatMap_append, vertexPackRun_append, List.flatMap_singleton]
      set stPrev := vertexPackRun cexWeight cls st0
        (((List.finRange 10).take n).flatMap fun k ↦
          (List.finRange (k.1 + 1)).map (CexEdge.aSmall k))
      let k : Fin 10 := ⟨n, by omega⟩
      let t : Fin 12 := ⟨n + 1, by omega⟩
      have hload_t : stPrev.openLoad t = 0 := by
        rw [hload]; simp [t]
      have hfit : stPrev.openLoad t +
          (((List.finRange (k.1 + 1)).map (CexEdge.aSmall k)).length : ℝ) *
            ((1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) + cexEps) ≤ 1 := by
        rw [hload_t, zero_add, List.length_map, List.length_finRange]
        simp only [k, cexEps]
        have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        have hle1 : ((n + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ (10 : ℝ) / 12 := by
          rw [div_le_div_iff₀ hpos (by norm_num)]
          have : (n + 1 : ℕ) * 12 ≤ 10 * (n + 3) := by omega
          exact_mod_cast this
        have hle2 : ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / 10000) ≤ (10 : ℝ) / 10000 := by
          have : ((n + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (by omega : n + 1 ≤ 10)
          linarith
        have : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 3 : ℕ) : ℝ) + 1 / 10000) =
            ((n + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * (1 / 10000) := by ring
        linarith
      have hpack := pack_same_class_fit cexWeight cls t
        ((1 : ℝ) / ((k.1 + 3 : ℕ) : ℝ) + cexEps)
        ((List.finRange (k.1 + 1)).map (CexEdge.aSmall k)) stPrev
        (fun e he ↦ by
          rcases List.mem_map.1 he with ⟨i, _, rfl⟩
          exact ⟨by simpa [cls, t, k] using cexWeight_harmonicClass (CexEdge.aSmall k i), rfl⟩)
        hfit (by unfold cexEps; positivity) (by rw [hused, hopen]; simp [t]; omega)
      refine ⟨hpack.1.trans hused, hpack.2.1.trans hopen, ?_⟩
      rw [hpack.2.2.1]
      ext s
      by_cases hst : s = t
      · subst hst
        have hcond : 1 ≤ t.1 ∧ t.1 ≤ n + 1 := by simp [t]
        rw [Function.update_self, hload_t, zero_add, List.length_map, List.length_finRange]
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, t, k]
      · rw [Function.update_of_ne hst, hload]
        have hsne : s.1 ≠ n + 1 := fun h ↦ hst (Fin.ext h)
        by_cases hle : 1 ≤ s.1 ∧ s.1 ≤ n
        · simp [hle.1, hle.2, Nat.le_succ_of_le hle.2]
        · have hle' : ¬ (1 ≤ s.1 ∧ s.1 ≤ n + 1) := by omega
          simp [hle, hle']
  set stA := vertexPackRun cexWeight cls st0 cexBundleA
  have hstA : stA.used = Finset.range 12 ∧ stA.openCol = (fun t ↦ t.1) ∧
      stA.openLoad = loadA := by
    have h10 := hA_loop 10 le_rfl
    rw [List.take_of_length_le (by simp)] at h10
    rcases h10 with ⟨hused10, hopen10, hload10⟩
    rw [show stA = vertexPackRun cexWeight cls
        (vertexPackRun cexWeight cls st0
          ((List.finRange 10).flatMap fun k ↦
            (List.finRange (k.1 + 1)).map (CexEdge.aSmall k)))
        ((List.finRange 11).map CexEdge.aTiny) by
      simp [stA, cexBundleA, vertexPackRun_append]]
    have hload11 : (vertexPackRun cexWeight cls st0
        ((List.finRange 10).flatMap fun k ↦
          (List.finRange (k.1 + 1)).map (CexEdge.aSmall k))).openLoad 11 = 0 := by
      rw [hload10]; simp
    have hpack11 := pack_same_class_fit cexWeight cls 11 ((1 : ℝ) / 12 - 2 * cexEps)
      ((List.finRange 11).map CexEdge.aTiny) _
      (fun e he ↦ by
        rcases List.mem_map.1 he with ⟨i, _, rfl⟩
        exact ⟨by simpa [cls] using cexWeight_harmonicClass (CexEdge.aTiny i), rfl⟩)
      (by rw [hload11]; simp [cexEps]; norm_num)
      (by unfold cexEps; norm_num) (by rw [hused10, hopen10]; simp)
    refine ⟨hpack11.1.trans hused10, hpack11.2.1.trans hopen10, ?_⟩
    rw [hpack11.2.2.1]
    ext t
    by_cases ht11 : t = 11
    · subst ht11
      simp [loadA, hload11]
    · rw [Function.update_of_ne ht11, hload10]
      have htlt : t.1 ≤ 10 := by
        have := t.2
        have : t.1 ≠ 11 := fun h ↦ ht11 (Fin.ext h)
        omega
      by_cases ht0 : t.1 = 0
      · simp [loadA, ht0]
      · have hge1 : 1 ≤ t.1 := by omega
        simp only [loadA, ht0, hge1, htlt, and_self, ↓reduceIte]
  have hB_loop : ∀ (n : ℕ) (hn : n ≤ 10),
      let stB := vertexPackRun cexWeight cls stA
        (((List.finRange 10).take n).flatMap fun k ↦
          [CexEdge.bSmall k 0, CexEdge.bSmall k 1])
      stB.used = Finset.range (12 + n) ∧
      stB.openCol = (fun t ↦ if 1 ≤ t.1 ∧ t.1 ≤ n then 11 + t.1 else t.1) ∧
      stB.openLoad = (fun t ↦
        if 1 ≤ t.1 ∧ t.1 ≤ n then (1 : ℝ) / ((t.1 + 2 : ℕ) : ℝ) + cexEps else loadA t) ∧
      (∀ (k : Fin 10), k.1 < n →
        stB.colorOf (CexEdge.bSmall k 0) = k.1 + 1 ∧
        stB.colorOf (CexEdge.bSmall k 1) = 12 + k.1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by simpa using hstA.1, ?_, ?_, fun k hk ↦ by omega⟩
      · ext t
        have hfalse : ¬ (1 ≤ t.1 ∧ t.1 ≤ 0) := by omega
        rw [List.take_zero, List.flatMap_nil, vertexPackRun_nil, hstA.2.1]
        simp only [hfalse, ↓reduceIte]
      · ext t
        have hfalse : ¬ (1 ≤ t.1 ∧ t.1 ≤ 0) := by omega
        rw [List.take_zero, List.flatMap_nil, vertexPackRun_nil, hstA.2.2]
        simp only [hfalse, ↓reduceIte]
    | succ n ih =>
      intro hn
      have htake : (List.finRange 10).take (n + 1) =
          (List.finRange 10).take n ++ [⟨n, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rcases ih (by omega) with ⟨hused, hopen, hload, hcols⟩
      dsimp only
      rw [htake, List.flatMap_append, vertexPackRun_append, List.flatMap_singleton,
        vertexPackRun_cons, vertexPackRun_cons, vertexPackRun_nil]
      set stPrev := vertexPackRun cexWeight cls stA
        (((List.finRange 10).take n).flatMap fun k ↦
          [CexEdge.bSmall k 0, CexEdge.bSmall k 1])
      let k : Fin 10 := ⟨n, by omega⟩
      let t : Fin 12 := ⟨n + 1, by omega⟩
      have hcls0 : cls (CexEdge.bSmall k 0) = t := by
        simpa [cls, t, k] using cexWeight_harmonicClass (CexEdge.bSmall k 0)
      have hcls1 : cls (CexEdge.bSmall k 1) = t := by
        simpa [cls, t, k] using cexWeight_harmonicClass (CexEdge.bSmall k 1)
      have hopen_t : stPrev.openCol t = n + 1 := by rw [hopen]; simp [t]
      have hload_t : stPrev.openLoad t =
          ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n + 3 : ℕ) : ℝ) + cexEps) := by
        rw [hload]
        have hnot : ¬ (1 ≤ t.1 ∧ t.1 ≤ n) := by simp [t]
        have hne0 : t.1 ≠ 0 := by simp [t]
        have hle10 : t.1 ≤ 10 := by simp [t]; omega
        simp only [hnot, ↓reduceIte, loadA, hne0, hle10, t, show n + 1 + 2 = n + 3 by omega]
      have hfit0 : stPrev.openLoad (cls (CexEdge.bSmall k 0)) +
          cexWeight (CexEdge.bSmall k 0) ≤ 1 := by
        rw [hcls0, hload_t]
        simp only [cexWeight, k, cexEps]
        have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        have hle1 : ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ (11 : ℝ) / 12 := by
          rw [div_le_div_iff₀ hpos (by norm_num)]
          have : (n + 2 : ℕ) * 12 ≤ 11 * (n + 3) := by omega
          exact_mod_cast this
        have hle2 : ((n + 2 : ℕ) : ℝ) * ((1 : ℝ) / 10000) ≤ (11 : ℝ) / 10000 := by
          have : ((n + 2 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (by omega : n + 2 ≤ 11)
          linarith
        have halg : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 3 : ℕ) : ℝ) + 1 / 10000) +
            (1 / ((n + 3 : ℕ) : ℝ) + 1 / 10000) =
            ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) + ((n + 2 : ℕ) : ℝ) * (1 / 10000) := by
          push_cast; ring
        linarith
      have hstep0 := vertexPackStep_of_le cexWeight cls stPrev (CexEdge.bSmall k 0) hfit0
      rw [hcls0, hopen_t, hload_t, hused,
        Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega))] at hstep0
      set st1 := vertexPackStep cexWeight cls stPrev (CexEdge.bSmall k 0)
      have hover1 : ¬ st1.openLoad (cls (CexEdge.bSmall k 1)) +
          cexWeight (CexEdge.bSmall k 1) ≤ 1 := by
        rw [hcls1, hstep0]
        simp only [Function.update_self, cexWeight, k, cexEps, not_le]
        have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        have halg : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 3 : ℕ) : ℝ) + 1 / 10000) +
            (1 / ((n + 3 : ℕ) : ℝ) + 1 / 10000) + (1 / ((n + 3 : ℕ) : ℝ) + 1 / 10000) =
            1 + ((n + 3 : ℕ) : ℝ) * (1 / 10000) := by
          field_simp; push_cast; ring
        have hpos2 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) * (1 / 10000) := by positivity
        linarith
      have hstep1 := vertexPackStep_of_gt cexWeight cls st1 (CexEdge.bSmall k 1) hover1
      have hst1_used : st1.used = Finset.range (12 + n) := by rw [hstep0]
      rw [hcls1, hst1_used, leastNotIn_range] at hstep1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep1, show 12 + (n + 1) = (12 + n) + 1 by omega, Finset.range_add_one]
      · rw [hstep1, hstep0]
        ext s
        dsimp only
        by_cases hst : s = t
        · subst hst; simp [t]; omega
        · rw [Function.update_of_ne hst, hopen]
          have hsne : s.1 ≠ n + 1 := fun h ↦ hst (Fin.ext h)
          by_cases hle : 1 ≤ s.1 ∧ s.1 ≤ n
          · simp [hle.1, hle.2, Nat.le_succ_of_le hle.2]
          · have hle' : ¬ (1 ≤ s.1 ∧ s.1 ≤ n + 1) := by omega
            simp [hle, hle']
      · rw [hstep1, hstep0]
        ext s
        dsimp only
        by_cases hst : s = t
        · subst hst; simp [t, k, cexWeight, show n + 1 + 2 = n + 3 by omega]
        · rw [Function.update_of_ne hst, Function.update_of_ne hst, hload]
          have hsne : s.1 ≠ n + 1 := fun h ↦ hst (Fin.ext h)
          by_cases hle : 1 ≤ s.1 ∧ s.1 ≤ n
          · simp [hle.1, hle.2, Nat.le_succ_of_le hle.2]
          · have hle' : ¬ (1 ≤ s.1 ∧ s.1 ≤ n + 1) := by omega
            simp [hle, hle']
      · intro k₀ hk₀
        rw [hstep1, hstep0]
        by_cases heq : k₀ = k
        · subst heq; simp [k]
        · have hne0 : CexEdge.bSmall k₀ 0 ≠ CexEdge.bSmall k 0 := by intro h; cases h; exact heq rfl
          have hne1 : CexEdge.bSmall k₀ 0 ≠ CexEdge.bSmall k 1 := by intro h; cases h
          have hne2 : CexEdge.bSmall k₀ 1 ≠ CexEdge.bSmall k 0 := by intro h; cases h
          have hne3 : CexEdge.bSmall k₀ 1 ≠ CexEdge.bSmall k 1 := by intro h; cases h; exact heq rfl
          have hlt : k₀.1 < n := by
            have : k₀.1 ≠ n := fun h ↦ heq (Fin.ext h)
            omega
          simp [hne0, hne1, hne2, hne3, hcols k₀ hlt]
  set stB := vertexPackRun cexWeight cls stA cexBundleB
  have hB10 := hB_loop 10 le_rfl
  rw [List.take_of_length_le (by simp)] at hB10
  rcases hB10 with ⟨hBused, hBopen, hBload, hBcols⟩
  set stB10 := vertexPackRun cexWeight cls stA
    ((List.finRange 10).flatMap fun k ↦ [CexEdge.bSmall k 0, CexEdge.bSmall k 1])
  have hstB_eq : stB =
      vertexPackStep cexWeight cls
        (vertexPackStep cexWeight cls stB10 (CexEdge.bTiny 0)) (CexEdge.bTiny 1) := by
    simp [stB, stB10, cexBundleB, vertexPackRun_append, vertexPackRun_cons]
  have hcls_bt0 : cls (CexEdge.bTiny 0) = 11 := cexWeight_harmonicClass (CexEdge.bTiny 0)
  have hcls_bt1 : cls (CexEdge.bTiny 1) = 11 := cexWeight_harmonicClass (CexEdge.bTiny 1)
  have hfit_bt0 : stB10.openLoad (cls (CexEdge.bTiny 0)) + cexWeight (CexEdge.bTiny 0) ≤ 1 := by
    rw [hcls_bt0, hBload]; simp [loadA, cexWeight, cexEps]; norm_num
  have hstep_bt0 := vertexPackStep_of_le cexWeight cls stB10 (CexEdge.bTiny 0) hfit_bt0
  have hopen_bt0 : stB10.openCol 11 = 11 := by rw [hBopen]; simp
  rw [hcls_bt0, hopen_bt0, hBused,
    Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega))] at hstep_bt0
  have hover_bt1 : ¬ (vertexPackStep cexWeight cls stB10 (CexEdge.bTiny 0)).openLoad
      (cls (CexEdge.bTiny 1)) + cexWeight (CexEdge.bTiny 1) ≤ 1 := by
    rw [hcls_bt1, hstep_bt0]
    simp [hBload, loadA, cexWeight, cexEps]; norm_num
  have hstep_bt1 := vertexPackStep_of_gt cexWeight cls _ (CexEdge.bTiny 1) hover_bt1
  have hused_bt0 : (vertexPackStep cexWeight cls stB10 (CexEdge.bTiny 0)).used =
      Finset.range 22 := by rw [hstep_bt0]
  rw [hcls_bt1, hused_bt0, leastNotIn_range] at hstep_bt1
  have hstB_open : stB.openCol = fun t ↦ if t.1 = 0 then 0 else 11 + t.1 := by
    rw [hstB_eq, hstep_bt1, hstep_bt0]
    ext t
    dsimp only
    by_cases ht11 : t = 11
    · subst ht11; simp
    · rw [Function.update_of_ne ht11, hBopen]
      have htlt : t.1 ≤ 10 := by
        have := t.2; have : t.1 ≠ 11 := fun h ↦ ht11 (Fin.ext h); omega
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · have hge1 : 1 ≤ t.1 := by omega
        simp [ht0, hge1, htlt]
  have hstB_col_small : ∀ k : Fin 10,
      stB.colorOf (CexEdge.bSmall k 0) = k.1 + 1 ∧
      stB.colorOf (CexEdge.bSmall k 1) = 12 + k.1 := fun k ↦ by
    rw [hstB_eq, hstep_bt1, hstep_bt0]
    simp [hBcols k k.2]
  have hstB_col_bt0 : stB.colorOf (CexEdge.bTiny 0) = 11 := by
    rw [hstB_eq, hstep_bt1, hstep_bt0]; simp
  have hstB_col_bt1 : stB.colorOf (CexEdge.bTiny 1) = 22 := by
    rw [hstB_eq, hstep_bt1]; simp
  have hbfs1 : alg4Run cexWeight cexChildren cexBundle 0 1 =
      { queue := [⟨1, cexBundleA, stA.openCol⟩, ⟨2, cexBundleB, stB.openCol⟩]
        colorOf := stB.colorOf } := by
    have hinit : treeBFSInit (V := Fin 4) (E := CexEdge) 12 0 =
        ⟨[⟨0, [], fun t ↦ t.1⟩], fun _ ↦ 0⟩ := by
      cases h : treeBFSInit (V := Fin 4) (E := CexEdge) 12 0 with
      | mk q c =>
        congr 1
        · exact (congrArg TreeBFSState.queue h).symm.trans (treeBFSInit_queue 12 (0 : Fin 4))
        · exact (congrArg TreeBFSState.colorOf h).symm.trans (treeBFSInit_colorOf 12 (0 : Fin 4))
    rw [show alg4Run cexWeight cexChildren cexBundle 0 1 =
      treeBFSRun cexWeight cls cexChildren cexBundle 0 (0 + 1) from rfl,
      treeBFSRun_succ, treeBFSRun_zero, hinit, treeBFSStep_cons]
    simp only [cexChildren, processChildren_eq_foldl, List.foldl_cons, List.foldl_nil,
      List.nil_append, List.singleton_append, cexBundle, stB, stA, st0]
  have hbfs2 : alg4Run cexWeight cexChildren cexBundle 0 2 =
      { queue := [⟨2, cexBundleB, stB.openCol⟩]
        colorOf := stB.colorOf } := by
    rw [show alg4Run cexWeight cexChildren cexBundle 0 2 =
      treeBFSRun cexWeight cls cexChildren cexBundle 0 (1 + 1) from rfl,
      treeBFSRun_succ]
    change treeBFSStep cexWeight cls cexChildren cexBundle
      (alg4Run cexWeight cexChildren cexBundle 0 1) = _
    rw [hbfs1, treeBFSStep_cons]
    simp [cexChildren, processChildren_eq_foldl]
  set stU0 := initVertexPackState cexWeight stB.colorOf ⟨(2 : Fin 4), cexBundleB, stB.openCol⟩
  have hstU0_used : stU0.used = Finset.range 23 := by
    rw [initVertexPackState_used]
    ext c
    simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro (⟨e, he, rfl⟩ | ⟨t, rfl⟩)
      · simp only [cexBundleB, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ⟨k, rfl | rfl⟩ | (rfl | rfl)
        · rw [(hstB_col_small k).1]; omega
        · rw [(hstB_col_small k).2]; omega
        · rw [hstB_col_bt0]; omega
        · rw [hstB_col_bt1]; omega
      · rw [hstB_open]; dsimp only; split_ifs <;> omega
    · intro hc
      by_cases hc0 : c = 0
      · subst hc0; right; exact ⟨0, by rw [hstB_open]; simp⟩
      · by_cases hc10 : c ≤ 10
        · left
          refine ⟨CexEdge.bSmall ⟨c - 1, by omega⟩ 0, ?_, by
            rw [(hstB_col_small _).1]; simp; omega⟩
          simp [cexBundleB]
        · by_cases hc11 : c = 11
          · subst hc11; left; exact ⟨CexEdge.bTiny 0, by simp [cexBundleB], hstB_col_bt0⟩
          · right
            refine ⟨⟨c - 11, by omega⟩, ?_⟩
            rw [hstB_open]; dsimp only; split_ifs <;> omega
  have hstU0_load0 : stU0.openLoad 0 = 0 := by
    rw [initVertexPackState_openLoad]
    have hf : cexBundleB.toFinset.filter (fun e ↦ stB.colorOf e = stB.openCol 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hcol
      rw [hstB_open] at hcol
      simp only [Fin.val_zero, ↓reduceIte] at hcol
      simp only [List.mem_toFinset, cexBundleB, List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨k, rfl | rfl⟩ | (rfl | rfl)
      · rw [(hstB_col_small k).1] at hcol; omega
      · rw [(hstB_col_small k).2] at hcol; omega
      · rw [hstB_col_bt0] at hcol; omega
      · rw [hstB_col_bt1] at hcol; omega
    simp [hf]
  have hstU0_load1 : stU0.openLoad 1 = (1 : ℝ) / 3 + cexEps := by
    rw [initVertexPackState_openLoad]
    have hf : cexBundleB.toFinset.filter (fun e ↦ stB.colorOf e = stB.openCol 1) =
        {CexEdge.bSmall 0 1} := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      rw [hstB_open]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
      constructor
      · rintro ⟨he, hcol⟩
        simp only [cexBundleB, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ⟨k, rfl | rfl⟩ | (rfl | rfl)
        · rw [(hstB_col_small k).1] at hcol; omega
        · rw [(hstB_col_small k).2] at hcol
          have hk0 : k = 0 := Fin.ext (by omega)
          rw [hk0]
        · rw [hstB_col_bt0] at hcol; omega
        · rw [hstB_col_bt1] at hcol; omega
      · rintro rfl
        exact ⟨by simp [cexBundleB], (hstB_col_small 0).2⟩
    rw [hf, Finset.sum_singleton]; simp [cexWeight]
  have hcls_cz : ∀ i : Fin 8, cls (CexEdge.cZero i) = 0 := fun i ↦
    cexWeight_harmonicClass (CexEdge.cZero i)
  have hcls_co : ∀ i : Fin 8, cls (CexEdge.cOne i) = 1 := fun i ↦
    cexWeight_harmonicClass (CexEdge.cOne i)
  set stC1 := vertexPackRun cexWeight cls stU0 ((List.finRange 8).map CexEdge.cZero)
  have hCzero : stC1.used = Finset.range 30 ∧
      stC1.openCol 1 = 12 ∧
      stC1.openLoad 1 = (1 : ℝ) / 3 + cexEps ∧
      stC1.colorOf (CexEdge.cZero 0) = 0 ∧
      (∀ i : Fin 7, stC1.colorOf (CexEdge.cZero ⟨i.1 + 1, by omega⟩) = 23 + i.1) ∧
      (∀ e ∈ cexBundleB, stC1.colorOf e = stB.colorOf e) := by
    have h0_fit : stU0.openLoad (cls (CexEdge.cZero 0)) + cexWeight (CexEdge.cZero 0) ≤ 1 := by
      rw [hcls_cz, hstU0_load0]; simp [cexWeight, cexEps]; norm_num
    have hstep0 := vertexPackStep_of_le cexWeight cls stU0 (CexEdge.cZero 0) h0_fit
    have hopen0 : stU0.openCol 0 = 0 := by rw [initVertexPackState_openCol, hstB_open]; simp
    rw [hcls_cz, hopen0, hstU0_used,
      Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega)), hstU0_load0, zero_add] at hstep0
    have hloop : ∀ (n : ℕ) (hn : n ≤ 7),
        let stN := vertexPackRun cexWeight cls (vertexPackStep cexWeight cls stU0 (CexEdge.cZero 0))
          (((List.finRange 7).take n).map fun i ↦ CexEdge.cZero ⟨i.1 + 1, by omega⟩)
        stN.used = Finset.range (23 + n) ∧
        stN.openCol 1 = 12 ∧
        stN.openLoad 0 = (1 : ℝ) / 2 + cexEps ∧
        stN.openLoad 1 = (1 : ℝ) / 3 + cexEps ∧
        stN.colorOf (CexEdge.cZero 0) = 0 ∧
        (∀ i : Fin 7, i.1 < n → stN.colorOf (CexEdge.cZero ⟨i.1 + 1, by omega⟩) = 23 + i.1) ∧
        (∀ e ∈ cexBundleB, stN.colorOf e = stB.colorOf e) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨by rw [List.take_zero, List.map_nil, vertexPackRun_nil, hstep0], ?_, ?_, ?_,
          ?_, fun i hi ↦ by omega, ?_⟩
        · rw [List.take_zero, List.map_nil, vertexPackRun_nil, hstep0, initVertexPackState_openCol,
            hstB_open]; simp
        · rw [List.take_zero, List.map_nil, vertexPackRun_nil, hstep0]; simp [cexWeight]
        · rw [List.take_zero, List.map_nil, vertexPackRun_nil, hstep0]; simp [hstU0_load1]
        · rw [List.take_zero, List.map_nil, vertexPackRun_nil, hstep0]; simp
        · intro e he
          rw [List.take_zero, List.map_nil, vertexPackRun_nil, hstep0]
          have hne : e ≠ CexEdge.cZero 0 := by
            simp only [cexBundleB, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with ⟨_, rfl | rfl⟩ | (rfl | rfl) <;> simp
          simp only [Function.update_of_ne hne]
          exact congrFun (initVertexPackState_colorOf cexWeight stB.colorOf _) e
      | succ n ih =>
        intro hn
        have htake : (List.finRange 7).take (n + 1) =
            (List.finRange 7).take n ++ [⟨n, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rcases ih (by omega) with ⟨hu, ho1, hl0, hl1, hc0, hcs, hB⟩
        dsimp only
        rw [htake, List.map_append, List.map_singleton, vertexPackRun_append, vertexPackRun_cons,
          vertexPackRun_nil]
        set stP := vertexPackRun cexWeight cls
          (vertexPackStep cexWeight cls stU0 (CexEdge.cZero 0))
          (((List.finRange 7).take n).map fun i ↦ CexEdge.cZero ⟨i.1 + 1, by omega⟩)
        let eN : CexEdge := CexEdge.cZero ⟨n + 1, by omega⟩
        have hover : ¬ stP.openLoad (cls eN) + cexWeight eN ≤ 1 := by
          rw [show cls eN = 0 from hcls_cz _, hl0]; simp [eN, cexWeight, cexEps]; norm_num
        have hstN := vertexPackStep_of_gt cexWeight cls stP eN hover
        rw [show cls eN = 0 from hcls_cz _, hu, leastNotIn_range] at hstN
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hstN, show 23 + (n + 1) = (23 + n) + 1 by omega, Finset.range_add_one]
        · rw [hstN]; simp [ho1]
        · rw [hstN]; simp [eN, cexWeight]
        · rw [hstN]; simp [hl1]
        · rw [hstN]
          have hne : CexEdge.cZero 0 ≠ eN := by simp [eN]
          simp [hne, hc0]
        · intro i hi
          rw [hstN]
          by_cases hin : i.1 = n
          · have heq : CexEdge.cZero ⟨i.1 + 1, by omega⟩ = eN := by simp [eN, hin]
            rw [heq]; simp [hin]
          · have hne : CexEdge.cZero ⟨i.1 + 1, by omega⟩ ≠ eN := by
              simp only [eN, ne_eq, CexEdge.cZero.injEq, Fin.mk.injEq]; omega
            simp [hne, hcs i (by omega)]
        · intro e he
          rw [hstN]
          have hne : e ≠ eN := by
            simp only [cexBundleB, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with ⟨_, rfl | rfl⟩ | (rfl | rfl) <;> simp [eN]
          simp [hne, hB e he]
    have hlist : (List.finRange 8).map CexEdge.cZero =
        CexEdge.cZero 0 :: (List.finRange 7).map fun i ↦ CexEdge.cZero ⟨i.1 + 1, by omega⟩ := by
      decide
    have h7 := hloop 7 le_rfl
    rw [List.take_of_length_le (by simp)] at h7
    rcases h7 with ⟨hu, ho1, _, hl1, hc0, hcs, hB⟩
    simpa only [stC1, hlist, vertexPackRun_cons] using ⟨hu, ho1, hl1, hc0, fun i ↦ hcs i i.2, hB⟩
  set stC2 := vertexPackRun cexWeight cls stC1 ((List.finRange 8).map CexEdge.cOne)
  have hCone : stC2.colorOf (CexEdge.cOne 7) = 33 ∧
      stC2.colorOf (CexEdge.cOne 1) = 30 ∧
      stC2.colorOf (CexEdge.cOne 3) = 31 ∧
      stC2.colorOf (CexEdge.cOne 5) = 32 ∧
      (∀ e ∈ cexBundleB, stC2.colorOf e = stB.colorOf e) ∧
      (∀ i : Fin 8, stC2.colorOf (CexEdge.cZero i) = stC1.colorOf (CexEdge.cZero i)) := by
    rcases hCzero with ⟨hu, ho1, hl1, _, _, hB⟩
    have hlist : (List.finRange 8).map CexEdge.cOne =
        [CexEdge.cOne 0, CexEdge.cOne 1, CexEdge.cOne 2, CexEdge.cOne 3,
         CexEdge.cOne 4, CexEdge.cOne 5, CexEdge.cOne 6, CexEdge.cOne 7] := by decide
    have hrun_eq : stC2 =
        vertexPackStep cexWeight cls (vertexPackStep cexWeight cls
        (vertexPackStep cexWeight cls (vertexPackStep cexWeight cls
        (vertexPackStep cexWeight cls (vertexPackStep cexWeight cls
        (vertexPackStep cexWeight cls (vertexPackStep cexWeight cls stC1 (CexEdge.cOne 0))
          (CexEdge.cOne 1)) (CexEdge.cOne 2)) (CexEdge.cOne 3)) (CexEdge.cOne 4))
          (CexEdge.cOne 5)) (CexEdge.cOne 6)) (CexEdge.cOne 7) := by
      simp [stC2, hlist, vertexPackRun_cons]
    have h0 : vertexPackStep cexWeight cls stC1 (CexEdge.cOne 0) =
        { colorOf := Function.update stC1.colorOf (CexEdge.cOne 0) 12
          used := Finset.range 30
          openCol := stC1.openCol
          openLoad := Function.update stC1.openLoad 1 ((2 : ℝ) / 3 + 2 * cexEps) } := by
      have h := vertexPackStep_of_le cexWeight cls stC1 (CexEdge.cOne 0)
        (by rw [hcls_co, hl1]; simp [cexWeight, cexEps]; norm_num)
      rw [hcls_co, ho1, hu, hl1,
        Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega))] at h
      rw [h]; congr 1; congr 1; simp [cexWeight]; ring
    set s0 := vertexPackStep cexWeight cls stC1 (CexEdge.cOne 0)
    have h1 : vertexPackStep cexWeight cls s0 (CexEdge.cOne 1) =
        { colorOf := Function.update s0.colorOf (CexEdge.cOne 1) 30
          used := Finset.range 31
          openCol := Function.update s0.openCol 1 30
          openLoad := Function.update s0.openLoad 1 ((1 : ℝ) / 3 + cexEps) } := by
      have h := vertexPackStep_of_gt cexWeight cls s0 (CexEdge.cOne 1)
        (by rw [hcls_co, h0]; simp [cexWeight, cexEps]; norm_num)
      rw [hcls_co, show s0.used = Finset.range 30 by rw [h0],
        leastNotIn_range, ← Finset.range_add_one] at h
      exact h
    set s1 := vertexPackStep cexWeight cls s0 (CexEdge.cOne 1)
    have h2 : vertexPackStep cexWeight cls s1 (CexEdge.cOne 2) =
        { colorOf := Function.update s1.colorOf (CexEdge.cOne 2) 30
          used := Finset.range 31
          openCol := s1.openCol
          openLoad := Function.update s1.openLoad 1 ((2 : ℝ) / 3 + 2 * cexEps) } := by
      have h := vertexPackStep_of_le cexWeight cls s1 (CexEdge.cOne 2)
        (by rw [hcls_co, h1]; simp [cexWeight, cexEps]; norm_num)
      have ho : s1.openCol 1 = 30 := by rw [h1]; simp
      have hl : s1.openLoad 1 = (1 : ℝ) / 3 + cexEps := by rw [h1]; simp
      rw [hcls_co, ho, show s1.used = Finset.range 31 by rw [h1], hl,
        Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega))] at h
      rw [h]; congr 1; congr 1; simp [cexWeight]; ring
    set s2 := vertexPackStep cexWeight cls s1 (CexEdge.cOne 2)
    have h3 : vertexPackStep cexWeight cls s2 (CexEdge.cOne 3) =
        { colorOf := Function.update s2.colorOf (CexEdge.cOne 3) 31
          used := Finset.range 32
          openCol := Function.update s2.openCol 1 31
          openLoad := Function.update s2.openLoad 1 ((1 : ℝ) / 3 + cexEps) } := by
      have h := vertexPackStep_of_gt cexWeight cls s2 (CexEdge.cOne 3)
        (by rw [hcls_co, h2]; simp [cexWeight, cexEps]; norm_num)
      rw [hcls_co, show s2.used = Finset.range 31 by rw [h2],
        leastNotIn_range, ← Finset.range_add_one] at h
      exact h
    set s3 := vertexPackStep cexWeight cls s2 (CexEdge.cOne 3)
    have h4 : vertexPackStep cexWeight cls s3 (CexEdge.cOne 4) =
        { colorOf := Function.update s3.colorOf (CexEdge.cOne 4) 31
          used := Finset.range 32
          openCol := s3.openCol
          openLoad := Function.update s3.openLoad 1 ((2 : ℝ) / 3 + 2 * cexEps) } := by
      have h := vertexPackStep_of_le cexWeight cls s3 (CexEdge.cOne 4)
        (by rw [hcls_co, h3]; simp [cexWeight, cexEps]; norm_num)
      have ho : s3.openCol 1 = 31 := by rw [h3]; simp
      have hl : s3.openLoad 1 = (1 : ℝ) / 3 + cexEps := by rw [h3]; simp
      rw [hcls_co, ho, show s3.used = Finset.range 32 by rw [h3], hl,
        Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega))] at h
      rw [h]; congr 1; congr 1; simp [cexWeight]; ring
    set s4 := vertexPackStep cexWeight cls s3 (CexEdge.cOne 4)
    have h5 : vertexPackStep cexWeight cls s4 (CexEdge.cOne 5) =
        { colorOf := Function.update s4.colorOf (CexEdge.cOne 5) 32
          used := Finset.range 33
          openCol := Function.update s4.openCol 1 32
          openLoad := Function.update s4.openLoad 1 ((1 : ℝ) / 3 + cexEps) } := by
      have h := vertexPackStep_of_gt cexWeight cls s4 (CexEdge.cOne 5)
        (by rw [hcls_co, h4]; simp [cexWeight, cexEps]; norm_num)
      rw [hcls_co, show s4.used = Finset.range 32 by rw [h4],
        leastNotIn_range, ← Finset.range_add_one] at h
      exact h
    set s5 := vertexPackStep cexWeight cls s4 (CexEdge.cOne 5)
    have h6 : vertexPackStep cexWeight cls s5 (CexEdge.cOne 6) =
        { colorOf := Function.update s5.colorOf (CexEdge.cOne 6) 32
          used := Finset.range 33
          openCol := s5.openCol
          openLoad := Function.update s5.openLoad 1 ((2 : ℝ) / 3 + 2 * cexEps) } := by
      have h := vertexPackStep_of_le cexWeight cls s5 (CexEdge.cOne 6)
        (by rw [hcls_co, h5]; simp [cexWeight, cexEps]; norm_num)
      have ho : s5.openCol 1 = 32 := by rw [h5]; simp
      have hl : s5.openLoad 1 = (1 : ℝ) / 3 + cexEps := by rw [h5]; simp
      rw [hcls_co, ho, show s5.used = Finset.range 33 by rw [h5], hl,
        Finset.insert_eq_of_mem (Finset.mem_range.2 (by omega))] at h
      rw [h]; congr 1; congr 1; simp [cexWeight]; ring
    set s6 := vertexPackStep cexWeight cls s5 (CexEdge.cOne 6)
    have h7 : vertexPackStep cexWeight cls s6 (CexEdge.cOne 7) =
        { colorOf := Function.update s6.colorOf (CexEdge.cOne 7) 33
          used := Finset.range 34
          openCol := Function.update s6.openCol 1 33
          openLoad := Function.update s6.openLoad 1 ((1 : ℝ) / 3 + cexEps) } := by
      have h := vertexPackStep_of_gt cexWeight cls s6 (CexEdge.cOne 7)
        (by rw [hcls_co, h6]; simp [cexWeight, cexEps]; norm_num)
      rw [hcls_co, show s6.used = Finset.range 33 by rw [h6],
        leastNotIn_range, ← Finset.range_add_one] at h
      exact h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun_eq, h7]; simp
    · rw [hrun_eq, h7, h6, h5, h4, h3, h2, h1]; simp
    · rw [hrun_eq, h7, h6, h5, h4, h3]; simp
    · rw [hrun_eq, h7, h6, h5]; simp
    · intro e he
      have hnot : e ∉ (List.finRange 8).map CexEdge.cOne := by
        intro h
        rcases List.mem_map.1 h with ⟨i, _, rfl⟩
        simp only [cexBundleB, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ⟨_, h1 | h1⟩ | (h1 | h1) <;> cases h1
      exact (vertexPackRun_colorOf_of_notMem cexWeight cls stC1 hnot).trans (hB e he)
    · intro i
      have hnot : CexEdge.cZero i ∉ (List.finRange 8).map CexEdge.cOne := by
        intro h; rcases List.mem_map.1 h with ⟨j, _, h'⟩; cases h'
      exact vertexPackRun_colorOf_of_notMem cexWeight cls stC1 hnot
  have hbfs4 : (alg4Run cexWeight cexChildren cexBundle 0 (Fintype.card (Fin 4))).colorOf =
      stC2.colorOf := by
    have hbfs3 : alg4Run cexWeight cexChildren cexBundle 0 3 =
        { queue := [⟨3, cexBundleC, stC2.openCol⟩]
          colorOf := stC2.colorOf } := by
      rw [show alg4Run cexWeight cexChildren cexBundle 0 3 =
        treeBFSRun cexWeight cls cexChildren cexBundle 0 (2 + 1) from rfl,
        treeBFSRun_succ]
      change treeBFSStep cexWeight cls cexChildren cexBundle
        (alg4Run cexWeight cexChildren cexBundle 0 2) = _
      rw [hbfs2, treeBFSStep_cons]
      simp only [cexChildren, processChildren_eq_foldl, List.foldl_cons, List.foldl_nil,
        List.nil_append, cexBundle, cexBundleC, vertexPackRun_append, stC2, stC1, stU0]
    rw [show Fintype.card (Fin 4) = 4 by decide,
      show alg4Run cexWeight cexChildren cexBundle 0 4 =
        treeBFSRun cexWeight cls cexChildren cexBundle 0 (3 + 1) from rfl,
      treeBFSRun_succ]
    change (treeBFSStep cexWeight cls cexChildren cexBundle
      (alg4Run cexWeight cexChildren cexBundle 0 3)).colorOf = _
    rw [hbfs3, treeBFSStep_cons]
    simp [cexChildren, processChildren_eq_foldl]
  refine ⟨Fin 4, CexEdge, inferInstance, instFintypeCexEdge, cexGraph, 0, cexChildren, cexBundle,
    cexWeight, cexGraph_isMultigraphTree, cexGraph_isValidTreeTraversal, cexWeight_isUnit,
    cexGraph_hasVertexBinBound, 2, CexEdge.cOne 7, ?_, ?_, ?_⟩
  · rw [Combinatorics.Multigraph.inc_iff]; simp [cexGraph]
  · rw [hbfs4, hCone.1]
    norm_num
  · rw [hbfs4]
    have hsub : Finset.range 34 ⊆ (incidentEdges cexGraph 2).image stC2.colorOf := by
      intro c hc
      rw [Finset.mem_range] at hc
      rw [Finset.mem_image]
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨CexEdge.cZero 0,
          by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
          (hCone.2.2.2.2.2 0).trans hCzero.2.2.2.1⟩
      · by_cases hc10 : c ≤ 10
        · let k : Fin 10 := ⟨c - 1, by omega⟩
          refine ⟨CexEdge.bSmall k 0,
            by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph], ?_⟩
          rw [hCone.2.2.2.2.1 _ (by simp [cexBundleB]), (hstB_col_small k).1]; simp [k]; omega
        · by_cases hc11 : c = 11
          · subst hc11
            exact ⟨CexEdge.bTiny 0,
              by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
              (hCone.2.2.2.2.1 _ (by simp [cexBundleB])).trans hstB_col_bt0⟩
          · by_cases hc21 : c ≤ 21
            · let k : Fin 10 := ⟨c - 12, by omega⟩
              refine ⟨CexEdge.bSmall k 1,
                by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph], ?_⟩
              rw [hCone.2.2.2.2.1 _ (by simp [cexBundleB]), (hstB_col_small k).2]; simp [k]; omega
            · by_cases hc22 : c = 22
              · subst hc22
                exact ⟨CexEdge.bTiny 1,
                  by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
                  (hCone.2.2.2.2.1 _ (by simp [cexBundleB])).trans hstB_col_bt1⟩
              · by_cases hc29 : c ≤ 29
                · let i : Fin 7 := ⟨c - 23, by omega⟩
                  refine ⟨CexEdge.cZero ⟨i.1 + 1, by omega⟩, ?_, ?_⟩
                  · rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph]
                  · rw [hCone.2.2.2.2.2 _, hCzero.2.2.2.2.1 i]; simp [i]; omega
                · have hc_tail : c = 30 ∨ c = 31 ∨ c = 32 ∨ c = 33 := by omega
                  rcases hc_tail with rfl | rfl | rfl | rfl
                  · exact ⟨CexEdge.cOne 1,
                      by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
                      hCone.2.1⟩
                  · exact ⟨CexEdge.cOne 3,
                      by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
                      hCone.2.2.1⟩
                  · exact ⟨CexEdge.cOne 5,
                      by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
                      hCone.2.2.2.1⟩
                  · exact ⟨CexEdge.cOne 7,
                      by rw [mem_incidentEdges, Combinatorics.Multigraph.inc_iff]; simp [cexGraph],
                      hCone.1⟩
    have hcard : 34 ≤ ((incidentEdges cexGraph 2).image stC2.colorOf).card := by
      simpa using Finset.card_le_card hsub
    have hcard' : (34 : ℝ) ≤ (((incidentEdges cexGraph 2).image stC2.colorOf).card : ℝ) :=
      Nat.cast_le.2 hcard
    linarith

end Papers.arxiv_2012_15056
