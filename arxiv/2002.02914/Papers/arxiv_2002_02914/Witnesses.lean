module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Campbell, Jack Romo, Detlef Plump,
   "Improving the GP 2 Compiler", arXiv:2002.02914, https://arxiv.org/abs/2002.02914. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02914.BigArrayAndLists
public import Papers.arxiv_2002_02914.RootedMatching
public import Papers.arxiv_2002_02914.RootReflectingDPO

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Constructs concrete, non-degenerate mathematical witnesses demonstrating that all joint
hypotheses of the main theorems in `Papers.arxiv_2002_02914` are simultaneously satisfiable on
intended-domain objects (multi-node graphs, arbitrary-size host graph families, arbitrary-length
host labels, unbounded in-degree stars, geometric chunk boundaries, and multi-node rooted DPO
derivations).

## Main results

- `witness_rooted_matching_constant_time`: concrete 2-node fast GP 2 rule (root + deleted
  non-root, repeated `int` variable, `list` and `string` variables, fast inequality condition)
  matched against an infinite family of host graphs of arbitrary size `n + 2` and arbitrary label
  length `k` within one uniform constant step bound `C`.
- `witness_separate_edge_lists_unbounded_inDegree`: concrete §2.3 separation family of star host
  graphs with bounded out-degree `1`, arbitrarily large in-degree `n`, and constant-time
  forward-only matching independent of `n`.
- `witness_bigArrayStore_and_liveNodeList`: concrete `BigArrayStore` allocation across geometric
  chunk boundaries with deletion, hole reuse, and pointer stability, plus explicit quadratic vs.
  linear probe gap for `holeArrayDeleteAllProbes` vs. `liveNodeListDeleteAllSteps`.
- `witness_partiallyRooted_rootIntro_and_invertible`: concrete 3-node, 2-edge totally-rooted
  graph matched by `prRootIntroRule` (excluding existing root nodes), increasing root count from
  `1` to `2` with an invertible `NaturalDirectDerivation`.
-/

public section

namespace Papers.arxiv_2002_02914

open CategoryTheory
open Cslib.Circuits.Frontier

/-! ### Witness 1 & 2: Fast GP 2 Rule, Arbitrary-Size Host Family, and §2.3 Separation -/

private def varX : GP2Var := ⟨"x", .intVar⟩
private def varL : GP2Var := ⟨"l", .listVar⟩
private def varS : GP2Var := ⟨"s", .stringVar⟩

private def patRoot : SimpleLabelPat where
  pre := [.var varX (by decide)]
  mid := some varL
  mid_isList := by intro x hx; injection hx with h; subst h; rfl
  suf := []

private def patLeaf : SimpleLabelPat where
  pre := [.var varX (by decide)]
  mid := none
  mid_isList := by intro x hx; cases hx
  suf := []

private def patEdge : SimpleLabelPat where
  pre := [.var varS (by decide)]
  mid := none
  mid_isList := by intro x hx; cases hx
  suf := []

private def sampleLHS : GP2RuleGraph (Fin 2) (Fin 1) where
  graph := ⟨fun _ ↦ 0, fun _ ↦ 1⟩
  nodeExpr v := if v = 0 then patRoot.toExpr else patLeaf.toExpr
  edgeExpr _ := patEdge.toExpr
  isRoot v := decide (v = 0)

private def sampleRHS : GP2RuleGraph (Fin 1) PEmpty where
  graph := ⟨PEmpty.elim, PEmpty.elim⟩
  nodeExpr _ := patRoot.toExpr
  edgeExpr e := e.elim
  isRoot _ := true

/-- Concrete fast conditional GP 2 rule with 2 LHS nodes (root `0` retained in interface,
non-root `1` deleted), directed edge `0 → 1`, repeated `int` variable `varX`, single `list`
variable `varL`, single `string` variable `varS`, and fast condition `varX < 10`. -/
def sampleFastRule : GP2Rule (Fin 2) (Fin 1) (Fin 1) PEmpty where
  lhs := sampleLHS
  rhs := sampleRHS
  interfaceNodes v := decide (v = 0)
  cond := .lt (.var varX) (.constInt 10)

/-- Simple-LHS pattern witness for `sampleFastRule`. -/
def sampleSpec : SimpleLHSSpec sampleFastRule.lhs where
  nodePat v := if v = 0 then patRoot else patLeaf
  edgePat _ := patEdge
  nodeExpr_eq v := by
    fin_cases v <;> rfl
  edgeExpr_eq e := by
    fin_cases e
    rfl

private lemma sampleFastRule_isFast : sampleFastRule.IsFast := by
  rw [GP2Rule.isFast_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [GP2RuleGraph.allNodesReachableFromRoot_iff]
    intro v
    refine ⟨0, rfl, ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · apply SimpleGraph.Adj.reachable
      exact ⟨⟨0, rfl⟩, by decide⟩
  · rw [GP2RuleGraph.noRepeatedNonIntVars_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v; fin_cases v <;> simp [sampleFastRule, sampleLHS, patRoot, patLeaf, varX, varL]
    · intro e; fin_cases e
      simp [sampleFastRule, sampleLHS, patEdge, varS]
    · intro v₁ v₂ hne x hx₁ hx₂
      fin_cases v₁ <;> fin_cases v₂ <;>
        simp_all [sampleFastRule, sampleLHS, patRoot, patLeaf, varX, varL]
    · intro e₁ e₂ hne; fin_cases e₁; fin_cases e₂; exact absurd rfl hne
    · intro v e x hv he
      fin_cases v <;> fin_cases e <;>
        simp_all [sampleFastRule, sampleLHS, patRoot, patLeaf, patEdge, varX, varL, varS]
  · rw [GP2RuleGraph.noRepeatedNonIntVars_iff]
    refine ⟨?_, fun e ↦ e.elim, ?_, fun e ↦ e.elim, fun _ e ↦ e.elim⟩
    · intro v; fin_cases v
      simp [sampleFastRule, sampleRHS, patRoot, varX, varL]
    · intro v₁ v₂ hne; fin_cases v₁; fin_cases v₂; exact absurd rfl hne
  · rfl

private lemma sampleFastRule_fwd : sampleFastRule.lhs.AllNodesForwardReachableFromRoot := by
  rw [GP2RuleGraph.allNodesForwardReachableFromRoot_iff]
  intro v
  refine ⟨0, rfl, ?_⟩
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ((GP2RuleGraph.forwardAdj_iff _ _ _).mpr ⟨0, rfl, rfl⟩)

private lemma sampleFastRule_condVars : sampleFastRule.CondVarsInLHS := by
  rw [GP2Rule.condVarsInLHS_iff]
  intro x hx
  simp only [sampleFastRule, GP2Cond.vars_lt, GP2Expr.vars_var, GP2Expr.vars_constInt,
    List.append_nil, List.mem_singleton] at hx
  subst hx
  refine Or.inl ⟨0, ?_⟩
  simp [sampleFastRule, sampleLHS, patRoot]

/-- Host graph of arbitrary size `n + 2` and arbitrary label length `k`, with root `0`,
directed edge `0 → 1`, bounded root count `1`, and bounded degree `2`. -/
def sampleHostGraph (n k : ℕ) : GP2HostGraph (Fin (n + 2)) (Fin 1) where
  graph := ⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨1, by omega⟩⟩
  nodeLabel v :=
    if v.val = 0 then .int 3 :: List.replicate k (.int 0) else [.int 3]
  edgeLabel _ := [.str (String.ofList (List.replicate k 'a'))]
  isRoot v := decide (v.val = 0)

/-- Explicit runtime representation of `sampleHostGraph n k`. -/
def sampleHostGraphRep (n k : ℕ) : HostGraphRep (sampleHostGraph n k) where
  rootList := [⟨0, by omega⟩]
  rootList_nodup := List.nodup_singleton _
  mem_rootList v := by
    simp only [List.mem_singleton, sampleHostGraph, decide_eq_true_eq, Fin.ext_iff]
  outList v := if v.val = 0 then [0] else []
  outList_nodup v := by split_ifs <;> simp
  mem_outList v e := by
    fin_cases e
    dsimp only [sampleHostGraph]
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte, List.mem_singleton]
      exact ⟨fun _ ↦ Fin.ext hv.symm, fun _ ↦ rfl⟩
    · simp only [hv, ↓reduceIte, List.not_mem_nil, false_iff]
      intro h
      exact hv (congrArg Fin.val h).symm
  inList v := if v.val = 1 then [0] else []
  inList_nodup v := by split_ifs <;> simp
  mem_inList v e := by
    fin_cases e
    dsimp only [sampleHostGraph]
    by_cases hv : v.val = 1
    · simp only [hv, ↓reduceIte, List.mem_singleton]
      exact ⟨fun _ ↦ Fin.ext hv.symm, fun _ ↦ rfl⟩
    · simp only [hv, ↓reduceIte, List.not_mem_nil, false_iff]
      intro h
      exact hv (congrArg Fin.val h).symm

private def sampleValuation (k : ℕ) : GP2Valuation := fun x ↦
  if x = varX then [.int 3]
  else if x = varL then List.replicate k (.int 0)
  else if x = varS then [.str (String.ofList (List.replicate k 'a'))]
  else
    match x.kind with
    | .intVar => [.int 0]
    | .charVar => [.str "a"]
    | .stringVar => [.str ""]
    | .atomVar => [.int 0]
    | .listVar => []

private lemma sampleValuation_wellTyped (k : ℕ) : (sampleValuation k).WellTyped := by
  rw [GP2Valuation.wellTyped_iff]
  intro x
  by_cases hx : x = varX
  · subst hx
    exact ⟨3, by simp [sampleValuation, varX]⟩
  · by_cases hl : x = varL
    · subst hl
      trivial
    · by_cases hs : x = varS
      · subst hs
        exact ⟨String.ofList (List.replicate k 'a'), by
          simp [sampleValuation, varS, varX, varL]⟩
      · cases hk : x.kind with
        | intVar => exact ⟨0, by simp [sampleValuation, hx, hl, hs, hk]⟩
        | charVar => exact ⟨"a", by decide, by simp [sampleValuation, hx, hl, hs, hk]⟩
        | stringVar => exact ⟨"", by simp [sampleValuation, hx, hl, hs, hk]⟩
        | atomVar => exact ⟨.int 0, by simp [sampleValuation, hx, hl, hs, hk]⟩
        | listVar => trivial

/-- **Non-degenerate Witness 1 (`rooted_matching_constant_time`, Theorem 1.1)**:
`sampleFastRule` satisfies all hypotheses of `rooted_matching_constant_time` and matches every
member of the infinite host-graph family `sampleHostGraph n k` (of arbitrary size `n + 2` and
arbitrary host label length `k`) in root-reflecting mode within one uniform constant step bound
`C` independent of both `n` and `k`. -/
theorem witness_rooted_matching_constant_time :
    ∃ (plan : List (SearchStep (Fin 2) (Fin 1))) (vs : List (Fin 2)) (es : List (Fin 1))
      (hval : PlanValid sampleFastRule.lhs [] [] plan vs es)
      (hcovV : ∀ v : Fin 2, v ∈ vs) (hcovE : ∀ e : Fin 1, e ∈ es) (C : ℕ),
      ∀ n k : ℕ,
        let G := sampleHostGraph n k
        let rep := sampleHostGraphRep n k
        G.HasBoundedRoots 1 ∧ G.HasBoundedDegree 2 ∧
        (matchFastRulePlan sampleFastRule sampleSpec hval hcovV hcovE G rep true).1.isSome = true ∧
        (matchFastRulePlan sampleFastRule sampleSpec hval hcovV hcovE G rep true).2 ≤ C := by
  rcases rooted_matching_constant_time sampleFastRule sampleSpec
      sampleFastRule_isFast sampleFastRule_condVars 1 2 with
    ⟨plan, vs, es, hval, hcovV, hcovE, C, hC⟩
  refine ⟨plan, vs, es, hval, hcovV, hcovE, C, fun n k ↦ ?_⟩
  let G := sampleHostGraph n k
  let rep := sampleHostGraphRep n k
  have hr : G.HasBoundedRoots 1 := by
    rw [GP2HostGraph.hasBoundedRoots_iff, ← rep.rootList_length]
    simp [rep, sampleHostGraphRep]
  have hd : G.HasBoundedDegree 2 := by
    rw [GP2HostGraph.hasBoundedDegree_iff]
    intro v
    rw [GP2HostGraph.degree_eq_outDegree_add_inDegree, ← rep.outList_length, ← rep.inList_length]
    dsimp only [rep, sampleHostGraphRep]
    split_ifs <;> simp
  have hmatch : Nonempty (GP2Match sampleFastRule G true) := ⟨{
    pre := {
      onV := fun v ↦ ⟨v.val, by omega⟩
      onE := id
      injV := fun v₁ v₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
      injE := fun _ _ h ↦ h
      map_src := fun e ↦ by fin_cases e; rfl
      map_tgt := fun e ↦ by fin_cases e; rfl
      map_root := fun v hv ↦ by
        fin_cases v <;> simp_all [sampleFastRule, sampleLHS, G, sampleHostGraph]
    }
    rootRefl_ok := fun _ ↦ (RootedPreMatch.reflectsRoots_iff _).mpr fun v hv ↦ by
      fin_cases v <;> simp_all [sampleFastRule, sampleLHS, G, sampleHostGraph]
    dangling := by
      rw [RootedPreMatch.satisfiesDangling_iff]
      intro v _ e _
      exact ⟨e, rfl⟩
    val := sampleValuation k
    val_wellTyped := sampleValuation_wellTyped k
    nodeLabel_ok := fun v ↦ by
      fin_cases v
      · simp [sampleFastRule, sampleLHS, patRoot, sampleValuation, varX, varL, G, sampleHostGraph]
      · simp [sampleFastRule, sampleLHS, patLeaf, sampleValuation, varX, G, sampleHostGraph]
    edgeLabel_ok := fun e ↦ by
      fin_cases e
      simp [sampleFastRule, sampleLHS, patEdge, sampleValuation, varX, varL, varS, G,
        sampleHostGraph]
    cond_ok := by
      simp [sampleFastRule, sampleValuation, varX]
  }⟩
  have hrun := hC G rep true hr hd
  exact ⟨hr, hd, hrun.1.mpr hmatch, hrun.2⟩

/-- In-star host graph on `n + 3` nodes and `n + 1` edges (`main.tex:406-410`):
- edge `0` runs `0 → 1` (matched by `sampleFastRule`),
- edges `i + 1` (`0 ≤ i < n`) run `(i + 2) → 0`, giving root `0` unbounded in-degree `n`,
- every node has out-degree `≤ 1`. -/
def inStarHostGraph (n : ℕ) : GP2HostGraph (Fin (n + 3)) (Fin (n + 1)) where
  graph := {
    src := fun e ↦ if e.val = 0 then ⟨0, by omega⟩ else ⟨e.val + 1, by omega⟩
    tgt := fun e ↦ if e.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  }
  nodeLabel _ := [.int 3]
  edgeLabel _ := [.str "ok"]
  isRoot v := decide (v.val = 0)

/-- Explicit runtime representation of `inStarHostGraph n`. -/
def inStarHostGraphRep (n : ℕ) : HostGraphRep (inStarHostGraph n) where
  rootList := [⟨0, by omega⟩]
  rootList_nodup := List.nodup_singleton _
  mem_rootList v := by
    simp only [List.mem_singleton, inStarHostGraph, decide_eq_true_eq, Fin.ext_iff]
  outList v :=
    if v.val = 0 then [⟨0, by omega⟩]
    else if hv : 2 ≤ v.val ∧ v.val ≤ n + 1 then [⟨v.val - 1, by omega⟩]
    else []
  outList_nodup v := by split_ifs <;> simp
  mem_outList v e := by
    dsimp only [inStarHostGraph]
    split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, Fin.ext_iff, false_iff]
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · omega
    · have := e.isLt; omega
  inList v :=
    if v.val = 1 then [⟨0, by omega⟩]
    else if v.val = 0 then (List.finRange n).map fun i ↦ ⟨i.val + 1, by omega⟩
    else []
  inList_nodup v := by
    split_ifs
    · exact List.nodup_singleton _
    · refine List.Nodup.map ?_ (List.nodup_finRange n)
      intro i j h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact Fin.ext (by omega)
    · exact List.nodup_nil
  mem_inList v e := by
    dsimp only [inStarHostGraph]
    split_ifs
    · simp only [List.mem_singleton, Fin.ext_iff]; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · simp only [List.mem_singleton, Fin.ext_iff]; exact ⟨by omega, by omega⟩
    · simp only [List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by omega, fun h ↦ by omega⟩
    · simp only [List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
      refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
      have := e.isLt
      exact ⟨⟨e.val - 1, by omega⟩, by dsimp only; omega⟩
    · simp only [List.not_mem_nil, false_iff, Fin.ext_iff]; omega
    · simp only [List.not_mem_nil, false_iff, Fin.ext_iff]; omega

/-- **Non-degenerate Witness 2 (§2.3 Separate Edge Lists Separation, `main.tex:406-410`)**:
For every `n : ℕ`, `inStarHostGraph n` has bounded out-degree `1`, bounded root count `1`, and
unbounded in-degree `n` at its root node `0`; yet `rooted_matching_constant_time_outDegree`
produces a forward-only search plan and ONE uniform constant `C` independent of `n` that finds a
valid `GP2Match` in at most `C` steps for every `n : ℕ`. -/
theorem witness_separate_edge_lists_unbounded_inDegree :
    ∃ (plan : List (SearchStep (Fin 2) (Fin 1))) (vs : List (Fin 2)) (es : List (Fin 1))
      (hval : PlanValid sampleFastRule.lhs [] [] plan vs es)
      (hcovV : ∀ v : Fin 2, v ∈ vs) (hcovE : ∀ e : Fin 1, e ∈ es) (C : ℕ),
      (∀ s ∈ plan, s.isForwardOnly = true) ∧
      ∀ n : ℕ,
        let G := inStarHostGraph n
        let rep := inStarHostGraphRep n
        G.HasBoundedRoots 1 ∧ G.HasBoundedOutDegree 1 ∧
        G.inDegree ⟨0, by omega⟩ = n ∧
        (matchFastRulePlan sampleFastRule sampleSpec hval hcovV hcovE G rep true).1.isSome = true ∧
        (matchFastRulePlan sampleFastRule sampleSpec hval hcovV hcovE G rep true).2 ≤ C := by
  rcases rooted_matching_constant_time_outDegree sampleFastRule sampleSpec
      sampleFastRule_isFast sampleFastRule_fwd sampleFastRule_condVars 1 1 with
    ⟨plan, vs, es, hval, hcovV, hcovE, C, hfwd, hC⟩
  refine ⟨plan, vs, es, hval, hcovV, hcovE, C, hfwd, fun n ↦ ?_⟩
  let G := inStarHostGraph n
  let rep := inStarHostGraphRep n
  have hr : G.HasBoundedRoots 1 := by
    rw [GP2HostGraph.hasBoundedRoots_iff, ← rep.rootList_length]
    simp [rep, inStarHostGraphRep]
  have hout : G.HasBoundedOutDegree 1 := by
    rw [GP2HostGraph.hasBoundedOutDegree_iff]
    intro v
    rw [← rep.outList_length]
    dsimp only [rep, inStarHostGraphRep]
    split_ifs <;> simp
  have hin0 : G.inDegree ⟨0, by omega⟩ = n := by
    rw [← rep.inList_length]
    simp [rep, inStarHostGraphRep]
  have hmatch : Nonempty (GP2Match sampleFastRule G true) := ⟨{
    pre := {
      onV := fun v ↦ ⟨v.val, by omega⟩
      onE := fun _ ↦ ⟨0, by omega⟩
      injV := fun v₁ v₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
      injE := fun e₁ e₂ _ ↦ by fin_cases e₁; fin_cases e₂; rfl
      map_src := fun e ↦ by fin_cases e; rfl
      map_tgt := fun e ↦ by fin_cases e; rfl
      map_root := fun v hv ↦ by
        fin_cases v <;> simp_all [sampleFastRule, sampleLHS, G, inStarHostGraph]
    }
    rootRefl_ok := fun _ ↦ (RootedPreMatch.reflectsRoots_iff _).mpr fun v hv ↦ by
      fin_cases v <;> simp_all [sampleFastRule, sampleLHS, G, inStarHostGraph]
    dangling := by
      rw [RootedPreMatch.satisfiesDangling_iff]
      intro v hv e he
      have hv1 : v = 1 := by
        fin_cases v
        · simp [sampleFastRule] at hv
        · rfl
      subst hv1
      have he0 : e = ⟨0, by omega⟩ := by
        rcases he with hs | ht
        · have hval := congrArg Fin.val hs
          dsimp only [G, inStarHostGraph] at hval
          by_cases h0 : e.val = 0
          · exact Fin.ext h0
          · simp only [h0, ↓reduceIte] at hval; omega
        · have hval := congrArg Fin.val ht
          dsimp only [G, inStarHostGraph] at hval
          by_cases h0 : e.val = 0
          · exact Fin.ext h0
          · simp only [h0, ↓reduceIte] at hval; omega
      exact ⟨0, he0.symm⟩
    val := fun x ↦
      if x = varX then [.int 3]
      else if x = varL then []
      else if x = varS then [.str "ok"]
      else
        match x.kind with
        | .intVar => [.int 0]
        | .charVar => [.str "a"]
        | .stringVar => [.str ""]
        | .atomVar => [.int 0]
        | .listVar => []
    val_wellTyped := by
      rw [GP2Valuation.wellTyped_iff]
      intro x
      by_cases hx : x = varX
      · subst hx; exact ⟨3, by simp [varX]⟩
      · by_cases hl : x = varL
        · subst hl; trivial
        · by_cases hs : x = varS
          · subst hs; exact ⟨"ok", by simp [varS, varX, varL]⟩
          · cases hk : x.kind with
            | intVar => exact ⟨0, by simp [hx, hl, hs]⟩
            | charVar => exact ⟨"a", by decide, by simp [hx, hl, hs]⟩
            | stringVar => exact ⟨"", by simp [hx, hl, hs]⟩
            | atomVar => exact ⟨.int 0, by simp [hx, hl, hs]⟩
            | listVar => trivial
    nodeLabel_ok := fun v ↦ by
      fin_cases v
      · simp [sampleFastRule, sampleLHS, patRoot, varX, varL, G, inStarHostGraph]
      · simp [sampleFastRule, sampleLHS, patLeaf, varX, G, inStarHostGraph]
    edgeLabel_ok := fun e ↦ by
      fin_cases e
      simp [sampleFastRule, sampleLHS, patEdge, varX, varL, varS, G, inStarHostGraph]
    cond_ok := by
      simp [sampleFastRule, varX]
  }⟩
  have hrun := hC G rep true hr hout
  exact ⟨hr, hout, hin0, hrun.1.mpr hmatch, hrun.2⟩

/-! ### Witness 3: `BigArrayStore` Chunk Growth, Hole Reuse, Pointer Stability, and Lists -/

/-- **Non-degenerate Witness 3 (`BigArrayStore` & `LiveNodeList`, §1.4 & §2.2)**:
Allocating `10, 20, 30` into `BigArrayStore.empty ℕ` crosses the first geometric chunk boundary
(`numChunks = 2`), deleting slot `1` preserves slots `0` and `2`, and a subsequent allocation of
`99` reuses hole `1` without allocating a third chunk or moving existing slots. Simultaneously,
deleting `10` live nodes takes `55` probes in an array-with-holes vs. `10` steps in a
`LiveNodeList`. -/
theorem witness_bigArrayStore_and_liveNodeList :
    let s0 := BigArrayStore.empty ℕ
    let r1 := s0.alloc 10
    let r2 := r1.1.alloc 20
    let r3 := r2.1.alloc 30
    r1.2 = 0 ∧ r2.2 = 1 ∧ r3.2 = 2 ∧ r3.1.numChunks = 2 ∧
    (∃ (hi : 1 < r3.1.usedSlots) (hlive : r3.1.read 1 ≠ none),
      let s4 := r3.1.delete 1 hi hlive
      let r5 := s4.alloc 99
      r5.2 = 1 ∧ r5.1.numChunks = 2 ∧
      r5.1.read 0 = some 10 ∧ r5.1.read 1 = some 99 ∧ r5.1.read 2 = some 30) ∧
    holeArrayDeleteAllProbes 10 = 55 ∧
    liveNodeListDeleteAllSteps 10 = 10 := by
  dsimp only
  have h0 := BigArrayStore.empty_spec ℕ
  have ha1 := BigArrayStore.alloc_of_freeList_nil (BigArrayStore.empty ℕ) 10 h0.2.2.1
  have hp1 := BigArrayStore.alloc_pointer_stable (BigArrayStore.empty ℕ) 10
  have ha2 := BigArrayStore.alloc_of_freeList_nil ((BigArrayStore.empty ℕ).alloc 10).1 20 ha1.2.2.1
  have hp2 := BigArrayStore.alloc_pointer_stable ((BigArrayStore.empty ℕ).alloc 10).1 20
  have ha3 := BigArrayStore.alloc_of_freeList_nil
    (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1 30 ha2.2.2.1
  have hp3 := BigArrayStore.alloc_pointer_stable
    (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1 30
  have hcap0 : bigArrayCapacity 0 = 0 := by rw [bigArrayCapacity_eq]; norm_num
  have hcap1 : bigArrayCapacity 1 = 2 := by rw [bigArrayCapacity_eq]; norm_num
  have hi1 : ((BigArrayStore.empty ℕ).alloc 10).2 = 0 := by rw [ha1.1, h0.2.1]
  have hu1 : ((BigArrayStore.empty ℕ).alloc 10).1.usedSlots = 1 := by rw [ha1.2.1, h0.2.1]
  have hc1 : ((BigArrayStore.empty ℕ).alloc 10).1.numChunks = 1 := by
    rw [ha1.2.2.2, h0.1, h0.2.1, hcap0]; norm_num
  have hi2 : (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).2 = 1 := by rw [ha2.1, hu1]
  have hu2 : (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.usedSlots = 2 := by
    rw [ha2.2.1, hu1]
  have hc2 : (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.numChunks = 1 := by
    rw [ha2.2.2.2, hc1, hu1, hcap1]; norm_num
  have hi3 : ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).2 = 2 := by
    rw [ha3.1, hu2]
  have hu3 : ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).1.usedSlots = 3 := by
    rw [ha3.2.1, hu2]
  have hc3 : ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).1.numChunks = 2 := by
    rw [ha3.2.2.2, hc2, hu2, hcap1]; norm_num
  have hr1_0 : ((BigArrayStore.empty ℕ).alloc 10).1.read 0 = some 10 := by
    rw [← hi1]; exact hp1.1
  have hr2_0 : (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.read 0 = some 10 := by
    rw [hp2.2 0 (by rw [hi2]; decide), hr1_0]
  have hr2_1 : (((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.read 1 = some 20 := by
    rw [← hi2]; exact hp2.1
  have hr3_0 : ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).1.read 0 = some 10 := by
    rw [hp3.2 0 (by rw [hi3]; decide), hr2_0]
  have hr3_1 : ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).1.read 1 = some 20 := by
    rw [hp3.2 1 (by rw [hi3]; decide), hr2_1]
  have hr3_2 : ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).1.read 2 = some 30 := by
    rw [← hi3]; exact hp3.1
  refine ⟨hi1, hi2, hi3, hc3, ?_, ?_, ?_⟩
  · set s3 := ((((BigArrayStore.empty ℕ).alloc 10).1.alloc 20).1.alloc 30).1
    have hlt : 1 < s3.usedSlots := by omega
    have hlive : s3.read 1 ≠ none := by rw [hr3_1]; simp
    refine ⟨hlt, hlive, ?_⟩
    have hd := s3.delete_pointer_stable 1 hlt hlive
    have hdm := s3.delete_meta 1 hlt hlive
    have ha5 := BigArrayStore.alloc_of_freeList_cons (s3.delete 1 hlt hlive) 99 hd.2.1
    have hp5 := BigArrayStore.alloc_pointer_stable (s3.delete 1 hlt hlive) 99
    refine ⟨ha5.1, by rw [ha5.2.2.2, hdm.1, hc3], ?_, ?_, ?_⟩
    · rw [hp5.2 0 (by rw [ha5.1]; decide), hd.2.2 0 (by decide), hr3_0]
    · simpa only [ha5.1] using hp5.1
    · rw [hp5.2 2 (by rw [ha5.1]; decide), hd.2.2 2 (by decide), hr3_2]
  · have h10 := holeArray_deleteAll_probes_eq 10
    omega
  · rw [liveNodeList_deleteAll_steps_eq]

/-! ### Witness 4: Non-Degenerate Root-Reflecting DPO Derivation & Invertibility (§2.5) -/

/-- Concrete 3-node, 2-edge totally-rooted host graph (`0 → 1 → 2`) with root `0` and non-roots
`1, 2`. -/
abbrev samplePRGraph : PartiallyRootedGraph.{0} where
  V := Fin 3
  E := Fin 2
  graph := ⟨fun e ↦ ⟨e.val, by omega⟩, fun e ↦ ⟨e.val + 1, by omega⟩⟩
  root? v := some (decide (v = 0))

/-- **Non-degenerate Witness 4 (§2.5 Root-Reflecting DPO, `main.tex:426, 437`)**:
On the 3-node, 2-edge totally-rooted graph `samplePRGraph` (`numRoots = 1`):
(1) `prRootIntroRule.L` cannot match the existing root node `0`,
(2) matching `prRootIntroRule` to non-root node `1` yields a totally-rooted output graph `H`
    with `H.numRoots = 2`, a `NaturalDirectDerivation prRootIntroRule samplePRGraph H`, AND
    an inverse `NaturalDirectDerivation prRootIntroRule.reverse H samplePRGraph`. -/
theorem witness_partiallyRooted_rootIntro_and_invertible :
    samplePRGraph.IsTotal ∧
    samplePRGraph.numRoots = 1 ∧
    (∀ m : prRootIntroRule.L ⟶ samplePRGraph, m.onV () ≠ 0) ∧
    ∃ (H : PartiallyRootedGraph.{0}) (_ : Fintype H.V),
      H.IsTotal ∧
      H.numRoots = 2 ∧
      Nonempty (NaturalDirectDerivation prRootIntroRule samplePRGraph H) ∧
      Nonempty (NaturalDirectDerivation prRootIntroRule.reverse H samplePRGraph) := by
  have htot : samplePRGraph.IsTotal :=
    (PartiallyRootedGraph.isTotal_iff _).mpr fun v ↦ by simp
  have hnum : samplePRGraph.numRoots = 1 := by
    rw [PartiallyRootedGraph.numRoots_eq_card]
    decide
  have hno0 : ∀ m : prRootIntroRule.L ⟶ samplePRGraph, m.onV () ≠ 0 := by
    intro m hm0
    have hf : samplePRGraph.root? (m.onV ()) = some false := m.map_root? () false rfl
    rw [hm0] at hf
    simp at hf
  let m1 : prRootIntroRule.L ⟶ samplePRGraph := {
    onV := fun _ ↦ 1
    onE := PEmpty.elim
    map_src := fun e ↦ e.elim
    map_tgt := fun e ↦ e.elim
    map_root? := fun _ b hb ↦ by
      rw [prRootIntroRule_L_root?] at hb
      have hbf : b = false := (Option.some.inj hb).symm
      subst hbf
      rfl
  }
  rcases (partiallyRooted_rootIntro_no_skip samplePRGraph htot m1).2 with
    ⟨H, instH, hHtot, ⟨δ⟩, hHnum⟩
  refine ⟨htot, hnum, hno0, H, instH, hHtot, ?_, ⟨δ⟩, partiallyRooted_dpo_invertible htot δ⟩
  rw [hHnum, hnum]

end Papers.arxiv_2002_02914
