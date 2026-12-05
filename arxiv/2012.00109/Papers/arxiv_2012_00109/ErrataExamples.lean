module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Bai, Peter Erdos, Charles Semple,
   Mike Steel, "Defining phylogenetic networks using ancestral profiles", arXiv:2012.00109,
   https://arxiv.org/abs/2012.00109. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00109.StackIdentifications
public import Papers.arxiv_2012_00109.Reconstruction

/-!
# Verified Counterexamples for Genuine Source Discrepancies

This module constructs and verifies concrete finite counterexamples on `Fin n` to the false or
unrepaired statements in `orchard2.tex`:

1. `errataN5` (5 vertices, 2 leaves): a binary, stack-free, orchard network satisfying the
   ancestor-set characterization of `Lemma lem_new` (`orchard2.tex`) at `(0, 1)` whose root `0`
   is a grandparent of leaf `1` yet not a tree vertex, refuting the literal grandparent condition
   in `Lemma lem_new` (`⇐`) and `Appendix Lemma 2`.
2. `errataN6` (6 vertices, 2 leaves): a stack-free orchard network with a Type-II reticulated
   cherry `(0, 1)` (`inDegree p₁ = 3`), where cutting `(0, 1)` leaves `|X| + |R| = 2 + 1 = 3`
   unchanged while strictly decreasing `|V|`, disproving the `n + r` induction measure in
   `Lemma clones1`.
3. `errataN7` (7 vertices, 2 leaves): a non-orchard network with stack arc `(3, 4)`, where
   `contractStackArcDigraph errataN7 3 4` has an internal vertex of in-degree `1` and out-degree
   `1` and no phylogenetic network matches `tupleIdentify (canonicalTuple errataN7) 3`,
   disproving `Lemma tuple2` without orchardness.
4. `(errataNN1, errataNN2)` (19 vertices, 4 leaves): two non-isomorphic stack-free orchard
   networks with identical ancestral profiles, disproving `Theorem main1` and `Theorem main2`
   when reticulations of in-degree `≥ 3` are permitted without degree matching.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

public section

section FiniteNetworkToolkit

private def adjOfOuts {nV : ℕ} (outs : List (List ℕ)) (u v : Fin nV) : Bool :=
  (outs.getD u.1 []).contains v.1

private def finDigraph {nV : ℕ} (adjb : Fin nV → Fin nV → Bool) : Digraph (Fin nV) where
  Adj u v := adjb u v = true

private def boolInDeg {nV : ℕ} (adjb : Fin nV → Fin nV → Bool) (v : Fin nV) : ℕ :=
  (List.finRange nV).countP (fun u ↦ adjb u v)

private def boolOutDeg {nV : ℕ} (adjb : Fin nV → Fin nV → Bool) (u : Fin nV) : ℕ :=
  (List.finRange nV).countP (fun v ↦ adjb u v)

private lemma list_sum_boole {α : Type*} (p : α → Bool) (l : List α) :
    (l.map fun a ↦ if p a = true then (1 : ℕ) else 0).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih, Nat.add_comm]

private lemma card_filter_fin_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun u : Fin n ↦ p u = true).card = (List.finRange n).countP p := by
  rw [Finset.card_filter, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange n)]
  exact list_sum_boole p (List.finRange n)

private lemma finDigraph_inDegree_eq {nV : ℕ} (adjb : Fin nV → Fin nV → Bool) (v : Fin nV) :
    (finDigraph adjb).inDegree v = boolInDeg adjb v := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun u : Fin nV ↦ (finDigraph adjb).Adj u v) =
      Finset.univ.filter fun u : Fin nV ↦ adjb u v = true := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1, card_filter_fin_eq_countP]
  rfl

private lemma finDigraph_outDegree_eq {nV : ℕ} (adjb : Fin nV → Fin nV → Bool) (u : Fin nV) :
    (finDigraph adjb).outDegree u = boolOutDeg adjb u := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun v : Fin nV ↦ (finDigraph adjb).Adj u v) =
      Finset.univ.filter fun v : Fin nV ↦ adjb u v = true := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1, card_filter_fin_eq_countP]
  rfl

private structure FinNetSpec (nL nV : ℕ) where
  hnL : 0 < nL
  hLV : nL < nV
  adjb : Fin nV → Fin nV → Bool
  htopo : ∀ u v : Fin nV, adjb u v = true → u < v
  hri : boolInDeg adjb ⟨0, Nat.lt_trans hnL hLV⟩ = 0
  hro : boolOutDeg adjb ⟨0, Nat.lt_trans hnL hLV⟩ = 2
  hli : ∀ v : Fin nV, nV - nL ≤ v.1 → boolInDeg adjb v = 1
  hlo : ∀ v : Fin nV, nV - nL ≤ v.1 → boolOutDeg adjb v = 0
  hint : ∀ v : Fin nV, v.1 ≠ 0 → v.1 < nV - nL →
    (boolInDeg adjb v = 1 ∧ boolOutDeg adjb v = 2) ∨
    (2 ≤ boolInDeg adjb v ∧ boolOutDeg adjb v = 1)

private def mkFinSpec (nL nV : ℕ) (outs : List (List ℕ))
    (hnL : 0 < nL := by decide) (hLV : nL < nV := by decide)
    (htopo : ∀ u v : Fin nV, adjOfOuts outs u v = true → u < v := by decide)
    (hri : boolInDeg (adjOfOuts outs) ⟨0, Nat.lt_trans hnL hLV⟩ = 0 := by decide)
    (hro : boolOutDeg (adjOfOuts outs) ⟨0, Nat.lt_trans hnL hLV⟩ = 2 := by decide)
    (hli : ∀ v : Fin nV, nV - nL ≤ v.1 → boolInDeg (adjOfOuts outs) v = 1 := by decide)
    (hlo : ∀ v : Fin nV, nV - nL ≤ v.1 → boolOutDeg (adjOfOuts outs) v = 0 := by decide)
    (hint : ∀ v : Fin nV, v.1 ≠ 0 → v.1 < nV - nL →
      (boolInDeg (adjOfOuts outs) v = 1 ∧ boolOutDeg (adjOfOuts outs) v = 2) ∨
      (2 ≤ boolInDeg (adjOfOuts outs) v ∧ boolOutDeg (adjOfOuts outs) v = 1) := by decide) :
    FinNetSpec nL nV :=
  ⟨hnL, hLV, adjOfOuts outs, htopo, hri, hro, hli, hlo, hint⟩

private def FinNetSpec.toNet {nL nV : ℕ} (S : FinNetSpec nL nV) :
    PhylogeneticNetwork (Fin nL) (Fin nV) where
  digraph := finDigraph S.adjb
  leaf := ⟨fun x ↦ (⟨(nV - nL) + x.1, by have := S.hLV; have := x.2; omega⟩ : Fin nV),
    fun x y h ↦ Fin.ext (by
      have hval : (nV - nL) + x.1 = (nV - nL) + y.1 := congrArg Fin.val h
      omega)⟩
  root := (⟨0, Nat.lt_trans S.hnL S.hLV⟩ : Fin nV)
  nonempty_leaves := ⟨⟨0, S.hnL⟩⟩
  acyclic := Digraph.isAcyclic_iff_exists_equiv_fin.mpr
    ⟨{ toFun := fun x ↦ ⟨x.1, lt_of_lt_of_eq x.2 (Fintype.card_fin nV).symm⟩
       invFun := fun x ↦ ⟨x.1, lt_of_lt_of_eq x.2 (Fintype.card_fin nV)⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl },
     fun u v h ↦ S.htopo u v h⟩
  root_inDegree := (finDigraph_inDegree_eq S.adjb ⟨0, Nat.lt_trans S.hnL S.hLV⟩).trans S.hri
  root_outDegree := Or.inr
    ⟨(finDigraph_outDegree_eq S.adjb ⟨0, Nat.lt_trans S.hnL S.hLV⟩).trans S.hro,
     fun ⟨x, hx⟩ ↦ by
      have hval : (nV - nL) + x.1 = 0 := congrArg Fin.val hx
      have := S.hLV
      omega⟩
  leaf_inDegree := fun x ↦ by
    have := S.hnL; have := S.hLV; have := x.2
    rw [ite_eq_right_iff.mpr (by rw [Fintype.card_fin]; omega)]
    exact (finDigraph_inDegree_eq S.adjb ⟨(nV - nL) + x.1, by omega⟩).trans
      (S.hli ⟨(nV - nL) + x.1, by omega⟩ (by dsimp; omega))
  leaf_outDegree := fun x ↦
    (finDigraph_outDegree_eq S.adjb ⟨(nV - nL) + x.1, by
      have := S.hLV; have := x.2; omega⟩).trans
      (S.hlo ⟨(nV - nL) + x.1, by have := S.hLV; have := x.2; omega⟩ (by dsimp; omega))
  internal_degree := fun v hne hnot ↦ by
    have := S.hnL; have := S.hLV
    have hlt : v.1 < nV - nL := by
      by_contra hge
      apply hnot
      have hle : nV - nL ≤ v.1 := Nat.le_of_not_lt hge
      refine ⟨⟨v.1 - (nV - nL), by omega⟩, Fin.ext ?_⟩
      change (nV - nL) + (v.1 - (nV - nL)) = v.1
      omega
    rw [finDigraph_inDegree_eq, finDigraph_outDegree_eq]
    exact S.hint v (fun h ↦ hne (Fin.ext h)) hlt

private lemma FinNetSpec.adj_iff {nL nV : ℕ} (S : FinNetSpec nL nV) (u v : Fin nV) :
    S.toNet.digraph.Adj u v ↔ S.adjb u v = true := Iff.rfl

private lemma FinNetSpec.root_eq {nL nV : ℕ} (S : FinNetSpec nL nV) :
    S.toNet.root = ⟨0, Nat.lt_trans S.hnL S.hLV⟩ := rfl

private lemma FinNetSpec.leaf_eq {nL nV : ℕ} (S : FinNetSpec nL nV) (x : Fin nL) :
    S.toNet.leaf x = ⟨(nV - nL) + x.1, by have := S.hLV; have := x.2; omega⟩ := rfl

private lemma FinNetSpec.inDegree_eq {nL nV : ℕ} (S : FinNetSpec nL nV) (v : Fin nV) :
    S.toNet.digraph.inDegree v = boolInDeg S.adjb v :=
  finDigraph_inDegree_eq S.adjb v

private lemma FinNetSpec.outDegree_eq {nL nV : ℕ} (S : FinNetSpec nL nV) (u : Fin nV) :
    S.toNet.digraph.outDegree u = boolOutDeg S.adjb u :=
  finDigraph_outDegree_eq S.adjb u

private lemma FinNetSpec.leafParent_eq {nL nV : ℕ} (S : FinNetSpec nL nV)
    {x : Fin nL} {p : Fin nV} (hp : S.adjb p ⟨(nV - nL) + x.1, by
      have := S.hLV; have := x.2; omega⟩ = true) :
    S.toNet.leafParent x = p := by
  have hcard : 1 < Fintype.card (Fin nV) := by
    rw [Fintype.card_fin]; have := S.hnL; have := S.hLV; omega
  exact ((S.toNet.adj_leaf_iff hcard).mp hp).symm

private lemma FinNetSpec.parent_eq {nL nV : ℕ} (S : FinNetSpec nL nV)
    {v g : Fin nV} (hin : boolInDeg S.adjb v = 1) (hg : S.adjb g v = true) :
    S.toNet.parent v = g := by
  have hin' : S.toNet.digraph.inDegree v = 1 := (S.inDegree_eq v).trans hin
  exact (S.toNet.eq_parent_of_adj hin' hg).symm

private lemma FinNetSpec.isBinary {nL nV : ℕ} (S : FinNetSpec nL nV)
    (hbin : ∀ v : Fin nV, boolInDeg S.adjb v ≤ 2 := by decide) :
    S.toNet.IsBinary := by
  rw [PhylogeneticNetwork.isBinary_iff]
  intro v
  rw [S.inDegree_eq v]
  exact hbin v

private lemma FinNetSpec.isStackFree {nL nV : ℕ} (S : FinNetSpec nL nV)
    (hsf : ∀ u v : Fin nV,
      boolOutDeg S.adjb u = 1 → boolOutDeg S.adjb v = 1 → S.adjb u v = false := by decide) :
    S.toNet.IsStackFree := by
  rw [PhylogeneticNetwork.isStackFree_iff]
  intro u v hst
  rw [PhylogeneticNetwork.isStackArc_iff,
    S.toNet.isReticulation_iff_outDegree_eq_one, S.toNet.isReticulation_iff_outDegree_eq_one,
    S.outDegree_eq, S.outDegree_eq] at hst
  have hf : S.adjb u v = false := hsf u v hst.1 hst.2.1
  have ht : S.adjb u v = true := (S.adj_iff u v).mp hst.2.2
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma finPathCount_eq_table {nL nV : ℕ} (S : FinNetSpec nL nV)
    (table : Fin nV → Fin nL → ℕ)
    (htab : ∀ (u : Fin nV) (x : Fin nL),
      table u x = if u.1 = (nV - nL) + x.1 then 1 else
        ((List.finRange nV).map (fun w ↦ if S.adjb u w then table w x else 0)).sum)
    (u : Fin nV) (x : Fin nL) :
    pathCount S.toNet.acyclic u (S.toNet.leaf x) = table u x := by
  let dist : Fin nV → ℕ := fun w ↦ nV - w.1
  have hrec : ∀ k : ℕ, ∀ w : Fin nV, dist w = k →
      pathCount S.toNet.acyclic w (S.toNet.leaf x) = table w x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hwk
      by_cases hw : w = S.toNet.leaf x
      · have hval : w.1 = (nV - nL) + x.1 := by rw [hw]; rfl
        rw [hw, pathCount_self, htab (S.toNet.leaf x) x,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hw] at hval; exact hval) h)]
      · have hval : w.1 ≠ (nV - nL) + x.1 := fun h ↦ hw (Fin.ext h)
        rw [pathCount_rec S.toNet.acyclic hw, htab w x,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hval)]
        have hfilt :
            (by classical exact Finset.univ.filter fun c : Fin nV ↦ S.toNet.digraph.Adj w c) =
            Finset.univ.filter (fun c : Fin nV ↦ S.adjb w c = true) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact S.adj_iff w c
        rw [hfilt]
        have hsum_eq :
            (∑ c ∈ Finset.univ.filter (fun c : Fin nV ↦ S.adjb w c = true),
              pathCount S.toNet.acyclic c (S.toNet.leaf x)) =
            ((List.finRange nV).map (fun c ↦
              if S.adjb w c then pathCount S.toNet.acyclic c (S.toNet.leaf x) else 0)).sum := by
          rw [Finset.sum_filter, ← List.toFinset_finRange,
            List.sum_toFinset _ (List.nodup_finRange nV)]
        rw [hsum_eq]
        refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
        by_cases hc : S.adjb w c = true
        · simp only [hc, ↓reduceIte]
          have hwc : w < c := S.htopo w c hc
          have hlt : dist c < k := by
            have hb : c.1 < nV := c.2
            dsimp only [dist] at hwk ⊢
            omega
          exact ih (dist c) hlt c rfl
        · simp [hc]
  exact hrec (dist u) u rfl

private lemma isOrchard_of_card_three {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (hcard : Fintype.card V = 3) {a b : X}
    (hc : N.IsCherry a b) : N.IsOrchard := by
  classical
  refine isOrchard_of_cherry_step hc (isOrchard_of_card_eq_one _ ?_)
  have h := reduceCherry_card_add_two N hc
  omega

private lemma cherryStep_of_reduce {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X₁ V₁) (N₂ : PhylogeneticNetwork X₂ V₂)
    {a b : X₁} (hc : N₁.IsCherry a b) (eL : EraseLeaf X₁ b ≃ X₂)
    (eV : ReduceCherryVerts N₁ b ≃ V₂)
    (hadj : ∀ u v : ReduceCherryVerts N₁ b,
      N₂.digraph.Adj (eV u) (eV v) ↔
        (N₁.digraph.Adj u.1 v.1 ∨
          (N₁.leafParent a ≠ N₁.root ∧ u.1 = N₁.parent (N₁.leafParent a) ∧ v.1 = N₁.leaf a)))
    (hleaf : ∀ (x : EraseLeaf X₁ b)
        (hmem : N₁.leaf x.1 ≠ N₁.leaf b ∧ N₁.leaf x.1 ≠ N₁.leafParent b),
      eV ⟨N₁.leaf x.1, hmem⟩ = N₂.leaf (eL x)) :
    CherryStep N₁ N₂ := by
  classical
  rw [cherryStep_iff]
  refine Or.inl ⟨a, b, hc, eL, ⟨{ toIso := { toEquiv := eV, map_rel_iff' := ?_ }, leaf_eq := ?_ }⟩⟩
  · intro u v
    rw [reduceCherry_adj_iff N₁ hc u v]
    exact hadj u v
  · intro x
    have hmem : N₁.leaf x.1 ≠ N₁.leaf b ∧ N₁.leaf x.1 ≠ N₁.leafParent b := by
      rw [← reduceCherry_leaf_val N₁ hc x]
      exact ((reduceCherry N₁ hc).leaf x).2
    have h1 : (reduceCherry N₁ hc).leaf x = ⟨N₁.leaf x.1, hmem⟩ :=
      Subtype.ext (reduceCherry_leaf_val N₁ hc x)
    rw [h1]
    exact hleaf x hmem

private lemma cherryStep_of_cut {X₁ X₂ V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X₁ V₁) (N₂ : PhylogeneticNetwork X₂ V₂)
    {a b : X₁} (hr : N₁.IsReticulatedCherry a b) (eL : X₁ ≃ X₂)
    (eV : CutCherryVerts N₁ a b ≃ V₂)
    (hadj : ∀ u v : CutCherryVerts N₁ a b,
      N₂.digraph.Adj (eV u) (eV v) ↔
        (N₁.digraph.Adj u.1 v.1 ∨
          (u.1 = N₁.parent (N₁.leafParent a) ∧ v.1 = N₁.leaf a) ∨
          (∃ hin2 : N₁.digraph.inDegree (N₁.leafParent b) = 2,
            u.1 = cutCherryOtherParent N₁ hr hin2 ∧ v.1 = N₁.leaf b)))
    (hleaf : ∀ (x : X₁) (hmem : N₁.leaf x ≠ N₁.leafParent a ∧
        (N₁.digraph.inDegree (N₁.leafParent b) = 2 → N₁.leaf x ≠ N₁.leafParent b)),
      eV ⟨N₁.leaf x, hmem⟩ = N₂.leaf (eL x)) :
    CherryStep N₁ N₂ := by
  classical
  rw [cherryStep_iff]
  refine Or.inr ⟨a, b, hr, eL, ⟨{ toIso := { toEquiv := eV, map_rel_iff' := ?_ }, leaf_eq := ?_ }⟩⟩
  · intro u v
    rw [cutReticulatedCherry_adj_iff N₁ hr u v]
    exact hadj u v
  · intro x
    have hmem : N₁.leaf x ≠ N₁.leafParent a ∧
        (N₁.digraph.inDegree (N₁.leafParent b) = 2 → N₁.leaf x ≠ N₁.leafParent b) := by
      rw [← cutReticulatedCherry_leaf_val N₁ hr x]
      exact ((cutReticulatedCherry N₁ hr).leaf x).2
    have h1 : (cutReticulatedCherry N₁ hr).leaf x = ⟨N₁.leaf x, hmem⟩ :=
      Subtype.ext (cutReticulatedCherry_leaf_val N₁ hr x)
    rw [h1]
    exact hleaf x hmem

private lemma FinNetSpec.cherryStep_reduce {nL1 nV1 nL2 nV2 : ℕ}
    (S1 : FinNetSpec nL1 nV1) (S2 : FinNetSpec nL2 nV2)
    (a b : Fin nL1) (pa ga : Fin nV1)
    (toL : Fin nL1 → Fin nL2) (invL : Fin nL2 → Fin nL1)
    (toV : Fin nV1 → Fin nV2) (invV : Fin nV2 → Fin nV1)
    (hab : a ≠ b := by decide)
    (hpa_a : S1.adjb pa ⟨(nV1 - nL1) + a.1, by
      have := S1.hLV; have := a.2; omega⟩ = true := by decide)
    (hpa_b : S1.adjb pa ⟨(nV1 - nL1) + b.1, by
      have := S1.hLV; have := b.2; omega⟩ = true := by decide)
    (hpa_ne : pa.1 ≠ 0 := by decide)
    (hpa_in : boolInDeg S1.adjb pa = 1 := by decide)
    (hga_pa : S1.adjb ga pa = true := by decide)
    (hinvL_to : ∀ x : Fin nL1, x ≠ b → invL (toL x) = x := by decide)
    (htoL_inv : ∀ y : Fin nL2, toL (invL y) = y := by decide)
    (hinvL_ne : ∀ y : Fin nL2, invL y ≠ b := by decide)
    (hinvV_to : ∀ u : Fin nV1, u.1 ≠ (nV1 - nL1) + b.1 → u ≠ pa → invV (toV u) = u := by decide)
    (htoV_inv : ∀ w : Fin nV2, toV (invV w) = w := by decide)
    (hinvV_ne : ∀ w : Fin nV2, (invV w).1 ≠ (nV1 - nL1) + b.1 ∧ invV w ≠ pa := by decide)
    (hadj_eq : ∀ u v : Fin nV2,
      S2.adjb u v = (S1.adjb (invV u) (invV v) ||
        (invV u == ga && (invV v).1 == (nV1 - nL1) + a.1)) := by decide)
    (hleaf_eq : ∀ x : Fin nL1, x ≠ b →
      toV ⟨(nV1 - nL1) + x.1, by have := S1.hLV; have := x.2; omega⟩ =
        ⟨(nV2 - nL2) + (toL x).1, by have := S2.hLV; have := (toL x).2; omega⟩ := by decide) :
    CherryStep S1.toNet S2.toNet := by
  have := S1.hnL; have := S1.hLV; have := S2.hnL; have := S2.hLV
  have hcard1 : 1 < Fintype.card (Fin nV1) := by rw [Fintype.card_fin]; omega
  have hlpa : S1.toNet.leafParent a = pa := S1.leafParent_eq hpa_a
  have hlpb : S1.toNet.leafParent b = pa := S1.leafParent_eq hpa_b
  have hga : S1.toNet.parent (S1.toNet.leafParent a) = ga := by
    rw [hlpa]; exact S1.parent_eq hpa_in hga_pa
  have hnr : S1.toNet.leafParent a ≠ S1.toNet.root := fun h ↦ by
    rw [S1.root_eq] at h
    have h0 : (S1.toNet.leafParent a).1 = 0 := congrArg Fin.val h
    rw [hlpa] at h0; exact hpa_ne h0
  have hc : S1.toNet.IsCherry a b :=
    (S1.toNet.isCherry_iff).mpr ⟨hab, hcard1, hlpa.trans hlpb.symm⟩
  let eL : EraseLeaf (Fin nL1) b ≃ Fin nL2 :=
    { toFun := fun x ↦ toL x.1
      invFun := fun y ↦ ⟨invL y, hinvL_ne y⟩
      left_inv := fun x ↦ Subtype.ext (hinvL_to x.1 x.2)
      right_inv := fun y ↦ htoL_inv y }
  have hb_val : (S1.toNet.leaf b).1 = (nV1 - nL1) + b.1 := congrArg Fin.val (S1.leaf_eq b)
  let eV : ReduceCherryVerts S1.toNet b ≃ Fin nV2 :=
    { toFun := fun v ↦ toV v.1
      invFun := fun w ↦ ⟨invV w, fun h ↦
          (hinvV_ne w).1 ((congrArg Fin.val h).trans hb_val),
        fun h ↦ (hinvV_ne w).2 (h.trans hlpb)⟩
      left_inv := fun v ↦ Subtype.ext (hinvV_to v.1
        (fun h ↦ v.2.1 (Fin.ext (h.trans hb_val.symm)))
        (fun h ↦ v.2.2 (h.trans hlpb.symm)))
      right_inv := fun w ↦ htoV_inv w }
  refine cherryStep_of_reduce S1.toNet S2.toNet hc eL eV (fun u v ↦ ?_)
    (fun x _ ↦ by
      dsimp only [eV, eL, Equiv.coe_fn_mk]
      rw [S1.leaf_eq x.1, S2.leaf_eq (toL x.1)]
      exact hleaf_eq x.1 x.2)
  have hu_eq : invV (toV u.1) = u.1 :=
    hinvV_to u.1 (fun h ↦ u.2.1 (Fin.ext (h.trans hb_val.symm)))
      (fun h ↦ u.2.2 (h.trans hlpb.symm))
  have hv_eq : invV (toV v.1) = v.1 :=
    hinvV_to v.1 (fun h ↦ v.2.1 (Fin.ext (h.trans hb_val.symm)))
      (fun h ↦ v.2.2 (h.trans hlpb.symm))
  change S2.toNet.digraph.Adj (toV u.1) (toV v.1) ↔ _
  rw [S2.adj_iff, hadj_eq (toV u.1) (toV v.1), hu_eq, hv_eq, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, beq_iff_eq, S1.adj_iff, and_iff_right hnr, hga]
  have hleaf_a : v.1.1 = (nV1 - nL1) + a.1 ↔ v.1 = S1.toNet.leaf a := by
    rw [S1.leaf_eq a]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  exact or_congr Iff.rfl (and_congr_right fun _ ↦ hleaf_a)

private lemma FinNetSpec.cherryStep_cut_typeI {nL nV1 nV2 : ℕ}
    (S1 : FinNetSpec nL nV1) (S2 : FinNetSpec nL nV2)
    (a b : Fin nL) (pa pb ga q : Fin nV1)
    (toV : Fin nV1 → Fin nV2) (invV : Fin nV2 → Fin nV1)
    (hab : a ≠ b := by decide)
    (hpa_a : S1.adjb pa ⟨(nV1 - nL) + a.1, by
      have := S1.hLV; have := a.2; omega⟩ = true := by decide)
    (hpb_b : S1.adjb pb ⟨(nV1 - nL) + b.1, by
      have := S1.hLV; have := b.2; omega⟩ = true := by decide)
    (hpab : S1.adjb pa pb = true := by decide)
    (hpb_out : boolOutDeg S1.adjb pb = 1 := by decide)
    (hpb_in : boolInDeg S1.adjb pb = 2 := by decide)
    (hpa_in : boolInDeg S1.adjb pa = 1 := by decide)
    (hga_pa : S1.adjb ga pa = true := by decide)
    (hq_ne : q ≠ pa := by decide)
    (hq_pb : S1.adjb q pb = true := by decide)
    (hinvV_to : ∀ u : Fin nV1, u ≠ pa → u ≠ pb → invV (toV u) = u := by decide)
    (htoV_inv : ∀ w : Fin nV2, toV (invV w) = w := by decide)
    (hinvV_ne : ∀ w : Fin nV2, invV w ≠ pa ∧ invV w ≠ pb := by decide)
    (hadj_eq : ∀ u v : Fin nV2,
      S2.adjb u v = (S1.adjb (invV u) (invV v) ||
        ((invV u == ga && (invV v).1 == (nV1 - nL) + a.1) ||
         (invV u == q && (invV v).1 == (nV1 - nL) + b.1))) := by decide)
    (hleaf_eq : ∀ x : Fin nL,
      toV ⟨(nV1 - nL) + x.1, by have := S1.hLV; have := x.2; omega⟩ =
        ⟨(nV2 - nL) + x.1, by have := S2.hLV; have := x.2; omega⟩ := by decide) :
    CherryStep S1.toNet S2.toNet := by
  have := S1.hnL; have := S1.hLV; have := S2.hnL; have := S2.hLV
  have hcard1 : 1 < Fintype.card (Fin nV1) := by rw [Fintype.card_fin]; omega
  have hlpa : S1.toNet.leafParent a = pa := S1.leafParent_eq hpa_a
  have hlpb : S1.toNet.leafParent b = pb := S1.leafParent_eq hpb_b
  have hret_pb : S1.toNet.IsReticulation (S1.toNet.leafParent b) := by
    rw [S1.toNet.isReticulation_iff_outDegree_eq_one, hlpb, S1.outDegree_eq]
    exact hpb_out
  have hr : S1.toNet.IsReticulatedCherry a b :=
    (S1.toNet.isReticulatedCherry_iff).mpr
      ⟨hab, hcard1, hret_pb, by rw [hlpa, hlpb]; exact hpab⟩
  have hga : S1.toNet.parent (S1.toNet.leafParent a) = ga := by
    rw [hlpa]; exact S1.parent_eq hpa_in hga_pa
  have hin2 : S1.toNet.digraph.inDegree (S1.toNet.leafParent b) = 2 := by
    rw [hlpb, S1.inDegree_eq]; exact hpb_in
  have hq : cutCherryOtherParent S1.toNet hr hin2 = q := by
    refine (eq_cutCherryOtherParent S1.toNet hr hin2 (hlpa ▸ hq_ne) ?_).symm
    rw [hlpb]; exact hq_pb
  let eV : CutCherryVerts S1.toNet a b ≃ Fin nV2 :=
    { toFun := fun v ↦ toV v.1
      invFun := fun w ↦ ⟨invV w, fun h ↦ (hinvV_ne w).1 (h.trans hlpa),
        fun _ h ↦ (hinvV_ne w).2 (h.trans hlpb)⟩
      left_inv := fun v ↦ Subtype.ext (hinvV_to v.1
        (fun h ↦ v.2.1 (h.trans hlpa.symm)) (fun h ↦ v.2.2 hin2 (h.trans hlpb.symm)))
      right_inv := fun w ↦ htoV_inv w }
  refine cherryStep_of_cut S1.toNet S2.toNet hr (Equiv.refl _) eV (fun u v ↦ ?_)
    (fun x _ ↦ by
      dsimp only [eV, Equiv.coe_fn_mk, Equiv.refl_apply]
      rw [S1.leaf_eq x, S2.leaf_eq x]
      exact hleaf_eq x)
  have hu_eq : invV (toV u.1) = u.1 :=
    hinvV_to u.1 (fun h ↦ u.2.1 (h.trans hlpa.symm)) (fun h ↦ u.2.2 hin2 (h.trans hlpb.symm))
  have hv_eq : invV (toV v.1) = v.1 :=
    hinvV_to v.1 (fun h ↦ v.2.1 (h.trans hlpa.symm)) (fun h ↦ v.2.2 hin2 (h.trans hlpb.symm))
  change S2.toNet.digraph.Adj (toV u.1) (toV v.1) ↔ _
  rw [S2.adj_iff, hadj_eq (toV u.1) (toV v.1), hu_eq, hv_eq, Bool.or_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq,
    S1.adj_iff, hga]
  have h2 : (u.1 = ga ∧ v.1 = S1.toNet.leaf a) ↔ (u.1 = ga ∧ v.1.1 = (nV1 - nL) + a.1) := by
    rw [S1.leaf_eq a]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  have h3 : (∃ hin2' : S1.toNet.digraph.inDegree (S1.toNet.leafParent b) = 2,
        u.1 = cutCherryOtherParent S1.toNet hr hin2' ∧ v.1 = S1.toNet.leaf b) ↔
      (u.1 = q ∧ v.1.1 = (nV1 - nL) + b.1) := by
    rw [S1.leaf_eq b]
    exact ⟨fun ⟨_, huq, hvb⟩ ↦ ⟨huq.trans hq, congrArg Fin.val hvb⟩,
      fun ⟨huq, hvb⟩ ↦ ⟨hin2, huq.trans hq.symm, Fin.ext hvb⟩⟩
  rw [h2, h3]

private lemma FinNetSpec.cherryStep_cut_typeII {nL nV1 nV2 : ℕ}
    (S1 : FinNetSpec nL nV1) (S2 : FinNetSpec nL nV2)
    (a b : Fin nL) (pa pb ga : Fin nV1)
    (toV : Fin nV1 → Fin nV2) (invV : Fin nV2 → Fin nV1)
    (hab : a ≠ b := by decide)
    (hpa_a : S1.adjb pa ⟨(nV1 - nL) + a.1, by
      have := S1.hLV; have := a.2; omega⟩ = true := by decide)
    (hpb_b : S1.adjb pb ⟨(nV1 - nL) + b.1, by
      have := S1.hLV; have := b.2; omega⟩ = true := by decide)
    (hpab : S1.adjb pa pb = true := by decide)
    (hpb_out : boolOutDeg S1.adjb pb = 1 := by decide)
    (hpb_in : boolInDeg S1.adjb pb ≠ 2 := by decide)
    (hpa_in : boolInDeg S1.adjb pa = 1 := by decide)
    (hga_pa : S1.adjb ga pa = true := by decide)
    (hinvV_to : ∀ u : Fin nV1, u ≠ pa → invV (toV u) = u := by decide)
    (htoV_inv : ∀ w : Fin nV2, toV (invV w) = w := by decide)
    (hinvV_ne : ∀ w : Fin nV2, invV w ≠ pa := by decide)
    (hadj_eq : ∀ u v : Fin nV2,
      S2.adjb u v = (S1.adjb (invV u) (invV v) ||
        (invV u == ga && (invV v).1 == (nV1 - nL) + a.1)) := by decide)
    (hleaf_eq : ∀ x : Fin nL,
      toV ⟨(nV1 - nL) + x.1, by have := S1.hLV; have := x.2; omega⟩ =
        ⟨(nV2 - nL) + x.1, by have := S2.hLV; have := x.2; omega⟩ := by decide) :
    CherryStep S1.toNet S2.toNet := by
  have := S1.hnL; have := S1.hLV; have := S2.hnL; have := S2.hLV
  have hcard1 : 1 < Fintype.card (Fin nV1) := by rw [Fintype.card_fin]; omega
  have hlpa : S1.toNet.leafParent a = pa := S1.leafParent_eq hpa_a
  have hlpb : S1.toNet.leafParent b = pb := S1.leafParent_eq hpb_b
  have hret_pb : S1.toNet.IsReticulation (S1.toNet.leafParent b) := by
    rw [S1.toNet.isReticulation_iff_outDegree_eq_one, hlpb, S1.outDegree_eq]
    exact hpb_out
  have hr : S1.toNet.IsReticulatedCherry a b :=
    (S1.toNet.isReticulatedCherry_iff).mpr
      ⟨hab, hcard1, hret_pb, by rw [hlpa, hlpb]; exact hpab⟩
  have hga : S1.toNet.parent (S1.toNet.leafParent a) = ga := by
    rw [hlpa]; exact S1.parent_eq hpa_in hga_pa
  have hne2 : S1.toNet.digraph.inDegree (S1.toNet.leafParent b) ≠ 2 := by
    rw [hlpb, S1.inDegree_eq]; exact hpb_in
  let eV : CutCherryVerts S1.toNet a b ≃ Fin nV2 :=
    { toFun := fun v ↦ toV v.1
      invFun := fun w ↦ ⟨invV w, fun h ↦ (hinvV_ne w) (h.trans hlpa),
        fun hin2 _ ↦ absurd hin2 hne2⟩
      left_inv := fun v ↦ Subtype.ext (hinvV_to v.1 (fun h ↦ v.2.1 (h.trans hlpa.symm)))
      right_inv := fun w ↦ htoV_inv w }
  refine cherryStep_of_cut S1.toNet S2.toNet hr (Equiv.refl _) eV (fun u v ↦ ?_)
    (fun x _ ↦ by
      dsimp only [eV, Equiv.coe_fn_mk, Equiv.refl_apply]
      rw [S1.leaf_eq x, S2.leaf_eq x]
      exact hleaf_eq x)
  have hu_eq : invV (toV u.1) = u.1 := hinvV_to u.1 (fun h ↦ u.2.1 (h.trans hlpa.symm))
  have hv_eq : invV (toV v.1) = v.1 := hinvV_to v.1 (fun h ↦ v.2.1 (h.trans hlpa.symm))
  change S2.toNet.digraph.Adj (toV u.1) (toV v.1) ↔ _
  rw [S2.adj_iff, hadj_eq (toV u.1) (toV v.1), hu_eq, hv_eq, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, beq_iff_eq, S1.adj_iff, hga]
  have h2 : (u.1 = ga ∧ v.1 = S1.toNet.leaf a) ↔ (u.1 = ga ∧ v.1.1 = (nV1 - nL) + a.1) := by
    rw [S1.leaf_eq a]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  have hno : ¬ ∃ hin2' : S1.toNet.digraph.inDegree (S1.toNet.leafParent b) = 2,
      u.1 = cutCherryOtherParent S1.toNet hr hin2' ∧ v.1 = S1.toNet.leaf b :=
    fun ⟨hin2', _⟩ ↦ absurd hin2' hne2
  rw [h2, iff_false_intro hno, or_false]

private def drop1 {n : ℕ} [NeZero n] (d : ℕ) (k : Fin (n + 1)) : Fin n :=
  ⟨(if k.1 < d then k.1 else k.1 - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private def ins1 {n : ℕ} (d : ℕ) (k : Fin n) : Fin (n + 1) :=
  ⟨(if k.1 < d then k.1 else k.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

private def drop2 {n : ℕ} [NeZero n] (d1 d2 : ℕ) (k : Fin (n + 2)) : Fin n :=
  ⟨(k.1 - (if d1 < k.1 then 1 else 0) - (if d2 < k.1 then 1 else 0)) % n,
    Nat.mod_lt _ (NeZero.pos n)⟩

private def ins2 {n : ℕ} (d1 d2 : ℕ) (k : Fin n) : Fin (n + 2) :=
  let lo := min d1 d2
  let hi := max d1 d2
  ⟨(if k.1 < lo then k.1 else if k.1 + 1 < hi then k.1 + 1 else k.1 + 2) % (n + 2),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

private def specTri : FinNetSpec 2 3 := mkFinSpec 2 3 [[1, 2], [], []]

private lemma specTri_isOrchard : specTri.toNet.IsOrchard := by
  refine isOrchard_of_card_three (Fintype.card_fin 3) (a := 0) (b := 1) ?_
  refine (specTri.toNet.isCherry_iff).mpr ⟨by decide, by decide, ?_⟩
  have h0 : specTri.toNet.leafParent 0 = 0 := specTri.leafParent_eq (by decide)
  have h1 : specTri.toNet.leafParent 1 = 0 := specTri.leafParent_eq (by decide)
  exact h0.trans h1.symm

end FiniteNetworkToolkit

section RootGrandparentWitness5

private def specN5 : FinNetSpec 2 5 := mkFinSpec 2 5 [[1, 2], [2, 3], [4], [], []]

/-- Five-vertex binary stack-free orchard network (`0→1,2; 1→2,3; 2→4`) with leaves `3, 4`
witnessing that the grandparent `0 = root` of reticulation leaf `1` is not a tree vertex. -/
def errataN5 : PhylogeneticNetwork (Fin 2) (Fin 5) := specN5.toNet

theorem errataN5_isBinary : errataN5.IsBinary := specN5.isBinary

theorem errataN5_isStackFree : errataN5.IsStackFree := specN5.isStackFree

theorem errataN5_isReticulatedCherry : errataN5.IsReticulatedCherry 0 1 := by
  change specN5.toNet.IsReticulatedCherry 0 1
  refine (specN5.toNet.isReticulatedCherry_iff).mpr ⟨by decide, by decide, ?_, ?_⟩
  · have hpb : specN5.toNet.leafParent 1 = 2 := specN5.leafParent_eq (by decide)
    rw [specN5.toNet.isReticulation_iff_outDegree_eq_one, hpb, specN5.outDegree_eq]
    decide
  · have hpa : specN5.toNet.leafParent 0 = 1 := specN5.leafParent_eq (by decide)
    have hpb : specN5.toNet.leafParent 1 = 2 := specN5.leafParent_eq (by decide)
    rw [hpa, hpb, specN5.adj_iff]
    decide

theorem errataN5_isOrchard : errataN5.IsOrchard :=
  isOrchard_of_cherryStep
    (specN5.cherryStep_cut_typeI specTri 0 1 1 2 0 0 (drop2 1 2) (ins2 1 2))
    specTri_isOrchard

/-- Counterexample to the literal grandparent condition in `Appendix Lemma 2`: `errataN5` is
binary, stack-free, and orchard, with reticulated cherry `(0, 1)`, yet `root` is a grandparent
of leaf `1` and is not a tree vertex. -/
theorem appendix_lemma2_counterexample :
    errataN5.IsStackFree ∧ errataN5.IsOrchard ∧ errataN5.IsReticulatedCherry 0 1 ∧
      errataN5.digraph.Adj errataN5.root (errataN5.leafParent 1) ∧
      ¬ errataN5.IsTreeVertex errataN5.root := by
  have hpb : specN5.toNet.leafParent 1 = 2 := specN5.leafParent_eq (by decide)
  refine ⟨errataN5_isStackFree, errataN5_isOrchard, errataN5_isReticulatedCherry, ?_, ?_⟩
  · change specN5.toNet.digraph.Adj specN5.toNet.root (specN5.toNet.leafParent 1)
    rw [specN5.root_eq, hpb, specN5.adj_iff]
    decide
  · intro ht
    have hin := ((errataN5.isTreeVertex_iff).mp ht).1
    rw [errataN5.root_inDegree] at hin
    omega

/-- Counterexample to the literal reverse (converse) implication of `Lemma lem_new`: `errataN5`
satisfies conditions `(i)–(iii)` at `(0, 1)` while a grandparent of leaf `1` (`root`) is not a
tree vertex. -/
theorem lem_new_counterexample :
    errataN5.ancestorSet 0 ⊂ errataN5.ancestorSet 1 ∧
      (∀ x : Fin 2, x ≠ 1 → ¬ (errataN5.ancestorSet 0 ⊂ errataN5.ancestorSet x)) ∧
      (errataN5.ancestorSet 1 \ ⋃ x ∈ {x : Fin 2 | x ≠ 1}, errataN5.ancestorSet x).ncard = 1 ∧
      errataN5.IsReticulatedCherry 0 1 ∧
      errataN5.digraph.Adj errataN5.root (errataN5.leafParent 1) ∧
      ¬ errataN5.IsTreeVertex errataN5.root := by
  have hnret : ∀ g : Fin 5, errataN5.digraph.Adj g (errataN5.leafParent 1) →
      ¬ errataN5.IsReticulation g := fun g hg ↦
    (appendix_lemma2_repaired errataN5_isStackFree errataN5_isReticulatedCherry g hg).1
  obtain ⟨hsub, hmax, hncard⟩ :=
    (errataN5.lem_new_repaired (by decide) (by decide : (0 : Fin 2) ≠ 1)).mp
      ⟨errataN5_isReticulatedCherry, hnret⟩
  have ⟨_, _, hr, hadj, hnt⟩ := appendix_lemma2_counterexample
  exact ⟨hsub, hmax, hncard, hr, hadj, hnt⟩

end RootGrandparentWitness5

section TypeIICutMeasureWitness6

private def specN6 : FinNetSpec 2 6 :=
  mkFinSpec 2 6 [[1, 3], [2, 3], [3, 4], [5], [], []]

/-- Six-vertex stack-free orchard network (`0→1,3; 1→2,3; 2→3,4; 3→5`) with leaves `4, 5` and a
single in-degree-`3` reticulation `3`, witnessing that a Type-II reticulated-cherry cut preserves
`n + r = 2 + 1 = 3`. -/
def errataN6 : PhylogeneticNetwork (Fin 2) (Fin 6) := specN6.toNet

theorem errataN6_isStackFree : errataN6.IsStackFree := specN6.isStackFree

theorem hr6 : errataN6.IsReticulatedCherry 0 1 := by
  change specN6.toNet.IsReticulatedCherry 0 1
  refine (specN6.toNet.isReticulatedCherry_iff).mpr ⟨by decide, by decide, ?_, ?_⟩
  · have hpb : specN6.toNet.leafParent 1 = 3 := specN6.leafParent_eq (by decide)
    rw [specN6.toNet.isReticulation_iff_outDegree_eq_one, hpb, specN6.outDegree_eq]
    decide
  · have hpa : specN6.toNet.leafParent 0 = 2 := specN6.leafParent_eq (by decide)
    have hpb : specN6.toNet.leafParent 1 = 3 := specN6.leafParent_eq (by decide)
    rw [hpa, hpb, specN6.adj_iff]
    decide

theorem errataN6_isOrchard : errataN6.IsOrchard :=
  isOrchard_of_cherryStep
    (specN6.cherryStep_cut_typeII specN5 0 1 2 3 1 (drop1 2) (ins1 2))
    errataN5_isOrchard

/-- Counterexample to the `n + r` induction measure in `Lemma clones1`: cutting the Type-II
reticulated cherry `(0, 1)` of `errataN6` leaves `|X| + |R| = 2 + 1 = 3` unchanged while strictly
decreasing the vertex count from `6` to `5`. -/
theorem clones1_measure_counterexample :
    let _inst : Fintype (CutCherryVerts errataN6 0 1) :=
      @Subtype.fintype (Fin 6) _
        (fun _ ↦ @instDecidableAnd _ _ (@instDecidableNot _ (Classical.propDecidable _))
          (@forall_prop_decidable _ _ (instDecidableEqNat _ 2)
            (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _))))
        (Fin.fintype 6)
    let _dec1 : DecidablePred (cutReticulatedCherry errataN6 hr6).IsReticulation :=
      Classical.decPred _
    let _dec2 : DecidablePred errataN6.IsReticulation := Classical.decPred _
    (Fintype.card (Fin 2) +
        (Finset.univ.filter (cutReticulatedCherry errataN6 hr6).IsReticulation).card =
      Fintype.card (Fin 2) + (Finset.univ.filter errataN6.IsReticulation).card) ∧
    Fintype.card (CutCherryVerts errataN6 0 1) < Fintype.card (Fin 6) ∧
    3 ≤ errataN6.digraph.inDegree (errataN6.leafParent 1) := by
  let instCut : Fintype (CutCherryVerts errataN6 0 1) :=
    @Subtype.fintype (Fin 6) _
      (fun _ ↦ @instDecidableAnd _ _ (@instDecidableNot _ (Classical.propDecidable _))
        (@forall_prop_decidable _ _ (instDecidableEqNat _ 2)
          (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _))))
      (Fin.fintype 6)
  have hpa : errataN6.leafParent 0 = 2 := specN6.leafParent_eq (by decide)
  have hpb : errataN6.leafParent 1 = 3 := specN6.leafParent_eq (by decide)
  have hin3 : errataN6.digraph.inDegree 3 = 3 := by
    change specN6.toNet.digraph.inDegree 3 = 3
    rw [specN6.inDegree_eq]
    decide
  have hret_iff : ∀ v : Fin 6, errataN6.IsReticulation v ↔ v = 3 := fun v ↦ by
    change specN6.toNet.IsReticulation v ↔ v = 3
    rw [specN6.toNet.isReticulation_iff_outDegree_eq_one, specN6.outDegree_eq]
    exact (by decide : ∀ u : Fin 6, boolOutDeg specN6.adjb u = 1 ↔ u = 3) v
  have h3_mem : (3 : Fin 6) ≠ errataN6.leafParent 0 ∧
      (errataN6.digraph.inDegree (errataN6.leafParent 1) = 2 →
        (3 : Fin 6) ≠ errataN6.leafParent 1) :=
    ⟨by rw [hpa]; decide, fun h ↦ by rw [hpb, hin3] at h; omega⟩
  let v3 : CutCherryVerts errataN6 0 1 := ⟨3, h3_mem⟩
  let dp1 : DecidablePred (cutReticulatedCherry errataN6 hr6).IsReticulation := Classical.decPred _
  let dp2 : DecidablePred errataN6.IsReticulation := Classical.decPred _
  have hc1 : (@Finset.filter (Fin 6) errataN6.IsReticulation dp2 Finset.univ).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨3, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hret_iff v
  have hc2 : (@Finset.filter (CutCherryVerts errataN6 0 1)
      (cutReticulatedCherry errataN6 hr6).IsReticulation dp1
      (@Finset.univ _ instCut)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨v3, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hret_v : (cutReticulatedCherry errataN6 hr6).IsReticulation v ↔
        errataN6.IsReticulation v.1 :=
      cutReticulatedCherry_isReticulation_iff errataN6 hr6 v
    rw [hret_v, hret_iff v.1]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hc1, hc2]
  · exact cutReticulatedCherry_card_lt errataN6
  · rw [hpb, hin3]

end TypeIICutMeasureWitness6

section StackContractionWitness7

private def specN7 : FinNetSpec 2 7 :=
  mkFinSpec 2 7 [[1, 2], [3, 6], [3, 4], [4], [5], [], []]

/-- Seven-vertex non-orchard network (`0→1,2; 1→3,6; 2→3,4; 3→4; 4→5`) with stack arc `(3, 4)`
and leaves `5, 6`, disproving `Lemma tuple2` without the orchard hypothesis. -/
def errataN7 : PhylogeneticNetwork (Fin 2) (Fin 7) := specN7.toNet

theorem errataN7_isStackArc : errataN7.IsStackArc 3 4 := by
  change specN7.toNet.IsStackArc 3 4
  rw [specN7.toNet.isStackArc_iff, specN7.toNet.isReticulation_iff_outDegree_eq_one,
    specN7.toNet.isReticulation_iff_outDegree_eq_one,
    specN7.outDegree_eq, specN7.outDegree_eq, specN7.adj_iff]
  decide

theorem errataN7_not_isOrchard : ¬ errataN7.IsOrchard := by
  intro ho
  change specN7.toNet.IsOrchard at ho
  have hcard : 1 < Fintype.card (Fin 7) := by rw [Fintype.card_fin]; omega
  have hpa : specN7.toNet.leafParent 0 = 4 := specN7.leafParent_eq (by decide)
  have hpb : specN7.toNet.leafParent 1 = 1 := specN7.leafParent_eq (by decide)
  rcases (specN7.toNet.hasReduciblePair_iff).mp (ho.exists_reduciblePair_of_one_lt_card hcard) with
      ⟨a, b, hc⟩ | ⟨a, b, hr⟩
  · have hc' := (specN7.toNet.isCherry_iff).mp hc
    fin_cases a <;> fin_cases b <;> dsimp at hc'
    · exact hc'.1 rfl
    · have := hc'.2.2; rw [hpa, hpb] at this; exact absurd this (by decide)
    · have := hc'.2.2; rw [hpa, hpb] at this; exact absurd this (by decide)
    · exact hc'.1 rfl
  · have hr' := (specN7.toNet.isReticulatedCherry_iff).mp hr
    fin_cases a <;> fin_cases b <;> dsimp at hr'
    · exact hr'.1 rfl
    · have hret := (specN7.toNet.isReticulation_iff_outDegree_eq_one).mp hr'.2.2.1
      rw [hpb, specN7.outDegree_eq] at hret
      exact absurd hret (by decide)
    · have hadj := hr'.2.2.2
      rw [hpb, hpa, specN7.adj_iff] at hadj
      exact absurd hadj (by decide)
    · exact hr'.1 rfl

/-- Counterexample showing `contractStackArcDigraph errataN7 3 4` fails degree axioms at `⟨2, _⟩`:
`inDegree ⟨2, _⟩ = 1` and `outDegree ⟨2, _⟩ = 1`, so no `PhylogeneticNetwork` has it as its
digraph. -/
theorem tuple2_counterexample_digraph :
    (contractStackArcDigraph errataN7 3 4).inDegree ⟨2, by decide⟩ = 1 ∧
      (contractStackArcDigraph errataN7 3 4).outDegree ⟨2, by decide⟩ = 1 ∧
      ¬ ∃ N' : PhylogeneticNetwork (Fin 2) (ContractVerts errataN7 3 4),
        N'.digraph = contractStackArcDigraph errataN7 3 4 := by
  classical
  have hdec_in : ∀ w : Fin 7, w ≠ 3 →
      ((specN7.adjb w 2 = true ∨ (2 = (4 : Fin 7) ∧ specN7.adjb w 3 = true)) ↔ w = 0) := by
    decide
  have hdec_out : ∀ w : Fin 7, w ≠ 3 →
      ((specN7.adjb 2 w = true ∨ (w = 4 ∧ specN7.adjb 2 3 = true)) ↔ w = 4) := by
    decide
  have hin : (contractStackArcDigraph errataN7 3 4).inDegree ⟨2, by decide⟩ = 1 := by
    rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]
    refine ⟨⟨0, by decide⟩, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      contractStackArcDigraph_adj]
    change (specN7.toNet.digraph.Adj x.1 2 ∨ (2 = (4 : Fin 7) ∧ specN7.toNet.digraph.Adj x.1 3)) ↔
      x = ⟨0, by decide⟩
    rw [specN7.adj_iff, specN7.adj_iff, Subtype.ext_iff]
    exact hdec_in x.1 x.2
  have hout : (contractStackArcDigraph errataN7 3 4).outDegree ⟨2, by decide⟩ = 1 := by
    rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
    refine ⟨⟨4, by decide⟩, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      contractStackArcDigraph_adj]
    change (specN7.toNet.digraph.Adj 2 y.1 ∨ (y.1 = 4 ∧ specN7.toNet.digraph.Adj 2 3)) ↔
      y = ⟨4, by decide⟩
    rw [specN7.adj_iff, specN7.adj_iff, Subtype.ext_iff]
    exact hdec_out y.1 y.2
  refine ⟨hin, hout, fun ⟨N', hD⟩ ↦ ?_⟩
  have hin' : N'.digraph.inDegree ⟨2, by decide⟩ = 1 := hD ▸ hin
  have hout' : N'.digraph.outDegree ⟨2, by decide⟩ = 1 := hD ▸ hout
  have hnr : (⟨2, by decide⟩ : ContractVerts errataN7 3 4) ≠ N'.root := by
    intro h; rw [h, N'.root_inDegree] at hin'; omega
  have hnl : (⟨2, by decide⟩ : ContractVerts errataN7 3 4) ∉ Set.range N'.leaf := by
    rintro ⟨x, hx⟩; have h0 := N'.leaf_outDegree x; rw [hx] at h0; omega
  rcases N'.internal_degree ⟨2, by decide⟩ hnr hnl with ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega

private def rowsN7 : List (List ℕ) :=
  [[3, 1], [1, 1], [2, 0], [1, 0], [1, 0], [1, 0], [0, 1]]

private def tableN7 (u : Fin 7) (x : Fin 2) : ℕ :=
  (rowsN7.getD u.1 []).getD x.1 0

private lemma errataN7_pathCount (u : Fin 7) (x : Fin 2) :
    pathCount errataN7.acyclic u (errataN7.leaf x) = tableN7 u x :=
  finPathCount_eq_table specN7 tableN7 (by decide) u x

private lemma errataN7_nonLeaf_iff (v : Fin 7) :
    v ∉ Set.range errataN7.leaf ↔ v.1 < 5 := by
  refine ⟨fun h ↦ by
    by_contra hge
    apply h
    refine ⟨⟨v.1 - 5, by omega⟩, Fin.ext ?_⟩
    rw [show errataN7.leaf ⟨v.1 - 5, by omega⟩ = specN7.toNet.leaf ⟨v.1 - 5, by omega⟩ from rfl,
      specN7.leaf_eq]
    change 5 + (v.1 - 5) = v.1
    omega,
    fun h ⟨x, hx⟩ ↦ by
      have hval : 5 + x.1 = v.1 := by
        have := congrArg Fin.val (hx.symm.trans (specN7.leaf_eq x))
        simpa using this.symm
      omega⟩

/-- Counterexample showing `tupleIdentify (canonicalTuple errataN7) 3` cannot match any
phylogenetic network on `Fin 2`, refuting `Lemma tuple2` without the orchard hypothesis. -/
theorem tuple2_counterexample_matchesTuple {W : Type*} [Fintype W]
    (N' : PhylogeneticNetwork (Fin 2) W) :
    ¬ MatchesTuple N' (tupleIdentify (canonicalTuple errataN7)
      ⟨3, (errataN7.isStackArc_iff.mp errataN7_isStackArc).1.notMem_range_leaf⟩) := by
  classical
  intro hM
  let j3 : errataN7.NonLeaf :=
    ⟨3, (errataN7.isStackArc_iff.mp errataN7_isStackArc).1.notMem_range_leaf⟩
  let τ := tupleIdentify (canonicalTuple errataN7) j3
  rw [matchesTuple_iff] at hM
  rcases hM with ⟨e, he⟩
  have hsome : ∀ (j : errataN7.NonLeaf),
      (∀ x : Fin 2, (τ x j).isSome) ↔ j.1.1 ≠ 3 := fun j ↦ by
    refine ⟨fun h hj3 ↦ ?_, fun hne x ↦ ?_⟩
    · have h0 := h 0
      have hj : j = j3 := Subtype.ext (Fin.ext hj3)
      rw [hj] at h0
      dsimp only [τ] at h0
      rw [tupleIdentify_apply_self] at h0
      simp at h0
    · have hj : j ≠ j3 := fun h ↦ hne (congrArg (fun z : errataN7.NonLeaf ↦ z.1.1) h)
      dsimp only [τ]
      rw [tupleIdentify_apply_ne (canonicalTuple errataN7) j3 x hj, canonicalTuple_apply]
      rfl
  let J := {j : errataN7.NonLeaf // ∀ x : Fin 2, (τ x j).isSome}
  let mkJ (v : Fin 7) (hv : v.1 < 5) (h3 : v.1 ≠ 3) : J :=
    ⟨⟨v, (errataN7_nonLeaf_iff v).mpr hv⟩, (hsome _).mpr h3⟩
  let k0 : J := mkJ 0 (by decide) (by decide)
  let k1 : J := mkJ 1 (by decide) (by decide)
  let k2 : J := mkJ 2 (by decide) (by decide)
  let k4 : J := mkJ 4 (by decide) (by decide)
  have hJ_cases : ∀ j : J, j = k0 ∨ j = k1 ∨ j = k2 ∨ j = k4 := fun j ↦ by
    have hv5 : j.1.1.1 < 5 := (errataN7_nonLeaf_iff j.1.1).mp j.1.2
    have hv3 : j.1.1.1 ≠ 3 := (hsome j.1).mp j.2
    have hval : j.1.1.1 = 0 ∨ j.1.1.1 = 1 ∨ j.1.1.1 = 2 ∨ j.1.1.1 = 4 := by omega
    rcases hval with h | h | h | h
    · exact Or.inl (Subtype.ext (Subtype.ext (Fin.ext h)))
    · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (Subtype.ext (Fin.ext h)))))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (Subtype.ext (Fin.ext h)))))
  let e4 : Fin 4 ≃ J :=
    { toFun := fun i ↦ match i with | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k4
      invFun := fun j ↦
        if j.1.1.1 = 0 then 0 else if j.1.1.1 = 1 then 1 else if j.1.1.1 = 2 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun j ↦ by
        rcases hJ_cases j with rfl | rfl | rfl | rfl <;> rfl }
  have hcardNL : Fintype.card N'.NonLeaf = 4 := by
    rw [← Fintype.card_congr e, ← Fintype.card_congr e4, Fintype.card_fin]
  have hcard_range : Fintype.card {w : W // w ∈ Set.range N'.leaf} = 2 := by
    let eL : Fin 2 ≃ {w : W // w ∈ Set.range N'.leaf} :=
      { toFun := fun x ↦ ⟨N'.leaf x, ⟨x, rfl⟩⟩
        invFun := fun w ↦ w.2.choose
        left_inv := fun x ↦
          N'.leaf.injective (Exists.choose_spec (⟨x, rfl⟩ : N'.leaf x ∈ Set.range N'.leaf))
        right_inv := fun w ↦ Subtype.ext w.2.choose_spec }
    rw [← Fintype.card_congr eL, Fintype.card_fin]
  have hcardW : Fintype.card W = 6 := by
    have hsplit := Fintype.card_congr (Equiv.sumCompl (fun w : W ↦ w ∈ Set.range N'.leaf))
    rw [Fintype.card_sum] at hsplit
    have hnl : Fintype.card {w : W // ¬ w ∈ Set.range N'.leaf} = Fintype.card N'.NonLeaf :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have hgt1 : 1 < Fintype.card W := by omega
  let w0 : W := (e k0).1
  let w1 : W := (e k1).1
  let w2 : W := (e k2).1
  let w4 : W := (e k4).1
  have hw_cases : ∀ w : W,
      w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w4 ∨ w = N'.leaf 0 ∨ w = N'.leaf 1 := fun w ↦ by
    by_cases hmem : w ∈ Set.range N'.leaf
    · rcases hmem with ⟨x, rfl⟩
      fin_cases x
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · let j := e.symm ⟨w, hmem⟩
      have hw_eq : (e j).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hmem⟩)
      rcases hJ_cases j with hj | hj | hj | hj <;> [left; right; right; right]
      · exact hw_eq.symm.trans (congrArg (fun z ↦ (e z).1) hj)
      · exact Or.inl (hw_eq.symm.trans (congrArg (fun z ↦ (e z).1) hj))
      · exact Or.inr (Or.inl (hw_eq.symm.trans (congrArg (fun z ↦ (e z).1) hj)))
      · exact Or.inr (Or.inr (Or.inl (hw_eq.symm.trans (congrArg (fun z ↦ (e z).1) hj))))
  have hpc_k : ∀ (k : J) (v : Fin 7) (x : Fin 2),
      k.1.1 = v → v.1 ≠ 3 → pathCount N'.acyclic (e k).1 (N'.leaf x) = tableN7 v x := by
    intro k v x hkv hv3
    have h1 := he k x
    have hne : k.1 ≠ j3 := fun h ↦ hv3 (by
      have := congrArg (fun z : errataN7.NonLeaf ↦ z.1.1) h
      rw [hkv] at this; exact this)
    rw [tupleIdentify_apply_ne _ _ _ hne, canonicalTuple_apply, Option.some.injEq,
      PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply,
      hkv, errataN7_pathCount] at h1
    exact h1.symm
  have hpc_w0_0 : pathCount N'.acyclic w0 (N'.leaf 0) = 3 := hpc_k k0 0 0 rfl (by decide)
  have hpc_w0_1 : pathCount N'.acyclic w0 (N'.leaf 1) = 1 := hpc_k k0 0 1 rfl (by decide)
  have hpc_w1_0 : pathCount N'.acyclic w1 (N'.leaf 0) = 1 := hpc_k k1 1 0 rfl (by decide)
  have hpc_w1_1 : pathCount N'.acyclic w1 (N'.leaf 1) = 1 := hpc_k k1 1 1 rfl (by decide)
  have hpc_w2_0 : pathCount N'.acyclic w2 (N'.leaf 0) = 2 := hpc_k k2 2 0 rfl (by decide)
  have hpc_w2_1 : pathCount N'.acyclic w2 (N'.leaf 1) = 0 := hpc_k k2 2 1 rfl (by decide)
  have hpc_w4_0 : pathCount N'.acyclic w4 (N'.leaf 0) = 1 := hpc_k k4 4 0 rfl (by decide)
  have hpc_w4_1 : pathCount N'.acyclic w4 (N'.leaf 1) = 0 := hpc_k k4 4 1 rfl (by decide)
  have hpc_leaf_ne : ∀ x y : Fin 2, x ≠ y → pathCount N'.acyclic (N'.leaf x) (N'.leaf y) = 0 := by
    intro x y hxy
    refine pathCount_eq_zero_of_not_reflTransGen N'.acyclic fun hreach ↦ ?_
    rcases ReflTransGen.cases_head hreach with heq | ⟨c, hxc, _⟩
    · exact hxy (N'.leaf.injective heq)
    · exact Digraph.outDegree_eq_zero_iff.mp (N'.leaf_outDegree x) c hxc
  have hpc_l0_0 : pathCount N'.acyclic (N'.leaf 0) (N'.leaf 0) = 1 := pathCount_self N'.acyclic _
  have hpc_l0_1 : pathCount N'.acyclic (N'.leaf 0) (N'.leaf 1) = 0 :=
    hpc_leaf_ne 0 1 (by decide)
  have hpc_l1_0 : pathCount N'.acyclic (N'.leaf 1) (N'.leaf 0) = 0 :=
    hpc_leaf_ne 1 0 (by decide)
  have hpc_l1_1 : pathCount N'.acyclic (N'.leaf 1) (N'.leaf 1) = 1 := pathCount_self N'.acyclic _
  have hroot_eq : N'.root = w0 := by
    have hr_le := N'.ancestralVec_le_root hgt1 (e k0) 0
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply,
      hpc_w0_0] at hr_le
    change 3 ≤ pathCount N'.acyclic N'.root (N'.leaf 0) at hr_le
    rcases hw_cases N'.root with h | h | h | h | h | h
    · exact h
    · exfalso; rw [h, hpc_w1_0] at hr_le; omega
    · exfalso; rw [h, hpc_w2_0] at hr_le; omega
    · exfalso; rw [h, hpc_w4_0] at hr_le; omega
    · exfalso; exact N'.root_notMem_range_leaf_of_one_lt_card hgt1 ⟨0, h.symm⟩
    · exfalso; exact N'.root_notMem_range_leaf_of_one_lt_card hgt1 ⟨1, h.symm⟩
  have hret_step : ∀ v : N'.NonLeaf, N'.IsReticulation v.1 →
      ∃ c : W, c ≠ v.1 ∧ ∀ x : Fin 2,
        pathCount N'.acyclic v.1 (N'.leaf x) = pathCount N'.acyclic c (N'.leaf x) := by
    intro v hv
    let c := N'.retChild v.1
    have hvc : N'.digraph.Adj v.1 c := N'.retChild_adj hv
    have hc_ne : c ≠ v.1 := (N'.acyclic.isLoopless.ne_of_adj hvc).symm
    refine ⟨c, hc_ne, fun x ↦ ?_⟩
    have hne_vx : v.1 ≠ N'.leaf x := fun h ↦ v.2 ⟨x, h.symm⟩
    rw [pathCount_rec N'.acyclic hne_vx]
    have hfilt : Finset.univ.filter (fun z : W ↦ N'.digraph.Adj v.1 z) = {c} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact N'.adj_iff_eq_retChild hv
    rw [hfilt, Finset.sum_singleton]
  have htree_of : ∀ (k : J), k ≠ k0 →
      (∀ c : W, c ≠ (e k).1 →
        ¬ (pathCount N'.acyclic c (N'.leaf 0) = pathCount N'.acyclic (e k).1 (N'.leaf 0) ∧
           pathCount N'.acyclic c (N'.leaf 1) = pathCount N'.acyclic (e k).1 (N'.leaf 1))) →
      N'.IsTreeVertex (e k).1 := by
    intro k hk0 hc_no
    have hne_root : (e k).1 ≠ N'.root := by
      rw [hroot_eq]
      intro h
      exact hk0 (e.injective (Subtype.ext h))
    rcases N'.internal_degree (e k).1 hne_root (e k).2 with ht | hret
    · exact (N'.isTreeVertex_iff).mpr ht
    · exfalso
      obtain ⟨c, hne, hpc⟩ := hret_step (e k) ((N'.isReticulation_iff).mpr hret)
      exact hc_no c hne ⟨(hpc 0).symm, (hpc 1).symm⟩
  have hne_J : ∀ {a b : J}, a.1.1.1 ≠ b.1.1.1 → a ≠ b := fun hne h ↦
    hne (congrArg (fun z : J ↦ z.1.1.1) h)
  have hk0v : k0.1.1.1 = 0 := rfl
  have hk1v : k1.1.1.1 = 1 := rfl
  have hk2v : k2.1.1.1 = 2 := rfl
  have hk4v : k4.1.1.1 = 4 := rfl
  have hk10 : k1 ≠ k0 := hne_J (by omega)
  have hk20 : k2 ≠ k0 := hne_J (by omega)
  have hw1_tree : N'.IsTreeVertex w1 := by
    refine htree_of k1 hk10 ?_
    rintro c hne ⟨h0, h1⟩
    rw [hpc_w1_0] at h0; rw [hpc_w1_1] at h1
    rcases hw_cases c with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpc_w0_0] at h0; omega
    · exact hne rfl
    · rw [hpc_w2_0] at h0; omega
    · rw [hpc_w4_1] at h1; omega
    · rw [hpc_l0_1] at h1; omega
    · rw [hpc_l1_0] at h0; omega
  have hw2_tree : N'.IsTreeVertex w2 := by
    refine htree_of k2 hk20 ?_
    rintro c hne ⟨h0, h1⟩
    rw [hpc_w2_0] at h0; rw [hpc_w2_1] at h1
    rcases hw_cases c with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpc_w0_1] at h1; omega
    · rw [hpc_w1_0] at h0; omega
    · exact hne rfl
    · rw [hpc_w4_0] at h0; omega
    · rw [hpc_l0_0] at h0; omega
    · rw [hpc_l1_0] at h0; omega
  have hne_w : ∀ {k₁ k₂ : J}, k₁.1.1.1 ≠ k₂.1.1.1 → (e k₁).1 ≠ (e k₂).1 := fun hne h ↦
    hne_J hne (e.injective (Subtype.ext h))
  have h01 : w0 ≠ w1 := hne_w (by omega)
  have h02 : w0 ≠ w2 := hne_w (by omega)
  have h04 : w0 ≠ w4 := hne_w (by omega)
  have h12 : w1 ≠ w2 := hne_w (by omega)
  have h14 : w1 ≠ w4 := hne_w (by omega)
  have h24 : w2 ≠ w4 := hne_w (by omega)
  have h0l : ∀ x : Fin 2, w0 ≠ N'.leaf x := fun x h ↦ (e k0).2 ⟨x, h.symm⟩
  have h1l : ∀ x : Fin 2, w1 ≠ N'.leaf x := fun x h ↦ (e k1).2 ⟨x, h.symm⟩
  have h2l : ∀ x : Fin 2, w2 ≠ N'.leaf x := fun x h ↦ (e k2).2 ⟨x, h.symm⟩
  have h4l : ∀ x : Fin 2, w4 ≠ N'.leaf x := fun x h ↦ (e k4).2 ⟨x, h.symm⟩
  have hl01 : N'.leaf 0 ≠ N'.leaf 1 := fun h ↦ absurd (N'.leaf.injective h) (by decide)
  have huniv : Finset.univ = ({w0, w1, w2, w4, N'.leaf 0, N'.leaf 1} : Finset W) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hw_cases w
  have hsum_deg : ∀ f : W → ℕ,
      ∑ w : W, f w = f w0 + f w1 + f w2 + f w4 + f (N'.leaf 0) + f (N'.leaf 1) := fun f ↦ by
    rw [huniv]
    rw [Finset.sum_insert (by simp [h01, h02, h04, h0l 0, h0l 1]),
      Finset.sum_insert (by simp [h12, h14, h1l 0, h1l 1]),
      Finset.sum_insert (by simp [h24, h2l 0, h2l 1]),
      Finset.sum_insert (by simp [h4l 0, h4l 1]),
      Finset.sum_pair hl01]
    omega
  have hout_root : N'.digraph.outDegree w0 = 2 := by
    rw [← hroot_eq]
    rcases N'.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩
    · omega
    · exact h2
  have hin_root : N'.digraph.inDegree w0 = 0 := hroot_eq ▸ N'.root_inDegree
  have hw1_deg := (N'.isTreeVertex_iff).mp hw1_tree
  have hw2_deg := (N'.isTreeVertex_iff).mp hw2_tree
  have hin_l0 : N'.digraph.inDegree (N'.leaf 0) = 1 := N'.leafParent_inDegree_eq_one hgt1 0
  have hin_l1 : N'.digraph.inDegree (N'.leaf 1) = 1 := N'.leafParent_inDegree_eq_one hgt1 1
  have hout_l0 : N'.digraph.outDegree (N'.leaf 0) = 0 := N'.leaf_outDegree 0
  have hout_l1 : N'.digraph.outDegree (N'.leaf 1) = 0 := N'.leaf_outDegree 1
  have hbal := N'.sum_outDegree_eq_sum_inDegree
  rw [hsum_deg N'.digraph.outDegree, hsum_deg N'.digraph.inDegree,
    hout_root, hw1_deg.2, hw2_deg.2, hout_l0, hout_l1,
    hin_root, hw1_deg.1, hw2_deg.1, hin_l0, hin_l1] at hbal
  have hw4_deg : N'.digraph.inDegree w4 = 3 := by
    rcases N'.internal_degree w4 (hroot_eq ▸ h04.symm) (e k4).2 with ⟨h1, h2⟩ | ⟨_, h1⟩ <;> omega
  have hnot_04 : ¬ N'.digraph.Adj w0 w4 := by
    intro h04_adj
    let c := N'.otherChild w0 w4
    have hc_ne : c ≠ w4 := N'.otherChild_ne hout_root h04_adj
    have hc_adj : N'.digraph.Adj w0 c := N'.otherChild_adj hout_root h04_adj
    have hchildren : Finset.univ.filter (fun z : W ↦ N'.digraph.Adj w0 z) = {w4, c} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ h04_adj) (· ▸ hc_adj)⟩
      by_cases hzw4 : z = w4
      · exact Or.inl hzw4
      · exact Or.inr (N'.eq_otherChild_of_adj_ne hout_root h04_adj hz hzw4)
    have hsum0 : pathCount N'.acyclic w0 (N'.leaf 0) =
        pathCount N'.acyclic w4 (N'.leaf 0) + pathCount N'.acyclic c (N'.leaf 0) := by
      rw [pathCount_rec N'.acyclic (h0l 0), hchildren, Finset.sum_pair hc_ne.symm]
    have hsum1 : pathCount N'.acyclic w0 (N'.leaf 1) =
        pathCount N'.acyclic w4 (N'.leaf 1) + pathCount N'.acyclic c (N'.leaf 1) := by
      rw [pathCount_rec N'.acyclic (h0l 1), hchildren, Finset.sum_pair hc_ne.symm]
    rw [hpc_w0_0, hpc_w4_0] at hsum0
    rw [hpc_w0_1, hpc_w4_1] at hsum1
    rcases hw_cases c with hc | hc | hc | hc | hc | hc
    · rw [hc, hpc_w0_0] at hsum0; omega
    · rw [hc, hpc_w1_0] at hsum0; omega
    · rw [hc, hpc_w2_1] at hsum1; omega
    · rw [hc, hpc_w4_0] at hsum0; omega
    · rw [hc, hpc_l0_0] at hsum0; omega
    · rw [hc, hpc_l1_0] at hsum0; omega
  have hsub : Finset.univ.filter (fun u : W ↦ N'.digraph.Adj u w4) ⊆ ({w1, w2} : Finset W) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw_cases u with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hu.2 hnot_04
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hu.2 (N'.acyclic.isLoopless.not_adj_self w4)
    · exact absurd hu.2 (Digraph.outDegree_eq_zero_iff.mp hout_l0 w4)
    · exact absurd hu.2 (Digraph.outDegree_eq_zero_iff.mp hout_l1 w4)
  have hle : N'.digraph.inDegree w4 ≤ ({w1, w2} : Finset W).card := by
    rw [Digraph.inDegree_eq_card_filter]
    exact Finset.card_le_card hsub
  have hcard2 : ({w1, w2} : Finset W).card ≤ 2 := Finset.card_le_two
  omega

end StackContractionWitness7

section StackFreeOrchardPair19

private def specNN1_0 : FinNetSpec 4 19 :=
  mkFinSpec 4 19 [[1, 2], [3, 4], [5, 6], [7, 8], [6, 7], [6, 13], [9], [10], [11, 12],
    [12, 14], [13, 14], [13, 18], [15], [16], [17], [], [], [], []]

private def specNN1_1 : FinNetSpec 4 18 :=
  mkFinSpec 4 18 [[1, 2], [3, 4], [5, 6], [7, 8], [6, 7], [6, 12], [9], [10], [11, 17],
    [11, 13], [12, 13], [14], [15], [16], [], [], [], []]

private def specNN1_2 : FinNetSpec 4 16 :=
  mkFinSpec 4 16 [[1, 2], [3, 4], [5, 6], [7, 15], [6, 7], [6, 10], [8], [9], [11, 12],
    [10, 11], [13], [14], [], [], [], []]

private def specNN1_3 : FinNetSpec 4 14 :=
  mkFinSpec 4 14 [[1, 2], [3, 4], [5, 6], [7, 13], [6, 7], [6, 9], [10], [8], [9, 12],
    [11], [], [], [], []]

private def specNN1_4 : FinNetSpec 4 12 :=
  mkFinSpec 4 12 [[1, 2], [3, 4], [5, 6], [7, 11], [6, 7], [6, 9], [8], [10], [], [], [], []]

private def specNN1_5 : FinNetSpec 4 11 :=
  mkFinSpec 4 11 [[1, 2], [3, 4], [5, 8], [6, 10], [5, 6], [7], [9], [], [], [], []]

private def specNN1_6 : FinNetSpec 4 9 :=
  mkFinSpec 4 9 [[1, 6], [2, 3], [4, 8], [4, 5], [7], [], [], [], []]

private def specNN1_7 : FinNetSpec 4 7 :=
  mkFinSpec 4 7 [[1, 4], [2, 6], [3, 5], [], [], [], []]

private def specNN1_8 : FinNetSpec 3 5 :=
  mkFinSpec 3 5 [[1, 3], [2, 4], [], [], []]

private def specNN2_0 : FinNetSpec 4 19 :=
  mkFinSpec 4 19 [[1, 2], [3, 4], [5, 6], [7, 8], [6, 7], [7, 12], [9], [10], [11, 12],
    [12, 14], [13, 14], [13, 18], [15], [16], [17], [], [], [], []]

private def specNN2_1 : FinNetSpec 4 17 :=
  mkFinSpec 4 17 [[1, 2], [3, 4], [5, 6], [7, 8], [6, 7], [7, 11], [9], [10], [11, 16],
    [11, 12], [12, 14], [13], [15], [], [], [], []]

private def specNN2_2 : FinNetSpec 4 15 :=
  mkFinSpec 4 15 [[1, 2], [3, 4], [5, 6], [7, 8], [6, 7], [7, 10], [9], [12], [10, 14],
    [10, 13], [11], [], [], [], []]

private def specNN2_3 : FinNetSpec 4 14 :=
  mkFinSpec 4 14 [[1, 2], [3, 4], [5, 6], [7, 8], [6, 7], [7, 9], [12], [11], [9, 13],
    [10], [], [], [], []]

private def specNN2_4 : FinNetSpec 4 12 :=
  mkFinSpec 4 12 [[1, 2], [3, 4], [5, 6], [7, 11], [6, 7], [7, 8], [10], [9], [], [], [], []]

private def specNN2_5 : FinNetSpec 4 11 :=
  mkFinSpec 4 11 [[1, 2], [3, 4], [5, 7], [6, 10], [5, 6], [9], [8], [], [], [], []]

private def specNN2_6 : FinNetSpec 4 9 :=
  mkFinSpec 4 9 [[1, 2], [3, 8], [4, 5], [4, 6], [7], [], [], [], []]

private def specNN2_7 : FinNetSpec 4 7 :=
  mkFinSpec 4 7 [[1, 3], [2, 6], [4, 5], [], [], [], []]

private def specNN2_8 : FinNetSpec 3 5 :=
  mkFinSpec 3 5 [[1, 2], [3, 4], [], [], []]

/-- First 19-vertex stack-free orchard network with `4` leaves (`15..18`), where `leafParent 0`
has in-degree `2` and `leafParent 1` has in-degree `3`. -/
def errataNN1 : PhylogeneticNetwork (Fin 4) (Fin 19) := specNN1_0.toNet

/-- Second 19-vertex stack-free orchard network with `4` leaves (`15..18`), sharing the exact
ancestral profile of `errataNN1`, where `leafParent 0` has in-degree `3` and `leafParent 1` has
in-degree `2`. -/
def errataNN2 : PhylogeneticNetwork (Fin 4) (Fin 19) := specNN2_0.toNet

theorem errataNN1_isStackFree : errataNN1.IsStackFree := specNN1_0.isStackFree

theorem errataNN2_isStackFree : errataNN2.IsStackFree := specNN2_0.isStackFree

theorem errataNN1_isOrchard : errataNN1.IsOrchard := by
  have h1 := specNN1_0.cherryStep_cut_typeII specNN1_1 3 1 11 13 8 (drop1 11) (ins1 11)
  have h2 := specNN1_1.cherryStep_cut_typeI specNN1_2 3 0 8 11 3 9 (drop2 8 11) (ins2 8 11)
  have h3 := specNN1_2.cherryStep_cut_typeI specNN1_3 0 2 8 11 6 9 (drop2 8 11) (ins2 8 11)
  have h4 := specNN1_3.cherryStep_cut_typeI specNN1_4 2 1 8 9 7 5 (drop2 8 9) (ins2 8 9)
  have h5 := specNN1_4.cherryStep_cut_typeII specNN1_5 1 0 5 6 2 (drop1 5) (ins1 5)
  have h6 := specNN1_5.cherryStep_cut_typeI specNN1_6 1 0 2 5 0 4 (drop2 2 5) (ins2 2 5)
  have h7 := specNN1_6.cherryStep_cut_typeI specNN1_7 3 2 2 4 1 3 (drop2 2 4) (ins2 2 4)
  have h8 := specNN1_7.cherryStep_reduce specNN1_8 0 2 2 1 (drop1 2) (ins1 2) (drop2 2 5) (ins2 2 5)
  have h9 := specNN1_8.cherryStep_reduce specTri 0 2 1 0 (drop1 2) (ins1 2) (drop2 1 4) (ins2 1 4)
  exact isOrchard_of_cherryStep h1 (isOrchard_of_cherryStep h2 (isOrchard_of_cherryStep h3
    (isOrchard_of_cherryStep h4 (isOrchard_of_cherryStep h5 (isOrchard_of_cherryStep h6
      (isOrchard_of_cherryStep h7 (isOrchard_of_cherryStep h8
        (isOrchard_of_cherryStep h9 specTri_isOrchard))))))))

theorem errataNN2_isOrchard : errataNN2.IsOrchard := by
  have h1 := specNN2_0.cherryStep_cut_typeI specNN2_1 3 1 11 13 8 10 (drop2 11 13) (ins2 11 13)
  have h2 := specNN2_1.cherryStep_cut_typeI specNN2_2 1 2 10 12 7 9 (drop2 10 12) (ins2 10 12)
  have h3 := specNN2_2.cherryStep_cut_typeII specNN2_3 2 0 9 10 6 (drop1 9) (ins1 9)
  have h4 := specNN2_3.cherryStep_cut_typeI specNN2_4 3 0 8 9 3 5 (drop2 8 9) (ins2 8 9)
  have h5 := specNN2_4.cherryStep_cut_typeII specNN2_5 0 1 5 7 2 (drop1 5) (ins1 5)
  have h6 := specNN2_5.cherryStep_cut_typeI specNN2_6 3 1 3 6 1 4 (drop2 3 6) (ins2 3 6)
  have h7 := specNN2_6.cherryStep_cut_typeI specNN2_7 0 2 2 4 0 3 (drop2 2 4) (ins2 2 4)
  have h8 := specNN2_7.cherryStep_reduce specNN2_8 1 2 2 1 (drop1 2) (ins1 2) (drop2 2 5) (ins2 2 5)
  have h9 := specNN2_8.cherryStep_reduce specTri 1 2 1 0 (drop1 2) (ins1 2) (drop2 1 4) (ins2 1 4)
  exact isOrchard_of_cherryStep h1 (isOrchard_of_cherryStep h2 (isOrchard_of_cherryStep h3
    (isOrchard_of_cherryStep h4 (isOrchard_of_cherryStep h5 (isOrchard_of_cherryStep h6
      (isOrchard_of_cherryStep h7 (isOrchard_of_cherryStep h8
        (isOrchard_of_cherryStep h9 specTri_isOrchard))))))))

private def rowsNN : List (List ℕ) :=
  [[4, 4, 5, 1], [2, 3, 3, 1], [2, 1, 2, 0], [1, 2, 1, 1], [1, 1, 2, 0],
   [1, 1, 1, 0], [1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 0, 1], [1, 0, 1, 0],
   [0, 1, 1, 0], [0, 1, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0],
   [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

private def tableNN (u : Fin 19) (x : Fin 4) : ℕ :=
  (rowsNN.getD u.1 []).getD x.1 0

theorem errataNN_sameAncestralProfile : SameAncestralProfile errataNN1 errataNN2 := by
  have hpc1 : ∀ u : Fin 19, ∀ x : Fin 4,
      pathCount errataNN1.acyclic u (errataNN1.leaf x) = tableNN u x :=
    finPathCount_eq_table specNN1_0 tableNN (by decide)
  have hpc2 : ∀ u : Fin 19, ∀ x : Fin 4,
      pathCount errataNN2.acyclic u (errataNN2.leaf x) = tableNN u x :=
    finPathCount_eq_table specNN2_0 tableNN (by decide)
  have hleaf_eq : ∀ u : Fin 19, u ∈ Set.range errataNN1.leaf ↔ u ∈ Set.range errataNN2.leaf := by
    intro u
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
    · exact (specNN2_0.leaf_eq x).trans ((specNN1_0.leaf_eq x).symm.trans hx)
    · exact (specNN1_0.leaf_eq x).trans ((specNN2_0.leaf_eq x).symm.trans hx)
  rw [sameAncestralProfile_iff]
  refine ⟨{ toFun := fun v ↦ ⟨v.1, fun h ↦ v.2 ((hleaf_eq v.1).mpr h)⟩
            invFun := fun v ↦ ⟨v.1, fun h ↦ v.2 ((hleaf_eq v.1).mp h)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }, fun v x ↦ ?_⟩
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
  dsimp only [Equiv.coe_fn_mk]
  rw [hpc1 v.1 x, hpc2 v.1 x]

theorem errataNN_not_isomorphic : ¬ Isomorphic errataNN1 errataNN2 := by
  intro hiso
  rcases (isomorphic_iff _ _).mp hiso with ⟨φ⟩
  have hin1 : errataNN1.digraph.inDegree (errataNN1.leafParent 0) = 2 := by
    have hp : specNN1_0.toNet.leafParent 0 = 12 := specNN1_0.leafParent_eq (by decide)
    change specNN1_0.toNet.digraph.inDegree (specNN1_0.toNet.leafParent 0) = 2
    rw [hp, specNN1_0.inDegree_eq]
    decide
  have hin2 : errataNN2.digraph.inDegree (errataNN2.leafParent 0) = 3 := by
    have hp : specNN2_0.toNet.leafParent 0 = 12 := specNN2_0.leafParent_eq (by decide)
    change specNN2_0.toNet.digraph.inDegree (specNN2_0.toNet.leafParent 0) = 3
    rw [hp, specNN2_0.inDegree_eq]
    decide
  have hdeg := φ.inDegree_eq (errataNN1.leafParent 0)
  rw [φ.leafParent_eq 0, Equiv.refl_apply, hin1, hin2] at hdeg
  omega

/-- Counterexample to `Theorem main1` without binaryness or in-degree matching: `errataNN1` and
`errataNN2` are stack-free orchard networks with identical ancestral profiles yet are not
isomorphic. -/
theorem main1_counterexample :
    errataNN1.IsStackFree ∧ errataNN1.IsOrchard ∧
      errataNN2.IsStackFree ∧ errataNN2.IsOrchard ∧
      SameAncestralProfile errataNN1 errataNN2 ∧
      ¬ Isomorphic errataNN1 errataNN2 :=
  ⟨errataNN1_isStackFree, errataNN1_isOrchard, errataNN2_isStackFree, errataNN2_isOrchard,
    errataNN_sameAncestralProfile, errataNN_not_isomorphic⟩

/-- Counterexample to `Theorem main2` without binaryness or in-degree matching: `errataNN1` and
`errataNN2` are orchard networks with identical ancestral profiles whose stack identifications are
not isomorphic. -/
theorem main2_counterexample :
    let _inst1 : Fintype (Sink errataNN1) := by classical exact inferInstance
    let _inst2 : Fintype (Sink errataNN2) := by classical exact inferInstance
    errataNN1.IsOrchard ∧ errataNN2.IsOrchard ∧
      SameAncestralProfile errataNN1 errataNN2 ∧
      ¬ Isomorphic (stackId errataNN1 errataNN1_isOrchard)
        (stackId errataNN2 errataNN2_isOrchard) := by
  classical
  refine ⟨errataNN1_isOrchard, errataNN2_isOrchard, errataNN_sameAncestralProfile, fun hiso ↦ ?_⟩
  have h1 : Isomorphic errataNN1 (stackId errataNN1 errataNN1_isOrchard) :=
    (isomorphic_iff _ _).mpr
      ⟨stackId_iso_of_isStackFree errataNN1 errataNN1_isStackFree errataNN1_isOrchard⟩
  have h2 : Isomorphic errataNN2 (stackId errataNN2 errataNN2_isOrchard) :=
    (isomorphic_iff _ _).mpr
      ⟨stackId_iso_of_isStackFree errataNN2 errataNN2_isStackFree errataNN2_isOrchard⟩
  exact errataNN_not_isomorphic (h1.trans (hiso.trans h2.symm))

end StackFreeOrchardPair19

end

end Papers.arxiv_2012_00109
