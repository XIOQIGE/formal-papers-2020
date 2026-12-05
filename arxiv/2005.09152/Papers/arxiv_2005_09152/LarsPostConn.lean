module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.LarsDijkstraStep

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Connection Single-Tree LARS Analysis (Section 5(c))

This module formalizes the post-connection analysis of Section 5(c) of Dong, Taghvaei, and
Georgiou (*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`,
`main-ArXiv.tex:1139-1337`), proved completely under standard Lean axioms.

Starting from `PostConnInv`, the merged active set `insert eStar (As ∪ At)` forms a single tree
on `Ts ∪ Tt` containing `s` and `t`. Rather than relying on the literal Equation (17)
display, we characterize `subsetPathMatrix` and `singleTreeSignedPot` on the merged tree, prove
strict inactive-edge correlation slack `< λ` for all `λ > 0`, deduce affine sign consistency on
`[0, lamConn]` by convex interpolation between `λ = 0` (the unique shortest `s`-`t` path) and
`λ = lamConn` (the two-tree solution), establish zero crossing and joining times
(`larsNextBreak = 0`), prove Lasso optimality and uniqueness on `(0, lamConn]`, and prove `λ → 0⁺`
convergence to `W x^{(p)}`.

## Main declarations

* `Papers.arxiv_2005_09152.postConnSign`: post-connection sign vector extending `twoTreesSign`
  by `stepIndicator o uStar vStar` on the connecting bridge `eStar`.
* `Papers.arxiv_2005_09152.postConn_isTree`, `postConn_singleTreeSignedPot_eq`,
  `postConn_res_eq`: tree structure, exact signed potential, and residual formula on `Ts ∪ Tt`.
* `Papers.arxiv_2005_09152.postConn_larsCrossTime_eq_zero`, `postConn_larsNextBreak_eq_zero`:
  vanishing of all joining and crossing times post-connection (`λ_{k+1} = 0`).
* `Papers.arxiv_2005_09152.postConn_kkt_on_Icc`, `postConn_equicorr_eq_on_Ioc`,
  `postConn_unique_on_Ioc`, `postConn_larsA_eq_shortestPath`, `postConn_tendsto_shortestPath`:
  Lasso KKT optimality, equicorrelation uniqueness on `(0, lamConn]`, and recovery of the
  unique shortest path as `λ → 0⁺`.
-/

public section

namespace Papers.arxiv_2005_09152

open Filter Matrix SimpleGraph
open scoped Topology

section PostConnBasic

variable {V : Type*} {G : SimpleGraph V}

/-- Post-connection active-edge sign vector extending `As` (away from `s`) and `At` (toward `t`)
with the bridge direction `stepIndicator o uStar vStar` on `eStar`. -/
noncomputable def postConnSign [DecidableEq G.edgeSet] (o : EdgeOrientation G) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) (eStar : G.edgeSet) (uStar vStar : V)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) : ℝ := by
  classical
  exact
    if hes : e.1 ∈ As then treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩
    else if het : e.1 ∈ At then -treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩
    else stepIndicator o uStar vStar e.1

lemma postConnSign_def [DecidableEq G.edgeSet] (o : EdgeOrientation G) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) (eStar : G.edgeSet) (uStar vStar : V)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    postConnSign o Ts Tt As At eStar uStar vStar hTs hTt s t hs ht e =
      if hes : e.1 ∈ As then treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩
      else if het : e.1 ∈ At then -treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩
      else stepIndicator o uStar vStar e.1 := by
  unfold postConnSign; split_ifs <;> rfl

lemma postConnSign_of_mem_left [DecidableEq G.edgeSet] (o : EdgeOrientation G) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) (eStar : G.edgeSet) (uStar vStar : V)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) (hes : e.1 ∈ As) :
    postConnSign o Ts Tt As At eStar uStar vStar hTs hTt s t hs ht e =
      treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩ := by
  rw [postConnSign_def, dite_eq_left hes]

lemma postConnSign_of_mem_right [DecidableEq G.edgeSet] (o : EdgeOrientation G) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) (eStar : G.edgeSet) (uStar vStar : V)
    (hdisjE : Disjoint As At)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) (het : e.1 ∈ At) :
    postConnSign o Ts Tt As At eStar uStar vStar hTs hTt s t hs ht e =
      -treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩ := by
  have hnot : e.1 ∉ As := Finset.disjoint_right.mp hdisjE het
  rw [postConnSign_def, dite_eq_right hnot, dite_eq_left het]

lemma postConnSign_of_eStar [DecidableEq G.edgeSet] (o : EdgeOrientation G) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) (eStar : G.edgeSet) (uStar vStar : V)
    (heStar_not : eStar ∉ As ∪ At)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) (he : e.1 = eStar) :
    postConnSign o Ts Tt As At eStar uStar vStar hTs hTt s t hs ht e =
      stepIndicator o uStar vStar eStar := by
  have hnot : e.1 ∉ As ∪ At := by rw [he]; exact heStar_not
  rw [Finset.mem_union, not_or] at hnot
  rw [postConnSign_def, dite_eq_right hnot.1, dite_eq_right hnot.2, he]

/-- Vertex residual coefficient `Ms - d_s v` on `Ts`, `d_t v - Mt` on `Tt`, and `0` outside. -/
noncomputable def postConnRes [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (s t : V) (Ts Tt : Finset V) (Ms Mt : ℝ) (v : V) : ℝ :=
  if v ∈ Ts then Ms - G.weightedDist w s v
  else if v ∈ Tt then G.weightedDist w t v - Mt
  else 0

lemma postConnRes_of_mem_left [DecidableEq V] {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {Ms Mt : ℝ} {v : V} (hv : v ∈ Ts) :
    postConnRes G w s t Ts Tt Ms Mt v = Ms - G.weightedDist w s v := by
  unfold postConnRes; simp [hv]

lemma postConnRes_of_mem_right [DecidableEq V] {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    (hdisj : Disjoint Ts Tt) {Ms Mt : ℝ} {v : V} (hv : v ∈ Tt) :
    postConnRes G w s t Ts Tt Ms Mt v = G.weightedDist w t v - Mt := by
  unfold postConnRes; simp [hv, Finset.disjoint_right.mp hdisj hv]

lemma postConnRes_of_notMem [DecidableEq V] {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {Ms Mt : ℝ} {v : V} (hvs : v ∉ Ts) (hvt : v ∉ Tt) :
    postConnRes G w s t Ts Tt Ms Mt v = 0 := by
  unfold postConnRes; simp [hvs, hvt]

end PostConnBasic

section PostConnTreeAndPotential

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

lemma PostConnInv.eStar_notMem {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    eStar ∉ As ∪ At := by
  intro hmem
  rcases Finset.mem_union.mp hmem with hes | het
  · exact Finset.disjoint_right.mp hpost.hdisj hpost.hvStar
      (hpost.hsSPT.endpoints_mem eStar hes vStar (hpost.heStar ▸ Sym2.mem_mk_right _ _))
  · exact Finset.disjoint_left.mp hpost.hdisj hpost.huStar
      (hpost.htSPT.endpoints_mem eStar het uStar (hpost.heStar ▸ Sym2.mem_mk_left _ _))

lemma PostConnInv.disjE {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    Disjoint As At := by
  let o := G.defaultOrientation
  exact Finset.disjoint_left.mpr fun e hes het ↦
    Finset.disjoint_left.mp hpost.hdisj
      (hpost.hsSPT.src_dst_mem o e hes).1 (hpost.htSPT.src_dst_mem o e het).1

lemma PostConnInv.ne {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) : s ≠ t :=
  fun h ↦ Finset.disjoint_left.mp hpost.hdisj hpost.hsSPT.root_mem (h ▸ hpost.htSPT.root_mem)

lemma PostConnInv.endpoints_mem {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    ∀ e ∈ insert eStar (As ∪ At), ∀ v, v ∈ e.1 → v ∈ Ts ∪ Tt := by
  intro e he v hv
  rcases Finset.mem_insert.mp he with rfl | heu
  · rw [hpost.heStar, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_union_left Tt hpost.huStar
    · exact Finset.mem_union_right Ts hpost.hvStar
  · rcases Finset.mem_union.mp heu with hes | het
    · exact Finset.mem_union_left Tt (hpost.hsSPT.endpoints_mem e hes v hv)
    · exact Finset.mem_union_right Ts (hpost.htSPT.endpoints_mem e het v hv)

lemma PostConnInv.src_dst_mem (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V}
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    ∀ e ∈ insert eStar (As ∪ At), o.src e ∈ Ts ∪ Tt ∧ o.dst e ∈ Ts ∪ Tt := fun e he ↦
  ⟨hpost.endpoints_mem e he _ (by rw [← o.mk_eq e]; exact Sym2.mem_mk_left _ _),
   hpost.endpoints_mem e he _ (by rw [← o.mk_eq e]; exact Sym2.mem_mk_right _ _)⟩

private lemma PostConnInv.s_mem {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    s ∈ Ts ∪ Tt :=
  Finset.mem_union_left Tt hpost.hsSPT.root_mem

private lemma PostConnInv.t_mem {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    t ∈ Ts ∪ Tt :=
  Finset.mem_union_right Ts hpost.htSPT.root_mem

private noncomputable abbrev PostConnInv.sign (o : EdgeOrientation G) {w : V → V → ℝ}
    {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet}
    {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    (insert eStar (As ∪ At) : Finset G.edgeSet) → ℝ :=
  postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem

/-- Under `PostConnInv`, the merged active set `insert eStar (As ∪ At)` induces a tree on
`Ts ∪ Tt`. -/
lemma postConn_isTree [Finite V] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree :=
  (isShortestPathTree_merge_edge hw hpost.hsSPT hpost.htSPT hpost.hdisj
    hpost.huStar hpost.hvStar hpost.heStar).choose

private lemma postConn_path_weight_eq_weightedDist [Finite V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (hT' : ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree) :
    ((treeUniquePath hT'
        ⟨s, Finset.mem_union_left Tt hpost.hsSPT.root_mem⟩
        ⟨t, Finset.mem_union_right Ts hpost.htSPT.root_mem⟩).map
      (inducedActiveHom G (Ts ∪ Tt) (insert eStar (As ∪ At)))).weight w =
      G.weightedDist w s t := by
  have hex := isShortestPathTree_merge_edge hw hpost.hsSPT hpost.htSPT hpost.hdisj
    hpost.huStar hpost.hvStar hpost.heStar
  cases Subsingleton.elim hex.choose hT'
  exact hex.choose_spec.trans hpost.hopt

omit [DecidableEq V] in
private lemma walk_copy_props (o : EdgeOrientation G) (w : V → V → ℝ) {a b x y : V}
    (q : G.Walk a b) (ha : a = x) (hb : b = y) :
    ((q.copy ha hb).IsPath ↔ q.IsPath) ∧
      (q.copy ha hb).weight w = q.weight w ∧
      (q.copy ha hb).edges = q.edges ∧
      walkIncidence o (q.copy ha hb) = walkIncidence o q := by
  subst ha; subst hb; simp

omit [DecidableEq V] in
private lemma stepIndicator_mul_self_of_mk {u v : V} {e : G.edgeSet} (o : EdgeOrientation G)
    (he : e.1 = s(u, v)) :
    stepIndicator o u v e * stepIndicator o u v e = 1 := by
  classical
  rw [stepIndicator_apply o, ite_eq_left he]
  split_ifs <;> norm_num

private lemma postConnSign_eq_one_or_neg_one [Finite V] [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem e = 1 ∨
      postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem e = -1 := by
  classical
  by_cases hes : e.1 ∈ As
  · rw [postConnSign_of_mem_left o Ts Tt As At eStar uStar vStar _ _ s t _ _ e hes]
    exact treeAwaySign_eq_one_or_neg_one o Ts As (hpost.hsSPT.src_dst_mem o)
      hpost.hsSPT.isTree s hpost.hsSPT.root_mem _
  · by_cases het : e.1 ∈ At
    · rw [postConnSign_of_mem_right o Ts Tt As At eStar uStar vStar hpost.disjE _ _ s t _ _ e het]
      rcases treeAwaySign_eq_one_or_neg_one o Tt At (hpost.htSPT.src_dst_mem o)
          hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ with h | h <;> simp [h]
    · have he_star : e.1 = eStar := by
        rcases Finset.mem_insert.mp e.2 with h | h
        · exact h
        · rcases Finset.mem_union.mp h with h1 | h1
          · exact absurd h1 hes
          · exact absurd h1 het
      rw [postConnSign_of_eStar o Ts Tt As At eStar uStar vStar hpost.eStar_notMem _ _ s t _ _ e
        he_star, stepIndicator_apply o, ite_eq_left hpost.heStar]
      split_ifs <;> simp

private lemma postConnSign_ne_zero [Finite V] [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
      hpost.hsSPT.root_mem hpost.htSPT.root_mem e ≠ 0 := by
  rcases postConnSign_eq_one_or_neg_one o hpost e with h | h <;> linarith

private lemma postConn_subsetPathMatrix_of_mem_left [Finite V] (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (hT' : ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree)
    {v : V} (hv : v ∈ Ts) (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    subsetPathMatrix o (Ts ∪ Tt) (insert eStar (As ∪ At)) hT' s
        (Finset.mem_union_left Tt hpost.hsSPT.root_mem) e v =
      if hes : e.1 ∈ As then
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩ v
      else 0 := by
  classical
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  let rhs : A' → ℝ := fun e' ↦
    if hes : e'.1 ∈ As then
      subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e'.1, hes⟩ v
    else 0
  have hinj := activeIncidence_mulVec_injective_of_singleTree o S A'
    (hpost.src_dst_mem o) hT'
  have hlhs : activeIncidence o A' *ᵥ
      (fun e' : A' ↦ subsetPathMatrix o S A' hT' s
        (Finset.mem_union_left Tt hpost.hsSPT.root_mem) e' v) = demandVec v s :=
    activeIncidence_mulVec_subsetPathMatrix_col o S A' (hpost.src_dst_mem o) hT' s
      (Finset.mem_union_left Tt hpost.hsSPT.root_mem) (Finset.mem_union_left Tt hv)
  have hrhs : activeIncidence o A' *ᵥ rhs = demandVec v s := by
    have hAs_sub : As ⊆ A' :=
      Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert eStar _)
    ext u
    have hmul_lhs : (activeIncidence o A' *ᵥ rhs) u =
        ∑ e' ∈ A', if hes : e' ∈ As then incidenceMatrix o u e' *
          subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e', hes⟩ v
          else 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_coe_sort A' (fun e' ↦ if hes : e' ∈ As then incidenceMatrix o u e' *
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e', hes⟩ v else 0)]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      dsimp only [rhs]; rw [activeIncidence_apply]; split_ifs <;> simp
    have hmul_As : (activeIncidence o As *ᵥ (fun e' : As ↦
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e' v)) u =
        ∑ e' ∈ As, if hes : e' ∈ As then incidenceMatrix o u e' *
          subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e', hes⟩ v
          else 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_coe_sort As (fun e' ↦ if hes : e' ∈ As then incidenceMatrix o u e' *
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e', hes⟩ v else 0)]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      simp [activeIncidence_apply, e'.2]
    rw [hmul_lhs, ← Finset.sum_subset hAs_sub (fun e' _ hnot ↦ by simp [hnot]), ← hmul_As]
    exact congrFun (activeIncidence_mulVec_subsetPathMatrix_col o Ts As
      (hpost.hsSPT.src_dst_mem o) hpost.hsSPT.isTree s hpost.hsSPT.root_mem hv) u
  exact congrFun (hinj (hlhs.trans hrhs.symm)) e

private lemma postConn_subsetPathMatrix_of_mem_right [Finite V] (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (hT' : ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree)
    {v : V} (hv : v ∈ Tt) (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    subsetPathMatrix o (Ts ∪ Tt) (insert eStar (As ∪ At)) hT' s
        (Finset.mem_union_left Tt hpost.hsSPT.root_mem) e v =
      if hes : e.1 ∈ As then
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩ uStar
      else if het : e.1 ∈ At then
        subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ v -
          subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ vStar
      else -(stepIndicator o uStar vStar e.1) := by
  classical
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  let rhs : A' → ℝ := fun e' ↦
    if hes : e'.1 ∈ As then
      subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e'.1, hes⟩ uStar
    else if het : e'.1 ∈ At then
      subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e'.1, het⟩ v -
        subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e'.1, het⟩ vStar
    else -(stepIndicator o uStar vStar e'.1)
  have hinj := activeIncidence_mulVec_injective_of_singleTree o S A'
    (hpost.src_dst_mem o) hT'
  have hlhs : activeIncidence o A' *ᵥ
      (fun e' : A' ↦ subsetPathMatrix o S A' hT' s
        (Finset.mem_union_left Tt hpost.hsSPT.root_mem) e' v) = demandVec v s :=
    activeIncidence_mulVec_subsetPathMatrix_col o S A' (hpost.src_dst_mem o) hT' s
      (Finset.mem_union_left Tt hpost.hsSPT.root_mem) (Finset.mem_union_right Ts hv)
  have hrhs : activeIncidence o A' *ᵥ rhs = demandVec v s := by
    let : Fintype V := Fintype.ofFinite V
    let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    ext u
    let g : G.edgeSet → ℝ := fun e' ↦
      if hes : e' ∈ As then
        incidenceMatrix o u e' *
          subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e', hes⟩ uStar
      else if het : e' ∈ At then
        incidenceMatrix o u e' *
          (subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e', het⟩ v -
           subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e', het⟩ vStar)
      else incidenceMatrix o u e' * -(stepIndicator o uStar vStar e')
    have hsumA' : (activeIncidence o A' *ᵥ rhs) u = ∑ e' ∈ A', g e' := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_coe_sort A' g]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      dsimp only [rhs, g]; rw [activeIncidence_apply]; split_ifs <;> rfl
    rw [hsumA']
    change ∑ e' ∈ insert eStar (As ∪ At), g e' = _
    rw [Finset.sum_insert hpost.eStar_notMem, Finset.sum_union hpost.disjE]
    have heStar_not : eStar ∉ As ∧ eStar ∉ At :=
      not_or.mp (Finset.mem_union.not.mp hpost.eStar_notMem)
    have hterm_star : g eStar = demandVec vStar uStar u := by
      have hadj_star : G.Adj uStar vStar := by rw [← G.mem_edgeSet, ← hpost.heStar]; exact eStar.2
      have hinc := congrFun (incidenceMatrix_mulVec_stepIndicator o hadj_star) u
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single eStar] at hinc
      · dsimp only [g]
        rw [dite_eq_right heStar_not.1, dite_eq_right heStar_not.2, mul_neg, hinc, demandVec_swap,
          Pi.neg_apply, neg_neg]
      · intro e' _ hne
        have hmk_ne : e'.1 ≠ s(uStar, vStar) := fun hEq ↦
          hne (Subtype.ext (hEq.trans hpost.heStar.symm))
        rw [stepIndicator_apply_of_ne o hmk_ne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hterm_As : ∑ e' ∈ As, g e' = demandVec uStar s u := by
      have h1 : ∑ e' ∈ As, g e' = (activeIncidence o As *ᵥ (fun e' : As ↦
          subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e' uStar)) u := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort As g]
        refine Finset.sum_congr rfl fun e' _ ↦ ?_
        dsimp only [g]; rw [dite_eq_left e'.2, activeIncidence_apply]
      rw [h1]
      exact congrFun (activeIncidence_mulVec_subsetPathMatrix_col o Ts As
        (hpost.hsSPT.src_dst_mem o) hpost.hsSPT.isTree s hpost.hsSPT.root_mem hpost.huStar) u
    have hterm_At : ∑ e' ∈ At, g e' = demandVec v t u - demandVec vStar t u := by
      have h1 : ∑ e' ∈ At, g e' =
          (activeIncidence o At *ᵥ (fun e' : At ↦
            subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem e' v)) u -
          (activeIncidence o At *ᵥ (fun e' : At ↦
            subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem e' vStar)) u := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort At g]
        refine Finset.sum_congr rfl fun e' _ ↦ ?_
        have hnot : e'.1 ∉ As := Finset.disjoint_right.mp hpost.disjE e'.2
        dsimp only [g]; rw [dite_eq_right hnot, dite_eq_left e'.2, activeIncidence_apply]; ring
      rw [h1]
      have hdv := congrFun (activeIncidence_mulVec_subsetPathMatrix_col o Tt At
        (hpost.htSPT.src_dst_mem o) hpost.htSPT.isTree t hpost.htSPT.root_mem hv) u
      have hdvStar := congrFun (activeIncidence_mulVec_subsetPathMatrix_col o Tt At
        (hpost.htSPT.src_dst_mem o) hpost.htSPT.isTree t hpost.htSPT.root_mem hpost.hvStar) u
      rw [hdv, hdvStar]
    rw [hterm_star, hterm_As, hterm_At]
    simp only [demandVec_apply]
    ring
  exact congrFun (hinj (hlhs.trans hrhs.symm)) e

/-- Exact post-connection signed potential on `Ts ∪ Tt`: `d_s v` on `Ts`, and `d(s, t) - d_t v` on
`Tt`. -/
theorem postConn_singleTreeSignedPot_eq [Finite V] [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (hT' : ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree)
    {v : V} (hv : v ∈ Ts ∪ Tt) :
    singleTreeSignedPot o w (Ts ∪ Tt) (insert eStar (As ∪ At)) hT' s
        (Finset.mem_union_left Tt hpost.hsSPT.root_mem)
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) v =
      if v ∈ Ts then G.weightedDist w s v else G.weightedDist w s t - G.weightedDist w t v := by
  classical
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  let sgn' := hpost.sign o
  have hs_S : s ∈ S := hpost.s_mem
  rw [singleTreeSignedPot_def]
  rcases Finset.mem_union.mp hv with hv_s | hv_t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv_s h]
    let g : G.edgeSet → ℝ := fun e ↦
      if hes : e ∈ As then
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e, hes⟩ v *
          (edgeWeight o w e * treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem
            ⟨e, hes⟩)
      else 0
    have hAs_sub : As ⊆ A' :=
      Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert eStar _)
    have hsum_eq :
        ∑ e : A', subsetPathMatrix o S A' hT' s hs_S e v * (edgeWeight o w e.1 * sgn' e) =
          ∑ e : As, subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e v *
            (edgeWeight o w e.1 *
              treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e) := by
      have h1 : ∑ e : A', subsetPathMatrix o S A' hT' s hs_S e v * (edgeWeight o w e.1 * sgn' e) =
          ∑ e ∈ A', g e := by
        rw [← Finset.sum_coe_sort A' g]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [postConn_subsetPathMatrix_of_mem_left o hpost hT' hv_s e]
        by_cases hes : e.1 ∈ As
        · dsimp only [g, sgn', PostConnInv.sign]
          rw [dite_eq_left hes, dite_eq_left hes,
            postConnSign_of_mem_left o Ts Tt As At eStar uStar vStar _ _ s t _ _ e hes]
        · dsimp only [g]; rw [dite_eq_right hes, dite_eq_right hes, zero_mul]
      have h2 : ∑ e : As, subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e v *
          (edgeWeight o w e.1 *
            treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e) = ∑ e ∈ As, g e := by
        rw [← Finset.sum_coe_sort As g]
        exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [g]; rw [dite_eq_left e.2]
      rw [h1,
        ← Finset.sum_subset hAs_sub (fun e _ hnot ↦ by dsimp only [g]; rw [dite_eq_right hnot]),
        ← h2]
    rw [hsum_eq, sum_subsetPathMatrix_mul_weight_awaySign o Ts As (hpost.hsSPT.src_dst_mem o)
      hpost.hsSPT.isTree s hpost.hsSPT.root_mem hw.symm hv_s, neg_neg,
      treeDist_mem Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w hv_s,
      hpost.hsSPT.treeDist_eq_weightedDist v hv_s]
  · have hv_ns : v ∉ Ts := Finset.disjoint_right.mp hpost.hdisj hv_t
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv_ns]
    let g : G.edgeSet → ℝ := fun e ↦
      if hes : e ∈ As then
        subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e, hes⟩ uStar *
          (edgeWeight o w e * treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem
            ⟨e, hes⟩)
      else if het : e ∈ At then
        (subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e, het⟩ v -
          subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e, het⟩ vStar) *
          (edgeWeight o w e * -treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem
            ⟨e, het⟩)
      else -(stepIndicator o uStar vStar e) * (edgeWeight o w e * stepIndicator o uStar vStar e)
    have hL :
        ∑ e : A', subsetPathMatrix o S A' hT' s hs_S e v * (edgeWeight o w e.1 * sgn' e) =
          ∑ e ∈ A', g e := by
      rw [← Finset.sum_coe_sort A' g]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [postConn_subsetPathMatrix_of_mem_right o hpost hT' hv_t e]
      by_cases hes : e.1 ∈ As
      · dsimp only [g, sgn', PostConnInv.sign]
        rw [dite_eq_left hes, dite_eq_left hes,
          postConnSign_of_mem_left o Ts Tt As At eStar uStar vStar _ _ s t _ _ e hes]
      · by_cases het : e.1 ∈ At
        · dsimp only [g, sgn', PostConnInv.sign]
          rw [dite_eq_right hes, dite_eq_right hes, dite_eq_left het, dite_eq_left het,
            postConnSign_of_mem_right o Ts Tt As At eStar uStar vStar hpost.disjE _ _ s t _ _ e
              het]
        · have he_star : e.1 = eStar := by
            rcases Finset.mem_insert.mp e.2 with h | h
            · exact h
            · rcases Finset.mem_union.mp h with h1 | h1
              · exact absurd h1 hes
              · exact absurd h1 het
          dsimp only [g, sgn', PostConnInv.sign]
          rw [dite_eq_right hes, dite_eq_right hes, dite_eq_right het, dite_eq_right het,
            postConnSign_of_eStar o Ts Tt As At eStar uStar vStar hpost.eStar_notMem _ _ s t _ _ e
              he_star,
            he_star]
    rw [hL]
    change -(∑ e ∈ insert eStar (As ∪ At), g e) = _
    rw [Finset.sum_insert hpost.eStar_notMem, Finset.sum_union hpost.disjE]
    have heStar_not : eStar ∉ As ∧ eStar ∉ At :=
      not_or.mp (Finset.mem_union.not.mp hpost.eStar_notMem)
    have hstar : g eStar = -w uStar vStar := by
      dsimp only [g]
      rw [dite_eq_right heStar_not.1, dite_eq_right heStar_not.2,
        edgeWeight_eq_of_eq_mk o hw.symm hpost.heStar]
      calc -(stepIndicator o uStar vStar eStar) *
            (w uStar vStar * stepIndicator o uStar vStar eStar)
          = -w uStar vStar * (stepIndicator o uStar vStar eStar *
              stepIndicator o uStar vStar eStar) := by ring
        _ = -w uStar vStar := by rw [stepIndicator_mul_self_of_mk o hpost.heStar, mul_one]
    have hAs_sum : ∑ e ∈ As, g e = -G.weightedDist w s uStar := by
      have hcoe : ∑ e ∈ As, g e =
          ∑ e : As, subsetPathMatrix o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e uStar *
            (edgeWeight o w e.1 *
              treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem e) := by
        rw [← Finset.sum_coe_sort As g]
        exact Finset.sum_congr rfl fun e _ ↦ by dsimp only [g]; rw [dite_eq_left e.2]
      rw [hcoe, sum_subsetPathMatrix_mul_weight_awaySign o Ts As (hpost.hsSPT.src_dst_mem o)
        hpost.hsSPT.isTree s hpost.hsSPT.root_mem hw.symm hpost.huStar,
        treeDist_mem Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w hpost.huStar,
        hpost.hsSPT.treeDist_eq_weightedDist uStar hpost.huStar]
    have hAt_sum : ∑ e ∈ At, g e = G.weightedDist w t v - G.weightedDist w t vStar := by
      have hcoe : ∑ e ∈ At, g e =
          ∑ e : At, subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem e vStar *
            (edgeWeight o w e.1 *
              treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem e) -
          ∑ e : At, subsetPathMatrix o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem e v *
            (edgeWeight o w e.1 *
              treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem e) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort At g]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hnot : e.1 ∉ As := Finset.disjoint_right.mp hpost.disjE e.2
        dsimp only [g]; rw [dite_eq_right hnot, dite_eq_left e.2]; ring
      rw [hcoe,
        sum_subsetPathMatrix_mul_weight_awaySign o Tt At (hpost.htSPT.src_dst_mem o)
          hpost.htSPT.isTree t hpost.htSPT.root_mem hw.symm hpost.hvStar,
        sum_subsetPathMatrix_mul_weight_awaySign o Tt At (hpost.htSPT.src_dst_mem o)
          hpost.htSPT.isTree t hpost.htSPT.root_mem hw.symm hv_t,
        treeDist_mem Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w hpost.hvStar,
        treeDist_mem Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w hv_t,
        hpost.htSPT.treeDist_eq_weightedDist vStar hpost.hvStar,
        hpost.htSPT.treeDist_eq_weightedDist v hv_t]
      ring
    rw [hstar, hAs_sum, hAt_sum]
    linarith [hpost.hopt]

private lemma postConn_sum_signedPot [Finite V] [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (hT' : ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree) :
    ∑ v ∈ Ts ∪ Tt, singleTreeSignedPot o w (Ts ∪ Tt) (insert eStar (As ∪ At)) hT' s
        (Finset.mem_union_left Tt hpost.hsSPT.root_mem)
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) v =
      ((Ts ∪ Tt).card : ℝ) * Ms := by
  rw [Finset.sum_union hpost.hdisj]
  have hsumS : ∑ v ∈ Ts, singleTreeSignedPot o w (Ts ∪ Tt) (insert eStar (As ∪ At)) hT' s
      hpost.s_mem (hpost.sign o) v = ∑ v ∈ Ts, G.weightedDist w s v :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [postConn_singleTreeSignedPot_eq o hw hpost hT' (Finset.mem_union_left Tt hv),
        ite_eq_left_iff.mpr fun h ↦ absurd hv h]
  have hsumT : ∑ v ∈ Tt, singleTreeSignedPot o w (Ts ∪ Tt) (insert eStar (As ∪ At)) hT' s
      hpost.s_mem (hpost.sign o) v =
      ∑ v ∈ Tt, (G.weightedDist w s t - G.weightedDist w t v) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hv_ns : v ∉ Ts := Finset.disjoint_right.mp hpost.hdisj hv
      rw [postConn_singleTreeSignedPot_eq o hw hpost hT' (Finset.mem_union_right Ts hv),
        ite_eq_right_iff.mpr fun h ↦ absurd h hv_ns]
  have hTs_eq : ∑ x ∈ Ts, G.weightedDist w s x = (Ts.card : ℝ) * Ms - lamConn⁻¹ := by
    have hs := hpost.hsum_s
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    linarith
  have hTt_eq : ∑ y ∈ Tt, G.weightedDist w t y = (Tt.card : ℝ) * Mt - lamConn⁻¹ := by
    have ht := hpost.hsum_t
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ht
    linarith
  rw [hsumS, hsumT, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hTs_eq, hTt_eq,
    ← hpost.hsum_M, Finset.card_union_of_disjoint hpost.hdisj, Nat.cast_add]
  ring

private lemma postConn_Qb_eq [Fintype V] [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (hT' : ((activeEdgeGraph G (insert eStar (As ∪ At))).induce
      ((Ts ∪ Tt : Finset V) : Set V)).IsTree) (v : V) :
    (activeScaledIncidence o w (insert eStar (As ∪ At)) *ᵥ
        larsB o w (insert eStar (As ∪ At))
          (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
            s t hpost.hsSPT.root_mem hpost.htSPT.root_mem)) v =
      postConnRes G w s t Ts Tt Ms Mt v := by
  let S := Ts ∪ Tt
  have hS_ne : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hpost.s_mem⟩).ne'
  rw [singleTree_Qb_eq o hw S (insert eStar (As ∪ At)) (hpost.src_dst_mem o) hT' s
      hpost.s_mem (hpost.sign o) v,
    postConn_sum_signedPot o hw hpost hT']
  by_cases hvs : v ∈ Ts
  · have hvS : v ∈ S := Finset.mem_union_left Tt hvs
    rw [ite_eq_left hvS, postConn_singleTreeSignedPot_eq o hw hpost hT' hvS, ite_eq_left hvs,
      postConnRes_of_mem_left hvs, inv_mul_cancel_left₀ hS_ne]
  · by_cases hvt : v ∈ Tt
    · have hvS : v ∈ S := Finset.mem_union_right Ts hvt
      rw [ite_eq_left hvS, postConn_singleTreeSignedPot_eq o hw hpost hT' hvS, ite_eq_right hvs,
        postConnRes_of_mem_right hpost.hdisj hvt, inv_mul_cancel_left₀ hS_ne]
      linarith [hpost.hsum_M]
    · have hvS : v ∉ S := fun h ↦ by
        rcases Finset.mem_union.mp h with hs' | ht' <;> [exact hvs hs'; exact hvt ht']
      rw [ite_eq_right hvS, postConnRes_of_notMem hvs hvt]

/-- Post-connection residual identity `(y - Q β(λ))_v = λ · postConnRes v` for every vertex `v`
and parameter `λ`. -/
theorem postConn_res_eq [Fintype V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) (lam : ℝ)
    (v : V) :
    (demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t (insert eStar (As ∪ At))
      (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem) lam) v =
      lam * postConnRes G w s t Ts Tt Ms Mt v := by
  have hT' := postConn_isTree hw hpost
  rw [Pi.sub_apply, scaledIncidence_mulVec_larsBeta, larsBetaActive_def, Matrix.mulVec_sub,
    Matrix.mulVec_smul, singleTree_Qa_eq_y o hw (Ts ∪ Tt) (insert eStar (As ∪ At))
      (hpost.src_dst_mem o) hT' s t hpost.s_mem hpost.t_mem,
    Pi.sub_apply, sub_sub_cancel, Pi.smul_apply, smul_eq_mul, postConn_Qb_eq o hw hpost hT' v]

end PostConnTreeAndPotential

section PostConnKKTAndTermination

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma postConn_bridge_strict [Finite V] (hG : G.Connected) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ} (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {u v : V} (hu : u ∈ Ts) (hv : v ∈ Tt) {e : G.edgeSet} (he : e.1 = s(u, v))
    (heA : e ∉ insert eStar (As ∪ At)) :
    G.weightedDist w s t < G.weightedDist w s u + w u v + G.weightedDist w t v := by
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  have hT' := postConn_isTree hw hpost
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hadj : G.Adj u v := by rw [← G.mem_edgeSet, ← he]; exact e.2
  have htri : G.weightedDist w s t ≤ G.weightedDist w s u + w u v + G.weightedDist w t v := by
    have h1 := G.weightedDist_triangle hG hwn s u t
    have h2 := G.weightedDist_triangle hG hwn u v t
    have h3 := G.weightedDist_adj_le hwn hadj
    rw [G.weightedDist_symm hw.symm v t] at h2
    linarith
  refine lt_of_le_of_ne htri fun hEq ↦ ?_
  obtain ⟨p₁, hp₁, hp₁w⟩ := exists_shortestPath_finite hG hw s u
  obtain ⟨p₂, hp₂, hp₂w⟩ := exists_shortestPath_finite hG hw t v
  have hp₁_sub := (unique_shortestPath_subpath_mem_tree hw huniq hpost.hsSPT hu hp₁ hp₁w).1
  have hp₂_sub := (unique_shortestPath_subpath_mem_tree hw huniq.symm hpost.htSPT hv hp₂ hp₂w).1
  have hdisj_supp : List.Disjoint p₁.support p₂.reverse.support := by
    intro x hx₁ hx₂
    rw [Walk.support_reverse, List.mem_reverse] at hx₂
    exact Finset.disjoint_left.mp hpost.hdisj (hp₁_sub x hx₁) (hp₂_sub x hx₂)
  have hq_path : (p₁.append (Walk.cons hadj p₂.reverse)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
    exact hp₁.support_nodup.append hp₂.reverse.support_nodup hdisj_supp
  have hq_w : (p₁.append (Walk.cons hadj p₂.reverse)).weight w = G.weightedDist w s t := by
    rw [Walk.weight_append, Walk.weight_cons, Walk.weight_reverse hw.symm, hp₁w, hp₂w]
    linarith
  have hs_S : s ∈ S := Finset.mem_union_left Tt hpost.hsSPT.root_mem
  have ht_S : t ∈ S := Finset.mem_union_right Ts hpost.htSPT.root_mem
  have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨s, hs_S, t, ht_S, hpost.ne⟩
  have hs_ind : inducedActiveHom G S A' ⟨s, hs_S⟩ = s :=
    inducedActiveHom_apply_of_isTree hpost.endpoints_mem hT' hcard ⟨s, hs_S⟩
  have ht_ind : inducedActiveHom G S A' ⟨t, ht_S⟩ = t :=
    inducedActiveHom_apply_of_isTree hpost.endpoints_mem hT' hcard ⟨t, ht_S⟩
  let pS := treeUniquePath hT' ⟨s, hs_S⟩ ⟨t, ht_S⟩
  let pStar0 := pS.map (inducedActiveHom G S A')
  let pStar : G.Walk s t := pStar0.copy hs_ind ht_ind
  let o := G.defaultOrientation
  have hcopy := walk_copy_props o w pStar0 hs_ind ht_ind
  have hpG := map_inducedActiveHom_isPath o S A' (hpost.src_dst_mem o) hT'
    ⟨eStar, Finset.mem_insert_self eStar _⟩ (treeUniquePath_isPath hT' ⟨s, hs_S⟩ ⟨t, ht_S⟩)
  have hpStar_path : pStar.IsPath := hcopy.1.mpr hpG.1
  have hpStar_w : pStar.weight w = G.weightedDist w s t :=
    hcopy.2.1.trans (postConn_path_weight_eq_weightedDist hw hpost hT')
  obtain ⟨_, _, huniq_st⟩ := (hasUniqueShortestPaths_iff.mp huniq).1 t
  have hpeq : p₁.append (Walk.cons hadj p₂.reverse) = pStar :=
    (huniq_st _ ⟨hq_path, hq_w⟩).trans (huniq_st _ ⟨hpStar_path, hpStar_w⟩).symm
  have he_mem : e.1 ∈ pStar.edges := by
    rw [← hpeq, Walk.edges_append, Walk.edges_cons, List.mem_append, he]
    exact Or.inr List.mem_cons_self
  rw [hcopy.2.2.1, hpG.2, List.mem_map] at he_mem
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := he_mem
  have hs₀_edge : s₀ ∈ ((activeEdgeGraph G A').induce (S : Set V)).edgeSet :=
    Walk.edges_subset_edgeSet pS hs₀
  rcases s₀ with ⟨a, b⟩
  change (activeEdgeGraph G A').Adj a.1 b.1 at hs₀_edge
  obtain ⟨e', he', he'_eq⟩ := (activeEdgeGraph_adj G A').mp hs₀_edge
  have he_eq : e = e' := Subtype.ext (hs₀_eq.symm.trans he'_eq.symm)
  exact heA (he_eq ▸ he')

/-- Under `PostConnInv` and `HasUniqueShortestPaths`, every inactive edge
`e ∉ insert eStar (As ∪ At)` satisfies strict correlation slack `< λ` for all `λ > 0`. -/
theorem postConn_inactive_corr_lt [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ} (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {lam : ℝ} (h0 : 0 < lam) {e : G.edgeSet} (he : e ∉ insert eStar (As ∪ At)) :
    |((scaledIncidence o w)ᵀ *ᵥ (demandVec s t - scaledIncidence o w *ᵥ
      larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lam)) e| < lam := by
  have hwt_pos : 0 < edgeWeight o w e := edgeWeight_pos o hw e
  have hwt1 : w (o.src e) (o.dst e) = edgeWeight o w e := (edgeWeight_def o w e).symm
  have hwt2 : w (o.dst e) (o.src e) = edgeWeight o w e := (hw.symm _ _).trans hwt1
  rw [transpose_scaledIncidence_mulVec o, postConn_res_eq o hw hpost lam (o.src e),
    postConn_res_eq o hw hpost lam (o.dst e), ← mul_sub, abs_mul, abs_mul, abs_of_pos h0,
    abs_of_pos (inv_pos.mpr hwt_pos)]
  suffices hdiff : |postConnRes G w s t Ts Tt Ms Mt (o.src e) -
      postConnRes G w s t Ts Tt Ms Mt (o.dst e)| < edgeWeight o w e by
    calc lam * |postConnRes G w s t Ts Tt Ms Mt (o.src e) -
          postConnRes G w s t Ts Tt Ms Mt (o.dst e)| * (edgeWeight o w e)⁻¹
        < lam * edgeWeight o w e * (edgeWeight o w e)⁻¹ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff h0) (inv_pos.mpr hwt_pos)
      _ = lam := mul_inv_cancel_right₀ hwt_pos.ne' _
  have hnot_As : e ∉ As := fun h ↦ he (Finset.mem_insert_of_mem (Finset.mem_union_left At h))
  have hnot_At : e ∉ At := fun h ↦ he (Finset.mem_insert_of_mem (Finset.mem_union_right As h))
  by_cases hts : o.src e ∈ Ts
  · by_cases hhs : o.dst e ∈ Ts
    · rw [postConnRes_of_mem_left hts, postConnRes_of_mem_left hhs]
      have h1 := weightedDist_lt_add_of_notMem_tree hG hw huniq hpost.hsSPT hhs
        (o.mk_eq e).symm hnot_As
      have h2 := weightedDist_lt_add_of_notMem_tree hG hw huniq hpost.hsSPT hts
        (by rw [Sym2.eq_swap, o.mk_eq]) hnot_As
      rw [hwt1] at h1; rw [hwt2] at h2
      rw [show (Ms - G.weightedDist w s (o.src e)) - (Ms - G.weightedDist w s (o.dst e)) =
        G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e) by ring]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · by_cases hht : o.dst e ∈ Tt
      · rw [postConnRes_of_mem_left hts, postConnRes_of_mem_right hpost.hdisj hht]
        have hlt := postConn_bridge_strict hG hw huniq hpost hts hht (o.mk_eq e).symm he
        have hds := hpost.hMs_ge (o.src e) hts
        have hdt := hpost.hMt_ge (o.dst e) hht
        have hdiff_eq : (Ms - G.weightedDist w s (o.src e)) -
            (G.weightedDist w t (o.dst e) - Mt) =
            G.weightedDist w s t -
              (G.weightedDist w s (o.src e) + G.weightedDist w t (o.dst e)) := by
          linarith [hpost.hsum_M]
        rw [hdiff_eq, abs_of_nonneg (by linarith [hpost.hsum_M])]
        linarith
      · have hh_not : o.dst e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hhs, hht⟩
        rw [postConnRes_of_mem_left hts, postConnRes_of_notMem hhs hht, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr (hpost.hMs_ge _ hts))]
        have hout := hpost.hout_s (o.src e) hts (o.dst e) hh_not (o.adj_src_dst e)
        rw [hwt1] at hout; linarith
  · by_cases htt : o.src e ∈ Tt
    · by_cases hhs : o.dst e ∈ Ts
      · rw [postConnRes_of_mem_right hpost.hdisj htt, postConnRes_of_mem_left hhs]
        have hlt := postConn_bridge_strict hG hw huniq hpost hhs htt
          (by rw [Sym2.eq_swap, o.mk_eq]) he
        have hds := hpost.hMs_ge (o.dst e) hhs
        have hdt := hpost.hMt_ge (o.src e) htt
        have hdiff_eq : (G.weightedDist w t (o.src e) - Mt) -
            (Ms - G.weightedDist w s (o.dst e)) =
            -(G.weightedDist w s t -
              (G.weightedDist w s (o.dst e) + G.weightedDist w t (o.src e))) := by
          linarith [hpost.hsum_M]
        rw [hdiff_eq, abs_neg, abs_of_nonneg (by linarith [hpost.hsum_M])]
        linarith
      · by_cases hht : o.dst e ∈ Tt
        · rw [postConnRes_of_mem_right hpost.hdisj htt, postConnRes_of_mem_right hpost.hdisj hht]
          have h1 := weightedDist_lt_add_of_notMem_tree hG hw huniq.symm hpost.htSPT hht
            (o.mk_eq e).symm hnot_At
          have h2 := weightedDist_lt_add_of_notMem_tree hG hw huniq.symm hpost.htSPT htt
            (by rw [Sym2.eq_swap, o.mk_eq]) hnot_At
          rw [hwt1] at h1; rw [hwt2] at h2
          rw [show (G.weightedDist w t (o.src e) - Mt) - (G.weightedDist w t (o.dst e) - Mt) =
            G.weightedDist w t (o.src e) - G.weightedDist w t (o.dst e) by ring]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · have hh_not : o.dst e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hhs, hht⟩
          rw [postConnRes_of_mem_right hpost.hdisj htt, postConnRes_of_notMem hhs hht, sub_zero,
            ← neg_sub Mt _, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hpost.hMt_ge _ htt))]
          have hout := hpost.hout_t (o.src e) htt (o.dst e) hh_not (o.adj_src_dst e)
          rw [hwt1] at hout; linarith
    · by_cases hhs : o.dst e ∈ Ts
      · have ht_not : o.src e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hts, htt⟩
        rw [postConnRes_of_notMem hts htt, postConnRes_of_mem_left hhs, zero_sub, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr (hpost.hMs_ge _ hhs))]
        have hout := hpost.hout_s (o.dst e) hhs (o.src e) ht_not (o.adj_src_dst e).symm
        rw [hwt2] at hout; linarith
      · by_cases hht : o.dst e ∈ Tt
        · have ht_not : o.src e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hts, htt⟩
          rw [postConnRes_of_notMem hts htt, postConnRes_of_mem_right hpost.hdisj hht, zero_sub,
            neg_sub, abs_of_nonneg (sub_nonneg.mpr (hpost.hMt_ge _ hht))]
          have hout := hpost.hout_t (o.dst e) hht (o.src e) ht_not (o.adj_src_dst e).symm
          rw [hwt2] at hout; linarith
        · rw [postConnRes_of_notMem hts htt, postConnRes_of_notMem hhs hht, sub_zero, abs_zero]
          exact hwt_pos

private lemma postConn_larsA_signed_nonneg [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    0 ≤ postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem e *
      larsA o w s t (insert eStar (As ∪ At)) e := by
  classical
  have hT' := postConn_isTree hw hpost
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  have hA_eq : larsA o w s t A' e =
      edgeWeight o w e.1 * (-subsetPathMatrix o S A' hT' s hpost.s_mem e t) := by
    rw [singleTree_larsA_eq o hw S A' (hpost.src_dst_mem o) hT' s t hpost.s_mem hpost.t_mem e]
    congr 1
    have hrev :
        (treeUniquePath hT' ⟨s, hpost.s_mem⟩ ⟨t, hpost.t_mem⟩).map (inducedActiveHom G S A') =
          ((treeUniquePath hT' ⟨t, hpost.t_mem⟩ ⟨s, hpost.s_mem⟩).map
            (inducedActiveHom G S A')).reverse := by
      rw [Walk.reverse_map, treeUniquePath_reverse]
    rw [hrev, walkIncidence_reverse o, Pi.neg_apply,
      ← subsetPathMatrix_apply_mem o S A' hT' s hpost.s_mem e hpost.t_mem]
  rw [hA_eq, postConn_subsetPathMatrix_of_mem_right o hpost hT' hpost.htSPT.root_mem e]
  by_cases hes : e.1 ∈ As
  · rw [dite_eq_left hes,
      postConnSign_of_mem_left o Ts Tt As At eStar uStar vStar _ _ s t _ _ e hes,
      subsetPathMatrix_eq_ite_treeSubtree o Ts As (hpost.hsSPT.src_dst_mem o) hpost.hsSPT.isTree
        s hpost.hsSPT.root_mem ⟨e.1, hes⟩ uStar]
    split_ifs
    · have hsq := treeAwaySign_mul_self o Ts As (hpost.hsSPT.src_dst_mem o) hpost.hsSPT.isTree
        s hpost.hsSPT.root_mem ⟨e.1, hes⟩
      calc treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩ *
            (edgeWeight o w e.1 *
              -(-treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩))
          = edgeWeight o w e.1 *
              (treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩ *
                treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩) := by
            ring
        _ = edgeWeight o w e.1 := by rw [hsq, mul_one]
        _ ≥ 0 := (edgeWeight_pos o hw e.1).le
    · simp
  · by_cases het : e.1 ∈ At
    · rw [dite_eq_right hes, dite_eq_left het,
        postConnSign_of_mem_right o Ts Tt As At eStar uStar vStar hpost.disjE _ _ s t _ _ e het,
        subsetPathMatrix_apply_root, zero_sub, neg_neg,
        subsetPathMatrix_eq_ite_treeSubtree o Tt At (hpost.htSPT.src_dst_mem o)
          hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ vStar]
      split_ifs
      · have hsq := treeAwaySign_mul_self o Tt At (hpost.htSPT.src_dst_mem o) hpost.htSPT.isTree
          t hpost.htSPT.root_mem ⟨e.1, het⟩
        calc -treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ *
              (edgeWeight o w e.1 *
                -treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩)
            = edgeWeight o w e.1 *
                (treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ *
                  treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩) := by
              ring
          _ = edgeWeight o w e.1 := by rw [hsq, mul_one]
          _ ≥ 0 := (edgeWeight_pos o hw e.1).le
      · simp
    · have he_star : e.1 = eStar := by
        rcases Finset.mem_insert.mp e.2 with h | h
        · exact h
        · rcases Finset.mem_union.mp h with h1 | h1
          · exact absurd h1 hes
          · exact absurd h1 het
      rw [dite_eq_right hes, dite_eq_right het, neg_neg,
        postConnSign_of_eStar o Ts Tt As At eStar uStar vStar hpost.eStar_notMem _ _ s t _ _ e
          he_star,
        he_star]
      calc stepIndicator o uStar vStar eStar *
            (edgeWeight o w eStar * stepIndicator o uStar vStar eStar)
          = edgeWeight o w eStar *
              (stepIndicator o uStar vStar eStar * stepIndicator o uStar vStar eStar) := by ring
        _ = edgeWeight o w eStar := by rw [stepIndicator_mul_self_of_mk o hpost.heStar, mul_one]
        _ ≥ 0 := (edgeWeight_pos o hw eStar).le

omit [Fintype V] [DecidableEq V] in
private lemma twoTrees_signedBeta_factor_aux (R S : Finset V) (d : V → ℝ) (we lam : ℝ)
    (hS : (S.card : ℝ) ≠ 0) :
    we * (R.card : ℝ) / (S.card : ℝ) -
        lam * (we * (∑ v ∈ R, d v - (R.card : ℝ) / (S.card : ℝ) * ∑ u ∈ S, d u)) =
      we * (S.card : ℝ)⁻¹ *
        ∑ v ∈ R, (1 - lam * ((S.card : ℝ) * d v - ∑ u ∈ S, d u)) := by
  have hsum_exp : ∑ v ∈ R, (1 - lam * ((S.card : ℝ) * d v - ∑ u ∈ S, d u)) =
      (R.card : ℝ) - lam * ((S.card : ℝ) * ∑ v ∈ R, d v -
        (R.card : ℝ) * ∑ u ∈ S, d u) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hsum_exp]
  field_simp [hS]

private lemma postConn_larsBeta_eq_twoTrees_at_lamConn [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lamConn =
      larsBeta o w s t (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lamConn := by
  let _ := Fintype.ofFinite G.edgeSet
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  let sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  let sgn2 := twoTreesSign o Ts Tt As At (As ∪ At) hpost.hsSPT.isTree hpost.htSPT.isTree s t
    hpost.hsSPT.root_mem hpost.htSPT.root_mem
  have htwo_res : ∀ v : V,
      (demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t (As ∪ At) sgn2 lamConn) v =
        lamConn * postConnRes G w s t Ts Tt Ms Mt v := fun v ↦ by
    rw [Pi.sub_apply, scaledIncidence_mulVec_larsBeta, larsBetaActive_def, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.sub_apply]
    have hQa := twoTrees_Qa_sub_y o hw Ts Tt hpost.hdisj As At (As ∪ At) rfl
      (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o)
      hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem v
    have hQb := twoTrees_Qb o hw Ts Tt hpost.hdisj As At (As ∪ At) rfl
      (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o)
      hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem v
    have hdiff : demandVec s t v - ((activeScaledIncidence o w (As ∪ At) *ᵥ
          larsA o w s t (As ∪ At)) v -
        (lamConn • (activeScaledIncidence o w (As ∪ At) *ᵥ larsB o w (As ∪ At) sgn2)) v) =
        -(activeScaledIncidence o w (As ∪ At) *ᵥ larsA o w s t (As ∪ At) - demandVec s t) v +
        lamConn * (activeScaledIncidence o w (As ∪ At) *ᵥ larsB o w (As ∪ At) sgn2) v := by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
    have hsumS : ∑ u ∈ Ts, treeDist Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w u =
        (Ts.card : ℝ) * Ms - lamConn⁻¹ := by
      have h1 : ∑ u ∈ Ts, treeDist Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w u =
          ∑ u ∈ Ts, G.weightedDist w s u := Finset.sum_congr rfl fun u hu ↦ by
        rw [treeDist_mem Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w hu,
          hpost.hsSPT.treeDist_eq_weightedDist u hu]
      have h2 := hpost.hsum_s
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    have hsumT : ∑ u ∈ Tt, treeDist Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w u =
        (Tt.card : ℝ) * Mt - lamConn⁻¹ := by
      have h1 : ∑ u ∈ Tt, treeDist Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w u =
          ∑ u ∈ Tt, G.weightedDist w t u := Finset.sum_congr rfl fun u hu ↦ by
        rw [treeDist_mem Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w hu,
          hpost.htSPT.treeDist_eq_weightedDist u hu]
      have h2 := hpost.hsum_t
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    rw [hdiff, hQa, hQb]
    by_cases hvs : v ∈ Ts
    · have hTs_ne : (Ts.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hpost.hsSPT.root_mem⟩).ne'
      rw [ite_eq_left hvs, ite_eq_left hvs, postConnRes_of_mem_left hvs, hsumS,
        treeDist_mem Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w hvs,
        hpost.hsSPT.treeDist_eq_weightedDist v hvs]
      field_simp [hTs_ne, hpost.hlam_pos.ne']; ring
    · by_cases hvt : v ∈ Tt
      · have hTt_ne : (Tt.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, hpost.htSPT.root_mem⟩).ne'
        rw [ite_eq_right hvs, ite_eq_left hvt, ite_eq_right hvs, ite_eq_left hvt,
          postConnRes_of_mem_right hpost.hdisj hvt,
          hsumT, treeDist_mem Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w hvt,
          hpost.htSPT.treeDist_eq_weightedDist v hvt]
        field_simp [hTt_ne, hpost.hlam_pos.ne']; ring
      · rw [ite_eq_right hvs, ite_eq_right hvt, ite_eq_right hvs, ite_eq_right hvt,
          postConnRes_of_notMem hvs hvt]
        ring
  have hfit_eq : scaledIncidence o w *ᵥ larsBeta o w s t A' sgn' lamConn =
      scaledIncidence o w *ᵥ larsBeta o w s t (As ∪ At) sgn2 lamConn := by
    have hsub : demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t A' sgn' lamConn =
        demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t (As ∪ At) sgn2 lamConn := by
      ext v
      rw [postConn_res_eq o hw hpost lamConn v, htwo_res v]
    exact sub_right_inj.mp hsub
  have hsub1 : activeScaledIncidence o w A' *ᵥ (fun e : A' ↦ larsBeta o w s t A' sgn' lamConn e.1) =
      scaledIncidence o w *ᵥ larsBeta o w s t A' sgn' lamConn := by
    rw [activeScaledIncidence_def]
    exact mulVec_submatrix_eq_of_support_subset (scaledIncidence o w)
      (fun e he ↦ larsBeta_apply_not_mem o w s t A' sgn' lamConn he)
  have hsub2 : activeScaledIncidence o w A' *ᵥ
        (fun e : A' ↦ larsBeta o w s t (As ∪ At) sgn2 lamConn e.1) =
      scaledIncidence o w *ᵥ larsBeta o w s t (As ∪ At) sgn2 lamConn := by
    rw [activeScaledIncidence_def]
    exact mulVec_submatrix_eq_of_support_subset (scaledIncidence o w)
      (fun e he ↦ larsBeta_apply_not_mem o w s t (As ∪ At) sgn2 lamConn
        fun h ↦ he (Finset.mem_insert_of_mem h))
  have hinj := activeScaledIncidence_mulVec_injective_of_isAcyclic o hw A'
    (activeEdgeGraph_isAcyclic_of_singleTree o S A' (hpost.src_dst_mem o)
      (postConn_isTree hw hpost))
  have heqA' : (fun e : A' ↦ larsBeta o w s t A' sgn' lamConn e.1) =
      fun e : A' ↦ larsBeta o w s t (As ∪ At) sgn2 lamConn e.1 :=
    hinj (hsub1.trans (hfit_eq.trans hsub2.symm))
  ext e
  by_cases he : e ∈ A'
  · exact congrFun heqA' ⟨e, he⟩
  · rw [larsBeta_apply_not_mem o w s t A' sgn' lamConn he,
      larsBeta_apply_not_mem o w s t (As ∪ At) sgn2 lamConn fun h ↦ he (Finset.mem_insert_of_mem h)]

private lemma postConn_signedBeta_nonneg_at_lamConn [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    0 ≤ postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem e *
      larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lamConn e.1 := by
  let sgn2 := twoTreesSign o Ts Tt As At (As ∪ At) hpost.hsSPT.isTree hpost.htSPT.isTree s t
    hpost.hsSPT.root_mem hpost.htSPT.root_mem
  rw [postConn_larsBeta_eq_twoTrees_at_lamConn o hw hpost]
  by_cases hes : e.1 ∈ As
  · have he2 : e.1 ∈ As ∪ At := Finset.mem_union_left At hes
    rw [postConnSign_of_mem_left o Ts Tt As At eStar uStar vStar _ _ s t _ _ e hes,
      larsBeta_apply_mem o w s t (As ∪ At) sgn2 lamConn he2, larsBetaActive_apply]
    have hsgn : treeAwaySign o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩ =
        sgn2 ⟨e.1, he2⟩ :=
      (twoTreesSign_of_mem_left o Ts Tt As At (As ∪ At) hpost.hsSPT.isTree hpost.htSPT.isTree
        s t hpost.hsSPT.root_mem hpost.htSPT.root_mem ⟨e.1, he2⟩ hes).symm
    have hsum_sub :
        ∑ v ∈ treeSubtree o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩,
          treeDist Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w v =
        ∑ v ∈ treeSubtree o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem ⟨e.1, hes⟩,
          G.weightedDist w s v := Finset.sum_congr rfl fun v hv ↦ by
      have hvTs := treeSubtree_subset o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem _ hv
      rw [treeDist_mem Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w hvTs,
        hpost.hsSPT.treeDist_eq_weightedDist v hvTs]
    have hsum_all :
        ∑ v ∈ Ts, treeDist Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w v =
        ∑ v ∈ Ts, G.weightedDist w s v := Finset.sum_congr rfl fun v hv ↦ by
      rw [treeDist_mem Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem w hv,
        hpost.hsSPT.treeDist_eq_weightedDist v hv]
    rw [hsgn, mul_sub, mul_left_comm (sgn2 ⟨e.1, he2⟩) lamConn _,
      twoTrees_larsA_s o hw Ts Tt hpost.hdisj As At (As ∪ At) rfl
        (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o)
        hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
        ⟨e.1, he2⟩ hes,
      twoTrees_larsB_s o hw Ts Tt hpost.hdisj As At (As ∪ At) rfl
        (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o)
        hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
        ⟨e.1, he2⟩ hes, hsum_sub, hsum_all]
    have hTs_ne : (Ts.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hpost.hsSPT.root_mem⟩).ne'
    rw [twoTrees_signedBeta_factor_aux _ Ts (G.weightedDist w s) (edgeWeight o w e.1) lamConn
      hTs_ne]
    refine mul_nonneg (mul_nonneg (edgeWeight_pos o hw e.1).le (by positivity))
      (Finset.sum_nonneg fun v hv ↦ ?_)
    have hvTs := treeSubtree_subset o Ts As hpost.hsSPT.isTree s hpost.hsSPT.root_mem _ hv
    have hsum_id : (Ts.card : ℝ) * Ms - ∑ u ∈ Ts, G.weightedDist w s u = lamConn⁻¹ := by
      have hs := hpost.hsum_s
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      exact hs
    have hdiff_le : (Ts.card : ℝ) * G.weightedDist w s v - ∑ u ∈ Ts, G.weightedDist w s u ≤
        lamConn⁻¹ := by
      have hcard_nonneg : (0 : ℝ) ≤ (Ts.card : ℝ) := Nat.cast_nonneg _
      have hv_le := hpost.hMs_ge v hvTs
      nlinarith
    have hmul_le : lamConn * ((Ts.card : ℝ) * G.weightedDist w s v -
        ∑ u ∈ Ts, G.weightedDist w s u) ≤ 1 := by
      calc lamConn * ((Ts.card : ℝ) * G.weightedDist w s v - ∑ u ∈ Ts, G.weightedDist w s u)
          ≤ lamConn * lamConn⁻¹ := mul_le_mul_of_nonneg_left hdiff_le hpost.hlam_pos.le
        _ = 1 := mul_inv_cancel₀ hpost.hlam_pos.ne'
    linarith
  · by_cases het : e.1 ∈ At
    · have he2 : e.1 ∈ As ∪ At := Finset.mem_union_right As het
      rw [postConnSign_of_mem_right o Ts Tt As At eStar uStar vStar hpost.disjE _ _ s t _ _ e het,
        larsBeta_apply_mem o w s t (As ∪ At) sgn2 lamConn he2, larsBetaActive_apply]
      have hsgn : -treeAwaySign o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩ =
          sgn2 ⟨e.1, he2⟩ :=
        (twoTreesSign_of_mem_right o Ts Tt As At (As ∪ At) hpost.hsSPT.isTree hpost.htSPT.isTree
          s t hpost.hsSPT.root_mem hpost.htSPT.root_mem hpost.hdisj
          (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o) ⟨e.1, he2⟩ het).symm
      have hsum_sub :
          ∑ v ∈ treeSubtree o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩,
            treeDist Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w v =
          ∑ v ∈ treeSubtree o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem ⟨e.1, het⟩,
            G.weightedDist w t v := Finset.sum_congr rfl fun v hv ↦ by
        have hvTt := treeSubtree_subset o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem _ hv
        rw [treeDist_mem Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w hvTt,
          hpost.htSPT.treeDist_eq_weightedDist v hvTt]
      have hsum_all :
          ∑ v ∈ Tt, treeDist Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w v =
          ∑ v ∈ Tt, G.weightedDist w t v := Finset.sum_congr rfl fun v hv ↦ by
        rw [treeDist_mem Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem w hv,
          hpost.htSPT.treeDist_eq_weightedDist v hv]
      rw [hsgn, mul_sub, mul_left_comm (sgn2 ⟨e.1, he2⟩) lamConn _,
        twoTrees_larsA_t o hw Ts Tt hpost.hdisj As At (As ∪ At) rfl
          (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o)
          hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
          ⟨e.1, he2⟩ het,
        twoTrees_larsB_t o hw Ts Tt hpost.hdisj As At (As ∪ At) rfl
          (hpost.hsSPT.src_dst_mem o) (hpost.htSPT.src_dst_mem o)
          hpost.hsSPT.isTree hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
          ⟨e.1, he2⟩ het, hsum_sub, hsum_all]
      have hTt_ne : (Tt.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, hpost.htSPT.root_mem⟩).ne'
      rw [twoTrees_signedBeta_factor_aux _ Tt (G.weightedDist w t) (edgeWeight o w e.1) lamConn
        hTt_ne]
      refine mul_nonneg (mul_nonneg (edgeWeight_pos o hw e.1).le (by positivity))
        (Finset.sum_nonneg fun v hv ↦ ?_)
      have hvTt := treeSubtree_subset o Tt At hpost.htSPT.isTree t hpost.htSPT.root_mem _ hv
      have hsum_id : (Tt.card : ℝ) * Mt - ∑ u ∈ Tt, G.weightedDist w t u = lamConn⁻¹ := by
        have ht := hpost.hsum_t
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ht
        exact ht
      have hdiff_le : (Tt.card : ℝ) * G.weightedDist w t v - ∑ u ∈ Tt, G.weightedDist w t u ≤
          lamConn⁻¹ := by
        have hcard_nonneg : (0 : ℝ) ≤ (Tt.card : ℝ) := Nat.cast_nonneg _
        have hv_le := hpost.hMt_ge v hvTt
        nlinarith
      have hmul_le : lamConn * ((Tt.card : ℝ) * G.weightedDist w t v -
          ∑ u ∈ Tt, G.weightedDist w t u) ≤ 1 := by
        calc lamConn * ((Tt.card : ℝ) * G.weightedDist w t v - ∑ u ∈ Tt, G.weightedDist w t u)
            ≤ lamConn * lamConn⁻¹ := mul_le_mul_of_nonneg_left hdiff_le hpost.hlam_pos.le
          _ = 1 := mul_inv_cancel₀ hpost.hlam_pos.ne'
      linarith
    · have hnot : e.1 ∉ As ∪ At := by rw [Finset.mem_union]; exact not_or.mpr ⟨hes, het⟩
      rw [larsBeta_apply_not_mem o w s t (As ∪ At) sgn2 lamConn hnot, mul_zero]

private lemma postConn_signedBeta_affine (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) (lam : ℝ) :
    let sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree
      hpost.htSPT.isTree s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
    let A' := insert eStar (As ∪ At)
    sgn' e * larsBeta o w s t A' sgn' lam e.1 =
      (1 - lam / lamConn) * (sgn' e * larsA o w s t A' e) +
        (lam / lamConn) * (sgn' e * larsBeta o w s t A' sgn' lamConn e.1) := by
  intro sgn' A'
  rw [larsBeta_apply_mem o w s t A' sgn' lam e.2,
    larsBeta_apply_mem o w s t A' sgn' lamConn e.2, larsBetaActive_apply, larsBetaActive_apply]
  field_simp [hpost.hlam_pos.ne']
  ring

/-- Post-connection signed active coordinates `s_e β_e(λ)` remain nonnegative for all
`λ ∈ [0, lamConn]`. -/
lemma postConn_signedBeta_nonneg_on_Icc [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) {lam : ℝ}
    (h0 : 0 ≤ lam) (hhi : lam ≤ lamConn) (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    0 ≤ postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem e *
      larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lam e.1 := by
  rw [postConn_signedBeta_affine o hpost e lam]
  have h1 : 0 ≤ 1 - lam / lamConn := sub_nonneg.mpr ((div_le_one hpost.hlam_pos).mpr hhi)
  have h2 : 0 ≤ lam / lamConn := div_nonneg h0 hpost.hlam_pos.le
  exact add_nonneg (mul_nonneg h1 (postConn_larsA_signed_nonneg o hw hpost e))
    (mul_nonneg h2 (postConn_signedBeta_nonneg_at_lamConn o hw hpost e))

/-- Section 5(c): post-connection, every active edge has zero crossing time below `lamConn`. -/
theorem postConn_larsCrossTime_eq_zero [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    (e : (insert eStar (As ∪ At) : Finset G.edgeSet)) :
    larsCrossTime o w s t (insert eStar (As ∪ At))
      (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem) (lamConn : WithTop ℝ) e = 0 := by
  let A' := insert eStar (As ∪ At)
  let sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  rw [larsCrossTime_def]; dsimp only
  split_ifs with h
  · exfalso
    rcases h with ⟨hr0, hr_lt⟩
    rw [WithTop.coe_lt_coe] at hr_lt
    set r := larsA o w s t A' e / larsB o w A' sgn' e
    have hb_ne : larsB o w A' sgn' e ≠ 0 := by
      intro hb0; dsimp only [r] at hr0; rw [hb0, div_zero] at hr0; exact lt_irrefl 0 hr0
    have ha_ne : larsA o w s t A' e ≠ 0 := by
      intro ha0; dsimp only [r] at hr0; rw [ha0, zero_div] at hr0; exact lt_irrefl 0 hr0
    have ha_pos : 0 < sgn' e * larsA o w s t A' e :=
      lt_of_le_of_ne (postConn_larsA_signed_nonneg o hw hpost e)
        (mul_ne_zero (postConnSign_ne_zero o hpost e) ha_ne).symm
    have hcoeff_pos : 0 < 1 - r / lamConn :=
      sub_pos.mpr ((div_lt_one hpost.hlam_pos).mpr hr_lt)
    have hpos : 0 < sgn' e * larsBeta o w s t A' sgn' r e.1 := by
      rw [postConn_signedBeta_affine o hpost e r]
      exact add_pos_of_pos_of_nonneg (mul_pos hcoeff_pos ha_pos)
        (mul_nonneg (div_nonneg hr0.le hpost.hlam_pos.le)
          (postConn_signedBeta_nonneg_at_lamConn o hw hpost e))
    rw [larsBeta_apply_mem o w s t A' sgn' r e.2, larsBetaActive_apply, div_mul_cancel₀ _ hb_ne,
      sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rfl

/-- Section 5(c): the aggregate post-connection crossing time vanishes identically. -/
theorem postConn_larsNextCross_eq_zero [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    larsNextCross o w s t (insert eStar (As ∪ At))
      (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem) (lamConn : WithTop ℝ) = 0 := by
  refine le_antisymm ?_ (larsNextCross_nonneg o w s t _ _ lamConn)
  rw [larsNextCross_le_iff]
  exact ⟨le_rfl, fun e ↦ le_of_eq (postConn_larsCrossTime_eq_zero o hw hpost e)⟩

/-- Section 5(c): post-connection, all joining times vanish (`larsNextJoin = 0`). -/
theorem postConn_larsNextJoin_eq_zero [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    larsNextJoin o w s t (insert eStar (As ∪ At))
      (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem) (lamConn : WithTop ℝ) = 0 := by
  refine le_antisymm ?_ (larsNextJoin_nonneg o w s t _ _ lamConn)
  rw [larsNextJoin_le_iff]
  refine ⟨le_rfl, fun e _ ↦ le_of_eq ?_⟩
  exact singleTree_larsJoinTime_eq_zero o hw (Ts ∪ Tt) (insert eStar (As ∪ At))
    (hpost.src_dst_mem o) (postConn_isTree hw hpost) s t
    (Finset.mem_union_left Tt hpost.hsSPT.root_mem)
    (Finset.mem_union_right Ts hpost.htSPT.root_mem) _ lamConn e

/-- Section 5(c): post-connection, the next LARS breakpoint equals `0` (immediate termination). -/
theorem postConn_larsNextBreak_eq_zero [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt) :
    larsNextBreak o w s t (insert eStar (As ∪ At))
      (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
        hpost.hsSPT.root_mem hpost.htSPT.root_mem) (lamConn : WithTop ℝ) = 0 := by
  rw [larsNextBreak_def, postConn_larsNextJoin_eq_zero o hw hpost,
    postConn_larsNextCross_eq_zero o hw hpost, max_self]

/-- Post-connection, `larsBeta` satisfies the Lasso KKT conditions for all `λ ∈ (0, lamConn]`. -/
theorem postConn_kkt_on_Icc [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ} (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {lam : ℝ} (h0 : 0 < lam) (hhi : lam ≤ lamConn) :
    IsLassoKKT (scaledIncidence o w) (demandVec s t) lam
      (larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lam) := by
  set A' := insert eStar (As ∪ At)
  set sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  have hD := activeIncidence_mulVec_injective_of_singleTree o (Ts ∪ Tt) A'
    (hpost.src_dst_mem o) (postConn_isTree hw hpost)
  rw [isLassoKKT_iff_pointwise h0.le]
  intro e
  by_cases he : e ∈ A'
  · have hakt := active_kkt_eq_of_injective o hw s t A' hD sgn' lam ⟨e, he⟩
    have hsβ := postConn_signedBeta_nonneg_on_Icc o hw hpost h0.le hhi ⟨e, he⟩
    change 0 ≤ sgn' ⟨e, he⟩ * larsBeta o w s t A' sgn' lam e at hsβ
    have hs_pm : sgn' ⟨e, he⟩ = 1 ∨ sgn' ⟨e, he⟩ = -1 :=
      postConnSign_eq_one_or_neg_one o hpost ⟨e, he⟩
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun _ ↦ ?_⟩
    · rcases hs_pm with h1 | h1
      · rw [hakt, h1, mul_one]
      · rw [h1, neg_one_mul] at hsβ; linarith
    · rcases hs_pm with h1 | h1
      · rw [h1, one_mul] at hsβ; linarith
      · rw [hakt, h1, mul_neg_one]
    · rw [hakt, abs_mul, abs_of_pos h0]
      rcases hs_pm with h1 | h1 <;> rw [h1] <;> simp
  · refine ⟨fun hpos ↦ by
        rw [larsBeta_apply_not_mem o w s t A' sgn' lam he] at hpos; linarith,
      fun hneg ↦ by rw [larsBeta_apply_not_mem o w s t A' sgn' lam he] at hneg; linarith,
      fun _ ↦ (postConn_inactive_corr_lt hG o hw huniq hpost h0 he).le⟩

/-- Post-connection, the equicorrelation set equals `insert eStar (As ∪ At)` on `(0, lamConn]`. -/
theorem postConn_equicorr_eq_on_Ioc [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ} (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {lam : ℝ} (h0 : 0 < lam) :
    equicorrSet (scaledIncidence o w) (demandVec s t) lam
      (larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lam) =
      insert eStar (As ∪ At) := by
  set A' := insert eStar (As ∪ At)
  set sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  have hD := activeIncidence_mulVec_injective_of_singleTree o (Ts ∪ Tt) A'
    (hpost.src_dst_mem o) (postConn_isTree hw hpost)
  ext e
  rw [mem_equicorrSet]
  constructor
  · intro heq
    by_contra he
    linarith [postConn_inactive_corr_lt hG o hw huniq hpost h0 he]
  · intro he
    have hs_pm : sgn' ⟨e, he⟩ = 1 ∨ sgn' ⟨e, he⟩ = -1 :=
      postConnSign_eq_one_or_neg_one o hpost ⟨e, he⟩
    rw [active_kkt_eq_of_injective o hw s t A' hD sgn' lam ⟨e, he⟩, abs_mul, abs_of_pos h0]
    rcases hs_pm with h | h <;> rw [h] <;> simp

/-- For every `λ ∈ (0, lamConn]`, `larsBeta` on the merged tree is the unique global minimizer
of the shortest-path Lasso problem. -/
theorem postConn_unique_on_Ioc [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ} (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {lam : ℝ} (h0 : 0 < lam) (hhi : lam ≤ lamConn) :
    ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β' →
      β' = larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) lam := by
  let A' := insert eStar (As ∪ At)
  let sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  have hmin : IsLassoMinimizer o w s t lam (larsBeta o w s t A' sgn' lam) :=
    (isLassoMinimizer_iff_isLassoKKT h0.le).mpr
      (postConn_kkt_on_Icc hG o hw huniq hpost h0 hhi)
  have heqE := postConn_equicorr_eq_on_Ioc hG o hw huniq hpost h0
  have hinjQ : Function.Injective (activeScaledIncidence o w A').mulVec :=
    activeScaledIncidence_mulVec_injective_of_isAcyclic o hw A'
      (activeEdgeGraph_isAcyclic_of_singleTree o (Ts ∪ Tt) A' (hpost.src_dst_mem o)
        (postConn_isTree hw hpost))
  have hinjE : Function.Injective ((scaledIncidence o w).submatrix id (Subtype.val :
      equicorrSet (scaledIncidence o w) (demandVec s t) lam (larsBeta o w s t A' sgn' lam) →
        G.edgeSet)).mulVec := by
    rw [heqE, ← activeScaledIncidence_def]; exact hinjQ
  intro β' hβ'
  exact lasso_unique_of_equicorr_injective h0
    (Eq.mp (isLassoMinimizer_def o w s t lam (larsBeta o w s t A' sgn' lam)) hmin) hinjE β'
    (Eq.mp (isLassoMinimizer_def o w s t lam β') hβ')

/-- At `λ = 0`, the post-connection LARS vector equals `W x^{(p)}` for the unique shortest path
`p` from `s` to `t`. -/
theorem postConn_larsA_eq_shortestPath [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {eStar : G.edgeSet} {uStar vStar : V}
    {lamConn Ms Mt : ℝ} (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {p : G.Walk s t} (hp : p.IsPath) (hpw : p.weight w = G.weightedDist w s t) :
    larsBeta o w s t (insert eStar (As ∪ At))
        (postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree s t
          hpost.hsSPT.root_mem hpost.htSPT.root_mem) 0 =
      fun e ↦ edgeWeight o w e * walkIncidence o p e := by
  let _ := Fintype.ofFinite G.edgeSet
  let S := Ts ∪ Tt
  let A' := insert eStar (As ∪ At)
  let sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  have hT' := postConn_isTree hw hpost
  have hs_S : s ∈ S := Finset.mem_union_left Tt hpost.hsSPT.root_mem
  have ht_S : t ∈ S := Finset.mem_union_right Ts hpost.htSPT.root_mem
  have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨s, hs_S, t, ht_S, hpost.ne⟩
  have hs_ind : inducedActiveHom G S A' ⟨s, hs_S⟩ = s :=
    inducedActiveHom_apply_of_isTree hpost.endpoints_mem hT' hcard ⟨s, hs_S⟩
  have ht_ind : inducedActiveHom G S A' ⟨t, ht_S⟩ = t :=
    inducedActiveHom_apply_of_isTree hpost.endpoints_mem hT' hcard ⟨t, ht_S⟩
  let pS := treeUniquePath hT' ⟨s, hs_S⟩ ⟨t, ht_S⟩
  let pStar0 := pS.map (inducedActiveHom G S A')
  set pStar : G.Walk s t := pStar0.copy hs_ind ht_ind
  have hcopy := walk_copy_props o w pStar0 hs_ind ht_ind
  have hpG := map_inducedActiveHom_isPath o S A' (hpost.src_dst_mem o) hT'
    ⟨eStar, Finset.mem_insert_self eStar _⟩ (treeUniquePath_isPath hT' ⟨s, hs_S⟩ ⟨t, ht_S⟩)
  have hpStar_path : pStar.IsPath := hcopy.1.mpr hpG.1
  have hpStar_w : pStar.weight w = G.weightedDist w s t :=
    hcopy.2.1.trans (postConn_path_weight_eq_weightedDist hw hpost hT')
  obtain ⟨_, _, huniq_st⟩ := (hasUniqueShortestPaths_iff.mp huniq).1 t
  have hpeq : pStar = p := (huniq_st _ ⟨hpStar_path, hpStar_w⟩).trans (huniq_st _ ⟨hp, hpw⟩).symm
  ext e
  by_cases he : e ∈ A'
  · rw [larsBeta_apply_mem o w s t A' sgn' 0 he, larsBetaActive_apply, zero_mul, sub_zero,
      singleTree_larsA_eq o hw S A' (hpost.src_dst_mem o) hT' s t hs_S ht_S ⟨e, he⟩,
      ← congrFun hcopy.2.2.2 e]
    exact congrArg (fun q ↦ edgeWeight o w e * walkIncidence o q e) hpeq
  · rw [larsBeta_apply_not_mem o w s t A' sgn' 0 he]
    have he_not : e.1 ∉ p.edges := by
      intro hmem
      rw [← hpeq, hcopy.2.2.1, hpG.2, List.mem_map] at hmem
      obtain ⟨s₀, hs₀, hs₀_eq⟩ := hmem
      have hs₀_edge : s₀ ∈ ((activeEdgeGraph G A').induce (S : Set V)).edgeSet :=
        Walk.edges_subset_edgeSet pS hs₀
      rcases s₀ with ⟨a, b⟩
      change (activeEdgeGraph G A').Adj a.1 b.1 at hs₀_edge
      obtain ⟨e', he', he'_eq⟩ := (activeEdgeGraph_adj G A').mp hs₀_edge
      exact he ((Subtype.ext (hs₀_eq.symm.trans he'_eq.symm) : e = e') ▸ he')
    rw [walkIncidence_apply_of_not_mem_edges o p he_not, mul_zero]

/-- As `λ → 0⁺`, any Lasso minimizer trajectory `β(λ)` converges to `W x^{(p)}` for the unique
shortest path `p` from `s` to `t`. -/
theorem postConn_tendsto_shortestPath [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {eStar : G.edgeSet} {uStar vStar : V} {lamConn Ms Mt : ℝ}
    (hpost : PostConnInv G w s t Ts Tt As At eStar uStar vStar lamConn Ms Mt)
    {p : G.Walk s t} (hp : p.IsPath) (hpw : p.weight w = G.weightedDist w s t)
    {β : ℝ → G.edgeSet → ℝ} (hβ : ∀ lam : ℝ, 0 < lam → IsLassoMinimizer o w s t lam (β lam)) :
    Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 fun e ↦ edgeWeight o w e * walkIncidence o p e) := by
  let A' := insert eStar (As ∪ At)
  let sgn' := postConnSign o Ts Tt As At eStar uStar vStar hpost.hsSPT.isTree hpost.htSPT.isTree
    s t hpost.hsSPT.root_mem hpost.htSPT.root_mem
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), larsBeta o w s t A' sgn' lam = β lam := by
    filter_upwards [Ioo_mem_nhdsGT hpost.hlam_pos] with lam ⟨h0, hlt⟩
    exact (postConn_unique_on_Ioc hG o hw huniq hpost h0 hlt.le (β lam) (hβ lam h0)).symm
  refine Tendsto.congr' hev ?_
  rw [← postConn_larsA_eq_shortestPath o hw huniq hpost hp hpw, tendsto_pi_nhds]
  intro e
  by_cases he : e ∈ A'
  · have hfn : (fun lam : ℝ ↦ larsBeta o w s t A' sgn' lam e) =
        fun lam ↦ larsA o w s t A' ⟨e, he⟩ - lam * larsB o w A' sgn' ⟨e, he⟩ := funext fun lam ↦ by
      rw [larsBeta_apply_mem o w s t A' sgn' lam he, larsBetaActive_apply]
    have h0 : larsBeta o w s t A' sgn' 0 e = larsA o w s t A' ⟨e, he⟩ := by
      rw [congrFun hfn 0, zero_mul, sub_zero]
    rw [hfn, h0]
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (ContinuousAt.tendsto (by fun_prop)).trans_eq (by ring)
  · have hfn : (fun lam : ℝ ↦ larsBeta o w s t A' sgn' lam e) = fun _ ↦ 0 := funext fun lam ↦
      larsBeta_apply_not_mem o w s t A' sgn' lam he
    have h0 : larsBeta o w s t A' sgn' 0 e = 0 := congrFun hfn 0
    rw [hfn, h0]
    exact tendsto_const_nhds

end PostConnKKTAndTermination

end Papers.arxiv_2005_09152
