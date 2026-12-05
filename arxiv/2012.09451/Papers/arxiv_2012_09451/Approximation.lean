module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang
   Zhang, Kian-Lee Tan, "Enhancing Balanced Graph Edge Partition with Effective Local Search",
   arXiv:2012.09451, https://arxiv.org/abs/2012.09451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2012_09451.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio Bounds and Tightness Constructions (`arXiv:2012.09451`)

This module formalizes Section 6 (*Approximation Ratio*, `main.tex:474-590`) of Zhenyu Guo,
Mingyu Xiao, Yi Zhou, Dongxiang Zhang, and Kian-Lee Tan,
*Enhancing Balanced Graph Edge Partition with Effective Local Search* (`arXiv:2012.09451`).

## Main results

* `EdgePartition.replicationFactor_le_min_k_averageDegree` and
  `EdgePartition.d_average_approxRatio`: Lemma 6.1 (`d_average`, `main.tex:481-497`), showing
  every feasible `k`-edge partition achieves `RF(P) ≤ min(k, d̃)` and approximation ratio at most
  `min(k, d̃)` on graphs without isolated vertices.
* `EdgePartition.highPartVerts_isIndepSet_of_noAdjustable`,
  `EdgePartition.replicationFactor_le_of_noAdjustable`,
  `EdgePartition.noAE_approxRatio_indepNum`, and `EdgePartition.noAE_approxRatio`: Lemma 6.2
  (`noAE`, `main.tex:508-533`), showing that any edge partition without adjustable edges achieves
  ratio at most `min(d̃, t * (|I_t| / |V| + 1))` where `t = (k + 1) / 2`,
  `V_t = {v ∈ V | |N(v)| > t}`, and `I_t` is a maximum independent set in `G[V_t]`.
* `disjointCliques_tight_d_average`: tightness construction (`main.tex:540-546`) of `k = p(p-1)/2`
  disjoint `p`-cliques (`p ≥ 2`) with a `1`-balanced partition having no adjustable edges that
  achieves exact replication factor and approximation ratio `p - 1 = d̃` (documenting the
  factor-of-`2` typo `(p - 1)/2` at `main.tex:545`).
* `disjointCompleteBipartite_tight_k`: tightness construction (`main.tex:565-573`) of `k` disjoint
  copies of `K_{k^2, k}` (`k ≥ 1`) with a `1`-balanced partition having no adjustable edges that
  achieves exact replication factor and approximation ratio `(k^2 + 1) / (k + 1) ≥ k / 2`
  (documenting the swapped `V^i`/`U^i` labels in prose at `main.tex:571`).
-/

public section

namespace Papers.arxiv_2012_09451

open SimpleGraph

section ApproximationBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace EdgePartition

/-- Every `k`-edge partition satisfies `RF(P) ≤ k` (`main.tex:486-487`). -/
theorem replicationFactor_le_k (P : EdgePartition G k) :
    P.replicationFactor ≤ (k : ℝ) := by
  rw [replicationFactor_eq_div]
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    rw [div_le_iff₀ hpos]
    exact_mod_cast P.totalVertexCopies_le_k_mul_card

/-- Every `k`-edge partition satisfies `RF(P) ≤ d̃ = 2|E|/|V|` (`main.tex:489-493`). -/
theorem replicationFactor_le_averageDegree (P : EdgePartition G k) :
    P.replicationFactor ≤ averageDegree G := by
  rw [replicationFactor_eq_div, averageDegree_eq_div]
  have hle : (P.totalVertexCopies : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast P.totalVertexCopies_le_two_mul_edges
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Every `k`-edge partition satisfies `RF(P) ≤ min(k, d̃)` (`main.tex:481-497`). -/
theorem replicationFactor_le_min_k_averageDegree (P : EdgePartition G k) :
    P.replicationFactor ≤ min (k : ℝ) (averageDegree G) :=
  le_min P.replicationFactor_le_k P.replicationFactor_le_averageDegree

/-- Lemma 6.1 (`d_average`, `main.tex:481-497`): on a graph without isolated vertices, any
`α`-balanced `k`-edge partition `P` achieves approximation ratio at most `min(k, d̃)`. -/
theorem d_average_approxRatio [Nonempty V] {α : ℝ} (P : EdgePartition G k)
    (hbal : P.IsAlphaBalanced α) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    P.replicationFactor / optimalRF G k α ≤ min (k : ℝ) (averageDegree G) := by
  have hopt : 1 ≤ optimalRF G k α := one_le_optimalRF_of_no_isolated hiso ⟨P, hbal⟩
  calc
    P.replicationFactor / optimalRF G k α ≤ P.replicationFactor / 1 :=
      div_le_div_of_nonneg_left P.replicationFactor_nonneg zero_lt_one hopt
    _ = P.replicationFactor := div_one _
    _ ≤ min (k : ℝ) (averageDegree G) := P.replicationFactor_le_min_k_averageDegree

/-- Pairwise form of Lemma 6.1 (`d_average`, `main.tex:481-497`): `RF(P) / RF(P_opt) ≤ min(k, d̃)`
against any feasible `k`-edge partition `P_opt` on a graph without isolated vertices. -/
theorem d_average_ratio_le_of_partition [Nonempty V] (P P_opt : EdgePartition G k)
    (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    P.replicationFactor / P_opt.replicationFactor ≤ min (k : ℝ) (averageDegree G) := by
  have hopt : 1 ≤ P_opt.replicationFactor := P_opt.one_le_replicationFactor_of_no_isolated hiso
  calc
    P.replicationFactor / P_opt.replicationFactor ≤ P.replicationFactor / 1 :=
      div_le_div_of_nonneg_left P.replicationFactor_nonneg zero_lt_one hopt
    _ = P.replicationFactor := div_one _
    _ ≤ min (k : ℝ) (averageDegree G) := P.replicationFactor_le_min_k_averageDegree

end EdgePartition

end ApproximationBounds

section HighDegreeGraph

variable {V : Type*} [Fintype V]

namespace EdgePartition

/-- The high-degree vertex set `V_t = {v ∈ V | |N(v)| > (k + 1) / 2}` (`main.tex:511`). -/
def highDegVerts (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Set V :=
  {v : V | ((k : ℝ) + 1) / 2 < (G.degree v : ℝ)}

theorem mem_highDegVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {v : V} :
    v ∈ highDegVerts G k ↔ ((k : ℝ) + 1) / 2 < (G.degree v : ℝ) := by
  unfold highDegVerts
  rfl

/-- Any maximum independent set `I_t` of `G[V_t]` has cardinality equal to
`(G.induce (highDegVerts G k)).indepNum`. -/
theorem card_eq_indepNum_of_isMaxIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (I_t : Finset V) (hI_sub : (I_t : Set V) ⊆ highDegVerts G k)
    (hI_indep : G.IsIndepSet (I_t : Set V))
    (hI_max : ∀ J : Finset V, (J : Set V) ⊆ highDegVerts G k → G.IsIndepSet (J : Set V) →
      J.card ≤ I_t.card) :
    I_t.card = (G.induce (highDegVerts G k)).indepNum := by
  classical
  apply le_antisymm
  · let sub : Finset (highDegVerts G k) :=
      Finset.univ.filter fun v : highDegVerts G k ↦ v.1 ∈ I_t
    have hcard : sub.card = I_t.card := by
      refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
      · intro v hv
        exact (Finset.mem_filter.mp hv).2
      · intro _ _ _ _ heq
        exact Subtype.ext heq
      · intro v hv
        exact ⟨⟨v, hI_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hind : (G.induce (highDegVerts G k)).IsIndepSet (sub : Set (highDegVerts G k)) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb hne hadj
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact hI_indep ha.2 hb.2 (fun h ↦ hne (Subtype.ext h)) hadj
    rw [← hcard]
    exact hind.card_le_indepNum
  · obtain ⟨S, hS⟩ := (G.induce (highDegVerts G k)).exists_isNIndepSet_indepNum
    let J : Finset V := S.image Subtype.val
    have hJ_sub : (J : Set V) ⊆ highDegVerts G k := by
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_image, J] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact x.2
    have hJ_ind : G.IsIndepSet (J : Set V) := by
      intro u hu v hv hne hadj
      simp only [Finset.mem_coe, Finset.mem_image, J] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact hS.1 hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj
    have hJ_card : J.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    calc
      (G.induce (highDegVerts G k)).indepNum = S.card := hS.2.symm
      _ = J.card := hJ_card.symm
      _ ≤ I_t.card := hI_max J hJ_sub hJ_ind

end EdgePartition

end HighDegreeGraph

section NoAdjustableBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

namespace EdgePartition

/-- The high-replication vertex set `V_> = {v ∈ V | p_v > (k + 1) / 2}` (`main.tex:520`). -/
noncomputable def highPartVerts (P : EdgePartition G k) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ ((k : ℝ) + 1) / 2 < (P.partCount v : ℝ)

theorem mem_highPartVerts_iff (P : EdgePartition G k) {v : V} :
    v ∈ P.highPartVerts ↔ ((k : ℝ) + 1) / 2 < (P.partCount v : ℝ) := by
  classical
  simp [highPartVerts]

theorem highPartVerts_subset_highDegVerts (P : EdgePartition G k) :
    (P.highPartVerts : Set V) ⊆ highDegVerts G k := by
  intro v hv
  rw [Finset.mem_coe, P.mem_highPartVerts_iff] at hv
  have hdeg : (P.partCount v : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_le.mpr (P.partCount_le_degree v)
  exact lt_of_lt_of_le hv hdeg

/-- Key structural claim in the proof of Lemma 6.2 (`noAE`, `main.tex:522-524`): when `P` has no
adjustable edges, `V_> = {v ∈ V | p_v > (k + 1) / 2}` is an independent set of `G`. -/
theorem highPartVerts_isIndepSet_of_noAdjustable (P : EdgePartition G k)
    (hno : ∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) :
    G.IsIndepSet (P.highPartVerts : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, P.mem_highPartVerts_iff] at hu hv
  have hpu : k + 1 < 2 * P.partCount u := by
    have : ((k + 1 : ℕ) : ℝ) < ((2 * P.partCount u : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpv : k + 1 < 2 * P.partCount v := by
    have : ((k + 1 : ℕ) : ℝ) < ((2 * P.partCount v : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsum : k + 2 ≤ P.partCount u + P.partCount v := by omega
  have hunion : (P.partsOfVertex u ∪ P.partsOfVertex v).card ≤ k := by
    simpa using Finset.card_le_univ (P.partsOfVertex u ∪ P.partsOfVertex v)
  have hinter_eq := Finset.card_union_add_card_inter (P.partsOfVertex u) (P.partsOfVertex v)
  have hinter_ge : 2 ≤ (P.partsOfVertex u ∩ P.partsOfVertex v).card := by
    have hpu_def : P.partCount u = (P.partsOfVertex u).card := P.partCount_eq_card u
    have hpv_def : P.partCount v = (P.partsOfVertex v).card := P.partCount_eq_card v
    omega
  have he : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  let i := P.assign ⟨s(u, v), he⟩
  have herase_pos : 0 < ((P.partsOfVertex u ∩ P.partsOfVertex v).erase i).card := by
    have hle := Finset.card_erase_le (s := P.partsOfVertex u ∩ P.partsOfVertex v) (a := i)
    have hsub :=
      Finset.pred_card_le_card_erase (s := P.partsOfVertex u ∩ P.partsOfVertex v) (a := i)
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp herase_pos
  rw [Finset.mem_erase, Finset.mem_inter, mem_partsOfVertex, mem_partsOfVertex] at hj
  have hadj_e : P.IsAdjustable s(u, v) := by
    rw [P.isAdjustable_iff (P.mem_part_assign ⟨s(u, v), he⟩)]
    exact ⟨j, hj.1, (P.reachable_iff).mpr hj.2⟩
  exact hno s(u, v) he hadj_e

/-- Cardinality bound `|V_>| ≤ α(G[V_t])` (`main.tex:524`). -/
theorem card_highPartVerts_le_indepNum (P : EdgePartition G k)
    (hno : ∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) :
    P.highPartVerts.card ≤ (G.induce (highDegVerts G k)).indepNum := by
  classical
  let sub : Finset (highDegVerts G k) :=
    Finset.univ.filter fun v : highDegVerts G k ↦ v.1 ∈ P.highPartVerts
  have hcard : sub.card = P.highPartVerts.card := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq
      exact Subtype.ext heq
    · intro v hv
      exact ⟨⟨v, P.highPartVerts_subset_highDegVerts hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hind : (G.induce (highDegVerts G k)).IsIndepSet (sub : Set (highDegVerts G k)) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hne hadj
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    exact (P.highPartVerts_isIndepSet_of_noAdjustable hno) ha.2 hb.2 hne' hadj
  rw [← hcard]
  exact hind.card_le_indepNum

/-- Direct replication-factor upper bound for Lemma 6.2 (`noAE`, `main.tex:508-533`) in terms of
any upper bound `m` on `|V_>|`. -/
theorem replicationFactor_le_of_card_highPartVerts_le [Nonempty V] (P : EdgePartition G k)
    {m : ℕ} (hm : P.highPartVerts.card ≤ m) :
    P.replicationFactor ≤
      (((k : ℝ) + 1) / 2) * ((m : ℝ) / (Fintype.card V : ℝ) + 1) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hVne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hVpos
  by_cases hk : k = 0
  · subst hk
    have hzero : P.totalVertexCopies = 0 := by
      have hle := P.totalVertexCopies_le_k_mul_card
      omega
    rw [replicationFactor_eq_div, hzero]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    let Vgt := P.highPartVerts
    let Vle := Finset.univ \ Vgt
    have hsplit : P.totalVertexCopies =
        (∑ v ∈ Vgt, P.partCount v) + (∑ v ∈ Vle, P.partCount v) := by
      rw [P.totalVertexCopies_eq_sum_partCount,
        ← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ Vgt)]
    have hsum_gt : (∑ v ∈ Vgt, (P.partCount v : ℝ)) ≤ (k : ℝ) * (Vgt.card : ℝ) := by
      calc
        ∑ v ∈ Vgt, (P.partCount v : ℝ) ≤ ∑ _v ∈ Vgt, (k : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (P.partCount_le_k v)
        _ = (Vgt.card : ℝ) * (k : ℝ) := by simp
        _ = (k : ℝ) * (Vgt.card : ℝ) := mul_comm _ _
    have hsum_le : (∑ v ∈ Vle, (P.partCount v : ℝ)) ≤
        (((k : ℝ) + 1) / 2) * (Vle.card : ℝ) := by
      calc
        ∑ v ∈ Vle, (P.partCount v : ℝ) ≤ ∑ _v ∈ Vle, (((k : ℝ) + 1) / 2) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hnot : v ∉ Vgt := (Finset.mem_sdiff.mp hv).2
          rw [P.mem_highPartVerts_iff, not_lt] at hnot
          exact hnot
        _ = (Vle.card : ℝ) * (((k : ℝ) + 1) / 2) := by simp
        _ = (((k : ℝ) + 1) / 2) * (Vle.card : ℝ) := mul_comm _ _
    have hVcard : (Vgt.card : ℝ) + (Vle.card : ℝ) = (Fintype.card V : ℝ) := by
      have hnat : Vgt.card + Vle.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ Vgt), Finset.card_univ]
      exact_mod_cast hnat
    have htot : (P.totalVertexCopies : ℝ) ≤
        (((k : ℝ) + 1) / 2) * ((m : ℝ) + (Fintype.card V : ℝ)) := by
      have hcast : (P.totalVertexCopies : ℝ) =
          (∑ v ∈ Vgt, (P.partCount v : ℝ)) + (∑ v ∈ Vle, (P.partCount v : ℝ)) := by
        have h1 := congrArg (Nat.cast (R := ℝ)) hsplit
        simpa [Nat.cast_add, Nat.cast_sum] using h1
      have hmR : (Vgt.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hVgt_nonneg : (0 : ℝ) ≤ (Vgt.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [replicationFactor_eq_div]
    calc
      (P.totalVertexCopies : ℝ) / (Fintype.card V : ℝ)
          ≤ (((k : ℝ) + 1) / 2) * ((m : ℝ) + (Fintype.card V : ℝ)) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right htot (le_of_lt hVpos)
      _ = (((k : ℝ) + 1) / 2) * ((m : ℝ) / (Fintype.card V : ℝ) + 1) := by
        field_simp [hVne]

/-- Direct replication-factor bound of Lemma 6.2 (`noAE`, `main.tex:508-533`): if `P` has no
adjustable edges, then `RF(P) ≤ min(d̃, t * (α(G[V_t]) / |V| + 1))` where `t = (k + 1) / 2`. -/
theorem replicationFactor_le_of_noAdjustable [Nonempty V] (P : EdgePartition G k)
    (hno : ∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) :
    P.replicationFactor ≤
      min (averageDegree G)
        ((((k : ℝ) + 1) / 2) *
          (((G.induce (highDegVerts G k)).indepNum : ℝ) / (Fintype.card V : ℝ) + 1)) :=
  le_min P.replicationFactor_le_averageDegree
    (P.replicationFactor_le_of_card_highPartVerts_le (P.card_highPartVerts_le_indepNum hno))

/-- Lemma 6.2 (`noAE`, `main.tex:508-533`), `indepNum` form: on a graph without isolated vertices,
an `α`-balanced `k`-edge partition `P` with no adjustable edges has approximation ratio at most
`min(d̃, t * (α(G[V_t]) / |V| + 1))` where `t = (k + 1) / 2`. -/
theorem noAE_approxRatio_indepNum [Nonempty V] {α : ℝ} (P : EdgePartition G k)
    (hbal : P.IsAlphaBalanced α) (hiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hno : ∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) :
    P.replicationFactor / optimalRF G k α ≤
      min (averageDegree G)
        ((((k : ℝ) + 1) / 2) *
          (((G.induce (highDegVerts G k)).indepNum : ℝ) / (Fintype.card V : ℝ) + 1)) := by
  have hopt : 1 ≤ optimalRF G k α := one_le_optimalRF_of_no_isolated hiso ⟨P, hbal⟩
  calc
    P.replicationFactor / optimalRF G k α ≤ P.replicationFactor / 1 :=
      div_le_div_of_nonneg_left P.replicationFactor_nonneg zero_lt_one hopt
    _ = P.replicationFactor := div_one _
    _ ≤ _ := P.replicationFactor_le_of_noAdjustable hno

/-- Lemma 6.2 (`noAE`, `main.tex:508-533`), explicit maximum-independent-set form: for any
upper-bounding independent-set witness `I_t` of `G[V_t]`, an `α`-balanced `k`-edge partition `P`
with no adjustable edges has approximation ratio at most `min(d̃, t * (|I_t| / |V| + 1))`. -/
theorem noAE_approxRatio [Nonempty V] {α : ℝ} (P : EdgePartition G k)
    (hbal : P.IsAlphaBalanced α) (hiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hno : ∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e)
    (I_t : Finset V)
    (hI_max : ∀ J : Finset V, (J : Set V) ⊆ highDegVerts G k → G.IsIndepSet (J : Set V) →
      J.card ≤ I_t.card) :
    P.replicationFactor / optimalRF G k α ≤
      min (averageDegree G)
        ((((k : ℝ) + 1) / 2) * ((I_t.card : ℝ) / (Fintype.card V : ℝ) + 1)) := by
  have hopt : 1 ≤ optimalRF G k α := one_le_optimalRF_of_no_isolated hiso ⟨P, hbal⟩
  have hle : P.highPartVerts.card ≤ I_t.card :=
    hI_max P.highPartVerts P.highPartVerts_subset_highDegVerts
      (P.highPartVerts_isIndepSet_of_noAdjustable hno)
  calc
    P.replicationFactor / optimalRF G k α ≤ P.replicationFactor / 1 :=
      div_le_div_of_nonneg_left P.replicationFactor_nonneg zero_lt_one hopt
    _ = P.replicationFactor := div_one _
    _ ≤ min (averageDegree G)
          ((((k : ℝ) + 1) / 2) * ((I_t.card : ℝ) / (Fintype.card V : ℝ) + 1)) :=
      le_min P.replicationFactor_le_averageDegree
        (P.replicationFactor_le_of_card_highPartVerts_le hle)

end EdgePartition

end NoAdjustableBounds

section TightnessCliques

/-- Disjoint union of `k = p(p - 1) / 2` cliques of size `p` (`main.tex:541-546`). -/
@[expose] def disjointCliques (p : ℕ) : SimpleGraph (Fin (p * (p - 1) / 2) × Fin p) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩

instance (p : ℕ) : DecidableRel (disjointCliques p).Adj := fun x y ↦ by
  unfold disjointCliques
  infer_instance

private theorem disjointCliques_adj_iff (p : ℕ) (x y : Fin (p * (p - 1) / 2) × Fin p) :
    (disjointCliques p).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  unfold disjointCliques
  rfl

private theorem card_top_edgeFinset_fin (p : ℕ) :
    (⊤ : SimpleGraph (Fin p)).edgeFinset.card = p * (p - 1) / 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-- Bijection between the edges of `K_p` and `Fin (p * (p - 1) / 2)`. -/
noncomputable def cliqueEdgeEquiv (p : ℕ) :
    (⊤ : SimpleGraph (Fin p)).edgeSet ≃ Fin (p * (p - 1) / 2) :=
  Fintype.equivFinOfCardEq (by
    rw [← SimpleGraph.edgeFinset_card, card_top_edgeFinset_fin])

private theorem disjointCliques_edgeFinset_card (p : ℕ) :
    (disjointCliques p).edgeFinset.card = (p * (p - 1) / 2) * (p * (p - 1) / 2) := by
  classical
  let k := p * (p - 1) / 2
  let f : Fin k × (⊤ : SimpleGraph (Fin p)).edgeSet → Sym2 (Fin k × Fin p) :=
    fun ⟨c, e⟩ ↦ Sym2.map (fun u : Fin p ↦ (c, u)) e.1
  have hcard : (disjointCliques p).edgeFinset.card =
      (Finset.univ : Finset (Fin k × (⊤ : SimpleGraph (Fin p)).edgeSet)).card := by
    symm
    refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
    · rintro ⟨c, ⟨e, he⟩⟩ _
      rcases e with ⟨u, v⟩
      rw [SimpleGraph.mem_edgeSet] at he
      change s((c, u), (c, v)) ∈ (disjointCliques p).edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (disjointCliques_adj_iff p (c, u) (c, v)).mpr ⟨rfl, he⟩
    · rintro ⟨c₁, ⟨e₁, he₁⟩⟩ _ ⟨c₂, ⟨e₂, he₂⟩⟩ _ heq
      rcases e₁ with ⟨u₁, v₁⟩
      rcases e₂ with ⟨u₂, v₂⟩
      change s((c₁, u₁), (c₁, v₁)) = s((c₂, u₂), (c₂, v₂)) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨_, rfl⟩ := Prod.mk.inj h2
        rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨_, rfl⟩ := Prod.mk.inj h2
        exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
    · intro e he
      rcases e with ⟨⟨c₁, u⟩, ⟨c₂, v⟩⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, disjointCliques_adj_iff] at he
      obtain ⟨rfl, huv⟩ := he
      exact ⟨(c₁, ⟨s(u, v), huv⟩), Finset.mem_univ _, rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card, card_top_edgeFinset_fin]

private theorem disjointCliques_edge_same_clique {p : ℕ} {e : Sym2 (Fin (p * (p - 1) / 2) × Fin p)}
    (he : e ∈ (disjointCliques p).edgeSet) :
    ∃ c : Fin (p * (p - 1) / 2), ∃ u v : Fin p, u ≠ v ∧ e = s((c, u), (c, v)) := by
  rcases e with ⟨⟨c₁, u⟩, ⟨c₂, v⟩⟩
  rw [SimpleGraph.mem_edgeSet, disjointCliques_adj_iff] at he
  obtain ⟨rfl, huv⟩ := he
  exact ⟨c₁, u, v, huv, rfl⟩

/-- Tightness construction 1 (`main.tex:540-546`): for every integer `p ≥ 2` and `k = p(p - 1) / 2`,
the graph of `k` disjoint `p`-cliques has average degree `d̃ = p - 1`, no isolated vertices,
optimal `1`-balanced replication factor `1`, and a `1`-balanced `k`-edge partition with no
adjustable edges where every vertex appears in `p - 1 = d̃` parts and the approximation ratio
equals `d̃ = p - 1` (noting `p - 1 ≠ (p - 1) / 2` for `p ≥ 2`, clarifying the factor-of-`2` typo
at `main.tex:545`). -/
theorem disjointCliques_tight_d_average {p : ℕ} (hp : 2 ≤ p) :
    let k := p * (p - 1) / 2
    let G := disjointCliques p
    (∀ v, ∃ w, G.Adj v w) ∧
    EdgePartition.averageDegree G = (p : ℝ) - 1 ∧
    EdgePartition.optimalRF G k 1 = 1 ∧
    ∃ P : EdgePartition G k,
      P.IsAlphaBalanced 1 ∧
      (∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) ∧
      (∀ v, P.partCount v = p - 1) ∧
      P.replicationFactor = EdgePartition.averageDegree G ∧
      P.replicationFactor / EdgePartition.optimalRF G k 1 = EdgePartition.averageDegree G := by
  classical
  intro k G
  have hk_pos : 0 < k := by
    have h2 : 2 ≤ p * (p - 1) := by
      have : 1 ≤ p - 1 := by omega
      nlinarith
    exact Nat.div_pos h2 (by norm_num)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  have hp_pos : 0 < p := by omega
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  have : Nonempty (Fin k × Fin p) := ⟨(⟨0, hk_pos⟩, ⟨0, hp_pos⟩)⟩
  have h2k : 2 * k = p * (p - 1) := by
    have heven : Even (p * (p - 1)) := by
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by
          have : 2 * m + 1 - 1 = 2 * m := by omega
          rw [this]; ring⟩
    obtain ⟨m, hm⟩ := heven
    dsimp [k]
    omega
  have hiso : ∀ v : Fin k × Fin p, ∃ w, G.Adj v w := by
    rintro ⟨c, u⟩
    by_cases hu : u.1 = 0
    · refine ⟨(c, ⟨1, by omega⟩), (disjointCliques_adj_iff p _ _).mpr ⟨rfl, ?_⟩⟩
      intro heq
      have hval : u.1 = 1 := congrArg Fin.val heq
      omega
    · refine ⟨(c, ⟨0, hp_pos⟩), (disjointCliques_adj_iff p _ _).mpr ⟨rfl, ?_⟩⟩
      intro heq
      have hval : u.1 = 0 := congrArg Fin.val heq
      omega
  have havg : EdgePartition.averageDegree G = (p : ℝ) - 1 := by
    rw [EdgePartition.averageDegree_eq_div, disjointCliques_edgeFinset_card p,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h2kR : (2 : ℝ) * (k : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      have hcast : (2 * k : ℕ) = p * (p - 1) := h2k
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
      have := congrArg (Nat.cast (R := ℝ)) hcast
      push_cast [hsub] at this
      exact this
    push_cast
    field_simp [hk_ne, hp_ne]
    nlinarith
  have hthresh : EdgePartition.balanceThreshold G k 1 = k := by
    rw [EdgePartition.balanceThreshold_eq_ceil, disjointCliques_edgeFinset_card p]
    have hval : (1 : ℝ) * (((k * k : ℕ) : ℝ)) / (k : ℝ) = (k : ℝ) := by
      push_cast
      field_simp [hk_ne]
    rw [hval, Nat.ceil_natCast]
  -- Optimal partition: clique c goes to part c.
  let P_opt : EdgePartition G k :=
    ⟨fun e ↦ (Classical.choose (disjointCliques_edge_same_clique e.2))⟩
  have hP_opt_assign : ∀ (c : Fin k) (u v : Fin p) (huv : u ≠ v),
      P_opt.assign ⟨s((c, u), (c, v)),
        (G.mem_edgeSet).mpr ((disjointCliques_adj_iff p _ _).mpr ⟨rfl, huv⟩)⟩ = c := by
    intro c u v huv
    have hspec := Classical.choose_spec
      (disjointCliques_edge_same_clique
        ((G.mem_edgeSet).mpr ((disjointCliques_adj_iff p (c, u) (c, v)).mpr ⟨rfl, huv⟩)))
    obtain ⟨u', v', _, heq⟩ := hspec
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Prod.mk.inj h1).1.symm
    · exact (Prod.mk.inj h1).1.symm
  have hP_opt_bal : P_opt.IsAlphaBalanced 1 := by
    rw [EdgePartition.isAlphaBalanced_iff, hthresh]
    intro c
    have hcard : (P_opt.partFinset c).card = (⊤ : SimpleGraph (Fin p)).edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map Prod.snd e) ?_ ?_ ?_
      · intro e he
        have heG := P_opt.mem_edgeSet_of_mem_part ((P_opt.mem_partFinset).mp he)
        obtain ⟨c', u, v, huv, rfl⟩ := disjointCliques_edge_same_clique heG
        change s(u, v) ∈ (⊤ : SimpleGraph (Fin p)).edgeFinset
        exact SimpleGraph.mem_edgeFinset.mpr huv
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' := (P_opt.mem_partFinset).mp he₁
        have he₂' := (P_opt.mem_partFinset).mp he₂
        obtain ⟨c₁, u₁, v₁, huv₁, rfl⟩ := disjointCliques_edge_same_clique
          (P_opt.mem_edgeSet_of_mem_part he₁')
        obtain ⟨c₂, u₂, v₂, huv₂, rfl⟩ := disjointCliques_edge_same_clique
          (P_opt.mem_edgeSet_of_mem_part he₂')
        have hc₁ : c₁ = c :=
          (hP_opt_assign c₁ u₁ v₁ huv₁).symm.trans (P_opt.assign_eq_of_mem_part he₁')
        have hc₂ : c₂ = c :=
          (hP_opt_assign c₂ u₂ v₂ huv₂).symm.trans (P_opt.assign_eq_of_mem_part he₂')
        subst hc₁; subst hc₂
        change s(u₁, v₁) = s(u₂, v₂) at heq
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · intro e he
        rcases e with ⟨u, v⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        refine ⟨s((c, u), (c, v)), ?_, rfl⟩
        rw [EdgePartition.mem_partFinset, EdgePartition.mem_part_iff]
        exact ⟨(G.mem_edgeSet).mpr ((disjointCliques_adj_iff p _ _).mpr ⟨rfl, he⟩),
          hP_opt_assign c u v he⟩
    rw [hcard, card_top_edgeFinset_fin]
  have hP_opt_rf : P_opt.replicationFactor = 1 := by
    have hpc : ∀ v : Fin k × Fin p, P_opt.partCount v = 1 := by
      rintro ⟨c, u⟩
      have hset : P_opt.partsOfVertex (c, u) = {c} := by
        ext c'
        rw [EdgePartition.mem_partsOfVertex, Finset.mem_singleton]
        constructor
        · intro h
          obtain ⟨e, he, hve⟩ := (P_opt.mem_partVerts_iff).mp h
          obtain ⟨c₁, a, b, hab, rfl⟩ := disjointCliques_edge_same_clique
            (P_opt.mem_edgeSet_of_mem_part he)
          have hc₁ : c₁ = c' :=
            (hP_opt_assign c₁ a b hab).symm.trans (P_opt.assign_eq_of_mem_part he)
          rw [Sym2.mem_iff] at hve
          rcases hve with h1 | h2
          · exact hc₁.symm.trans (congrArg Prod.fst h1).symm
          · exact hc₁.symm.trans (congrArg Prod.fst h2).symm
        · intro hc
          rw [hc]
          obtain ⟨⟨c₁, w⟩, hadj⟩ := hiso (c, u)
          obtain ⟨hceq, huw⟩ := (disjointCliques_adj_iff p _ _).mp hadj
          have hc_eq : c₁ = c := hceq.symm
          subst hc_eq
          refine (P_opt.mem_partVerts_iff).mpr ⟨s((c₁, u), (c₁, w)), ?_, Sym2.mem_mk_left _ _⟩
          exact (P_opt.mem_part_iff).mpr ⟨(G.mem_edgeSet).mpr hadj, hP_opt_assign c₁ u w huw⟩
      rw [P_opt.partCount_eq_card, hset, Finset.card_singleton]
    rw [EdgePartition.replicationFactor_eq_div, P_opt.totalVertexCopies_eq_sum_partCount]
    simp only [hpc, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < (Fintype.card (Fin k × Fin p) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact div_self (ne_of_gt hpos)
  have hopt : EdgePartition.optimalRF G k 1 = 1 := by
    apply le_antisymm
    · calc
        EdgePartition.optimalRF G k 1 ≤ P_opt.replicationFactor :=
          EdgePartition.optimalRF_le_replicationFactor hP_opt_bal
        _ = 1 := hP_opt_rf
    · exact EdgePartition.one_le_optimalRF_of_no_isolated hiso ⟨P_opt, hP_opt_bal⟩
  -- Tight partition without adjustable edges: edge (c, {u,v}) goes to cliqueEdgeEquiv p {u,v}.
  let P_tight : EdgePartition G k :=
    ⟨fun e ↦ cliqueEdgeEquiv p ⟨Sym2.map Prod.snd e.1, by
      obtain ⟨c, u, v, huv, heq⟩ := disjointCliques_edge_same_clique e.2
      rw [heq]
      exact huv⟩⟩
  have hP_tight_assign : ∀ (c : Fin k) (u v : Fin p) (huv : u ≠ v),
      P_tight.assign ⟨s((c, u), (c, v)),
        (G.mem_edgeSet).mpr ((disjointCliques_adj_iff p _ _).mpr ⟨rfl, huv⟩)⟩ =
        cliqueEdgeEquiv p ⟨s(u, v), huv⟩ := by
    intro c u v huv
    rfl
  have hP_tight_bal : P_tight.IsAlphaBalanced 1 := by
    rw [EdgePartition.isAlphaBalanced_iff, hthresh]
    intro j
    obtain ⟨⟨e₀, he₀⟩, hj_symm⟩ : ∃ x, (cliqueEdgeEquiv p).symm j = x := ⟨_, rfl⟩
    have hcard : (P_tight.partFinset j).card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun e he ↦ Classical.choose (disjointCliques_edge_same_clique
        (P_tight.mem_edgeSet_of_mem_part ((P_tight.mem_partFinset).mp he)))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        have he₁' := (P_tight.mem_partFinset).mp he₁
        have he₂' := (P_tight.mem_partFinset).mp he₂
        have hc₁_eq := Classical.choose_spec (disjointCliques_edge_same_clique
          (P_tight.mem_edgeSet_of_mem_part he₁'))
        have hc₂_eq := Classical.choose_spec (disjointCliques_edge_same_clique
          (P_tight.mem_edgeSet_of_mem_part he₂'))
        obtain ⟨u₁, v₁, huv₁, h1⟩ := hc₁_eq
        obtain ⟨u₂, v₂, huv₂, h2⟩ := hc₂_eq
        have hj₁ := P_tight.assign_eq_of_mem_part he₁'
        have hj₂ := P_tight.assign_eq_of_mem_part he₂'
        have hsnd : Sym2.map Prod.snd e₁ = Sym2.map Prod.snd e₂ := by
          have hinj := (cliqueEdgeEquiv p).injective (hj₁.trans hj₂.symm)
          exact congrArg Subtype.val hinj
        rw [h1, h2, heq] at hsnd ⊢
        change s(u₁, v₁) = s(u₂, v₂) at hsnd
        rw [Sym2.eq_iff] at hsnd ⊢
        rcases hsnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · intro c _
        rcases e₀ with ⟨u₀, v₀⟩
        rw [SimpleGraph.mem_edgeSet] at he₀
        refine ⟨s((c, u₀), (c, v₀)), ?_, ?_⟩
        · rw [EdgePartition.mem_partFinset, EdgePartition.mem_part_iff]
          refine ⟨(G.mem_edgeSet).mpr ((disjointCliques_adj_iff p _ _).mpr ⟨rfl, he₀⟩), ?_⟩
          rw [hP_tight_assign c u₀ v₀ he₀]
          have hsym := congrArg (cliqueEdgeEquiv p) hj_symm
          rw [Equiv.apply_symm_apply] at hsym
          exact hsym.symm
        · have hspec := Classical.choose_spec (disjointCliques_edge_same_clique
            ((G.mem_edgeSet).mpr
              ((disjointCliques_adj_iff p (c, u₀) (c, v₀)).mpr ⟨rfl, he₀⟩)))
          obtain ⟨u', v', _, heq⟩ := hspec
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (Prod.mk.inj h1).1.symm
          · exact (Prod.mk.inj h1).1.symm
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hP_tight_noAdj : ∀ e ∈ G.edgeSet, ¬ P_tight.IsAdjustable e := by
    intro e he hadj
    obtain ⟨c, u, v, huv, rfl⟩ := disjointCliques_edge_same_clique he
    have he_mem : s((c, u), (c, v)) ∈ P_tight.part (cliqueEdgeEquiv p ⟨s(u, v), huv⟩) :=
      (P_tight.mem_part_iff).mpr ⟨he, hP_tight_assign c u v huv⟩
    obtain ⟨j, hjne, hreach⟩ := (P_tight.isAdjustable_iff he_mem).mp hadj
    rw [EdgePartition.reachable_iff] at hreach
    obtain ⟨f₁, hf₁, hu_f₁⟩ := (P_tight.mem_partVerts_iff).mp hreach.1
    obtain ⟨f₂, hf₂, hv_f₂⟩ := (P_tight.mem_partVerts_iff).mp hreach.2
    obtain ⟨c₁, a₁, b₁, hab₁, rfl⟩ := disjointCliques_edge_same_clique
      (P_tight.mem_edgeSet_of_mem_part hf₁)
    obtain ⟨c₂, a₂, b₂, hab₂, rfl⟩ := disjointCliques_edge_same_clique
      (P_tight.mem_edgeSet_of_mem_part hf₂)
    have hEq1 : cliqueEdgeEquiv p ⟨s(a₁, b₁), hab₁⟩ = j :=
      (hP_tight_assign c₁ a₁ b₁ hab₁).symm.trans (P_tight.assign_eq_of_mem_part hf₁)
    have hEq2 : cliqueEdgeEquiv p ⟨s(a₂, b₂), hab₂⟩ = j :=
      (hP_tight_assign c₂ a₂ b₂ hab₂).symm.trans (P_tight.assign_eq_of_mem_part hf₂)
    have hsame : s(a₁, b₁) = s(a₂, b₂) :=
      congrArg Subtype.val ((cliqueEdgeEquiv p).injective (hEq1.trans hEq2.symm))
    have hu_in : u ∈ s(a₁, b₁) := by
      rw [Sym2.mem_iff] at hu_f₁ ⊢
      rcases hu_f₁ with h1 | h2
      · exact Or.inl (congrArg Prod.snd h1)
      · exact Or.inr (congrArg Prod.snd h2)
    have hv_in : v ∈ s(a₁, b₁) := by
      rw [hsame]
      rw [Sym2.mem_iff] at hv_f₂ ⊢
      rcases hv_f₂ with h1 | h2
      · exact Or.inl (congrArg Prod.snd h1)
      · exact Or.inr (congrArg Prod.snd h2)
    have hs_eq : s(a₁, b₁) = s(u, v) := by
      rw [Sym2.mem_iff] at hu_in hv_in
      rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huv
    have : j = cliqueEdgeEquiv p ⟨s(u, v), huv⟩ := by
      rw [← hEq1]
      congr 1
      exact Subtype.ext hs_eq
    exact hjne this
  have hP_tight_pc : ∀ v : Fin k × Fin p, P_tight.partCount v = p - 1 := by
    rintro ⟨c, u⟩
    have hcard : (P_tight.partsOfVertex (c, u)).card = (Finset.univ.erase u).card := by
      symm
      refine Finset.card_bij
        (fun w hw ↦ cliqueEdgeEquiv p ⟨s(u, w), (Finset.ne_of_mem_erase hw).symm⟩) ?_ ?_ ?_
      · intro w hw
        have huw : u ≠ w := (Finset.ne_of_mem_erase hw).symm
        rw [EdgePartition.mem_partsOfVertex, EdgePartition.mem_partVerts_iff]
        refine ⟨s((c, u), (c, w)), ?_, Sym2.mem_mk_left _ _⟩
        exact (P_tight.mem_part_iff).mpr
          ⟨(disjointCliques_adj_iff p _ _).mpr ⟨rfl, huw⟩, hP_tight_assign c u w huw⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hs : s(u, w₁) = s(u, w₂) :=
          congrArg Subtype.val ((cliqueEdgeEquiv p).injective heq)
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd h2 (Finset.ne_of_mem_erase hw₁)
      · intro j hj
        rw [EdgePartition.mem_partsOfVertex] at hj
        obtain ⟨f, hf, huf⟩ := (P_tight.mem_partVerts_iff).mp hj
        obtain ⟨c₁, a, b, hab, rfl⟩ := disjointCliques_edge_same_clique
          (P_tight.mem_edgeSet_of_mem_part hf)
        have hEqj : cliqueEdgeEquiv p ⟨s(a, b), hab⟩ = j :=
          (hP_tight_assign c₁ a b hab).symm.trans (P_tight.assign_eq_of_mem_part hf)
        rw [Sym2.mem_iff] at huf
        rcases huf with h1 | h2
        · have hua : u = a := congrArg Prod.snd h1
          subst hua
          refine ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, hEqj⟩
        · have hub : u = b := congrArg Prod.snd h2
          subst hub
          refine ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩, ?_⟩
          rw [← hEqj]
          congr 1
          exact Subtype.ext Sym2.eq_swap
    rw [P_tight.partCount_eq_card, hcard, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  have hP_tight_rf : P_tight.replicationFactor = EdgePartition.averageDegree G := by
    rw [EdgePartition.replicationFactor_eq_div, P_tight.totalVertexCopies_eq_sum_partCount, havg]
    simp only [hP_tight_pc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (Fin k × Fin p) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    rw [Nat.cast_mul, hsub, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  refine ⟨hiso, havg, hopt, P_tight, hP_tight_bal, hP_tight_noAdj, hP_tight_pc, hP_tight_rf, ?_⟩
  rw [hopt, div_one, hP_tight_rf]

/-- Clarifying note for `main.tex:545`: for every `p ≥ 2`, the true average degree `p - 1` of
`disjointCliques p` differs from `(p - 1) / 2`. -/
theorem disjointCliques_avgDeg_ne_half {p : ℕ} (hp : 2 ≤ p) :
    EdgePartition.averageDegree (disjointCliques p) ≠ ((p : ℝ) - 1) / 2 := by
  have havg := (disjointCliques_tight_d_average hp).2.1
  rw [havg]
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith

end TightnessCliques

section TightnessBipartite

/-- Disjoint union of `k` complete bipartite subgraphs `K_{k^2, k}` (`main.tex:568-573`). -/
@[expose] def disjointCompleteBipartite (k : ℕ) :
    SimpleGraph (Fin k × (Fin (k ^ 2) ⊕ Fin k)) where
  Adj x y :=
    x.1 = y.1 ∧ ((x.2.isLeft ∧ y.2.isRight) ∨ (x.2.isRight ∧ y.2.isLeft))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦
    ⟨h1.symm, h2.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩
  loopless := ⟨fun x ⟨_, h⟩ ↦ by cases h' : x.2 <;> simp [h'] at h⟩

instance (k : ℕ) : DecidableRel (disjointCompleteBipartite k).Adj := fun x y ↦ by
  unfold disjointCompleteBipartite
  infer_instance

private theorem disjointCompleteBipartite_adj_iff (k : ℕ)
    (x y : Fin k × (Fin (k ^ 2) ⊕ Fin k)) :
    (disjointCompleteBipartite k).Adj x y ↔
      x.1 = y.1 ∧ ((x.2.isLeft ∧ y.2.isRight) ∨ (x.2.isRight ∧ y.2.isLeft)) := by
  unfold disjointCompleteBipartite
  rfl

private theorem disjointCompleteBipartite_edge_decompose {k : ℕ}
    {e : Sym2 (Fin k × (Fin (k ^ 2) ⊕ Fin k))}
    (he : e ∈ (disjointCompleteBipartite k).edgeSet) :
    ∃ (c : Fin k) (a : Fin (k ^ 2)) (j : Fin k),
      e = s((c, Sum.inl a), (c, Sum.inr j)) := by
  rcases e with ⟨⟨c₁, x₁⟩, ⟨c₂, x₂⟩⟩
  rw [SimpleGraph.mem_edgeSet, disjointCompleteBipartite_adj_iff] at he
  obtain ⟨rfl, h⟩ := he
  cases x₁ with
  | inl a =>
    cases x₂ with
    | inl _ => simp at h
    | inr j => exact ⟨c₁, a, j, rfl⟩
  | inr j =>
    cases x₂ with
    | inl a => exact ⟨c₁, a, j, Sym2.eq_swap⟩
    | inr _ => simp at h

private theorem disjointCompleteBipartite_edgeFinset_card (k : ℕ) :
    (disjointCompleteBipartite k).edgeFinset.card = k * (k ^ 2 * k) := by
  classical
  have hcard : (disjointCompleteBipartite k).edgeFinset.card =
      (Finset.univ : Finset (Fin k × Fin (k ^ 2) × Fin k)).card := by
    symm
    refine Finset.card_bij
      (fun ⟨c, a, j⟩ _ ↦ s((c, Sum.inl a), (c, Sum.inr j))) ?_ ?_ ?_
    · rintro ⟨c, a, j⟩ _
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, disjointCompleteBipartite_adj_iff]
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨c₁, a₁, j₁⟩ _ ⟨c₂, a₂, j₂⟩ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, and_false, or_false] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
      rfl
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      obtain ⟨c, a, j, rfl⟩ := disjointCompleteBipartite_edge_decompose he
      exact ⟨(c, a, j), Finset.mem_univ _, rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Tightness construction 2 (`main.tex:565-573`): for every integer `k ≥ 1`, the graph of `k`
disjoint copies of `K_{k^2, k}` has no isolated vertices, optimal `1`-balanced replication factor
`1`, and a `1`-balanced `k`-edge partition with no adjustable edges where each vertex in `U^i`
appears in `k` parts, each vertex in `V^i` appears in `1` part, and the replication factor and
approximation ratio equal `(k^2 + 1) / (k + 1) ≥ k / 2`. -/
theorem disjointCompleteBipartite_tight_k {k : ℕ} (hk : 1 ≤ k) :
    let G := disjointCompleteBipartite k
    (∀ v, ∃ w, G.Adj v w) ∧
    EdgePartition.optimalRF G k 1 = 1 ∧
    ∃ P : EdgePartition G k,
      P.IsAlphaBalanced 1 ∧
      (∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) ∧
      (∀ (c : Fin k) (a : Fin (k ^ 2)), P.partCount (c, Sum.inl a) = k) ∧
      (∀ (c : Fin k) (j : Fin k), P.partCount (c, Sum.inr j) = 1) ∧
      P.replicationFactor = ((k : ℝ) ^ 2 + 1) / ((k : ℝ) + 1) ∧
      P.replicationFactor / EdgePartition.optimalRF G k 1 = ((k : ℝ) ^ 2 + 1) / ((k : ℝ) + 1) ∧
      (k : ℝ) / 2 ≤ P.replicationFactor / EdgePartition.optimalRF G k 1 := by
  classical
  intro G
  have hk_pos : 0 < k := hk
  have hk2_pos : 0 < k ^ 2 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  have : Nonempty (Fin k × (Fin (k ^ 2) ⊕ Fin k)) := ⟨(⟨0, hk_pos⟩, Sum.inr ⟨0, hk_pos⟩)⟩
  have hiso : ∀ v : Fin k × (Fin (k ^ 2) ⊕ Fin k), ∃ w, G.Adj v w := by
    rintro ⟨c, x⟩
    cases x with
    | inl a =>
      exact ⟨(c, Sum.inr ⟨0, hk_pos⟩),
        (disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    | inr j =>
      exact ⟨(c, Sum.inl ⟨0, hk2_pos⟩),
        (disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hthresh : EdgePartition.balanceThreshold G k 1 = k ^ 2 * k := by
    rw [EdgePartition.balanceThreshold_eq_ceil, disjointCompleteBipartite_edgeFinset_card k]
    have hval : (1 : ℝ) * (((k * (k ^ 2 * k) : ℕ) : ℝ)) / (k : ℝ) = ((k ^ 2 * k : ℕ) : ℝ) := by
      push_cast
      field_simp [hk_ne]
    rw [hval, Nat.ceil_natCast]
  -- Optimal partition: component c goes to part c.
  let P_opt : EdgePartition G k :=
    ⟨fun e ↦ Classical.choose (disjointCompleteBipartite_edge_decompose e.2)⟩
  have hP_opt_assign : ∀ (c : Fin k) (a : Fin (k ^ 2)) (j : Fin k),
      P_opt.assign ⟨s((c, Sum.inl a), (c, Sum.inr j)),
        (G.mem_edgeSet).mpr
          ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩ = c := by
    intro c a j
    have hspec := Classical.choose_spec (disjointCompleteBipartite_edge_decompose
      ((G.mem_edgeSet).mpr
        ((disjointCompleteBipartite_adj_iff k (c, Sum.inl a) (c, Sum.inr j)).mpr
          ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)))
    obtain ⟨a', j', heq⟩ := hspec
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Prod.mk.inj h1).1.symm
    · exact (Prod.mk.inj h1).1.symm
  have hP_opt_bal : P_opt.IsAlphaBalanced 1 := by
    rw [EdgePartition.isAlphaBalanced_iff, hthresh]
    intro c
    have hcard : (P_opt.partFinset c).card =
        (Finset.univ : Finset (Fin (k ^ 2) × Fin k)).card := by
      symm
      refine Finset.card_bij
        (fun ⟨a, j⟩ _ ↦ s((c, Sum.inl a), (c, Sum.inr j))) ?_ ?_ ?_
      · rintro ⟨a, j⟩ _
        rw [EdgePartition.mem_partFinset, EdgePartition.mem_part_iff]
        exact ⟨(G.mem_edgeSet).mpr
            ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩),
          hP_opt_assign c a j⟩
      · rintro ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, and_false, or_false] at heq
        rcases heq with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
        rfl
      · intro e he
        have he' := (P_opt.mem_partFinset).mp he
        obtain ⟨c₁, a, j, rfl⟩ := disjointCompleteBipartite_edge_decompose
          (P_opt.mem_edgeSet_of_mem_part he')
        have hc₁ : c₁ = c := (hP_opt_assign c₁ a j).symm.trans (P_opt.assign_eq_of_mem_part he')
        subst hc₁
        exact ⟨(a, j), Finset.mem_univ _, rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hP_opt_rf : P_opt.replicationFactor = 1 := by
    have hpc : ∀ v : Fin k × (Fin (k ^ 2) ⊕ Fin k), P_opt.partCount v = 1 := by
      rintro ⟨c, x⟩
      have hset : P_opt.partsOfVertex (c, x) = {c} := by
        ext c'
        rw [EdgePartition.mem_partsOfVertex, Finset.mem_singleton]
        constructor
        · intro h
          obtain ⟨e, he, hve⟩ := (P_opt.mem_partVerts_iff).mp h
          obtain ⟨c₁, a, j, rfl⟩ := disjointCompleteBipartite_edge_decompose
            (P_opt.mem_edgeSet_of_mem_part he)
          have hc₁ : c₁ = c' := (hP_opt_assign c₁ a j).symm.trans (P_opt.assign_eq_of_mem_part he)
          rw [Sym2.mem_iff] at hve
          rcases hve with h1 | h2
          · exact hc₁.symm.trans (congrArg Prod.fst h1).symm
          · exact hc₁.symm.trans (congrArg Prod.fst h2).symm
        · intro hc'
          subst hc'
          cases x with
          | inl a =>
            refine (P_opt.mem_partVerts_iff).mpr
              ⟨s((c', Sum.inl a), (c', Sum.inr ⟨0, hk_pos⟩)), ?_, Sym2.mem_mk_left _ _⟩
            exact (P_opt.mem_part_iff).mpr
              ⟨(G.mem_edgeSet).mpr
                  ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩),
                hP_opt_assign c' a ⟨0, hk_pos⟩⟩
          | inr j =>
            refine (P_opt.mem_partVerts_iff).mpr
              ⟨s((c', Sum.inl ⟨0, hk2_pos⟩), (c', Sum.inr j)), ?_, Sym2.mem_mk_right _ _⟩
            exact (P_opt.mem_part_iff).mpr
              ⟨(G.mem_edgeSet).mpr
                  ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩),
                hP_opt_assign c' ⟨0, hk2_pos⟩ j⟩
      rw [P_opt.partCount_eq_card, hset, Finset.card_singleton]
    rw [EdgePartition.replicationFactor_eq_div, P_opt.totalVertexCopies_eq_sum_partCount]
    simp only [hpc, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < (Fintype.card (Fin k × (Fin (k ^ 2) ⊕ Fin k)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact div_self (ne_of_gt hpos)
  have hopt : EdgePartition.optimalRF G k 1 = 1 := by
    apply le_antisymm
    · calc
        EdgePartition.optimalRF G k 1 ≤ P_opt.replicationFactor :=
          EdgePartition.optimalRF_le_replicationFactor hP_opt_bal
        _ = 1 := hP_opt_rf
    · exact EdgePartition.one_le_optimalRF_of_no_isolated hiso ⟨P_opt, hP_opt_bal⟩
  -- Tight partition: edge s((c, inl a), (c, inr j)) goes to part j.
  let P_tight : EdgePartition G k :=
    ⟨fun e ↦
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (disjointCompleteBipartite_edge_decompose e.2)))⟩
  have hP_tight_assign : ∀ (c : Fin k) (a : Fin (k ^ 2)) (j : Fin k),
      P_tight.assign ⟨s((c, Sum.inl a), (c, Sum.inr j)),
        (G.mem_edgeSet).mpr
          ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩ = j := by
    intro c a j
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (disjointCompleteBipartite_edge_decompose
        ((G.mem_edgeSet).mpr
          ((disjointCompleteBipartite_adj_iff k (c, Sum.inl a) (c, Sum.inr j)).mpr
            ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)))))
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (Sum.inr.inj (Prod.mk.inj h2).2).symm
    · exact absurd (Prod.mk.inj h1).2 (by simp)
  have hP_tight_bal : P_tight.IsAlphaBalanced 1 := by
    rw [EdgePartition.isAlphaBalanced_iff, hthresh]
    intro j
    have hcard : (P_tight.partFinset j).card =
        (Finset.univ : Finset (Fin k × Fin (k ^ 2))).card := by
      symm
      refine Finset.card_bij
        (fun ⟨c, a⟩ _ ↦ s((c, Sum.inl a), (c, Sum.inr j))) ?_ ?_ ?_
      · rintro ⟨c, a⟩ _
        rw [EdgePartition.mem_partFinset, EdgePartition.mem_part_iff]
        exact ⟨(G.mem_edgeSet).mpr
            ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩),
          hP_tight_assign c a j⟩
      · rintro ⟨c₁, a₁⟩ _ ⟨c₂, a₂⟩ _ heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
          reduceCtorEq, and_false, or_false] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, _⟩
        rfl
      · intro e he
        have he' := (P_tight.mem_partFinset).mp he
        obtain ⟨c, a, j₁, rfl⟩ := disjointCompleteBipartite_edge_decompose
          (P_tight.mem_edgeSet_of_mem_part he')
        have hj₁ : j₁ = j := (hP_tight_assign c a j₁).symm.trans (P_tight.assign_eq_of_mem_part he')
        subst hj₁
        exact ⟨(c, a), Finset.mem_univ _, rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hP_tight_inr : ∀ (c : Fin k) (j : Fin k),
      P_tight.partsOfVertex (c, Sum.inr j) = {j} := by
    intro c j
    ext j'
    rw [EdgePartition.mem_partsOfVertex, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨e, he, hve⟩ := (P_tight.mem_partVerts_iff).mp h
      obtain ⟨c₁, a₁, j₁, rfl⟩ := disjointCompleteBipartite_edge_decompose
        (P_tight.mem_edgeSet_of_mem_part he)
      have hj₁ : j₁ = j' :=
        (hP_tight_assign c₁ a₁ j₁).symm.trans (P_tight.assign_eq_of_mem_part he)
      rw [Sym2.mem_iff] at hve
      rcases hve with h1 | h2
      · simp at h1
      · have hjeq : j = j₁ := Sum.inr.inj (congrArg Prod.snd h2)
        exact hj₁.symm.trans hjeq.symm
    · intro hj'
      subst hj'
      refine (P_tight.mem_partVerts_iff).mpr
        ⟨s((c, Sum.inl ⟨0, hk2_pos⟩), (c, Sum.inr j')), ?_, Sym2.mem_mk_right _ _⟩
      exact (P_tight.mem_part_iff).mpr
        ⟨(G.mem_edgeSet).mpr
            ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩),
          hP_tight_assign c ⟨0, hk2_pos⟩ j'⟩
  have hP_tight_inl : ∀ (c : Fin k) (a : Fin (k ^ 2)),
      P_tight.partsOfVertex (c, Sum.inl a) = Finset.univ := by
    intro c a
    ext j
    simp only [EdgePartition.mem_partsOfVertex, Finset.mem_univ, iff_true]
    refine (P_tight.mem_partVerts_iff).mpr
      ⟨s((c, Sum.inl a), (c, Sum.inr j)), ?_, Sym2.mem_mk_left _ _⟩
    exact (P_tight.mem_part_iff).mpr
      ⟨(G.mem_edgeSet).mpr
          ((disjointCompleteBipartite_adj_iff k _ _).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩),
        hP_tight_assign c a j⟩
  have hP_tight_pc_inl : ∀ (c : Fin k) (a : Fin (k ^ 2)),
      P_tight.partCount (c, Sum.inl a) = k := by
    intro c a
    rw [P_tight.partCount_eq_card, hP_tight_inl, Finset.card_univ, Fintype.card_fin]
  have hP_tight_pc_inr : ∀ (c : Fin k) (j : Fin k),
      P_tight.partCount (c, Sum.inr j) = 1 := by
    intro c j
    rw [P_tight.partCount_eq_card, hP_tight_inr, Finset.card_singleton]
  have hP_tight_noAdj : ∀ e ∈ G.edgeSet, ¬ P_tight.IsAdjustable e := by
    intro e he hadj
    obtain ⟨c, a, j, rfl⟩ := disjointCompleteBipartite_edge_decompose he
    have he_mem : s((c, Sum.inl a), (c, Sum.inr j)) ∈ P_tight.part j :=
      (P_tight.mem_part_iff).mpr ⟨he, hP_tight_assign c a j⟩
    obtain ⟨j', hjne, hreach⟩ := (P_tight.isAdjustable_iff he_mem).mp hadj
    rw [EdgePartition.reachable_iff] at hreach
    have hj'_mem : j' ∈ P_tight.partsOfVertex (c, Sum.inr j) :=
      (P_tight.mem_partsOfVertex).mpr hreach.2
    rw [hP_tight_inr c j, Finset.mem_singleton] at hj'_mem
    exact hjne hj'_mem
  have hP_tight_rf : P_tight.replicationFactor = ((k : ℝ) ^ 2 + 1) / ((k : ℝ) + 1) := by
    rw [EdgePartition.replicationFactor_eq_div, P_tight.totalVertexCopies_eq_sum_partCount]
    have htot : ∑ v : Fin k × (Fin (k ^ 2) ⊕ Fin k), P_tight.partCount v =
        k * (k ^ 2 * k + k) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ c : Fin k,
          ∑ x : Fin (k ^ 2) ⊕ Fin k, P_tight.partCount (c, x) = k ^ 2 * k + k := by
        intro c
        rw [Fintype.sum_sum_type]
        simp [hP_tight_pc_inl, hP_tight_pc_inr]
      simp [hinner]
    rw [htot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk_ne, hk1_ne]
  have hhalf : (k : ℝ) / 2 ≤ ((k : ℝ) ^ 2 + 1) / ((k : ℝ) + 1) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hk1_pos]
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  refine ⟨hiso, hopt, P_tight, hP_tight_bal, hP_tight_noAdj, hP_tight_pc_inl, hP_tight_pc_inr,
    hP_tight_rf, ?_, ?_⟩
  · rw [hopt, div_one, hP_tight_rf]
  · rw [hopt, div_one, hP_tight_rf]
    exact hhalf

end TightnessBipartite

end Papers.arxiv_2012_09451
