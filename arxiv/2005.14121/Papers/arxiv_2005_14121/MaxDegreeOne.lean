module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Gaar, Daniel Krenn, "A
   characterization of graphs with regular distance-$2$ graphs", arXiv:2005.14121 (v6),
   https://arxiv.org/abs/2005.14121, DOI: https://doi.org/10.1016/j.dam.2022.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_14121.OneRegular

/-!
# Graphs with Maximum Metamour-Degree at Most $1$

Complete structural characterizations, complement and diameter criteria, exact unlabeled
enumerations, and boundary counterexamples for finite connected graphs in which every vertex has
at most one metamour, formalized under standard Lean axioms inside
`namespace Papers.arxiv_2005_14121`:

1. **Structural characterization of connected graphs with `maxMetamourDegree G ≤ 1` and `= 1`**:
   repaired characterization (`maxMetamourDegree_le_one_iff`) classifying connected graphs with
   every vertex having at most one metamour into $K_1$, $K_2$, $P_4$, and $K_n - \mu$ for $n \ge 3$
   and an edge matching $\mu$ of $K_n$; exact maximum-degree-$1$ characterization
   (`maxMetamourDegree_eq_one_iff`) requiring $\mu \ne \emptyset$; and explicit counterexample
   (`not_literal_thm_max1mm_top_three`) on $K_3$.
2. **Complement and diameter criteria for $n \ge 5$**: equivalence between `maxDegree ≤ 1` and
   edge-set matchings (`maxDegree_le_one_iff_exists_isMatchingSet`), repaired complement
   characterization (`forall_metamourDegree_le_one_iff_compl`), diameter-$2$-or-complete extension
   (`diam_eq_two_or_eq_top_of_forall_metamourDegree_le_one`,
   `forall_metamourDegree_le_one_iff_diam_and_maxDegree`), exact `maxDegree = 1` form
   (`maxMetamourDegree_eq_one_iff_compl`), and explicit counterexample
   (`not_literal_cor_max1mm_complement_top_five`) on $K_5$.
3. **Exact enumeration of unlabeled connected graphs with at most one metamour per vertex**:
   canonical $k$-edge matchings on `Fin n`, classification of `⊤.deleteEdges μ` up to graph
   isomorphism by matching size $0 \le k \le \lfloor n / 2 \rfloor$, base values
   $m_{\le 1}(0) = 0$, $m_{\le 1}(1) = 1$, $m_{\le 1}(2) = 1$, $m_{\le 1}(3) = 2$,
   $m_{\le 1}(4) = 4$, explicit bijection `unlabeledConnectedAtMostOneMetamourEquiv` and general
   formula $m_{\le 1}(n) = \lfloor n / 2 \rfloor + 1$ for $n \ge 5$
   (`countConnectedAtMostOneMetamour_of_five_le`), and small-value table verification for
   $1 \le n \le 10$ (`countConnectedAtMostOneMetamour_small`).

## Main declarations

- `Papers.arxiv_2005_14121.maxMetamourDegree_le_one_iff`,
  `Papers.arxiv_2005_14121.maxMetamourDegree_eq_one_iff`,
  `Papers.arxiv_2005_14121.not_literal_thm_max1mm_top_three`
- `Papers.arxiv_2005_14121.maxDegree_le_one_iff_exists_isMatchingSet`,
  `Papers.arxiv_2005_14121.forall_metamourDegree_le_one_iff_compl`,
  `Papers.arxiv_2005_14121.diam_eq_two_or_eq_top_of_forall_metamourDegree_le_one`,
  `Papers.arxiv_2005_14121.forall_metamourDegree_le_one_iff_diam_and_maxDegree`,
  `Papers.arxiv_2005_14121.maxMetamourDegree_eq_one_iff_compl`,
  `Papers.arxiv_2005_14121.not_literal_cor_max1mm_complement_top_five`
- `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_zero`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_one`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_two`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_three`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_four`,
  `Papers.arxiv_2005_14121.unlabeledConnectedAtMostOneMetamourEquiv`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_of_five_le`,
  `Papers.arxiv_2005_14121.countConnectedAtMostOneMetamour_small`

## Source correspondence

Sections 3.3 (`sec:results:at-most-1m`) and 8 (`sec:proofs:max-1mm`) of Gaar–Krenn
(`arXiv:2005.14121v6`): `thm:max1mm` (`maxMetamourDegree_le_one_iff`,
`maxMetamourDegree_eq_one_iff`), `cor:max1mm-complement`
(`maxDegree_le_one_iff_exists_isMatchingSet`, `forall_metamourDegree_le_one_iff_compl`,
`diam_eq_two_or_eq_top_of_forall_metamourDegree_le_one`,
`forall_metamourDegree_le_one_iff_diam_and_maxDegree`, `maxMetamourDegree_eq_one_iff_compl`),
and `cor:max1mm-counting` (`countConnectedAtMostOneMetamour_zero`,
`countConnectedAtMostOneMetamour_one`, `countConnectedAtMostOneMetamour_two`,
`countConnectedAtMostOneMetamour_three`, `countConnectedAtMostOneMetamour_four`,
`unlabeledConnectedAtMostOneMetamourEquiv`, `countConnectedAtMostOneMetamour_of_five_le`,
`countConnectedAtMostOneMetamour_small`).

## Formalization notes

In `arXiv:2005.14121v6`, `def:mm-degree` defines the maximum metamour-degree of $G$ as
$\max_{v \in V(G)} \deg_M(v)$, yet `thm:max1mm` phrases the condition "every vertex of $G$ has at
most one metamour" as "the maximum metamour-degree of $G$ is $1$", and `cor:max1mm-complement`
phrases the condition on the metamour graph / complement as "has maximum degree $1$" (explicitly
noting immediately below `cor:max1mm-complement` that this is meant to include the empty matching
$\mu = \emptyset$). Under the literal `= 1` reading, both biconditionals fail on complete graphs:
$K_1$, $K_2$, and $K_n - \emptyset = K_n$ ($n \ge 3$) satisfy the structural right-hand side of
`thm:max1mm` (`not_literal_thm_max1mm_top_three` for $n = 3$), and $K_5$ satisfies the left-hand
side of `cor:max1mm-complement` (`not_literal_cor_max1mm_complement_top_five`), while having
maximum metamour-degree (and metamour-graph maximum degree) equal to $0 \ne 1$. Both the intended
`≤ 1` theorems (`maxMetamourDegree_le_one_iff`, `forall_metamourDegree_le_one_iff_compl`) and the
exact `= 1` characterizations (`maxMetamourDegree_eq_one_iff`,
`maxMetamourDegree_eq_one_iff_compl`) are formalized below.
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Characterization of Connected Graphs with Maximum Metamour-Degree at Most $1$ -/

/-- On a nonempty `Fin n`, the complete graph `⊤` has maximum metamour-degree `0`. -/
theorem maxMetamourDegree_top_fin {n : ℕ} [NeZero n] :
    maxMetamourDegree (⊤ : SimpleGraph (Fin n)) = 0 :=
  isMetamourRegular_top.maxMetamourDegree_eq

/-- Characterization of finite connected graphs in which every vertex has metamour-degree at most
`1`: `maxMetamourDegree G ≤ 1` holds if and only if either `G` is isomorphic to $K_1$, $K_2$, or
$P_4$, or `3 ≤ Fintype.card V` and `G = (⊤ : SimpleGraph V).deleteEdges μ` for some matching `μ`
of `(⊤ : SimpleGraph V)`. -/
theorem maxMetamourDegree_le_one_iff [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    maxMetamourDegree G ≤ 1 ↔
      (Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1))) ∨
       Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∨
       Nonempty (G ≃g pathGraph 4)) ∨
      (3 ≤ Fintype.card V ∧
       ∃ μ : Set (Sym2 V), (⊤ : SimpleGraph V).IsMatchingSet μ ∧
         G = (⊤ : SimpleGraph V).deleteEdges μ) := by
  rw [maxMetamourDegree_le_iff]
  refine ⟨fun hle ↦ ?_, fun hcases v ↦ ?_⟩
  · have : Nonempty V := hconn.nonempty
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    by_cases hreg0 : IsMetamourRegular G 0
    · have htop : G = ⊤ := (isMetamourRegular_zero_iff_eq_top hconn).mp hreg0
      obtain ⟨φ⟩ := (isMetamourRegular_zero_iff hconn).mp hreg0
      rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ 3 ≤ Fintype.card V) with
        hc1 | hc2 | hc3
      · exact Or.inl (Or.inl ⟨φ.trans (Iso.completeGraph (finCongr hc1))⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨φ.trans (Iso.completeGraph (finCongr hc2))⟩))
      · exact Or.inr ⟨hc3, ∅, isMatchingSet_empty _, by rw [htop, deleteEdges_empty]⟩
    · by_cases hreg1 : IsMetamourRegular G 1
      · obtain ⟨hcard4, _, hp4 | ⟨μ, hμ, rfl⟩⟩ := (isMetamourRegular_one_iff hconn).mp hreg1
        · exact Or.inl (Or.inr (Or.inr hp4))
        · exact Or.inr ⟨by omega, μ, hμ.isMatchingSet, rfl⟩
      · rw [isMetamourRegular_iff] at hreg0 hreg1
        push Not at hreg0 hreg1
        obtain ⟨w₀, hw₀_ne0⟩ := hreg0
        obtain ⟨v₀, hv₀_ne1⟩ := hreg1
        have hv₀ : metamourDegree G v₀ = 0 := by have := hle v₀; omega
        have hw₀ : metamourDegree G w₀ = 1 := by have := hle w₀; omega
        obtain ⟨w₀', hw₀'_mm, _⟩ := metamourDegree_eq_one_iff.mp hw₀
        have hw₀' : metamourDegree G w₀' = 1 :=
          (metamourDegree_eq_one_of_isMetamour_of_forall_le_one hle hw₀'_mm).2
        have hvw₀ : v₀ ≠ w₀ := by rintro rfl; omega
        have hvw₀' : v₀ ≠ w₀' := by rintro rfl; omega
        have hw₀w₀' : w₀ ≠ w₀' := hw₀'_mm.ne
        have hcard3 : 3 ≤ Fintype.card V := by
          classical
          have h3 : ({v₀, w₀, w₀'} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · exact Finset.notMem_singleton.mpr hw₀w₀'
            · simp [hvw₀, hvw₀']
          have hle_u : ({v₀, w₀, w₀'} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          omega
        refine Or.inr ⟨hcard3, (metamourGraph G).edgeSet,
          isMatchingSet_metamourGraph_of_forall_le_one hle, ?_⟩
        ext x y
        rw [deleteEdges_adj, top_adj, mem_edgeSet, metamourGraph_adj]
        refine ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, fun hm ↦ hm.not_adj hadj⟩,
          fun ⟨hne, hnmm⟩ ↦ ?_⟩
        by_cases hx0 : metamourDegree G x = 0
        · exact adj_of_metamourDegree_eq_zero hconn hx0 hne
        · by_cases hy0 : metamourDegree G y = 0
          · exact (adj_of_metamourDegree_eq_zero hconn hy0 hne.symm).symm
          · have hvx : v₀ ≠ x := by rintro rfl; exact hx0 hv₀
            have hvy : v₀ ≠ y := by rintro rfl; exact hy0 hv₀
            have hadj_vx : G.Adj v₀ x := adj_of_metamourDegree_eq_zero hconn hv₀ hvx
            have hadj_vy : G.Adj v₀ y := adj_of_metamourDegree_eq_zero hconn hv₀ hvy
            exact by_contra fun hnadj ↦
              hnmm (isMetamour_iff.mpr ⟨hne, hnadj, v₀, hadj_vx.symm, hadj_vy⟩)
  · rcases hcases with (hφ | hφ | hφ) | ⟨hcard3, μ, hμ, rfl⟩
    · obtain ⟨φ⟩ := hφ
      have h0 := (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_top
      rw [h0.metamourDegree_eq v]; omega
    · obtain ⟨φ⟩ := hφ
      have h0 := (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_top
      rw [h0.metamourDegree_eq v]; omega
    · obtain ⟨φ⟩ := hφ
      have h1 := (iso_isMetamourRegular_iff φ).mpr isMetamourRegular_pathGraph_four
      rw [h1.metamourDegree_eq v]
    · exact metamourDegree_deleteEdges_top_le_one hcard3 hμ v

/-- Exact characterization of finite connected graphs whose maximum metamour-degree equals `1`:
`maxMetamourDegree G = 1` holds if and only if either `G` is isomorphic to $P_4$, or
`3 ≤ Fintype.card V` and `G = (⊤ : SimpleGraph V).deleteEdges μ` for some nonempty matching `μ`
of `(⊤ : SimpleGraph V)`. -/
theorem maxMetamourDegree_eq_one_iff [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    maxMetamourDegree G = 1 ↔
      Nonempty (G ≃g pathGraph 4) ∨
      (3 ≤ Fintype.card V ∧
       ∃ μ : Set (Sym2 V), μ.Nonempty ∧ (⊤ : SimpleGraph V).IsMatchingSet μ ∧
         G = (⊤ : SimpleGraph V).deleteEdges μ) := by
  have : Nonempty V := hconn.nonempty
  refine ⟨fun h1 ↦ ?_, fun hcases ↦ ?_⟩
  · have hle : maxMetamourDegree G ≤ 1 := h1.le
    rcases (maxMetamourDegree_le_one_iff hconn).mp hle with
      (hφ | hφ | hp4) | ⟨hcard3, μ, hμ, rfl⟩
    · obtain ⟨φ⟩ := hφ
      have h0 : maxMetamourDegree G = 0 :=
        (iso_maxMetamourDegree_eq φ).trans maxMetamourDegree_top_fin
      omega
    · obtain ⟨φ⟩ := hφ
      have h0 : maxMetamourDegree G = 0 :=
        (iso_maxMetamourDegree_eq φ).trans maxMetamourDegree_top_fin
      omega
    · exact Or.inl hp4
    · refine Or.inr ⟨hcard3, μ, Set.nonempty_iff_ne_empty.mpr fun hμ0 ↦ ?_, hμ, rfl⟩
      subst hμ0
      rw [deleteEdges_empty, isMetamourRegular_top.maxMetamourDegree_eq] at h1
      omega
  · rcases hcases with hφ | ⟨hcard3, μ, ⟨e, he⟩, hμ, rfl⟩
    · obtain ⟨φ⟩ := hφ
      exact ((iso_isMetamourRegular_iff φ).mpr
        isMetamourRegular_pathGraph_four).maxMetamourDegree_eq
    · have hle_all : ∀ u : V, metamourDegree ((⊤ : SimpleGraph V).deleteEdges μ) u ≤ 1 :=
        metamourDegree_deleteEdges_top_le_one hcard3 hμ
      have hle : maxMetamourDegree ((⊤ : SimpleGraph V).deleteEdges μ) ≤ 1 :=
        maxMetamourDegree_le_iff.mpr hle_all
      induction e using Sym2.ind with | _ u w =>
      have hmm : IsMetamour ((⊤ : SimpleGraph V).deleteEdges μ) u w :=
        (isMetamour_deleteEdges_top_iff hcard3 hμ).mpr he
      have hu1 : metamourDegree ((⊤ : SimpleGraph V).deleteEdges μ) u = 1 :=
        (metamourDegree_eq_one_of_isMetamour_of_forall_le_one hle_all hmm).1
      have hge : 1 ≤ maxMetamourDegree ((⊤ : SimpleGraph V).deleteEdges μ) :=
        hu1 ▸ metamourDegree_le_maxMetamourDegree _ u
      omega

/-- Counterexample to the literal `maxMetamourDegree G = 1` wording on $K_3$: the complete graph
`(⊤ : SimpleGraph (Fin 3))` is connected on `3` vertices and equals `⊤.deleteEdges ∅` for the
empty matching `∅`, yet its maximum metamour-degree is `0` rather than `1`. -/
theorem not_literal_thm_max1mm_top_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      3 ≤ Fintype.card (Fin 3) ∧
      (⊤ : SimpleGraph (Fin 3)).IsMatchingSet ∅ ∧
      (⊤ : SimpleGraph (Fin 3)) = (⊤ : SimpleGraph (Fin 3)).deleteEdges ∅ ∧
      maxMetamourDegree (⊤ : SimpleGraph (Fin 3)) = 0 ∧
      ¬(maxMetamourDegree (⊤ : SimpleGraph (Fin 3)) = 1 ↔
        (Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 1))) ∨
         Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 2))) ∨
         Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g pathGraph 4)) ∨
        (3 ≤ Fintype.card (Fin 3) ∧
         ∃ μ : Set (Sym2 (Fin 3)), (⊤ : SimpleGraph (Fin 3)).IsMatchingSet μ ∧
           (⊤ : SimpleGraph (Fin 3)) = (⊤ : SimpleGraph (Fin 3)).deleteEdges μ)) := by
  refine ⟨connected_top, by decide, isMatchingSet_empty _, deleteEdges_empty.symm,
    maxMetamourDegree_top_fin, fun hiff ↦ ?_⟩
  have h1 : maxMetamourDegree (⊤ : SimpleGraph (Fin 3)) = 1 :=
    hiff.mpr (Or.inr ⟨by decide, ∅, isMatchingSet_empty _, deleteEdges_empty.symm⟩)
  rw [maxMetamourDegree_top_fin] at h1
  omega

/-! ### 2. Complement and Diameter Characterizations for $n \ge 5$ -/

/-- A finite simple graph `H` has maximum degree at most `1` if and only if `H = fromEdgeSet μ`
for some matching set `μ` of `(⊤ : SimpleGraph V)`. -/
theorem maxDegree_le_one_iff_exists_isMatchingSet [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] :
    H.maxDegree ≤ 1 ↔
      ∃ μ : Set (Sym2 V), (⊤ : SimpleGraph V).IsMatchingSet μ ∧ H = fromEdgeSet μ := by
  classical
  refine ⟨fun hmax ↦ ⟨H.edgeSet,
    isMatchingSet_iff_unique_endpoint.mpr ⟨edgeSet_mono le_top, fun v u w hu hw ↦ ?_⟩,
    (fromEdgeSet_edgeSet (G := H)).symm⟩, ?_⟩
  · rw [mem_edgeSet] at hu hw
    have hcard : (H.neighborFinset v).card ≤ 1 :=
      (H.degree_le_maxDegree v).trans hmax
    exact Finset.card_le_one.mp hcard
      u ((H.mem_neighborFinset v u).mpr hu) w ((H.mem_neighborFinset v w).mpr hw)
  · rintro ⟨μ, hμ, hH⟩
    refine H.maxDegree_le_of_forall_degree_le 1 fun v ↦ Finset.card_le_one.mpr fun u hu w hw ↦ ?_
    rw [mem_neighborFinset, hH, fromEdgeSet_adj] at hu hw
    exact (isMatchingSet_iff_unique_endpoint.mp hμ).2 hu.1 hw.1

private lemma exists_matching_of_forall_le_one_of_five_le [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) (hle : ∀ v : V, metamourDegree G v ≤ 1) :
    ∃ μ : Set (Sym2 V), (⊤ : SimpleGraph V).IsMatchingSet μ ∧
      G = (⊤ : SimpleGraph V).deleteEdges μ := by
  rcases (maxMetamourDegree_le_one_iff hconn).mp (maxMetamourDegree_le_iff.mpr hle) with
    (hφ | hφ | hφ) | ⟨_, μ, hμ, hG⟩
  · obtain ⟨φ⟩ := hφ
    have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 1); omega
  · obtain ⟨φ⟩ := hφ
    have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 2); omega
  · obtain ⟨φ⟩ := hφ
    have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4); omega
  · exact ⟨μ, hμ, hG⟩

/-- On at least `5` vertices, a connected graph `G` has every vertex of metamour-degree at most `1`
if and only if its metamour graph equals its complement and has maximum degree at most `1`. -/
theorem forall_metamourDegree_le_one_iff_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 5 ≤ Fintype.card V) :
    (∀ v : V, metamourDegree G v ≤ 1) ↔
      metamourGraph G = Gᶜ ∧ (metamourGraph G).maxDegree ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, hmax⟩ v ↦ ?_⟩
  · obtain ⟨μ, hμ, rfl⟩ := exists_matching_of_forall_le_one_of_five_le hconn hn hle
    refine ⟨(metamourGraph_deleteEdges_top (by omega) hμ).trans (compl_deleteEdges_top μ).symm, ?_⟩
    rw [← maxMetamourDegree_eq_maxDegree]
    exact maxMetamourDegree_le_iff.mpr hle
  · rw [metamourDegree_eq_degree]
    exact ((metamourGraph G).degree_le_maxDegree v).trans hmax

/-- On at least `5` vertices, a connected graph `G` has every vertex of metamour-degree at most `1`
if and only if its complement `Gᶜ` has maximum degree at most `1`. -/
theorem forall_metamourDegree_le_one_iff_compl_maxDegree_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 5 ≤ Fintype.card V) :
    (∀ v : V, metamourDegree G v ≤ 1) ↔ Gᶜ.maxDegree ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hmax ↦ ?_⟩
  · obtain ⟨hMc, _⟩ := (forall_metamourDegree_le_one_iff_compl hconn hn).mp hle
    refine Gᶜ.maxDegree_le_of_forall_degree_le 1 fun v ↦ ?_
    rw [← ncard_neighborSet, ← hMc, ← metamourDegree_def]
    exact hle v
  · obtain ⟨μ, hμ, hcompl⟩ := maxDegree_le_one_iff_exists_isMatchingSet.mp hmax
    have hG : G = (⊤ : SimpleGraph V).deleteEdges μ := by
      rw [← compl_compl G, hcompl, ← compl_deleteEdges_top μ, compl_compl]
    rw [hG]
    exact metamourDegree_deleteEdges_top_le_one (by omega) hμ

/-- On at least `5` vertices, any connected graph `G` in which every vertex has metamour-degree at
most `1` either has diameter `2` or is the complete graph `⊤`. -/
theorem diam_eq_two_or_eq_top_of_forall_metamourDegree_le_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 5 ≤ Fintype.card V)
    (hle : ∀ v : V, metamourDegree G v ≤ 1) :
    G.diam = 2 ∨ G = ⊤ := by
  classical
  have hMc : metamourGraph G = Gᶜ := ((forall_metamourDegree_le_one_iff_compl hconn hn).mp hle).1
  exact (metamourGraph_eq_compl_iff_diam_or_eq_top hconn).mp hMc

/-- Diameter extension of the complement criterion: on at least `5` vertices, a connected graph `G`
has every vertex of metamour-degree at most `1` if and only if `G` has diameter `2` or `G = ⊤`,
and `metamourGraph G` has maximum degree at most `1`. -/
theorem forall_metamourDegree_le_one_iff_diam_and_maxDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 5 ≤ Fintype.card V) :
    (∀ v : V, metamourDegree G v ≤ 1) ↔
      (G.diam = 2 ∨ G = ⊤) ∧ (metamourGraph G).maxDegree ≤ 1 := by
  rw [forall_metamourDegree_le_one_iff_compl hconn hn,
    metamourGraph_eq_compl_iff_diam_or_eq_top hconn]

/-- Exact maximum-degree-`1` complement characterization: on at least `5` vertices, a connected
graph `G` satisfies `maxMetamourDegree G = 1` if and only if its metamour graph equals its
complement and has maximum degree `1`. -/
theorem maxMetamourDegree_eq_one_iff_compl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 5 ≤ Fintype.card V) :
    maxMetamourDegree G = 1 ↔
      metamourGraph G = Gᶜ ∧ (metamourGraph G).maxDegree = 1 := by
  refine ⟨fun h1 ↦ ?_, fun ⟨_, hmax⟩ ↦ by rw [maxMetamourDegree_eq_maxDegree, hmax]⟩
  have hle : ∀ v : V, metamourDegree G v ≤ 1 := maxMetamourDegree_le_iff.mp h1.le
  refine ⟨((forall_metamourDegree_le_one_iff_compl hconn hn).mp hle).1, ?_⟩
  rw [← maxMetamourDegree_eq_maxDegree, h1]

/-- Counterexample to the literal `maxDegree = 1` wording in the complement criterion on $K_5$:
the complete graph `(⊤ : SimpleGraph (Fin 5))` is connected on `5` vertices and every vertex has
metamour-degree at most `1`, yet `(metamourGraph ⊤).maxDegree` equals `0` rather than `1`. -/
theorem not_literal_cor_max1mm_complement_top_five :
    (⊤ : SimpleGraph (Fin 5)).Connected ∧
      5 ≤ Fintype.card (Fin 5) ∧
      (∀ v : Fin 5, metamourDegree (⊤ : SimpleGraph (Fin 5)) v ≤ 1) ∧
      (metamourGraph (⊤ : SimpleGraph (Fin 5))).maxDegree = 0 ∧
      ¬((∀ v : Fin 5, metamourDegree (⊤ : SimpleGraph (Fin 5)) v ≤ 1) ↔
        metamourGraph (⊤ : SimpleGraph (Fin 5)) = (⊤ : SimpleGraph (Fin 5))ᶜ ∧
          (metamourGraph (⊤ : SimpleGraph (Fin 5))).maxDegree = 1) := by
  have hle : ∀ v : Fin 5, metamourDegree (⊤ : SimpleGraph (Fin 5)) v ≤ 1 := fun v ↦ by
    rw [isMetamourRegular_top.metamourDegree_eq v]; omega
  have hmax0 : (metamourGraph (⊤ : SimpleGraph (Fin 5))).maxDegree = 0 := by
    rw [← maxMetamourDegree_eq_maxDegree]; exact maxMetamourDegree_top_fin
  refine ⟨connected_top, by decide, hle, hmax0, fun hiff ↦ ?_⟩
  have h1 : (metamourGraph (⊤ : SimpleGraph (Fin 5))).maxDegree = 1 := (hiff.mp hle).2
  rw [hmax0] at h1
  omega

/-! ### 3. Enumeration of Unlabeled Connected Graphs with at Most One Metamour -/

private lemma edgeSet_fromEdgeSet_of_isMatchingSet {G : SimpleGraph V} {μ : Set (Sym2 V)}
    (hμ : G.IsMatchingSet μ) : (fromEdgeSet μ).edgeSet = μ := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeSet, fromEdgeSet_adj]
  exact ⟨And.left, fun h ↦ ⟨h, ne_of_mem_of_isMatchingSet hμ h⟩⟩

private def isoCompl {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    change Hᶜ.Adj (φ a) (φ b) ↔ Gᶜ.Adj a b
    rw [compl_adj, compl_adj, φ.injective.ne_iff, φ.map_adj_iff]

private lemma card_matching_eq_of_iso_deleteEdges {μ₁ : Set (Sym2 V)} {μ₂ : Set (Sym2 W)}
    (h₁ : (⊤ : SimpleGraph V).IsMatchingSet μ₁)
    (h₂ : (⊤ : SimpleGraph W).IsMatchingSet μ₂)
    (φ : (⊤ : SimpleGraph V).deleteEdges μ₁ ≃g (⊤ : SimpleGraph W).deleteEdges μ₂) :
    Nat.card μ₁ = Nat.card μ₂ := by
  have ψ : fromEdgeSet μ₁ ≃g fromEdgeSet μ₂ := by
    rw [← compl_deleteEdges_top μ₁, ← compl_deleteEdges_top μ₂]
    exact isoCompl φ
  have hcard : Nat.card (fromEdgeSet μ₁).edgeSet = Nat.card (fromEdgeSet μ₂).edgeSet :=
    Nat.card_congr ψ.mapEdgeSet
  rwa [edgeSet_fromEdgeSet_of_isMatchingSet h₁, edgeSet_fromEdgeSet_of_isMatchingSet h₂] at hcard

private def standardMatching (n k : ℕ) : Set (Sym2 (Fin n)) :=
  {e : Sym2 (Fin n) | ∃ (i : ℕ) (hi : 2 * i + 1 < n), i < k ∧
    e = s(⟨2 * i, by omega⟩, ⟨2 * i + 1, hi⟩)}

private lemma isMatchingSet_standardMatching (n k : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsMatchingSet (standardMatching n k) := by
  rw [isMatchingSet_iff_unique_endpoint]
  refine ⟨?_, fun v u w hu hw ↦ ?_⟩
  · rintro _ ⟨i, hi, _, rfl⟩
    rw [mem_edgeSet, top_adj]
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  · obtain ⟨i, hi, _, hui⟩ := hu
    obtain ⟨j, hj, _, hwj⟩ := hw
    have h1 := Sym2.eq_iff.mp hui
    have h2 := Sym2.eq_iff.mp hwj
    apply Fin.ext
    rcases h1 with ⟨hv1, hu1⟩ | ⟨hv1, hu1⟩ <;> rcases h2 with ⟨hv2, hw2⟩ | ⟨hv2, hw2⟩
    · have := congrArg Fin.val hv1; have := congrArg Fin.val hu1
      have := congrArg Fin.val hv2; have := congrArg Fin.val hw2
      simp only at *; omega
    · have := congrArg Fin.val hv1; have := congrArg Fin.val hv2
      simp only at *; omega
    · have := congrArg Fin.val hv1; have := congrArg Fin.val hv2
      simp only at *; omega
    · have := congrArg Fin.val hv1; have := congrArg Fin.val hu1
      have := congrArg Fin.val hv2; have := congrArg Fin.val hw2
      simp only at *; omega

private lemma natCard_standardMatching {n k : ℕ} (hk : 2 * k ≤ n) :
    Nat.card (standardMatching n k) = k := by
  let f : Fin k → standardMatching n k := fun x ↦
    ⟨s(⟨2 * x.1, by omega⟩, ⟨2 * x.1 + 1, by omega⟩), ⟨x.1, by omega, x.2, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro x y heq
    have hs : s((⟨2 * x.1, by omega⟩ : Fin n), ⟨2 * x.1 + 1, by omega⟩) =
        s(⟨2 * y.1, by omega⟩, ⟨2 * y.1 + 1, by omega⟩) := congrArg Subtype.val heq
    apply Fin.ext
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hval := congrArg Fin.val h1; simp only at hval; omega
    · have hval := congrArg Fin.val h1; simp only at hval; omega
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, i, hi_n, hi_k, rfl⟩
    exact ⟨⟨i, hi_k⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm).trans (Nat.card_fin k)

private lemma matching_support_fibers [Finite V] {μ : Set (Sym2 V)}
    (hμ : (⊤ : SimpleGraph V).IsMatchingSet μ) :
    ∃ (π : {v : V // ∃ w : V, s(v, w) ∈ μ} → μ),
      (∀ e : μ, Nat.card {x : {v : V // ∃ w : V, s(v, w) ∈ μ} // π x = e} = 2) ∧
      (∀ x y : {v : V // ∃ w : V, s(v, w) ∈ μ}, x ≠ y → (s(x.1, y.1) ∈ μ ↔ π x = π y)) := by
  classical
  let S := {v : V // ∃ w : V, s(v, w) ∈ μ}
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype S := Fintype.ofFinite S
  have huniq := (isMatchingSet_iff_unique_endpoint.mp hμ).2
  let f : S → V := fun x ↦ x.2.choose
  have hf_mem : ∀ x : S, s(x.1, f x) ∈ μ := fun x ↦ x.2.choose_spec
  have hf_eq : ∀ {x : S} {w : V}, s(x.1, w) ∈ μ → w = f x :=
    fun {x w} h ↦ huniq h (hf_mem x)
  let π : S → μ := fun x ↦ ⟨s(x.1, f x), hf_mem x⟩
  have hiff : ∀ x y : S, x ≠ y → (s(x.1, y.1) ∈ μ ↔ π x = π y) := by
    intro x y hxy
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hy : y.1 = f x := hf_eq h
      have hx : x.1 = f y := hf_eq (by rwa [Sym2.eq_swap])
      refine Subtype.ext ?_
      change s(x.1, f x) = s(y.1, f y)
      rw [← hy, ← hx, Sym2.eq_swap]
    · have hs : s(x.1, f x) = s(y.1, f y) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, hfx⟩
      · exact False.elim (hxy (Subtype.ext h1))
      · rw [← hfx]; exact hf_mem x
  have hfib : ∀ e : μ, Nat.card {x : S // π x = e} = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := ne_of_mem_of_isMatchingSet hμ he
    let xa : S := ⟨a, b, he⟩
    let xb : S := ⟨b, a, by rwa [Sym2.eq_swap]⟩
    have hxab : xa ≠ xb := fun h ↦ hab (congrArg Subtype.val h)
    have hfb : b = f xa := hf_eq he
    have hfa : a = f xb := hf_eq (by rwa [Sym2.eq_swap])
    have hmem_iff : ∀ x : S, x ∈ ({xa, xb} : Finset S) ↔ π x = ⟨s(a, b), he⟩ := by
      intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, π]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (rfl | rfl)
        · rw [← hfb]
        · change s(b, f xb) = s(a, b); rw [← hfa, Sym2.eq_swap]
      · rcases Sym2.eq_iff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext h1)
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ({xa, xb} : Finset S) hmem_iff,
      Finset.card_pair hxab]
  exact ⟨π, hfib, hiff⟩

private lemma two_mul_natCard_le_and_iso_of_isMatchingSet [Fintype V] [Fintype W]
    {μ₁ : Set (Sym2 V)} {μ₂ : Set (Sym2 W)}
    (h₁ : (⊤ : SimpleGraph V).IsMatchingSet μ₁)
    (h₂ : (⊤ : SimpleGraph W).IsMatchingSet μ₂) :
    2 * Nat.card μ₁ ≤ Fintype.card V ∧
      (Fintype.card V = Fintype.card W → Nat.card μ₁ = Nat.card μ₂ →
        Nonempty ((⊤ : SimpleGraph V).deleteEdges μ₁ ≃g (⊤ : SimpleGraph W).deleteEdges μ₂)) := by
  classical
  let P₁ : V → Prop := fun v ↦ ∃ w : V, s(v, w) ∈ μ₁
  let P₂ : W → Prop := fun w ↦ ∃ u : W, s(w, u) ∈ μ₂
  obtain ⟨π₁, hfib₁, hiff₁⟩ := matching_support_fibers h₁
  obtain ⟨π₂, hfib₂, hiff₂⟩ := matching_support_fibers h₂
  have hcS₁ : Nat.card {v : V // P₁ v} = 2 * Nat.card μ₁ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π₁), Nat.card_sigma]
    simp_rw [hfib₁]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
  have hcS₂ : Nat.card {w : W // P₂ w} = 2 * Nat.card μ₂ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π₂), Nat.card_sigma]
    simp_rw [hfib₂]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
  have hsum₁ : Fintype.card V = Nat.card {v : V // P₁ v} + Nat.card {v : V // ¬P₁ v} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P₁).symm
  have hsum₂ : Fintype.card W = Nat.card {w : W // P₂ w} + Nat.card {w : W // ¬P₂ w} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P₂).symm
  refine ⟨by omega, fun hcard hcard_μ ↦ ?_⟩
  let eE : μ₁ ≃ μ₂ := Fintype.equivOfCardEq (by
    simp_rw [← Nat.card_eq_fintype_card]; exact hcard_μ)
  let eFib : ∀ e : μ₁, {x : {v : V // P₁ v} // π₁ x = e} ≃
      {y : {w : W // P₂ w} // π₂ y = eE e} := fun e ↦
    Fintype.equivOfCardEq (by
      simp_rw [← Nat.card_eq_fintype_card]; exact (hfib₁ e).trans (hfib₂ (eE e)).symm)
  let eS : {v : V // P₁ v} ≃ {w : W // P₂ w} :=
    (Equiv.sigmaFiberEquiv π₁).symm.trans
      ((Equiv.sigmaCongr eE eFib).trans (Equiv.sigmaFiberEquiv π₂))
  have hπ : ∀ x : {v : V // P₁ v}, π₂ (eS x) = eE (π₁ x) :=
    fun x ↦ (eFib (π₁ x) ⟨x, rfl⟩).2
  let eU : {v : V // ¬P₁ v} ≃ {w : W // ¬P₂ w} :=
    Fintype.equivOfCardEq (by
      simp_rw [← Nat.card_eq_fintype_card]; omega)
  let eVW : V ≃ W :=
    (Equiv.sumCompl P₁).symm.trans ((Equiv.sumCongr eS eU).trans (Equiv.sumCompl P₂))
  refine ⟨{
    toEquiv := eVW
    map_rel_iff' := fun {a b} ↦ by
      rw [deleteEdges_adj, deleteEdges_adj, top_adj, top_adj, eVW.injective.ne_iff]
      refine and_congr_right fun hab ↦ not_congr ?_
      by_cases ha : P₁ a <;> by_cases hb : P₁ b
      · have hea : eVW a = (eS ⟨a, ha⟩).1 := by simp [eVW, ha]
        have heb : eVW b = (eS ⟨b, hb⟩).1 := by simp [eVW, hb]
        have hne_sub : (⟨a, ha⟩ : {v : V // P₁ v}) ≠ ⟨b, hb⟩ :=
          fun h ↦ hab (congrArg Subtype.val h)
        rw [hea, heb, hiff₂ _ _ (eS.injective.ne hne_sub), hiff₁ _ _ hne_sub, hπ, hπ,
          eE.apply_eq_iff_eq]
      · have heb : eVW b = (eU ⟨b, hb⟩).1 := by simp [eVW, hb]
        have hnb₂ : ¬P₂ (eVW b) := by rw [heb]; exact (eU ⟨b, hb⟩).2
        exact ⟨fun hμ₂_ab ↦ False.elim (hnb₂ ⟨eVW a, by rwa [Sym2.eq_swap]⟩),
          fun hμ₁_ab ↦ False.elim (hb ⟨a, by rwa [Sym2.eq_swap]⟩)⟩
      · have hea : eVW a = (eU ⟨a, ha⟩).1 := by simp [eVW, ha]
        have hna₂ : ¬P₂ (eVW a) := by rw [hea]; exact (eU ⟨a, ha⟩).2
        exact ⟨fun hμ₂_ab ↦ False.elim (hna₂ ⟨eVW b, hμ₂_ab⟩),
          fun hμ₁_ab ↦ False.elim (ha ⟨b, hμ₁_ab⟩)⟩
      · have hea : eVW a = (eU ⟨a, ha⟩).1 := by simp [eVW, ha]
        have hna₂ : ¬P₂ (eVW a) := by rw [hea]; exact (eU ⟨a, ha⟩).2
        exact ⟨fun hμ₂_ab ↦ False.elim (hna₂ ⟨eVW b, hμ₂_ab⟩),
          fun hμ₁_ab ↦ False.elim (ha ⟨b, hμ₁_ab⟩)⟩ }⟩

private lemma not_nonempty_iso_pathGraph_four_deleteEdges_matching {μ : Set (Sym2 V)}
    (hμ : (⊤ : SimpleGraph V).IsMatchingSet μ) :
    ¬Nonempty ((⊤ : SimpleGraph V).deleteEdges μ ≃g pathGraph 4) := by
  rintro ⟨φ⟩
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin 4) φ.toEquiv.symm
  have hcard : Fintype.card V = 4 := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4)
  let x : V := φ.symm 0
  let y : V := if h : ∃ w : V, s(x, w) ∈ μ then h.choose else x
  have hnot_μ : ∀ z : V, z ≠ y → s(x, z) ∉ μ := fun z hzy hz ↦ by
    have hex : ∃ w : V, s(x, w) ∈ μ := ⟨z, hz⟩
    have hy : y = hex.choose := by simp only [y, hex, ↓reduceDIte]
    exact hzy ((isMatchingSet_iff_unique_endpoint.mp hμ).2 hz (hy ▸ hex.choose_spec))
  have hlt₁ : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({x, y} : Finset V).card ≤ 2 := Finset.card_insert_le x {y}
    rw [Finset.card_univ, hcard]; omega
  obtain ⟨z₁, _, hz₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt₁
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁
  obtain ⟨hz₁x, hz₁y⟩ := hz₁
  have hlt₂ : ({x, y, z₁} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({x, y, z₁} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le x {y, z₁}).trans (Nat.succ_le_succ (Finset.card_insert_le y {z₁}))
    rw [Finset.card_univ, hcard]; omega
  obtain ⟨z₂, _, hz₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt₂
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₂
  obtain ⟨hz₂x, hz₂y, hz₂z₁⟩ := hz₂
  have hadj₁ : ((⊤ : SimpleGraph V).deleteEdges μ).Adj x z₁ :=
    deleteEdges_adj.mpr ⟨by simp [Ne.symm hz₁x], hnot_μ z₁ hz₁y⟩
  have hadj₂ : ((⊤ : SimpleGraph V).deleteEdges μ).Adj x z₂ :=
    deleteEdges_adj.mpr ⟨by simp [Ne.symm hz₂x], hnot_μ z₂ hz₂y⟩
  have hp₁ : (pathGraph 4).Adj 0 (φ z₁) := by
    have := φ.map_adj_iff.mpr hadj₁; rwa [φ.apply_symm_apply] at this
  have hp₂ : (pathGraph 4).Adj 0 (φ z₂) := by
    have := φ.map_adj_iff.mpr hadj₂; rwa [φ.apply_symm_apply] at this
  have h0 : ∀ i : Fin 4, (pathGraph 4).Adj 0 i → i = 1 := by decide
  exact hz₂z₁ (φ.injective ((h0 _ hp₂).trans (h0 _ hp₁).symm))

private noncomputable def standardMatchingClass {n : ℕ} (hn : 3 ≤ n) (k : Fin (n / 2 + 1)) :
    {g : UnlabeledGraph n // g.Connected ∧ g.AtMostOneMetamour} :=
  ⟨Quotient.mk (isoSetoid (Fin n)) ((⊤ : SimpleGraph (Fin n)).deleteEdges (standardMatching n k.1)),
    ⟨(UnlabeledGraph.connected_mk _).mpr
       (connected_deleteEdges_top_of_three_le (by rw [Fintype.card_fin]; exact hn)
         (isMatchingSet_standardMatching n k.1)),
     (UnlabeledGraph.atMostOneMetamour_mk _).mpr
       (metamourDegree_deleteEdges_top_le_one (by rw [Fintype.card_fin]; exact hn)
         (isMatchingSet_standardMatching n k.1))⟩⟩

private lemma standardMatchingClass_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (standardMatchingClass hn) := by
  intro k₁ k₂ heq
  have hmk := congrArg Subtype.val heq
  obtain ⟨φ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp hmk
  have hc := card_matching_eq_of_iso_deleteEdges
    (isMatchingSet_standardMatching n k₁.1) (isMatchingSet_standardMatching n k₂.1) φ
  have hk₁ : 2 * k₁.1 ≤ n := by omega
  have hk₂ : 2 * k₂.1 ≤ n := by omega
  rw [natCard_standardMatching hk₁, natCard_standardMatching hk₂] at hc
  exact Fin.ext hc

private lemma exists_standardMatchingClass_of_deleteEdges {n : ℕ} (hn : 3 ≤ n)
    {μ : Set (Sym2 (Fin n))} (hμ : (⊤ : SimpleGraph (Fin n)).IsMatchingSet μ) :
    ∃ k : Fin (n / 2 + 1),
      (⟨Quotient.mk (isoSetoid (Fin n)) ((⊤ : SimpleGraph (Fin n)).deleteEdges μ),
        ⟨(UnlabeledGraph.connected_mk _).mpr
           (connected_deleteEdges_top_of_three_le (by rw [Fintype.card_fin]; exact hn) hμ),
         (UnlabeledGraph.atMostOneMetamour_mk _).mpr
           (metamourDegree_deleteEdges_top_le_one (by rw [Fintype.card_fin]; exact hn) hμ)⟩⟩ :
        {g : UnlabeledGraph n // g.Connected ∧ g.AtMostOneMetamour}) =
        standardMatchingClass hn k := by
  let k₀ : ℕ := Nat.card μ
  have hk₀_le : 2 * k₀ ≤ n := by
    have h2 := (two_mul_natCard_le_and_iso_of_isMatchingSet hμ hμ).1
    rwa [Fintype.card_fin] at h2
  let k : Fin (n / 2 + 1) := ⟨k₀, by omega⟩
  refine ⟨k, Subtype.ext (UnlabeledGraph.mk_eq_mk_iff.mpr ?_)⟩
  exact (two_mul_natCard_le_and_iso_of_isMatchingSet hμ (isMatchingSet_standardMatching n k₀)).2
    rfl (natCard_standardMatching hk₀_le).symm

private noncomputable def finEquivAtMostOneOfThreeLeNeFour {n : ℕ} (hn : 3 ≤ n) (hne4 : n ≠ 4) :
    Fin (n / 2 + 1) ≃ {g : UnlabeledGraph n // g.Connected ∧ g.AtMostOneMetamour} :=
  Equiv.ofBijective (standardMatchingClass hn) ⟨standardMatchingClass_injective hn, by
    rintro ⟨g, hgc, hgm⟩
    refine Quotient.inductionOn g (fun G hGc hGm ↦ ?_) hgc hgm
    rw [UnlabeledGraph.connected_mk] at hGc
    rw [UnlabeledGraph.atMostOneMetamour_mk] at hGm
    rcases (maxMetamourDegree_le_one_iff hGc).mp (maxMetamourDegree_le_iff.mpr hGm) with
      (hφ | hφ | hφ) | ⟨_, μ, hμ, rfl⟩
    · obtain ⟨φ⟩ := hφ
      have hc := (Fintype.card_fin n).symm.trans
        ((Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 1))
      omega
    · obtain ⟨φ⟩ := hφ
      have hc := (Fintype.card_fin n).symm.trans
        ((Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 2))
      omega
    · obtain ⟨φ⟩ := hφ
      have hc := (Fintype.card_fin n).symm.trans
        ((Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4))
      exact False.elim (hne4 hc)
    · obtain ⟨k, hk⟩ := exists_standardMatchingClass_of_deleteEdges hn hμ
      exact ⟨k, hk.symm⟩⟩

/-- There are no connected graphs on `0` vertices with metamour-degree at most `1`. -/
@[simp] theorem countConnectedAtMostOneMetamour_zero :
    countConnectedAtMostOneMetamour 0 = 0 := by
  rw [countConnectedAtMostOneMetamour_def]
  have : IsEmpty {g : UnlabeledGraph 0 // g.Connected ∧ g.AtMostOneMetamour} :=
    ⟨fun ⟨g, hg, _⟩ ↦ Quotient.inductionOn g
      (fun G hG ↦ Fin.elim0 ((UnlabeledGraph.connected_mk G).mp hG).nonempty.some) hg⟩
  simp

/-- On `1` vertex, there is `1` unlabeled connected graph with metamour-degree at most `1`
($K_1$). -/
@[simp] theorem countConnectedAtMostOneMetamour_one :
    countConnectedAtMostOneMetamour 1 = 1 := by
  rw [countConnectedAtMostOneMetamour_def]
  let g₀ : {g : UnlabeledGraph 1 // g.Connected ∧ g.AtMostOneMetamour} :=
    ⟨Quotient.mk (isoSetoid (Fin 1)) ⊤,
      ⟨(UnlabeledGraph.connected_mk _).mpr connected_top,
       (UnlabeledGraph.atMostOneMetamour_mk _).mpr fun v ↦ by
         rw [isMetamourRegular_top.metamourDegree_eq v]; omega⟩⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨g₀, fun ⟨g, hgc, hgm⟩ ↦ Subtype.ext ?_⟩
  change g = Quotient.mk (isoSetoid (Fin 1)) ⊤
  refine Quotient.inductionOn g (fun G _ _ ↦ ?_) hgc hgm
  have : Subsingleton (SimpleGraph (Fin 1)) := SimpleGraph.subsingleton_iff.mpr inferInstance
  rw [Subsingleton.elim G ⊤]

/-- On `2` vertices, there is `1` unlabeled connected graph with metamour-degree at most `1`
($K_2$). -/
@[simp] theorem countConnectedAtMostOneMetamour_two :
    countConnectedAtMostOneMetamour 2 = 1 := by
  rw [countConnectedAtMostOneMetamour_def]
  let g₀ : {g : UnlabeledGraph 2 // g.Connected ∧ g.AtMostOneMetamour} :=
    ⟨Quotient.mk (isoSetoid (Fin 2)) ⊤,
      ⟨(UnlabeledGraph.connected_mk _).mpr connected_top,
       (UnlabeledGraph.atMostOneMetamour_mk _).mpr fun v ↦ by
         rw [isMetamourRegular_top.metamourDegree_eq v]; omega⟩⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨g₀, fun ⟨g, hgc, hgm⟩ ↦ Subtype.ext ?_⟩
  change g = Quotient.mk (isoSetoid (Fin 2)) ⊤
  refine Quotient.inductionOn g (fun G hGc hGm ↦ ?_) hgc hgm
  rw [UnlabeledGraph.connected_mk] at hGc
  rw [UnlabeledGraph.atMostOneMetamour_mk] at hGm
  rcases (maxMetamourDegree_le_one_iff hGc).mp (maxMetamourDegree_le_iff.mpr hGm) with
    (hφ | hφ | hφ) | ⟨hc3, _⟩
  · obtain ⟨φ⟩ := hφ
    have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 1)
    rw [Fintype.card_fin] at hc; omega
  · exact UnlabeledGraph.mk_eq_mk_iff.mpr hφ
  · obtain ⟨φ⟩ := hφ
    have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 4)
    rw [Fintype.card_fin] at hc; omega
  · rw [Fintype.card_fin] at hc3; omega

/-- On `3` vertices, there are `2` unlabeled connected graphs with metamour-degree at most `1`
($K_3$ and $P_3 = K_3 - e$). -/
@[simp] theorem countConnectedAtMostOneMetamour_three :
    countConnectedAtMostOneMetamour 3 = 2 := by
  rw [countConnectedAtMostOneMetamour_def,
    ← Nat.card_congr (finEquivAtMostOneOfThreeLeNeFour (n := 3) (by decide) (by decide)),
    Nat.card_fin]

/-- On `4` vertices, there are `4` unlabeled connected graphs with metamour-degree at most `1`
($K_4$, $K_4 - e$, $C_4$, and $P_4$). -/
@[simp] theorem countConnectedAtMostOneMetamour_four :
    countConnectedAtMostOneMetamour 4 = 4 := by
  rw [countConnectedAtMostOneMetamour_def]
  let p4Class : {g : UnlabeledGraph 4 // g.Connected ∧ g.AtMostOneMetamour} :=
    ⟨Quotient.mk (isoSetoid (Fin 4)) (pathGraph 4),
      ⟨(UnlabeledGraph.connected_mk _).mpr connected_pathGraph_four,
       (UnlabeledGraph.atMostOneMetamour_mk _).mpr fun v ↦ by
         rw [isMetamourRegular_pathGraph_four.metamourDegree_eq v]⟩⟩
  let f : Option (Fin 3) → {g : UnlabeledGraph 4 // g.Connected ∧ g.AtMostOneMetamour}
    | none => p4Class
    | some k => standardMatchingClass (by decide) k
  have hf_inj : Function.Injective f := by
    rintro (_ | k₁) (_ | k₂) heq
    · rfl
    · obtain ⟨φ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp (congrArg Subtype.val heq)
      exact False.elim (not_nonempty_iso_pathGraph_four_deleteEdges_matching
        (isMatchingSet_standardMatching 4 k₂.1) ⟨φ.symm⟩)
    · obtain ⟨φ⟩ := UnlabeledGraph.mk_eq_mk_iff.mp (congrArg Subtype.val heq)
      exact False.elim (not_nonempty_iso_pathGraph_four_deleteEdges_matching
        (isMatchingSet_standardMatching 4 k₁.1) ⟨φ⟩)
    · exact congrArg some (standardMatchingClass_injective (by decide) heq)
  have hf_surj : Function.Surjective f := by
    rintro ⟨g, hgc, hgm⟩
    refine Quotient.inductionOn g (fun G hGc hGm ↦ ?_) hgc hgm
    rw [UnlabeledGraph.connected_mk] at hGc
    rw [UnlabeledGraph.atMostOneMetamour_mk] at hGm
    rcases (maxMetamourDegree_le_one_iff hGc).mp (maxMetamourDegree_le_iff.mpr hGm) with
      (hφ | hφ | hφ) | ⟨_, μ, hμ, rfl⟩
    · obtain ⟨φ⟩ := hφ
      have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 1)
      rw [Fintype.card_fin] at hc; omega
    · obtain ⟨φ⟩ := hφ
      have hc := (Fintype.card_congr φ.toEquiv).trans (Fintype.card_fin 2)
      rw [Fintype.card_fin] at hc; omega
    · obtain ⟨φ⟩ := hφ
      exact ⟨none, Subtype.ext (UnlabeledGraph.mk_eq_mk_iff.mpr ⟨φ.symm⟩)⟩
    · obtain ⟨k, hk⟩ := exists_standardMatchingClass_of_deleteEdges (n := 4) (by decide) hμ
      exact ⟨some k, hk.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]

/-- Explicit bijection for `n ≥ 5` between unlabeled connected graphs on `n` vertices with at
most one metamour per vertex and `Fin (n / 2 + 1)`, indexed by the number `k` of removed matching
edges in $K_n - \mu$. -/
noncomputable def unlabeledConnectedAtMostOneMetamourEquiv {n : ℕ} (hn : 5 ≤ n) :
    {g : UnlabeledGraph n // g.Connected ∧ g.AtMostOneMetamour} ≃ Fin (n / 2 + 1) :=
  (finEquivAtMostOneOfThreeLeNeFour (by omega) (by omega)).symm

/-- For `n ≥ 5`, the number $m_{\le 1}(n)$ of unlabeled connected graphs on `n` vertices in which
every vertex has at most one metamour equals `n / 2 + 1`. -/
theorem countConnectedAtMostOneMetamour_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    countConnectedAtMostOneMetamour n = n / 2 + 1 := by
  rw [countConnectedAtMostOneMetamour_def,
    Nat.card_congr (unlabeledConnectedAtMostOneMetamourEquiv hn), Nat.card_fin]

/-- Values of $m_{\le 1}(n)$ for $1 \le n \le 10$. -/
theorem countConnectedAtMostOneMetamour_small :
    List.map countConnectedAtMostOneMetamour [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
      [1, 1, 2, 4, 3, 4, 4, 5, 5, 6] := by
  have h5 : ∀ m, 5 ≤ m → countConnectedAtMostOneMetamour m = m / 2 + 1 :=
    fun _ ↦ countConnectedAtMostOneMetamour_of_five_le
  simp only [List.map_cons, List.map_nil, countConnectedAtMostOneMetamour_one,
    countConnectedAtMostOneMetamour_two, countConnectedAtMostOneMetamour_three,
    countConnectedAtMostOneMetamour_four, h5 5 (by decide), h5 6 (by decide),
    h5 7 (by decide), h5 8 (by decide), h5 9 (by decide), h5 10 (by decide)]

end Papers.arxiv_2005_14121
