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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2005_14121.Defs
public import Papers.arxiv_2005_14121.ExceptionalGraphs

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2005_14121.ComponentTrichotomy
import Papers.arxiv_2005_14121.HamiltonianFellows
import Papers.arxiv_2005_14121.NonHamiltonianCycle

/-!
# Extreme-Degree Hamiltonian Cases and Connected-Metamour Classification

Complete formalization of the metamour structure of cycle graphs, the uniform and mixed
extreme-degree Hamiltonian lemmas (`deg(v) ∈ {2, n - 3}`), the vertex-count and non-tree bounds,
and the classification of finite connected $2$-metamour-regular graphs whose metamour graph is
connected, formalized under standard Lean axioms inside `namespace Papers.arxiv_2005_14121`:

1. **Metamour properties of `cycleGraph n`**: for `5 ≤ n`, `cycleGraph n` is $2$-metamour-regular
   with metamours `v ± 2` (`isMetamour_cycleGraph_iff`, `isMetamourRegular_cycleGraph`,
   `isMetamourRegular_cycleGraph_iff`); its metamour graph is connected if and only if `Odd n`
   (`connected_metamourGraph_cycleGraph_iff`), in which case
   `metamourGraph (cycleGraph n) ≃g cycleGraph n` (`nonempty_metamourGraph_cycleGraph_iso_of_odd`).
2. **Uniform extreme-degree graphs**: if every vertex has degree `n - 3`, then
   `G ≃g (cycleGraph n)ᶜ` (`metamourGraph_cycle_all_deg_sub_three_iso_compl`); if every vertex has
   degree `2`, then `G ≃g cycleGraph n` and `Odd n`
   (`metamourGraph_cycle_all_deg_two_iso_cycleGraph_odd`). Both results hold without needing a
   separate Hamiltonian hypothesis, strictly generalizing the corresponding source lemmas.
3. **Order lower bound and non-tree property**: every finite connected $2$-metamour-regular graph
   with connected metamour graph has at least `5` vertices
   (`five_le_card_of_connected_metamourGraph`) and is not a tree
   (`not_isTree_of_connected_metamourGraph`).
4. **Mixed extreme degrees `{2, n - 3}`**: a finite connected Hamiltonian $2$-metamour-regular
   graph with cycle metamour graph whose vertex degrees all lie in `{2, n - 3}` and attain both
   values (`n = 5` makes `2 = n - 3`) is isomorphic to `cycleGraph 5` or `graphH6c`
   (`hamiltonian_deg_two_and_sub_three_iso`).
5. **Connected-metamour classification**: every finite connected $2$-metamour-regular graph whose
   metamour graph is connected (equivalently, isomorphic to `cycleGraph (Fintype.card V)`) has
   `5 ≤ Fintype.card V` and is isomorphic to `cycleGraph n` (`Odd n`), `(cycleGraph n)ᶜ`, or one of
   the five exceptional graphs `graphH6a`, `graphH6b`, `graphH6c`, `graphH7a`, `graphH7b`
   (`connected_metamourGraph_two_regular_classification`,
   `metamourGraph_cycle_two_regular_classification`).

## Main declarations

- `Papers.arxiv_2005_14121.isMetamour_cycleGraph_iff`,
  `Papers.arxiv_2005_14121.isMetamourRegular_cycleGraph`,
  `Papers.arxiv_2005_14121.isMetamourRegular_cycleGraph_iff`,
  `Papers.arxiv_2005_14121.connected_metamourGraph_cycleGraph_iff`,
  `Papers.arxiv_2005_14121.nonempty_metamourGraph_cycleGraph_iso_of_odd`
- `Papers.arxiv_2005_14121.metamourGraph_cycle_all_deg_sub_three_iso_compl`,
  `Papers.arxiv_2005_14121.metamourGraph_cycle_all_deg_two_iso_cycleGraph_odd`
- `Papers.arxiv_2005_14121.connected_metamourGraph_iff_nonempty_iso_cycleGraph`,
  `Papers.arxiv_2005_14121.five_le_card_of_connected_metamourGraph`,
  `Papers.arxiv_2005_14121.not_isTree_of_connected_metamourGraph`
- `Papers.arxiv_2005_14121.hamiltonian_deg_two_and_sub_three_iso`
- `Papers.arxiv_2005_14121.connected_metamourGraph_two_regular_classification`,
  `Papers.arxiv_2005_14121.metamourGraph_cycle_two_regular_classification`

## Source correspondence

Section 9.1 (`metamour-graphs.tex` L4836–5440) of Gaar–Krenn (`arXiv:2005.14121v6`):
Lemma 9.3 (`lemma:2mmr:all-deg-nMinus3`: `metamourGraph_cycle_all_deg_sub_three_iso_compl`),
Lemma 9.4 (`lemma:2mmr:all-deg-2`: `metamourGraph_cycle_all_deg_two_iso_cycleGraph_odd`,
`isMetamourRegular_cycleGraph_iff`, `connected_metamourGraph_cycleGraph_iff`), Lemma 9.5
(`lem:2mmr:deg-2-and-nm3`, Claims A–D: `beh:2mmr:mixed-degrees-nle7`, `beh:2mmr:case-n5`,
`beh:2mmr:case-n6`, `beh:2mmr:case-n7`: `hamiltonian_deg_two_and_sub_three_iso`), and
Proposition 9.6 (`pro:2mmr:Cn-or-complementCn`, Claims A–B: `beh:2mmr:n-ge-5`,
`beh:2mmr:not-tree`: `five_le_card_of_connected_metamourGraph`,
`not_isTree_of_connected_metamourGraph`, `connected_metamourGraph_two_regular_classification`,
`metamourGraph_cycle_two_regular_classification`).
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V : Type*}

/-! ### 1. Metamour Structure of `cycleGraph n` -/

private lemma val_two_fin_add_five (m : ℕ) : ((2 : Fin (m + 5)).val) = 2 := by
  change 2 % (m + 5) = 2
  exact Nat.mod_eq_of_lt (by omega)

private lemma one_add_one_fin_add_five (m : ℕ) :
    (1 : Fin (m + 5)) + 1 = 2 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one, val_two_fin_add_five]
  exact Nat.mod_eq_of_lt (by omega)

private lemma two_sub_one_fin_add_five (m : ℕ) :
    (2 : Fin (m + 5)) - 1 = 1 :=
  sub_eq_iff_eq_add.mpr (one_add_one_fin_add_five m).symm

private lemma two_ne_zero_fin_add_five (m : ℕ) : (2 : Fin (m + 5)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_two_fin_add_five, Fin.val_zero] at hv
  omega

private lemma two_ne_one_fin_add_five (m : ℕ) : (2 : Fin (m + 5)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_two_fin_add_five, Fin.val_one] at hv
  omega

private lemma two_ne_neg_one_fin_add_five (m : ℕ) : (2 : Fin (m + 5)) ≠ -1 := by
  intro h
  have h3 : (2 : Fin (m + 5)) + 1 = 0 := by
    rw [h, neg_add_cancel]
  have hv := congrArg Fin.val h3
  rw [Fin.val_add, val_two_fin_add_five, Fin.val_one, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma sub_two_ne_add_two_fin_add_five {m : ℕ} (v : Fin (m + 5)) :
    v - 2 ≠ v + 2 := by
  intro h
  have h4 : (2 : Fin (m + 5)) + 2 = 0 := by
    calc
      (2 : Fin (m + 5)) + 2 = (v + 2) - (v - 2) := by abel
      _ = (v + 2) - (v + 2) := by rw [h]
      _ = 0 := sub_self _
  have hv := congrArg Fin.val h4
  rw [Fin.val_add, val_two_fin_add_five, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma isMetamour_cycleGraph_add_five_iff {m : ℕ} {u v : Fin (m + 5)} :
    IsMetamour (cycleGraph (m + 5)) u v ↔ u - v = 2 ∨ v - u = 2 := by
  rw [isMetamour_iff]
  refine ⟨fun ⟨hne, _, w, huw, hwv⟩ ↦ ?_, fun hdiff ↦ ?_⟩
  · rw [cycleGraph_adj] at huw hwv
    rcases huw with huw1 | hwu1 <;> rcases hwv with hwv1 | hvw1
    · left
      calc
        u - v = (u - w) + (w - v) := by abel
        _ = 1 + 1 := by rw [huw1, hwv1]
        _ = 2 := one_add_one_fin_add_five m
    · exfalso
      apply hne
      calc
        u = w + (u - w) := by abel
        _ = w + 1 := by rw [huw1]
        _ = w + (v - w) := by rw [← hvw1]
        _ = v := by abel
    · exfalso
      apply hne
      calc
        u = w - (w - u) := by abel
        _ = w - 1 := by rw [hwu1]
        _ = w - (w - v) := by rw [← hwv1]
        _ = v := by abel
    · right
      calc
        v - u = (v - w) + (w - u) := by abel
        _ = 1 + 1 := by rw [hvw1, hwu1]
        _ = 2 := one_add_one_fin_add_five m
  · rcases hdiff with huv | hvu
    · refine ⟨fun h ↦ two_ne_zero_fin_add_five m (by rw [← huv, h, sub_self]),
        fun hadj ↦ ?_, u - 1, ?_, ?_⟩
      · rw [cycleGraph_adj, huv] at hadj
        rcases hadj with h21 | h2m1
        · exact two_ne_one_fin_add_five m h21
        · exact two_ne_neg_one_fin_add_five m
            (neg_eq_iff_eq_neg.mp (by rw [← h2m1, ← huv]; abel))
      · rw [cycleGraph_adj]
        exact Or.inl (by abel)
      · rw [cycleGraph_adj]
        refine Or.inl ?_
        calc
          (u - 1) - v = (u - v) - 1 := by abel
          _ = 2 - 1 := by rw [huv]
          _ = 1 := two_sub_one_fin_add_five m
    · refine ⟨fun h ↦ two_ne_zero_fin_add_five m (by rw [← hvu, h, sub_self]),
        fun hadj ↦ ?_, u + 1, ?_, ?_⟩
      · rw [cycleGraph_adj] at hadj
        rcases hadj with hm21 | h21
        · exact two_ne_neg_one_fin_add_five m
            (neg_eq_iff_eq_neg.mp (by rw [← hm21, ← hvu]; abel))
        · rw [hvu] at h21
          exact two_ne_one_fin_add_five m h21
      · rw [cycleGraph_adj]
        exact Or.inr (by abel)
      · rw [cycleGraph_adj]
        refine Or.inr ?_
        calc
          v - (u + 1) = (v - u) - 1 := by abel
          _ = 2 - 1 := by rw [hvu]
          _ = 1 := two_sub_one_fin_add_five m

/-- For `5 ≤ n`, two vertices `u, v : Fin n` are metamours in `cycleGraph n` if and only if
`(u - v).val = 2` or `(v - u).val = 2`. -/
theorem isMetamour_cycleGraph_iff {n : ℕ} (hn : 5 ≤ n) {u v : Fin n} :
    IsMetamour (cycleGraph n) u v ↔ (u - v).val = 2 ∨ (v - u).val = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [isMetamour_cycleGraph_add_five_iff]
  exact or_congr
    ⟨fun h ↦ by rw [h, val_two_fin_add_five],
      fun h ↦ Fin.ext (h.trans (val_two_fin_add_five m).symm)⟩
    ⟨fun h ↦ by rw [h, val_two_fin_add_five],
      fun h ↦ Fin.ext (h.trans (val_two_fin_add_five m).symm)⟩

/-- For `5 ≤ n`, the cycle graph `cycleGraph n` is $2$-metamour-regular. -/
theorem isMetamourRegular_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    IsMetamourRegular (cycleGraph n) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [isMetamourRegular_iff]
  intro u
  rw [metamourDegree_def]
  have hset : (metamourGraph (cycleGraph (m + 5))).neighborSet u = {u - 2, u + 2} := by
    ext v
    rw [mem_neighborSet, metamourGraph_adj, isMetamour_cycleGraph_add_five_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with huv | hvu
      · exact Or.inl (by rw [← huv]; abel)
      · exact Or.inr (by rw [← hvu]; abel)
    · rcases h with rfl | rfl
      · exact Or.inl (by abel)
      · exact Or.inr (by abel)
  rw [hset, Set.ncard_pair (sub_two_ne_add_two_fin_add_five u)]

/-- For `1 ≤ n`, `cycleGraph n` is $2$-metamour-regular if and only if `5 ≤ n`. -/
theorem isMetamourRegular_cycleGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsMetamourRegular (cycleGraph n) 2 ↔ 5 ≤ n := by
  refine ⟨fun hreg ↦ ?_, isMetamourRegular_cycleGraph⟩
  by_contra hlt5
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hv := hreg.metamourDegree_eq 0
    rw [metamourDegree_def, cycleGraph_one_eq_top, metamourGraph_top] at hv
    simp at hv
  · have hv := hreg.metamourDegree_eq 0
    rw [metamourDegree_def, cycleGraph_two_eq_top, metamourGraph_top] at hv
    simp at hv
  · have hv := hreg.metamourDegree_eq 0
    rw [metamourDegree_def, cycleGraph_three_eq_top, metamourGraph_top] at hv
    simp at hv
  · have hdegM : (metamourGraph (cycleGraph 4)).degree 0 = 2 := by
      rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
    have hle : (metamourGraph (cycleGraph 4)).degree 0 ≤ (cycleGraph 4)ᶜ.degree 0 :=
      degree_le_of_le (metamourGraph_le_compl _)
    have hdegC : (cycleGraph 4).degree (0 : Fin 4) = 2 := cycleGraph_degree_three_le
    rw [hdegM, degree_compl, Fintype.card_fin, hdegC] at hle
    omega

/-- For `5 ≤ n`, `metamourGraph (cycleGraph n)` is connected if and only if `Odd n`. -/
theorem connected_metamourGraph_cycleGraph_iff {n : ℕ} (hn : 5 ≤ n) :
    (metamourGraph (cycleGraph n)).Connected ↔ Odd n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  refine ⟨fun hconn ↦ ?_, fun hodd ↦ ?_⟩
  · by_contra hnot_odd
    have hdvd : 2 ∣ m + 5 := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
    have hstep_mod : ∀ z : Fin (m + 5), (z + 2).val % 2 = z.val % 2 := fun z ↦ by
      rw [Fin.val_add, val_two_fin_add_five, Nat.mod_mod_of_dvd _ hdvd]
      omega
    have hadj_mod : ∀ x y : Fin (m + 5),
        (metamourGraph (cycleGraph (m + 5))).Adj x y → x.val % 2 = y.val % 2 := by
      intro x y hadj
      rw [metamourGraph_adj, isMetamour_cycleGraph_add_five_iff] at hadj
      rcases hadj with hxy | hyx
      · have hx : x = y + 2 := by rw [← hxy]; abel
        rw [hx, hstep_mod]
      · have hy : y = x + 2 := by rw [← hyx]; abel
        rw [hy, hstep_mod]
    have hwalk : ∀ {u v : Fin (m + 5)},
        (metamourGraph (cycleGraph (m + 5))).Walk u v → u.val % 2 = v.val % 2 := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_mod _ _ hadj).trans ih
    obtain ⟨p⟩ := hconn (0 : Fin (m + 5)) (1 : Fin (m + 5))
    have h01 := hwalk p
    simp at h01
  · have hreach_mul : ∀ t : ℕ,
        (metamourGraph (cycleGraph (m + 5))).Reachable 0 (Fin.ofNat (m + 5) (2 * t)) := by
      intro t
      induction t with
      | zero => exact Reachable.refl 0
      | succ t ih =>
        have hcast : Fin.ofNat (m + 5) (2 * (t + 1)) = Fin.ofNat (m + 5) (2 * t) + 2 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, val_two_fin_add_five]
          simp [Nat.mul_succ, Nat.add_mod]
        rw [hcast]
        refine ih.trans (Adj.reachable ?_)
        rw [metamourGraph_adj, isMetamour_cycleGraph_add_five_iff]
        exact Or.inr (by abel)
    have hreach_zero : ∀ x : Fin (m + 5),
        (metamourGraph (cycleGraph (m + 5))).Reachable 0 x := by
      intro x
      by_cases hx_even : x.val % 2 = 0
      · let t := x.val / 2
        have hxt : Fin.ofNat (m + 5) (2 * t) = x := by
          apply Fin.ext
          rw [Fin.val_ofNat, show 2 * t = x.val by omega, Nat.mod_eq_of_lt x.isLt]
        exact hxt ▸ hreach_mul t
      · obtain ⟨k, hk⟩ := hodd
        let t := (x.val + (m + 5)) / 2
        have hxt : Fin.ofNat (m + 5) (2 * t) = x := by
          apply Fin.ext
          rw [Fin.val_ofNat, show 2 * t = x.val + (m + 5) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt x.isLt]
        exact hxt ▸ hreach_mul t
    exact ⟨fun u v ↦ (hreach_zero u).symm.trans (hreach_zero v)⟩

/-- For odd `n ≥ 5`, the metamour graph of `cycleGraph n` is isomorphic to `cycleGraph n`. -/
theorem nonempty_metamourGraph_cycleGraph_iso_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    Nonempty (metamourGraph (cycleGraph n) ≃g cycleGraph n) := by
  have hM :=
    (nonempty_metamourGraph_iso_cycleGraph_of_connected
      (isMetamourRegular_cycleGraph hn)
      ((connected_metamourGraph_cycleGraph_iff hn).mpr hodd)).2
  rwa [Fintype.card_fin] at hM

/-! ### 2. Uniform Extreme-Degree Graphs (`n - 3` and `2`) -/

/-- If a finite connected $2$-metamour-regular graph `G` has metamour graph isomorphic to
`cycleGraph (Fintype.card V)` and every vertex has degree `Fintype.card V - 3`, then `G` is
isomorphic to `(cycleGraph (Fintype.card V))ᶜ`. Dropping Hamiltonicity strictly generalizes the
corresponding uniform-degree lemma. -/
theorem metamourGraph_cycle_all_deg_sub_three_iso_compl [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    (hdeg : G.IsRegularOfDegree (Fintype.card V - 3)) :
    Nonempty (G ≃g (cycleGraph (Fintype.card V))ᶜ) := by
  have hdeg' : G.IsRegularOfDegree (Fintype.card V - 1 - 2) := by
    rwa [show Fintype.card V - 1 - 2 = Fintype.card V - 3 by omega]
  have hMc : metamourGraph G = Gᶜ :=
    ((isMetamourRegular_metamourGraph_eq_compl_tfae hconn hreg).out 4 1).mp hdeg'
  have hGeq : G = (metamourGraph G)ᶜ := by rw [hMc, compl_compl]
  obtain ⟨φ⟩ := hM
  refine ⟨hGeq ▸ { toEquiv := φ.toEquiv, map_rel_iff' := ?_ }⟩
  intro u v
  rw [compl_adj, compl_adj]
  exact and_congr φ.injective.ne_iff (not_congr φ.map_adj_iff)

/-- If a finite connected $2$-metamour-regular graph `G` has metamour graph isomorphic to
`cycleGraph (Fintype.card V)` and every vertex has degree `2`, then `G` is isomorphic to
`cycleGraph (Fintype.card V)` and `Fintype.card V` is odd. Dropping Hamiltonicity strictly
generalizes the corresponding uniform-degree lemma. -/
theorem metamourGraph_cycle_all_deg_two_iso_cycleGraph_odd [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    (hdeg : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) ∧ Odd (Fintype.card V) := by
  obtain ⟨hn3, ⟨ψ⟩⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hdeg
  have hreg_cyc : IsMetamourRegular (cycleGraph (Fintype.card V)) 2 :=
    (iso_isMetamourRegular_iff ψ).mp hreg
  have hn5 : 5 ≤ Fintype.card V :=
    (isMetamourRegular_cycleGraph_iff (by omega)).mp hreg_cyc
  obtain ⟨φ⟩ := hM
  have hconn_cyc : (cycleGraph (Fintype.card V)).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm]
    exact connected_cycleGraph_add_one
  have hconn_MG : (metamourGraph G).Connected := φ.connected_iff.mpr hconn_cyc
  have hconn_Mcyc : (metamourGraph (cycleGraph (Fintype.card V))).Connected :=
    (isoMetamourGraph ψ).connected_iff.mp hconn_MG
  exact ⟨⟨ψ⟩, (connected_metamourGraph_cycleGraph_iff hn5).mp hconn_Mcyc⟩

/-! ### 3. Order Lower Bound and Non-Tree Property -/

/-- On a finite connected $2$-metamour-regular graph `G`, connectedness of `metamourGraph G` is
equivalent to `metamourGraph G ≃g cycleGraph (Fintype.card V)`. -/
theorem connected_metamourGraph_iff_nonempty_iso_cycleGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2) :
    (metamourGraph G).Connected ↔
      Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)) := by
  refine ⟨fun hM ↦ (nonempty_metamourGraph_iso_cycleGraph_of_connected hreg hM).2, fun ⟨φ⟩ ↦ ?_⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hn2 : 2 < Fintype.card V := hreg.metamourDegree_eq v₀ ▸ metamourDegree_lt_card G v₀
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  exact φ.connected_iff.mpr (hm ▸ connected_cycleGraph_add_one)

/-- Every finite connected $2$-metamour-regular graph whose metamour graph is connected has at
least `5` vertices. -/
theorem five_le_card_of_connected_metamourGraph [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2) (hM : (metamourGraph G).Connected) :
    5 ≤ Fintype.card V := by
  classical
  have hn3 : 3 ≤ Fintype.card V := (nonempty_metamourGraph_iso_cycleGraph_of_connected hreg hM).1
  have hG_edges : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    have hle := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hle
    exact hle
  have hM_reg : (metamourGraph G).IsRegularOfDegree 2 :=
    isMetamourRegular_iff_metamourGraph_isRegularOfDegree.mp hreg
  have hM_twice : 2 * (metamourGraph G).edgeFinset.card = 2 * Fintype.card V := by
    have hsum := (metamourGraph G).sum_degrees_eq_twice_card_edges
    simp only [hM_reg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    omega
  have hGc_edges : Fintype.card V ≤ Gᶜ.edgeFinset.card := by
    have hmono : (metamourGraph G).edgeFinset.card ≤ Gᶜ.edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono (metamourGraph_le_compl G))
    omega
  have hsum_compl :
      2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card =
        Fintype.card V * (Fintype.card V - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Gᶜ.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_distrib]
    have hpt : ∀ v : V, G.degree v + Gᶜ.degree v = Fintype.card V - 1 := fun v ↦ by
      rw [degree_compl]
      have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      omega
    simp only [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hineq : 4 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) + 2 := by omega
  by_contra hlt5
  have hcases : Fintype.card V = 3 ∨ Fintype.card V = 4 := by omega
  rcases hcases with h | h <;> rw [h] at hineq <;> omega

private lemma eq_or_eq_of_isMetamour_two [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) {v u w x : V}
    (hu : IsMetamour G v u) (hw : IsMetamour G v w) (huw : u ≠ w) (hx : IsMetamour G v x) :
    x = u ∨ x = w := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : (metamourGraph G).degree v = 2 := by
    rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
  have hsub : ({u, w} : Finset V) ⊆ (metamourGraph G).neighborFinset v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset, metamourGraph_adj]
    rcases hy with rfl | rfl <;> assumption
  have heq : ({u, w} : Finset V) = (metamourGraph G).neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← degree, hdeg, Finset.card_pair huw])
  have hmem : x ∈ ({u, w} : Finset V) := by
    rw [heq, mem_neighborFinset, metamourGraph_adj]
    exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma metamour_closed_forall_mem [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) (hM : (metamourGraph G).Connected)
    {S : Set V} (hne : S.Nonempty)
    (hcl : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ IsMetamour G x y ∧ IsMetamour G x z) :
    ∀ v : V, v ∈ S := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hstep : ∀ x ∈ S, ∀ w, (metamourGraph G).Adj x w → w ∈ S := by
    intro x hx w hadj
    rw [metamourGraph_adj] at hadj
    obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ := hcl x hx
    rcases eq_or_eq_of_isMetamour_two hreg hxy hxz hyz hadj with rfl | rfl <;> assumption
  have hwalk : ∀ {u v : V}, u ∈ S → (metamourGraph G).Walk u v → v ∈ S := by
    intro u v hu p
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hstep _ hu _ hadj)
  intro v
  obtain ⟨p⟩ := hM x₀ v
  exact hwalk hx₀ p

private lemma no_metamour_triangle_of_five_le [Fintype V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) (hM : (metamourGraph G).Connected)
    (hn5 : 5 ≤ Fintype.card V) {a b c : V}
    (hab : IsMetamour G a b) (hbc : IsMetamour G b c) (hca : IsMetamour G c a) : False := by
  classical
  have huniv : ∀ v : V, v ∈ ({a, b, c} : Set V) := by
    refine metamour_closed_forall_mem hreg hM ⟨a, by simp⟩ ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, by simp, c, by simp, hbc.ne, hab, hca.symm⟩
    · exact ⟨c, by simp, a, by simp, hca.ne, hbc, hab.symm⟩
    · exact ⟨a, by simp, b, by simp, hab.ne, hca, hbc.symm⟩
  have hsub : (Finset.univ : Finset V) ⊆ ({a, b, c} : Finset V) := by
    intro v _
    simpa using huniv v
  have hcard_le : Fintype.card V ≤ ({a, b, c} : Finset V).card := by
    simpa using Finset.card_le_card hsub
  have hcard3 : ({a, b, c} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  omega

/-- No finite connected $2$-metamour-regular graph whose metamour graph is connected is a tree. -/
theorem not_isTree_of_connected_metamourGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2) (hM : (metamourGraph G).Connected) :
    ¬G.IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro htree
  have hn5 : 5 ≤ Fintype.card V := five_le_card_of_connected_metamourGraph hconn hreg hM
  have hnbr_mm : ∀ {v u w : V}, G.Adj v u → G.Adj v w → u ≠ w → IsMetamour G u w := by
    intro v u w hvu hvw huw
    refine isMetamour_iff.mpr ⟨huw, fun hadj ↦ ?_, v, hvu.symm, hvw⟩
    have hdist_u : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
    have hdist_w : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hvw
    exact htree.dist_ne_of_adj v hadj (hdist_u.trans hdist_w.symm)
  have hdeg_le_two : ∀ v : V, G.degree v ≤ 2 := by
    intro v
    by_contra hgt2
    have hcard_gt2 : 2 < (G.neighborFinset v).card := by
      rw [← degree]
      omega
    obtain ⟨a, ha, hrest1⟩ : ∃ a ∈ G.neighborFinset v,
        1 < ((G.neighborFinset v).erase a).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
      refine ⟨a, ha, ?_⟩
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b, hb_mem, c, hc_mem, hbc⟩ := Finset.one_lt_card.mp hrest1
    rw [Finset.mem_erase] at hb_mem hc_mem
    rw [mem_neighborFinset] at ha
    have hb : G.Adj v b := (mem_neighborFinset G v b).mp hb_mem.2
    have hc : G.Adj v c := (mem_neighborFinset G v c).mp hc_mem.2
    exact no_metamour_triangle_of_five_le hreg hM hn5
      (hnbr_mm ha hb hb_mem.1.symm) (hnbr_mm hb hc hbc) (hnbr_mm hc ha hc_mem.1)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu_deg1⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hw_fin⟩ := Finset.card_eq_one.mp (show (G.neighborFinset u).card = 1 from hu_deg1)
  have huw : G.Adj u w := by
    have hmem : w ∈ G.neighborFinset u := hw_fin ▸ Finset.mem_singleton_self w
    exact (mem_neighborFinset G u w).mp hmem
  have hsub_mm : (metamourGraph G).neighborFinset u ⊆ (G.neighborFinset w).erase u := by
    intro z hz
    rw [mem_neighborFinset, metamourGraph_adj, isMetamour_iff] at hz
    obtain ⟨huz, _, x, hux, hxz⟩ := hz
    have hxw : x = w := by
      have hx_mem : x ∈ G.neighborFinset u := (mem_neighborFinset G u x).mpr hux
      rw [hw_fin, Finset.mem_singleton] at hx_mem
      exact hx_mem
    subst hxw
    rw [Finset.mem_erase, mem_neighborFinset]
    exact ⟨huz.symm, hxz⟩
  have hu_in_w : u ∈ G.neighborFinset w := (mem_neighborFinset G w u).mpr huw.symm
  have hcard_erase : ((G.neighborFinset w).erase u).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hu_in_w]
    have hdw := hdeg_le_two w
    rw [degree] at hdw
    omega
  have hmm_le1 : metamourDegree G u ≤ 1 := by
    rw [metamourDegree_eq_degree, degree]
    exact (Finset.card_le_card hsub_mm).trans hcard_erase
  have hmm_eq2 := hreg.metamourDegree_eq u
  omega

/-! ### 4. Mixed Extreme Degrees `{2, n - 3}` -/

private lemma val_sub_of_le {n : ℕ} [NeZero n] {a b : Fin n} (h : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  have hb : b = ⟨b.val - a.val, by omega⟩ + a := Fin.ext <| by
    rw [Fin.val_add]
    dsimp
    rw [show b.val - a.val + a.val = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  exact congrArg Fin.val (sub_eq_iff_eq_add.mpr hb)

private lemma val_sub_of_lt {n : ℕ} [NeZero n] {a b : Fin n} (h : b.val < a.val) :
    (b - a).val = n + b.val - a.val := by
  have hb : b = ⟨n + b.val - a.val, by omega⟩ + a := Fin.ext <| by
    rw [Fin.val_add]
    dsimp
    rw [show n + b.val - a.val + a.val = b.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt b.isLt]
  exact congrArg Fin.val (sub_eq_iff_eq_add.mpr hb)

private lemma cycleGraph_le_comap_addLeft {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (v : Fin n) :
    cycleGraph n ≤ G.comap (Equiv.addLeft v) := by
  intro x y hxy
  apply hcyc
  rw [cycleGraph_adj'] at hxy ⊢
  change ((v + x) - (v + y)).val = 1 ∨ ((v + y) - (v + x)).val = 1
  simpa only [add_sub_add_left_eq_sub] using hxy

private lemma cycleGraph_le_comap_neg {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) :
    cycleGraph n ≤ G.comap (Equiv.neg (Fin n)) := by
  intro x y hxy
  apply hcyc
  rw [cycleGraph_adj'] at hxy ⊢
  change ((-x) - (-y)).val = 1 ∨ ((-y) - (-x)).val = 1
  simpa only [neg_sub_neg, or_comm] using hxy

private lemma cycleGraph_adj_consec {n : ℕ} (hn : 3 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    (cycleGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [cycleGraph_adj']
  right
  have hval := val_sub_of_le (n := n) (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi⟩) (by dsimp; omega)
  dsimp at hval
  omega

private lemma cycleGraph_adj_zero_last {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [cycleGraph_adj']
  left
  have hval :=
    val_sub_of_lt (n := n) (a := ⟨n - 1, by omega⟩) (b := ⟨0, by omega⟩) (by dsimp; omega)
  dsimp at hval ⊢
  omega

private lemma adj_or_isMetamour_of_degree_eq_sub_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : IsMetamourRegular G 2) {v w : V}
    (hdeg : G.degree v = Fintype.card V - 3) (hne : v ≠ w) :
    G.Adj v w ∨ IsMetamour G v w := by
  classical
  by_cases hadj : G.Adj v w
  · exact Or.inl hadj
  · right
    have hn3 : 3 ≤ Fintype.card V := by
      have hlt := metamourDegree_lt_card G v
      rw [hreg.metamourDegree_eq v] at hlt
      omega
    have hdegM : (metamourGraph G).degree v = 2 := by
      rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
    have hdegC : Gᶜ.degree v = 2 := by
      rw [degree_compl, hdeg]
      omega
    have heq : (metamourGraph G).neighborFinset v = Gᶜ.neighborFinset v :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rw [mem_neighborFinset] at hx ⊢
          exact metamourGraph_le_compl G hx)
        (by rw [← degree, ← degree, hdegM, hdegC])
    have hmem : w ∈ (metamourGraph G).neighborFinset v := by
      rw [heq, mem_neighborFinset, compl_adj]
      exact ⟨hne, hadj⟩
    rwa [mem_neighborFinset, metamourGraph_adj] at hmem

private lemma degree_two_neighbors_and_metamours_zero {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2) (hdeg0 : G.degree 0 = 2) :
    (∀ x : Fin n, G.Adj 0 x ↔ x.val = 1 ∨ x.val = n - 1) ∧
      (∀ x : Fin n, IsMetamour G 0 x ↔ x.val = 2 ∨ x.val = n - 2) := by
  have hadj01 : G.Adj 0 ⟨1, by omega⟩ :=
    hcyc (cycleGraph_adj_consec (i := 0) (by omega) (by omega))
  have hadj0last : G.Adj 0 ⟨n - 1, by omega⟩ :=
    hcyc (cycleGraph_adj_zero_last (by omega))
  have hne_1_last : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hsub_nbr : ({⟨1, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ G.neighborFinset 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have heq_nbr : ({⟨1, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) = G.neighborFinset 0 :=
    Finset.eq_of_subset_of_card_le hsub_nbr
      (by rw [← degree, hdeg0, Finset.card_pair hne_1_last])
  have hnbr_iff : ∀ x : Fin n, G.Adj 0 x ↔ x.val = 1 ∨ x.val = n - 1 := by
    intro x
    rw [← mem_neighborFinset, ← heq_nbr, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.imp (congrArg Fin.val) (congrArg Fin.val),
      fun h ↦ h.imp (fun hx ↦ Fin.ext hx) (fun hx ↦ Fin.ext hx)⟩
  have hm02 : IsMetamour G 0 ⟨2, by omega⟩ := by
    refine isMetamour_iff.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
      fun hadj ↦ by have := (hnbr_iff ⟨2, by omega⟩).mp hadj; dsimp at this; omega,
      ⟨1, by omega⟩, hadj01,
      hcyc (cycleGraph_adj_consec (i := 1) (by omega) (by omega))⟩
  have hm0nm2 : IsMetamour G 0 ⟨n - 2, by omega⟩ := by
    have hadj_nm2_last : G.Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
      have h := hcyc (cycleGraph_adj_consec (i := n - 2) (by omega) (by omega))
      convert h using 2
      omega
    refine isMetamour_iff.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
      fun hadj ↦ by have := (hnbr_iff ⟨n - 2, by omega⟩).mp hadj; dsimp at this; omega,
      ⟨n - 1, by omega⟩, hadj0last, hadj_nm2_last.symm⟩
  have hne_2_nm2 : (⟨2, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  refine ⟨hnbr_iff, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rcases eq_or_eq_of_isMetamour_two hreg hm02 hm0nm2 hne_2_nm2 hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hx with hx2 | hxnm2
    · exact (show x = ⟨2, by omega⟩ from Fin.ext hx2) ▸ hm02
    · exact (show x = ⟨n - 2, by omega⟩ from Fin.ext hxnm2) ▸ hm0nm2

private lemma mixed_degrees_card_le_seven {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    (hdeg0 : G.degree 0 = 2) (hdeg1 : G.degree ⟨1, by omega⟩ = n - 3) :
    n ≤ 7 := by
  obtain ⟨hnbr0, hmm0⟩ := degree_two_neighbors_and_metamours_zero hn hcyc hreg hdeg0
  by_contra hgt7
  have hn8 : 8 ≤ n := by omega
  let v1 : Fin n := ⟨1, by omega⟩
  let a3 : Fin n := ⟨3, by omega⟩
  let a4 : Fin n := ⟨4, by omega⟩
  let a5 : Fin n := ⟨5, by omega⟩
  have hnot_adj_v1 : ∀ a : Fin n, 3 ≤ a.val → a.val ≤ 5 → a ∈ Gᶜ.neighborFinset v1 := by
    intro a ha_lo ha_hi
    rw [mem_neighborFinset, compl_adj]
    refine ⟨by intro h; have hv := congrArg Fin.val h; dsimp [v1] at hv; omega, fun hadj1a ↦ ?_⟩
    have hadj01 : G.Adj 0 v1 := (hnbr0 v1).mpr (Or.inl rfl)
    have h0_ne_a : (0 : Fin n) ≠ a := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hnot0a : ¬G.Adj 0 a := by
      intro h0a
      have hv := (hnbr0 a).mp h0a
      omega
    have hm0a : IsMetamour G 0 a := isMetamour_iff.mpr ⟨h0_ne_a, hnot0a, v1, hadj01, hadj1a⟩
    have hv := (hmm0 a).mp hm0a
    omega
  have hsub : ({a3, a4, a5} : Finset (Fin n)) ⊆ Gᶜ.neighborFinset v1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hnot_adj_v1 a3 (by dsimp [a3]; omega) (by dsimp [a3]; omega)
    · exact hnot_adj_v1 a4 (by dsimp [a4]; omega) (by dsimp [a4]; omega)
    · exact hnot_adj_v1 a5 (by dsimp [a5]; omega) (by dsimp [a5]; omega)
  have hcard3 : ({a3, a4, a5} : Finset (Fin n)).card = 3 := by
    have h34 : a3 ≠ a4 := by intro h; have hv := congrArg Fin.val h; dsimp [a3, a4] at hv; omega
    have h35 : a3 ≠ a5 := by intro h; have hv := congrArg Fin.val h; dsimp [a3, a5] at hv; omega
    have h45 : a4 ≠ a5 := by intro h; have hv := congrArg Fin.val h; dsimp [a4, a5] at hv; omega
    simp [h34, h35, h45]
  have hle := Finset.card_le_card hsub
  rw [hcard3, ← degree, degree_compl, Fintype.card_fin, hdeg1] at hle
  omega

private abbrev cycleFormH6c : SimpleGraph (Fin 6) :=
  edgeListGraph 6 [(0, 1), (0, 5), (1, 5), (2, 3), (3, 4), (2, 4), (1, 2), (4, 5)]

private def cycleFormH6cIsoGraphH6c : cycleFormH6c ≃g graphH6c where
  toFun := ![0, 1, 4, 3, 5, 2]
  invFun := ![0, 1, 5, 3, 2, 4]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private lemma exists_second_metamour_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (hreg : IsMetamourRegular G 2) {x u₁ : Fin n} (hm₁ : IsMetamour G x u₁) :
    ∃ u₂ : Fin n, u₂ ≠ u₁ ∧ IsMetamour G x u₂ := by
  classical
  have hmem : u₁ ∈ (metamourGraph G).neighborFinset x := by
    rwa [mem_neighborFinset, metamourGraph_adj]
  have hcard : (((metamourGraph G).neighborFinset x).erase u₁).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, ← degree, ← metamourDegree_eq_degree,
      hreg.metamourDegree_eq x]
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
  rw [Finset.mem_erase, mem_neighborFinset, metamourGraph_adj] at hu₂
  exact ⟨u₂, hu₂.1, hu₂.2⟩

private lemma mixed_degrees_case_six {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (hcyc : cycleGraph 6 ≤ G) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph 6))
    (hdeg0 : G.degree 0 = 2) :
    Nonempty (G ≃g graphH6c) := by
  obtain ⟨φM⟩ := hM
  have hMc : (metamourGraph G).Connected :=
    φM.connected_iff.mpr (connected_cycleGraph_add_one (n := 5))
  obtain ⟨hnbr0, hmm0⟩ := degree_two_neighbors_and_metamours_zero (by omega) hcyc hreg hdeg0
  have hadj01 : G.Adj 0 1 := hcyc (by decide)
  have hadj12 : G.Adj 1 2 := hcyc (by decide)
  have hadj23 : G.Adj 2 3 := hcyc (by decide)
  have hadj34 : G.Adj 3 4 := hcyc (by decide)
  have hadj45 : G.Adj 4 5 := hcyc (by decide)
  have hadj05 : G.Adj 0 5 := hcyc (by decide)
  have hm02 : IsMetamour G 0 2 := (hmm0 2).mpr (Or.inl rfl)
  have hm04 : IsMetamour G 0 4 := (hmm0 4).mpr (Or.inr rfl)
  have hnot02 : ¬G.Adj 0 2 := hm02.not_adj
  have hnot03 : ¬G.Adj 0 3 := fun h ↦ by have hv := (hnbr0 3).mp h; simp at hv
  have hnot04 : ¬G.Adj 0 4 := hm04.not_adj
  have hadj24 : G.Adj 2 4 := by
    by_contra hnot24
    have hm24 : IsMetamour G 2 4 := isMetamour_iff.mpr ⟨by decide, hnot24, 3, hadj23, hadj34⟩
    exact no_metamour_triangle_of_five_le hreg hMc (by simp) hm02 hm24 hm04.symm
  have hm25 : IsMetamour G 2 5 := by
    obtain ⟨z, hz_ne0, hm2z⟩ := exists_second_metamour_fin hreg hm02.symm
    match z with
    | 0 => exact False.elim (hz_ne0 rfl)
    | 1 => exact False.elim (hm2z.not_adj hadj12.symm)
    | 2 => exact False.elim (hm2z.ne rfl)
    | 3 => exact False.elim (hm2z.not_adj hadj23)
    | 4 => exact False.elim (hm2z.not_adj hadj24)
    | 5 => exact hm2z
  have hm41 : IsMetamour G 4 1 := by
    obtain ⟨z, hz_ne0, hm4z⟩ := exists_second_metamour_fin hreg hm04.symm
    match z with
    | 0 => exact False.elim (hz_ne0 rfl)
    | 1 => exact hm4z
    | 2 => exact False.elim (hm4z.not_adj hadj24.symm)
    | 3 => exact False.elim (hm4z.not_adj hadj34.symm)
    | 4 => exact False.elim (hm4z.ne rfl)
    | 5 => exact False.elim (hm4z.not_adj hadj45)
  have hadj15 : G.Adj 1 5 := by
    by_contra hnot15
    have hm15 : IsMetamour G 1 5 :=
      isMetamour_iff.mpr ⟨by decide, hnot15, 0, hadj01.symm, hadj05⟩
    have huniv : ∀ v : Fin 6, v ∈ ({0, 2, 5, 1, 4} : Set (Fin 6)) := by
      refine metamour_closed_forall_mem hreg hMc ⟨0, by simp⟩ ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, by simp, 4, by simp, by decide, hm02, hm04⟩
      · exact ⟨0, by simp, 5, by simp, by decide, hm02.symm, hm25⟩
      · exact ⟨2, by simp, 1, by simp, by decide, hm25.symm, hm15.symm⟩
      · exact ⟨5, by simp, 4, by simp, by decide, hm15, hm41.symm⟩
      · exact ⟨1, by simp, 0, by simp, by decide, hm41, hm04.symm⟩
    have h3 := huniv 3
    simp at h3
  have hnot_mm_30 : ¬IsMetamour G 3 0 := fun h ↦ by
    have hv := (hmm0 3).mp h.symm
    simp at hv
  have hm3_only_15 : ∀ z : Fin 6, IsMetamour G 3 z → z = 1 ∨ z = 5 := by
    intro z hmz
    match z with
    | 0 => exact False.elim (hnot_mm_30 hmz)
    | 1 => exact Or.inl rfl
    | 2 => exact False.elim (hmz.not_adj hadj23.symm)
    | 3 => exact False.elim (hmz.ne rfl)
    | 4 => exact False.elim (hmz.not_adj hadj34)
    | 5 => exact Or.inr rfl
  have hdegM3 : ((metamourGraph G).neighborFinset 3).card = 2 := by
    rw [← degree, ← metamourDegree_eq_degree, hreg.metamourDegree_eq]
  obtain ⟨u, hu, w, hw, huw⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((metamourGraph G).neighborFinset 3).card)
  rw [mem_neighborFinset, metamourGraph_adj] at hu hw
  have h15_mm : IsMetamour G 3 1 ∧ IsMetamour G 3 5 := by
    rcases hm3_only_15 u hu with rfl | rfl <;> rcases hm3_only_15 w hw with rfl | rfl
    · exact False.elim (huw rfl)
    · exact ⟨hu, hw⟩
    · exact ⟨hw, hu⟩
    · exact False.elim (huw rfl)
  have hnot13 : ¬G.Adj 1 3 := h15_mm.1.symm.not_adj
  have hnot14 : ¬G.Adj 1 4 := hm41.symm.not_adj
  have hnot25 : ¬G.Adj 2 5 := hm25.not_adj
  have hnot35 : ¬G.Adj 3 5 := h15_mm.2.not_adj
  have heq : G = cycleFormH6c := by
    suffices ∀ x y : Fin 6, x < y → (G.Adj x y ↔ cycleFormH6c.Adj x y) by
      ext x y
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact this x y hxy
      · simp
      · rw [adj_comm, adj_comm (G := cycleFormH6c)]
        exact this y x hyx
    intro x y hxy
    match x, y with
    | ⟨0, _⟩, ⟨1, _⟩ => exact iff_of_true hadj01 (by decide +revert)
    | ⟨0, _⟩, ⟨2, _⟩ => exact iff_of_false hnot02 (by decide +revert)
    | ⟨0, _⟩, ⟨3, _⟩ => exact iff_of_false hnot03 (by decide +revert)
    | ⟨0, _⟩, ⟨4, _⟩ => exact iff_of_false hnot04 (by decide +revert)
    | ⟨0, _⟩, ⟨5, _⟩ => exact iff_of_true hadj05 (by decide +revert)
    | ⟨1, _⟩, ⟨2, _⟩ => exact iff_of_true hadj12 (by decide +revert)
    | ⟨1, _⟩, ⟨3, _⟩ => exact iff_of_false hnot13 (by decide +revert)
    | ⟨1, _⟩, ⟨4, _⟩ => exact iff_of_false hnot14 (by decide +revert)
    | ⟨1, _⟩, ⟨5, _⟩ => exact iff_of_true hadj15 (by decide +revert)
    | ⟨2, _⟩, ⟨3, _⟩ => exact iff_of_true hadj23 (by decide +revert)
    | ⟨2, _⟩, ⟨4, _⟩ => exact iff_of_true hadj24 (by decide +revert)
    | ⟨2, _⟩, ⟨5, _⟩ => exact iff_of_false hnot25 (by decide +revert)
    | ⟨3, _⟩, ⟨4, _⟩ => exact iff_of_true hadj34 (by decide +revert)
    | ⟨3, _⟩, ⟨5, _⟩ => exact iff_of_false hnot35 (by decide +revert)
    | ⟨4, _⟩, ⟨5, _⟩ => exact iff_of_true hadj45 (by decide +revert)
    | ⟨_ + 5, _⟩, ⟨_, _⟩ => simp only [Fin.mk_lt_mk] at hxy; omega
    | _, ⟨_ + 6, _⟩ => omega
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
    | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩
    | ⟨4, _⟩, ⟨4, _⟩ => simp only [Fin.mk_lt_mk] at hxy; omega
  exact ⟨heq ▸ cycleFormH6cIsoGraphH6c⟩

private lemma mixed_degrees_not_seven {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hcyc : cycleGraph 7 ≤ G) (hreg : IsMetamourRegular G 2)
    (hdeg : ∀ x : Fin 7, G.degree x = 2 ∨ G.degree x = 4)
    (hdeg0 : G.degree 0 = 2) (hdeg1 : G.degree 1 = 4) : False := by
  obtain ⟨hnbr0, hmm0⟩ := degree_two_neighbors_and_metamours_zero (by omega) hcyc hreg hdeg0
  have hnot04 : ¬G.Adj 0 4 := fun h ↦ by have hv := (hnbr0 4).mp h; simp at hv
  have hnot_mm04 : ¬IsMetamour G 0 4 := fun h ↦ by have hv := (hmm0 4).mp h; simp at hv
  have hdeg4_ne4 : G.degree 4 ≠ 4 := fun hd4 ↦ by
    rcases adj_or_isMetamour_of_degree_eq_sub_three hreg
      (by simpa using hd4) (by decide : (4 : Fin 7) ≠ 0) with hadj | hmm
    · exact hnot04 hadj.symm
    · exact hnot_mm04 hmm.symm
  have hdeg4 : G.degree 4 = 2 := (hdeg 4).resolve_right hdeg4_ne4
  let G' : SimpleGraph (Fin 7) := G.comap (Equiv.addLeft (4 : Fin 7))
  let ψ : G' ≃g G := { toEquiv := Equiv.addLeft (4 : Fin 7), map_rel_iff' := Iff.rfl }
  have hcyc' : cycleGraph 7 ≤ G' := cycleGraph_le_comap_addLeft hcyc 4
  have hreg' : IsMetamourRegular G' 2 := (iso_isMetamourRegular_iff ψ).mpr hreg
  have hψ0 : ψ 0 = 4 := show (4 : Fin 7) + 0 = 4 by decide
  have hψ4 : ψ 4 = 1 := show (4 : Fin 7) + 4 = 1 by decide
  have hdeg0' : G'.degree 0 = 2 := by
    rw [← ψ.degree_eq 0, hψ0]
    exact hdeg4
  obtain ⟨hnbr0', hmm0'⟩ := degree_two_neighbors_and_metamours_zero (by omega) hcyc' hreg' hdeg0'
  have hnot41 : ¬G.Adj 4 1 := by
    intro hadj
    have hadj' : G'.Adj 0 4 := by
      rw [← ψ.map_adj_iff, hψ0, hψ4]
      exact hadj
    have hv := (hnbr0' 4).mp hadj'
    simp at hv
  have hnot_mm41 : ¬IsMetamour G 4 1 := by
    intro hmm
    have hmm' : IsMetamour G' 0 4 := by
      rw [← iso_isMetamour_iff ψ, hψ0, hψ4]
      exact hmm
    have hv := (hmm0' 4).mp hmm'
    simp at hv
  rcases adj_or_isMetamour_of_degree_eq_sub_three hreg
    (by simpa using hdeg1) (by decide : (1 : Fin 7) ≠ 4) with hadj | hmm
  · exact hnot41 hadj.symm
  · exact hnot_mm41 hmm.symm

private lemma exists_consec_diff_degree {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {u w : Fin n} (huw : G.degree u ≠ G.degree w) :
    ∃ k : Fin n, G.degree k ≠ G.degree (k + 1) := by
  by_contra hall
  push Not at hall
  have hconst_nat : ∀ m : ℕ, G.degree (Fin.ofNat n m) = G.degree 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hcast : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one']
        simp [Nat.add_mod]
      rw [hcast, ← hall (Fin.ofNat n m), ih]
  have hconst : ∀ x : Fin n, G.degree x = G.degree 0 := fun x ↦ by
    have hx : Fin.ofNat n x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    rw [← hx]
    exact hconst_nat x.val
  exact huw ((hconst u).trans (hconst w).symm)

private lemma mixed_degrees_fin {n : ℕ} [NeZero n] (hn6 : 6 ≤ n)
    {G₁ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj]
    (hcyc₁ : cycleGraph n ≤ G₁) (hreg₁ : IsMetamourRegular G₁ 2)
    (hM₁ : Nonempty (metamourGraph G₁ ≃g cycleGraph n))
    (hdeg₁ : ∀ x : Fin n, G₁.degree x = 2 ∨ G₁.degree x = n - 3)
    {u₀ w₀ : Fin n} (hu₀ : G₁.degree u₀ = 2) (hw₀ : G₁.degree w₀ = n - 3) :
    Nonempty (G₁ ≃g graphH6c) := by
  obtain ⟨k, hk_ne⟩ := exists_consec_diff_degree (G := G₁) (u := u₀) (w := w₀) (by omega)
  have hex_norm : ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
      Nonempty (G' ≃g G₁) ∧
      cycleGraph n ≤ G' ∧ IsMetamourRegular G' 2 ∧
      Nonempty (metamourGraph G' ≃g cycleGraph n) ∧
      (∀ x : Fin n, G'.degree x = 2 ∨ G'.degree x = n - 3) ∧
      G'.degree 0 = 2 ∧ G'.degree ⟨1, by omega⟩ = n - 3 := by
    have h1_eq : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext <| by
      rw [Fin.val_one']
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rcases hdeg₁ k with hk2 | hknm3
    · have hk1_nm3 : G₁.degree (k + 1) = n - 3 :=
        (hdeg₁ (k + 1)).resolve_left fun h2' ↦ hk_ne (hk2.trans h2'.symm)
      let G' : SimpleGraph (Fin n) := G₁.comap (Equiv.addLeft k)
      let ψ : G' ≃g G₁ := { toEquiv := Equiv.addLeft k, map_rel_iff' := Iff.rfl }
      have hd0 : G'.degree 0 = 2 := by
        rw [← ψ.degree_eq 0]
        change G₁.degree (k + 0) = 2
        rwa [add_zero]
      have hd1 : G'.degree ⟨1, by omega⟩ = n - 3 := by
        rw [h1_eq, ← ψ.degree_eq 1]
        exact hk1_nm3
      exact ⟨G', inferInstance, ⟨ψ⟩, cycleGraph_le_comap_addLeft hcyc₁ k,
        (iso_isMetamourRegular_iff ψ).mpr hreg₁,
        let ⟨χ⟩ := hM₁; ⟨(isoMetamourGraph ψ).trans χ⟩,
        fun x ↦ by rw [← ψ.degree_eq x]; exact hdeg₁ (ψ x), hd0, hd1⟩
    · have hk1_2 : G₁.degree (k + 1) = 2 :=
        (hdeg₁ (k + 1)).resolve_right fun hnm3' ↦ hk_ne (hknm3.trans hnm3'.symm)
      let G_rot : SimpleGraph (Fin n) := G₁.comap (Equiv.addLeft (k + 1))
      let G' : SimpleGraph (Fin n) := G_rot.comap (Equiv.neg (Fin n))
      let ψ : G' ≃g G₁ :=
        { toEquiv := (Equiv.neg (Fin n)).trans (Equiv.addLeft (k + 1))
          map_rel_iff' := Iff.rfl }
      have hd0 : G'.degree 0 = 2 := by
        rw [← ψ.degree_eq 0]
        change G₁.degree ((k + 1) + (-0)) = 2
        rwa [neg_zero, add_zero]
      have hd1 : G'.degree ⟨1, by omega⟩ = n - 3 := by
        rw [h1_eq, ← ψ.degree_eq 1]
        change G₁.degree ((k + 1) + (-1)) = n - 3
        have hsub : (k + 1) + (-1 : Fin n) = k := by abel
        rwa [hsub]
      exact ⟨G', inferInstance, ⟨ψ⟩,
        cycleGraph_le_comap_neg (cycleGraph_le_comap_addLeft hcyc₁ (k + 1)),
        (iso_isMetamourRegular_iff ψ).mpr hreg₁,
        let ⟨χ⟩ := hM₁; ⟨(isoMetamourGraph ψ).trans χ⟩,
        fun x ↦ by rw [← ψ.degree_eq x]; exact hdeg₁ (ψ x), hd0, hd1⟩
  obtain ⟨G', _, ⟨ψ⟩, hcyc', hreg', hM', hdeg', hd0', hd1'⟩ := hex_norm
  have hn_le7 : n ≤ 7 := mixed_degrees_card_le_seven hn6 hcyc' hreg' hd0' hd1'
  have hn_cases : n = 6 ∨ n = 7 := by omega
  rcases hn_cases with rfl | rfl
  · obtain ⟨χ⟩ := mixed_degrees_case_six hcyc' hreg' hM' hd0'
    exact ⟨ψ.symm.trans χ⟩
  · exact False.elim (mixed_degrees_not_seven hcyc' hreg' hdeg' hd0' hd1')

/-- If a finite connected $2$-metamour-regular graph `G` has metamour graph isomorphic to
`cycleGraph (Fintype.card V)`, is Hamiltonian, has every vertex of degree `2` or
`Fintype.card V - 3`, and possesses both a vertex of degree `2` and a vertex of degree
`Fintype.card V - 3`, then `G` is isomorphic to `cycleGraph 5` or `graphH6c`. -/
theorem hamiltonian_deg_two_and_sub_three_iso [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    (hham : G.IsHamiltonian)
    (hdeg : ∀ v : V, G.degree v = 2 ∨ G.degree v = Fintype.card V - 3)
    (h2 : ∃ v : V, G.degree v = 2)
    (hnm3 : ∃ v : V, G.degree v = Fintype.card V - 3) :
    Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g graphH6c) := by
  have hMc : (metamourGraph G).Connected :=
    (connected_metamourGraph_iff_nonempty_iso_cycleGraph hconn hreg).mpr hM
  have hn5 : 5 ≤ Fintype.card V := five_le_card_of_connected_metamourGraph hconn hreg hMc
  by_cases hn_eq5 : Fintype.card V = 5
  · have hreg2 : G.IsRegularOfDegree 2 := fun v ↦ by
      rcases hdeg v with hd | hd <;> omega
    obtain ⟨⟨ψ⟩, _⟩ := metamourGraph_cycle_all_deg_two_iso_cycleGraph_odd hconn hreg hM hreg2
    exact Or.inl ⟨hn_eq5 ▸ ψ⟩
  · set n := Fintype.card V
    have hn6 : 6 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hcont : cycleGraph n ⊑ G :=
      (isHamiltonian_iff_cycleGraph_isContained (by omega)).mp hham
    obtain ⟨f, hf_le⟩ := isContained_iff_exists_le_comap.mp hcont
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [n]⟩
    let e₁ : Fin n ≃ V := Equiv.ofBijective f hf_bij
    let G₁ : SimpleGraph (Fin n) := G.comap e₁
    let φ₁ : G₁ ≃g G := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
    have hcyc₁ : cycleGraph n ≤ G₁ := hf_le
    obtain ⟨v₂, hv₂⟩ := h2
    obtain ⟨v_nm3, hv_nm3⟩ := hnm3
    have hu₀ : G₁.degree (φ₁.symm v₂) = 2 := by
      rw [← φ₁.degree_eq (φ₁.symm v₂), φ₁.apply_symm_apply]
      exact hv₂
    have hw₀ : G₁.degree (φ₁.symm v_nm3) = n - 3 := by
      rw [← φ₁.degree_eq (φ₁.symm v_nm3), φ₁.apply_symm_apply]
      exact hv_nm3
    obtain ⟨χ⟩ := mixed_degrees_fin hn6 hcyc₁ ((iso_isMetamourRegular_iff φ₁).mpr hreg)
      (let ⟨ξ⟩ := hM; ⟨(isoMetamourGraph φ₁).trans ξ⟩)
      (fun x ↦ by rw [← φ₁.degree_eq x]; exact hdeg (φ₁ x)) hu₀ hw₀
    exact Or.inr ⟨φ₁.symm.trans χ⟩

/-! ### 5. Classification of $2$-Metamour-Regular Graphs with Connected Metamour Graph -/

private lemma two_le_degree_of_cycleGraph_le {n : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hcyc : cycleGraph n ≤ H) (x : Fin n) :
    2 ≤ H.degree x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdeg : (cycleGraph (m + 3)).degree x = 2 := cycleGraph_degree_three_le
  exact hdeg ▸ degree_le_of_le hcyc

/-- Every finite connected $2$-metamour-regular graph `G` whose metamour graph is connected has
`5 ≤ Fintype.card V` and satisfies one of:
- `Odd (Fintype.card V)` and `G ≃g cycleGraph (Fintype.card V)`,
- `G ≃g (cycleGraph (Fintype.card V))ᶜ`, or
- `G` is isomorphic to one of `graphH6a`, `graphH6b`, `graphH6c`, `graphH7a`, `graphH7b`. -/
theorem connected_metamourGraph_two_regular_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : (metamourGraph G).Connected) :
    5 ≤ Fintype.card V ∧
      ((Odd (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        Nonempty (G ≃g (cycleGraph (Fintype.card V))ᶜ) ∨
        (Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
          Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b))) := by
  classical
  have hn5 : 5 ≤ Fintype.card V := five_le_card_of_connected_metamourGraph hconn hreg hM
  refine ⟨hn5, ?_⟩
  have hM_iso : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)) :=
    (nonempty_metamourGraph_iso_cycleGraph_of_connected hreg hM).2
  have hntree : ¬G.IsTree := not_isTree_of_connected_metamourGraph hconn hreg hM
  by_cases hham : G.IsHamiltonian
  · by_cases hint : ∃ v : V, 2 < G.degree v ∧ G.degree v < Fintype.card V - 3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hamiltonian_intermediate_degree_iso_graphH7b hreg hM_iso hham hint))))))
    · push Not at hint
      have hdeg_ge2 : ∀ v : V, 2 ≤ G.degree v := by
        set n := Fintype.card V
        have hcont : cycleGraph n ⊑ G :=
          (isHamiltonian_iff_cycleGraph_isContained (by omega)).mp hham
        obtain ⟨f, hf_le⟩ := isContained_iff_exists_le_comap.mp hcont
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [n]⟩
        let e : Fin n ≃ V := Equiv.ofBijective f hf_bij
        let φ : G.comap e ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
        intro v
        have hle := two_le_degree_of_cycleGraph_le (by omega) hf_le (φ.symm v)
        have heq_deg := φ.degree_eq (φ.symm v)
        rw [φ.apply_symm_apply] at heq_deg
        exact heq_deg ▸ hle
      have hdeg_le_nm3 : ∀ v : V, G.degree v ≤ Fintype.card V - 3 := by
        intro v
        have hdegM : (metamourGraph G).degree v = 2 := by
          rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
        have hle : (metamourGraph G).degree v ≤ Gᶜ.degree v :=
          degree_le_of_le (metamourGraph_le_compl G)
        have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
        rw [hdegM, degree_compl] at hle
        omega
      have hdeg_dich : ∀ v : V, G.degree v = 2 ∨ G.degree v = Fintype.card V - 3 := by
        intro v
        have hge := hdeg_ge2 v
        have hle := hdeg_le_nm3 v
        have hni := hint v
        by_cases hgt2 : 2 < G.degree v
        · exact Or.inr (by have := hni hgt2; omega)
        · exact Or.inl (by omega)
      by_cases hall2 : ∀ v : V, G.degree v = 2
      · obtain ⟨hiso, hodd⟩ :=
          metamourGraph_cycle_all_deg_two_iso_cycleGraph_odd hconn hreg hM_iso hall2
        exact Or.inl ⟨hodd, hiso⟩
      · push Not at hall2
        obtain ⟨w, hw_ne2⟩ := hall2
        have hnm3 : ∃ v : V, G.degree v = Fintype.card V - 3 :=
          ⟨w, (hdeg_dich w).resolve_left hw_ne2⟩
        by_cases hall_nm3 : ∀ v : V, G.degree v = Fintype.card V - 3
        · exact Or.inr (Or.inl
            (metamourGraph_cycle_all_deg_sub_three_iso_compl hconn hreg hM_iso hall_nm3))
        · push Not at hall_nm3
          obtain ⟨u, hu_nenm3⟩ := hall_nm3
          have h2 : ∃ v : V, G.degree v = 2 :=
            ⟨u, (hdeg_dich u).resolve_right hu_nenm3⟩
          rcases hamiltonian_deg_two_and_sub_three_iso hconn hreg hM_iso hham hdeg_dich h2 hnm3
            with h5 | hiso6c
          · obtain ⟨φ5⟩ := h5
            have hcard5 : Fintype.card V = 5 := by
              simpa using Fintype.card_congr φ5.toEquiv
            exact Or.inl ⟨hcard5 ▸ ⟨2, rfl⟩, ⟨hcard5.symm ▸ φ5⟩⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hiso6c))))
  · rcases nonHamiltonian_metamourGraph_cycle_iso hconn hreg hM_iso hntree hham
      with h6a | h6b | h7a
    · exact Or.inr (Or.inr (Or.inl h6a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h6b)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7a)))))

/-- Companion formulation of `connected_metamourGraph_two_regular_classification` under the
hypothesis `Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V))`. -/
theorem metamourGraph_cycle_two_regular_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V))) :
    5 ≤ Fintype.card V ∧
      ((Odd (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        Nonempty (G ≃g (cycleGraph (Fintype.card V))ᶜ) ∨
        (Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
          Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b))) :=
  connected_metamourGraph_two_regular_classification hconn hreg
    ((connected_metamourGraph_iff_nonempty_iso_cycleGraph hconn hreg).mpr hM)

end Papers.arxiv_2005_14121
