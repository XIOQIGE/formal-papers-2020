module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi B. Boppana, Joel Brewster Lewis, "The
   tree search game for two players", arXiv:2008.11543, https://arxiv.org/abs/2008.11543.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2008_11543.GameDefs
public import Papers.arxiv_2008_11543.Limbs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal-versus-Optimal Tree Search Game and Fixed-Target Leaf Fairness

This module formalizes, under standard Lean axioms, the complete analysis of the two-player tree
search game when both players play optimally, the characterization of all optimal initial moves on
general finite trees and on path graphs, and the exact fairness (`1 / 2`) of the all-random game
when the fixed hidden target is a leaf of a tree.

## Main declarations

- `Papers.arxiv_2008_11543.oddComponentCount`, `Papers.arxiv_2008_11543.oddComponentCount_def`:
  number of odd-order connected components of `T.induce {v}ᶜ`.
- `Papers.arxiv_2008_11543.optOptWinProb_eq`,
  `Papers.arxiv_2008_11543.optOptWinProb_eq_half_of_even`,
  `Papers.arxiv_2008_11543.optOptWinProb_eq_of_odd`:
  exact first-player win probability under optimal play on every finite tree `T`.
- `Papers.arxiv_2008_11543.optOptMoveWinProb_eq_half_add`,
  `Papers.arxiv_2008_11543.optOptMoveWinProb_eq_optOptWinProb_iff`,
  `Papers.arxiv_2008_11543.optOptMoveWinProb_eq_of_ncard_neighborSet_eq_one`,
  `Papers.arxiv_2008_11543.IsLeafVertex.optOptMoveWinProb_eq`,
  `Papers.arxiv_2008_11543.optOptMoveWinProb_pathGraph_of_even`,
  `Papers.arxiv_2008_11543.optOptMoveWinProb_pathGraph_eq_iff_of_odd`:
  exact move-value formula, characterization of optimal first moves on finite trees, optimality of
  leaves, and specialization to binary search on path graphs.
- `Papers.arxiv_2008_11543.fixedTargetRandWinProb_eq_half_of_ncard_neighborSet_eq_one`,
  `Papers.arxiv_2008_11543.IsLeafVertex.fixedTargetRandWinProb_eq_half`:
  exact fairness (`1 / 2`) of the all-random game when the fixed target is a leaf of a tree.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Optimal-versus-optimal main theorem and optimal-move / path-search remark:
  Section 3 (lines 532–575).
- Fixed-target random game leaf fairness: Section 6.4 (lines 1956–1966).
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Complete Analysis of Optimal-versus-Optimal Play on Trees -/

/-- Number of connected components of `T.induce {v}ᶜ` having odd vertex count. -/
noncomputable def oddComponentCount {V : Type*} (T : SimpleGraph V) (v : V) : ℕ :=
  {C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent | Odd (Nat.card C)}.ncard

/-- Unfolding lemma for `oddComponentCount`. -/
theorem oddComponentCount_def {V : Type*} (T : SimpleGraph V) (v : V) :
    oddComponentCount T v =
      {C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent | Odd (Nat.card C)}.ncard := by
  rfl

private lemma natCard_compl_singleton {V : Type*} [Fintype V] (v : V) :
    Nat.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have h1 : Fintype.card ↥({v} : Set V) = 1 := Fintype.card_unique
  rw [h1]

private lemma sum_natCard_connectedComponent_compl {V : Type*} [Fintype V] (T : SimpleGraph V)
    (v : V) :
    1 + ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (Nat.card C : ℝ) =
      (Fintype.card V : ℝ) := by
  classical
  let H := T.induce ({v}ᶜ : Set V)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  have hsum := H.sum_connectedComponent_ncard_supp
  simp only [SimpleGraph.ConnectedComponent.ncard_supp] at hsum
  have hcard_compl := natCard_compl_singleton v
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact_mod_cast (by omega : 1 + ∑ C : H.ConnectedComponent, Nat.card C = Fintype.card V)

private lemma odd_oddComponentCount_iff {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    Odd (oddComponentCount T v) ↔ Odd (Fintype.card V - 1) := by
  have heq : oddComponentCount T v = (T.induce ({v}ᶜ : Set V)).oddComponents.ncard := by
    simp [oddComponentCount_def, SimpleGraph.oddComponents]
  rw [heq, SimpleGraph.odd_ncard_oddComponents, natCard_compl_singleton]

private def connectedToSimpleGraphEquiv {W : Type*} {G : SimpleGraph W}
    (hG : G.Connected) (C : G.ConnectedComponent) : C ≃ W := by
  have _ : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  exact ⟨fun x ↦ x.1, fun w ↦ ⟨w, Subsingleton.elim (G.connectedComponentMk w) C⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma oddComponentCount_of_ncard_neighborSet_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} (hv : (T.neighborSet v).ncard = 1) :
    oddComponentCount T v = if Odd (Fintype.card V) then 0 else 1 := by
  classical
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hv
  have hvu : T.Adj v u := by
    have : u ∈ T.neighborSet v := by rw [hu]; exact Set.mem_singleton u
    exact this
  have hcard2 : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨v, u, hvu.ne⟩⟩; exact Fintype.one_lt_card
  let H := T.induce ({v}ᶜ : Set V)
  have hconn := (isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hT hv).connected
  have _ : Subsingleton H.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  obtain ⟨w₀⟩ := hconn.nonempty
  let C₀ : H.ConnectedComponent := H.connectedComponentMk w₀
  have hcardC₀ : Nat.card C₀ = Fintype.card V - 1 := by
    rw [Nat.card_congr (connectedToSimpleGraphEquiv hconn C₀), natCard_compl_singleton]
  have hparity : Odd (Fintype.card V - 1) ↔ ¬Odd (Fintype.card V) := by
    rw [Nat.not_odd_iff_even]
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ ⟨k - 1, by omega⟩⟩
    · exact ⟨fun ⟨m, _⟩ ↦ absurd (by omega : 2 * k + 1 = 2 * m + 2) (by omega),
        fun ⟨m, _⟩ ↦ absurd (by omega : 2 * k + 1 = 2 * m) (by omega)⟩
  by_cases hodd : Odd (Fintype.card V)
  · have hnot : ¬Odd (Nat.card C₀) := by rw [hcardC₀, hparity]; exact not_not.mpr hodd
    have hempty : {C : H.ConnectedComponent | Odd (Nat.card C)} = ∅ := by
      ext C; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim C C₀]
    rw [oddComponentCount_def, hempty, Set.ncard_empty]; simp [hodd]
  · have hC₀odd : Odd (Nat.card C₀) := by rw [hcardC₀, hparity]; exact hodd
    have hsing : {C : H.ConnectedComponent | Odd (Nat.card C)} = {C₀} := by
      ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim C C₀, fun h ↦ h ▸ hC₀odd⟩
    rw [oddComponentCount_def, hsing, Set.ncard_singleton]; simp [hodd]

private lemma optOptMoveWinProb_eq_half_add_of_components {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v : V)
    (hcomp : ∀ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      optOptWinProb C.toSimpleGraph =
        1 / 2 + (if Odd (Nat.card C) then 1 / (2 * (Nat.card C : ℝ)) else 0)) :
    optOptMoveWinProb T v =
      1 / 2 + (1 - (oddComponentCount T v : ℝ)) / (2 * (Fintype.card V : ℝ)) := by
  classical
  let H := T.induce ({v}ᶜ : Set V)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have _ : Nonempty V := ⟨v⟩
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_card := sum_natCard_connectedComponent_compl T v
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)] at hsum_card
  rw [optOptMoveWinProb_eq_one_sub,
    tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  have hterm : ∀ C ∈ (Finset.univ : Finset H.ConnectedComponent),
      (Nat.card C : ℝ) * optOptWinProb C.toSimpleGraph =
        (Nat.card C : ℝ) / 2 + (if Odd (Nat.card C) then (1 / 2 : ℝ) else 0) := fun C _ ↦ by
    have hCpos : 0 < Nat.card C := by
      rw [← C.ncard_supp]; exact (Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp
    have hCne : (Nat.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCpos.ne'
    rw [hcomp C]; split_ifs
    · field_simp [hCne]
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_div]
  have hodd_sum : (∑ C : H.ConnectedComponent, if Odd (Nat.card C) then (1 / 2 : ℝ) else 0) =
      (oddComponentCount T v : ℝ) / 2 := by
    have hncard : oddComponentCount T v =
        (Finset.univ.filter fun C : H.ConnectedComponent ↦ Odd (Nat.card C)).card := by
      rw [oddComponentCount_def, ← Finset.coe_filter_univ, Set.ncard_coe_finset]
    rw [hncard, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hodd_sum]; field_simp [hn]; linarith

private lemma optOptWinProb_tree_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      optOptWinProb T =
        1 / 2 + (if Odd (Fintype.card V) then 1 / (2 * (Fintype.card V : ℝ)) else 0) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hcard
    classical
    have _ : Nonempty V := hT.connected.nonempty
    by_cases hn1 : Fintype.card V = 1
    · rw [optOptWinProb_of_card_eq_one T hn1, hn1]
      simp only [show Odd 1 from ⟨0, rfl⟩, ↓reduceIte]; norm_num
    · have hcard2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
      have hmove : ∀ v : V, optOptMoveWinProb T v =
          1 / 2 + (1 - (oddComponentCount T v : ℝ)) / (2 * (Fintype.card V : ℝ)) := fun v ↦ by
        refine optOptMoveWinProb_eq_half_add_of_components T v fun C ↦ ?_
        let _ : Fintype C := Fintype.ofFinite C
        have hCcard : Fintype.card C = Nat.card C := (Nat.card_eq_fintype_card (α := C)).symm
        have hClt : Fintype.card C < n := by
          have hle := Set.ncard_le_ncard (s := C.supp) (t := Set.univ)
            (Set.subset_univ _) (Set.toFinite _)
          rw [C.ncard_supp, ← hCcard, Set.ncard_univ, natCard_compl_singleton] at hle; omega
        have hih := ih (Fintype.card C) hClt (isTree_toSimpleGraph_connectedComponent_compl hT v C)
          rfl
        rwa [hCcard] at hih
      rw [optOptWinProb_eq_sup']
      let _ : DecidableRel T.Adj := Classical.decRel T.Adj
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨vLeaf, hvLeaf_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hvLeaf : (T.neighborSet vLeaf).ncard = 1 := by
        rw [T.ncard_neighborSet vLeaf, hvLeaf_deg]
      refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_) ?_
      · rw [hmove v]; split_ifs with hodd
        · gcongr; linarith
        · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
          obtain ⟨m, hm⟩ := (odd_oddComponentCount_iff T v).mpr ⟨k - 1, by omega⟩
          have h1le : (1 : ℝ) ≤ oddComponentCount T v := by
            exact_mod_cast (by omega : 1 ≤ oddComponentCount T v)
          have hnonpos : (1 - (oddComponentCount T v : ℝ)) / (2 * (Fintype.card V : ℝ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          linarith
      · refine le_trans ?_ (Finset.le_sup' (optOptMoveWinProb T) (Finset.mem_univ vLeaf))
        rw [hmove vLeaf, oddComponentCount_of_ncard_neighborSet_eq_one hT hvLeaf]
        split_ifs <;> norm_num

/-- On every finite tree `T` on `n` vertices, the first player wins with probability `1 / 2` when
`n` is even and `1 / 2 + 1 / (2 * n)` when `n` is odd under optimal play by both players. -/
theorem optOptWinProb_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    optOptWinProb T =
      1 / 2 + (if Odd (Fintype.card V) then 1 / (2 * (Fintype.card V : ℝ)) else 0) :=
  optOptWinProb_tree_ind (Fintype.card V) hT rfl

/-- On every finite tree `T` of even order, the optimal-versus-optimal tree search game is fair
(`optOptWinProb T = 1 / 2`). -/
theorem optOptWinProb_eq_half_of_even {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even (Fintype.card V)) :
    optOptWinProb T = 1 / 2 := by
  rw [optOptWinProb_eq hT, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven),
    add_zero]

/-- On every finite tree `T` of odd order `n`, the first player wins with probability
`1 / 2 + 1 / (2 * n)` under optimal play by both players. -/
theorem optOptWinProb_eq_of_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd (Fintype.card V)) :
    optOptWinProb T = 1 / 2 + 1 / (2 * (Fintype.card V : ℝ)) := by
  rw [optOptWinProb_eq hT, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]

/-- On a finite tree `T`, guessing vertex `v` first gives optimal-play win probability
`1 / 2 + (1 - oddComponentCount T v) / (2 * n)`. -/
theorem optOptMoveWinProb_eq_half_add {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    optOptMoveWinProb T v =
      1 / 2 + (1 - (oddComponentCount T v : ℝ)) / (2 * (Fintype.card V : ℝ)) := by
  refine optOptMoveWinProb_eq_half_add_of_components T v fun C ↦ ?_
  let _ : Fintype C := Fintype.ofFinite C
  have hCcard : Fintype.card C = Nat.card C := (Nat.card_eq_fintype_card (α := C)).symm
  have h := optOptWinProb_eq (isTree_toSimpleGraph_connectedComponent_compl hT v C)
  rwa [hCcard] at h

/-- Characterization of optimal first moves on a finite tree `T`: a move `v` is optimal if and only
if `T \ {v}` has `0` odd components (when `|V|` is odd) or `1` odd component (when `|V|` is
even). -/
theorem optOptMoveWinProb_eq_optOptWinProb_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    optOptMoveWinProb T v = optOptWinProb T ↔
      oddComponentCount T v = if Odd (Fintype.card V) then 0 else 1 := by
  have hpos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; positivity
  rw [optOptMoveWinProb_eq_half_add hT v, optOptWinProb_eq hT]
  split_ifs with hodd
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
    have h' : 1 - (oddComponentCount T v : ℝ) = 1 := (div_left_inj₀ hpos.ne').mp (by linarith)
    exact_mod_cast (by linarith : (oddComponentCount T v : ℝ) = 0)
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
    have h' : 1 - (oddComponentCount T v : ℝ) = 0 := (div_eq_zero_iff.mp (by linarith :
      (1 - (oddComponentCount T v : ℝ)) / (2 * (Fintype.card V : ℝ)) = 0)).resolve_right hpos.ne'
    exact_mod_cast (by linarith : (oddComponentCount T v : ℝ) = 1)

/-- Choosing a leaf (`(T.neighborSet v).ncard = 1`) is always an optimal first move on a finite
tree `T`. -/
theorem optOptMoveWinProb_eq_of_ncard_neighborSet_eq_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} (hv : (T.neighborSet v).ncard = 1) :
    optOptMoveWinProb T v = optOptWinProb T := by
  let _ : Fintype V := Fintype.ofFinite V
  exact (optOptMoveWinProb_eq_optOptWinProb_iff hT v).mpr
    (oddComponentCount_of_ncard_neighborSet_eq_one hT hv)

/-- Choosing a leaf vertex (`IsLeafVertex T v`) is always an optimal first move on a finite tree
`T`. -/
theorem IsLeafVertex.optOptMoveWinProb_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    {v : V} (hv : IsLeafVertex T v) (hT : T.IsTree) :
    optOptMoveWinProb T v = optOptWinProb T :=
  optOptMoveWinProb_eq_of_ncard_neighborSet_eq_one hT (isLeafVertex_def T v |>.mp hv)

private lemma pathGraph_compl_reachable_iff {n : ℕ} (i : Fin n) (x y : ↥({i}ᶜ : Set (Fin n))) :
    ((SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))).Reachable x y ↔
      ((x.1 : ℕ) < (i : ℕ) ↔ (y.1 : ℕ) < (i : ℕ)) := by
  let H := (SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))
  refine ⟨fun ⟨p⟩ ↦ ?_, fun hside ↦ ?_⟩
  · induction p with
    | nil => rfl
    | @cons a b _ hab p' ih =>
      have ha_ne : (a.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne a.2
      have hb_ne : (b.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne b.2
      have hadj : (a.1 : ℕ) + 1 = (b.1 : ℕ) ∨ (b.1 : ℕ) + 1 = (a.1 : ℕ) :=
        SimpleGraph.pathGraph_adj.mp hab
      exact (by omega : (a.1 : ℕ) < (i : ℕ) ↔ (b.1 : ℕ) < (i : ℕ)).trans (ih p'.reachable)
  · have hx_ne : (x.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne x.2
    have hy_ne : (y.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne y.2
    have hwalk : ∀ (d a : ℕ) (ha : a + d < n) (hno : ∀ m, a ≤ m → m ≤ a + d → m ≠ (i : ℕ))
        (u v : ↥({i}ᶜ : Set (Fin n))), (u.1 : ℕ) = a → (v.1 : ℕ) = a + d → H.Reachable u v := by
      intro d; induction d with
      | zero => intro _ _ _ u v hu hv; exact (Subtype.ext (Fin.ext (by omega)) : u = v) ▸ .rfl
      | succ d ih =>
        intro a ha hno u v hu hv
        let w : ↥({i}ᶜ : Set (Fin n)) :=
          ⟨⟨a + d, by omega⟩, fun h ↦ hno (a + d) (by omega) (by omega) (congrArg Fin.val h)⟩
        have hadj : H.Adj w v := SimpleGraph.pathGraph_adj.mpr
          (Or.inl (by change (a + d) + 1 = (v.1 : ℕ); omega))
        exact (ih a (by omega) (fun m hm1 hm2 ↦ hno m hm1 (by omega)) u w hu rfl).trans
          hadj.reachable
    rcases le_total (x.1 : ℕ) (y.1 : ℕ) with hxy | hyx
    · exact hwalk ((y.1 : ℕ) - (x.1 : ℕ)) (x.1 : ℕ) (by have := y.1.2; omega)
        (fun m hm1 hm2 ↦ by omega) x y rfl (by omega)
    · exact (hwalk ((x.1 : ℕ) - (y.1 : ℕ)) (y.1 : ℕ) (by have := x.1.2; omega)
        (fun m hm1 hm2 ↦ by omega) y x rfl (by omega)).symm

private lemma oddComponentCount_pathGraph {n : ℕ} (i : Fin n) :
    oddComponentCount (SimpleGraph.pathGraph n) i =
      (if Odd (i : ℕ) then 1 else 0) + (if Odd (n - 1 - (i : ℕ)) then 1 else 0) := by
  classical
  let H := (SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hi_lt : (i : ℕ) < n := i.2
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hi_lt
  have hsupp_lt : ∀ (x : ↥({i}ᶜ : Set (Fin n))), (x.1 : ℕ) < (i : ℕ) →
      Nat.card (H.connectedComponentMk x) = (i : ℕ) := fun x hx ↦ by
    rw [← (H.connectedComponentMk x).ncard_supp]
    have hsupp : (H.connectedComponentMk x).supp =
        {y : ↥({i}ᶜ : Set (Fin n)) | (y.1 : ℕ) < (i : ℕ)} := by
      ext y; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        pathGraph_compl_reachable_iff]; simp [hx]
    rw [hsupp, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr ⟨fun y ↦ (⟨(y.1.1 : ℕ), y.2⟩ : Fin (i : ℕ)),
      fun k ↦ ⟨⟨⟨k.1, k.2.trans hi_lt⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩, k.2⟩,
      fun _ ↦ Subtype.ext (Subtype.ext (Fin.ext rfl)), fun _ ↦ Fin.ext rfl⟩).trans
      (Nat.card_fin (i : ℕ))
  have hsupp_gt : ∀ (x : ↥({i}ᶜ : Set (Fin n))), ¬(x.1 : ℕ) < (i : ℕ) →
      Nat.card (H.connectedComponentMk x) = n - 1 - (i : ℕ) := fun x hx ↦ by
    rw [← (H.connectedComponentMk x).ncard_supp]
    have hsupp : (H.connectedComponentMk x).supp =
        {y : ↥({i}ᶜ : Set (Fin n)) | (i : ℕ) < (y.1 : ℕ)} := by
      ext y; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        pathGraph_compl_reachable_iff, Set.mem_ofPred_eq]
      have := Fin.val_ne_of_ne y.2; simp only [hx, iff_false]; omega
    rw [hsupp, ← Nat.card_coe_set_eq]
    let eGt : {y : ↥({i}ᶜ : Set (Fin n)) | (i : ℕ) < (y.1 : ℕ)} ≃ Fin (n - 1 - (i : ℕ)) :=
      { toFun := fun y ↦ ⟨(y.1.1 : ℕ) - ((i : ℕ) + 1), by
          have h1 : (i : ℕ) < (y.1.1 : ℕ) := y.2; have h2 := y.1.1.2; omega⟩
        invFun := fun k ↦ ⟨⟨⟨(i : ℕ) + 1 + k.1, by have := k.2; omega⟩, fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega⟩, by
          change (i : ℕ) < (i : ℕ) + 1 + k.1; omega⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (Fin.ext (by
          dsimp only; have h1 : (i : ℕ) < (y.1.1 : ℕ) := y.2; omega)))
        right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
    exact (Nat.card_congr eGt).trans (Nat.card_fin _)
  rw [oddComponentCount_def, ← Finset.coe_filter_univ, Set.ncard_coe_finset, Finset.card_filter]
  by_cases hL : 0 < (i : ℕ)
  · let xL : ↥({i}ᶜ : Set (Fin n)) := ⟨⟨0, hn_pos⟩, fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega⟩
    let CL := H.connectedComponentMk xL
    have hxL : (xL.1 : ℕ) < (i : ℕ) := hL
    by_cases hR : (i : ℕ) + 1 < n
    · let xR : ↥({i}ᶜ : Set (Fin n)) := ⟨⟨(i : ℕ) + 1, hR⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
      let CR := H.connectedComponentMk xR
      have hxR : ¬(xR.1 : ℕ) < (i : ℕ) := by change ¬(i : ℕ) + 1 < (i : ℕ); omega
      have hne_LR : CL ≠ CR := fun heq ↦
        hxR (((pathGraph_compl_reachable_iff i xL xR).mp
          (SimpleGraph.ConnectedComponent.eq.mp heq)).mp hxL)
      have huniv : (Finset.univ : Finset H.ConnectedComponent) = {CL, CR} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        refine C.ind fun y ↦ ?_
        by_cases hy : (y.1 : ℕ) < (i : ℕ)
        · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr
            ((pathGraph_compl_reachable_iff i y xL).mpr (by simp [hy, hxL])))
        · exact Or.inr (SimpleGraph.ConnectedComponent.eq.mpr
            ((pathGraph_compl_reachable_iff i y xR).mpr (by simp [hy, hxR])))
      rw [huniv, Finset.sum_pair hne_LR, hsupp_lt xL hxL, hsupp_gt xR hxR]
    · have huniv : (Finset.univ : Finset H.ConnectedComponent) = {CL} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        refine C.ind fun y ↦ SimpleGraph.ConnectedComponent.eq.mpr
          ((pathGraph_compl_reachable_iff i y xL).mpr (by
            have := Fin.val_ne_of_ne y.2; have := y.1.2
            simp [show (y.1 : ℕ) < (i : ℕ) by omega, hxL]))
      rw [huniv, Finset.sum_singleton, hsupp_lt xL hxL, show n - 1 - (i : ℕ) = 0 by omega]; simp
  · have hi0 : (i : ℕ) = 0 := by omega
    by_cases hR : 1 < n
    · let xR : ↥({i}ᶜ : Set (Fin n)) := ⟨⟨1, hR⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
      let CR := H.connectedComponentMk xR
      have hxR : ¬(xR.1 : ℕ) < (i : ℕ) := by change ¬1 < (i : ℕ); omega
      have huniv : (Finset.univ : Finset H.ConnectedComponent) = {CR} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        refine C.ind fun y ↦ SimpleGraph.ConnectedComponent.eq.mpr
          ((pathGraph_compl_reachable_iff i y xR).mpr
            (by simp [show ¬(y.1 : ℕ) < (i : ℕ) by omega, hxR]))
      rw [huniv, Finset.sum_singleton, hsupp_gt xR hxR, hi0]; simp
    · have hn1 : n = 1 := by omega
      have hempty : IsEmpty H.ConnectedComponent := by
        have hsub : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (by simp [hn1])
        exact SimpleGraph.isEmpty_connectedComponent_iff.mpr
          ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x i)⟩
      simp [hi0, hn1]

/-- On a path graph `pathGraph n` of even order `n`, every initial guess `i : Fin n` is optimal. -/
theorem optOptMoveWinProb_pathGraph_of_even {n : ℕ} (heven : Even n) (i : Fin n) :
    optOptMoveWinProb (SimpleGraph.pathGraph n) i = optOptWinProb (SimpleGraph.pathGraph n) := by
  have hT : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr i.pos.ne'
  rw [optOptMoveWinProb_eq_optOptWinProb_iff hT i, Fintype.card_fin, oddComponentCount_pathGraph]
  simp only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte]
  obtain ⟨k, hk⟩ := heven; have hi_lt : (i : ℕ) < n := i.2
  by_cases ho : Odd (i : ℕ)
  · have ⟨m, hm⟩ := ho
    have hnot : ¬Odd (n - 1 - (i : ℕ)) := Nat.not_odd_iff_even.mpr ⟨k - m - 1, by omega⟩
    simp [ho, hnot]
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
    have hodd_r : Odd (n - 1 - (i : ℕ)) := ⟨k - m - 1, by omega⟩
    simp [ho, hodd_r]

/-- On a path graph `pathGraph n` of odd order `n`, an initial guess `i : Fin n` is optimal if and
only if its 1-indexed label `(i : ℕ) + 1` is odd. -/
theorem optOptMoveWinProb_pathGraph_eq_iff_of_odd {n : ℕ} (hodd : Odd n) (i : Fin n) :
    optOptMoveWinProb (SimpleGraph.pathGraph n) i = optOptWinProb (SimpleGraph.pathGraph n) ↔
      Odd ((i : ℕ) + 1) := by
  have hT : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr i.pos.ne'
  rw [optOptMoveWinProb_eq_optOptWinProb_iff hT i, Fintype.card_fin, oddComponentCount_pathGraph]
  simp only [hodd, ↓reduceIte]
  obtain ⟨k, hk⟩ := hodd; have hi_lt : (i : ℕ) < n := i.2
  by_cases ho : Odd (i : ℕ)
  · have ⟨m, hm⟩ := ho
    have hodd_r : Odd (n - 1 - (i : ℕ)) := ⟨k - m - 1, by omega⟩
    have hnot_i1 : ¬Odd ((i : ℕ) + 1) := Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
    simp [ho, hodd_r, hnot_i1]
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
    have hnot_r : ¬Odd (n - 1 - (i : ℕ)) := Nat.not_odd_iff_even.mpr ⟨k - m, by omega⟩
    have hodd_i1 : Odd ((i : ℕ) + 1) := ⟨m, by omega⟩
    simp [ho, hnot_r, hodd_i1]

/-! ### 2. Fixed-Target Leaf Fairness -/

private lemma fixedTargetRand_leaf_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n → ∀ {t : V}, (T.neighborSet t).ncard = 1 →
      fixedTargetRandWinProb T t = 1 / 2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hcard t ht_leaf
    classical
    obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp ht_leaf
    have htu : T.Adj t u := by
      have : u ∈ T.neighborSet t := by rw [hu_eq]; exact Set.mem_singleton u
      exact this
    have htu_ne : t ≠ u := htu.ne
    have hcard2 : 2 ≤ Fintype.card V := by
      have : Nontrivial V := ⟨⟨t, u, htu_ne⟩⟩; exact Fintype.one_lt_card
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [fixedTargetRandWinProb_eq, one_div_mul_eq_div]
    have hterm : ∀ v : V,
        (if hvt : v = t then (1 : ℝ)
          else 1 - fixedTargetRandWinProb
            (T.induce (targetCompFinset T Finset.univ v t : Set V))
            ⟨t, self_mem_targetCompFinset T (Finset.mem_univ t) hvt⟩) =
        if v = t then 1 else if v = u then 0 else 1 / 2 := fun v ↦ by
      split_ifs with hvt hvu
      · rfl
      · subst hvu
        have hsing : targetCompFinset T Finset.univ v t = {t} := by
          ext w; rw [mem_targetCompFinset_iff, Finset.mem_singleton]
          refine ⟨fun ⟨_, _, ⟨p⟩⟩ ↦ ?_, fun hwt ↦ ?_⟩
          · cases p with
            | nil => rfl
            | @cons _ z _ htz _ =>
              have hz_mem : z.1 ∈ T.neighborSet t := htz
              rw [hu_eq, Set.mem_singleton_iff] at hz_mem; exact False.elim (z.2.2 hz_mem)
          · rw [hwt]; exact ⟨⟨Finset.mem_univ t, htu_ne⟩, ⟨Finset.mem_univ t, htu_ne⟩, .rfl⟩
        have hcard1 : Fintype.card ↥(targetCompFinset T Finset.univ v t : Set V) = 1 := by
          simp [hsing]
        rw [fixedTargetRandWinProb_of_card_eq_one _ hcard1]; ring
      · let U' := targetCompFinset T Finset.univ v t
        let H := T.induce (U' : Set V)
        have hHtree : H.IsTree := isTree_induce_targetCompFinset_univ hT hvt
        have htU' := self_mem_targetCompFinset T (Finset.mem_univ t) hvt
        have huU' := (mem_targetCompFinset_iff T Finset.univ v t u).mpr
          ⟨⟨Finset.mem_univ t, Ne.symm hvt⟩, ⟨Finset.mem_univ u, Ne.symm hvu⟩,
            SimpleGraph.Adj.reachable
              (G := T.induce (((Finset.univ : Finset V) : Set V) \ {v})) htu⟩
        have htH_leaf : (H.neighborSet ⟨t, htU'⟩).ncard = 1 := by
          have hnb : H.neighborSet ⟨t, htU'⟩ = {⟨u, huU'⟩} := by
            ext ⟨w, _⟩
            simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, Subtype.mk.injEq]
            exact ⟨fun htw ↦ by
              have hw_mem : w ∈ T.neighborSet t := htw; simpa [hu_eq] using hw_mem,
              fun hwu ↦ hwu ▸ htu⟩
          rw [hnb, Set.ncard_singleton]
        have hlt : Fintype.card ↥(U' : Set V) < n := by
          have hc : Fintype.card ↥(U' : Set V) = U'.card := Fintype.card_coe U'
          rw [hc, ← hcard, ← Finset.card_univ]
          exact card_targetCompFinset_lt T (Finset.mem_univ v) t
        rw [ih (Fintype.card ↥(U' : Set V)) hlt hHtree rfl htH_leaf]; norm_num
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
    have hu_mem : u ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨htu_ne.symm, Finset.mem_univ u⟩
    rw [(Finset.insert_erase (Finset.mem_univ t)).symm,
      Finset.sum_insert (Finset.notMem_erase t Finset.univ),
      (Finset.insert_erase hu_mem).symm,
      Finset.sum_insert (Finset.notMem_erase u (Finset.univ.erase t))]
    simp only [↓reduceIte, htu_ne.symm]
    rw [Finset.sum_congr rfl (fun v hv ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1] :
      ∀ v ∈ (Finset.univ.erase t).erase u,
        (if v = t then (1 : ℝ) else if v = u then 0 else 1 / 2) = 1 / 2),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hu_mem,
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
      show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega, Nat.cast_sub hcard2,
      Nat.cast_ofNat]
    field_simp [hn_ne]; ring

/-- If the fixed target `t` is a leaf of a finite tree `T` (`(T.neighborSet t).ncard = 1`), then
the all-random tree search game with fixed target `t` is fair (`fixedTargetRandWinProb T t = 1/2`).
-/
theorem fixedTargetRandWinProb_eq_half_of_ncard_neighborSet_eq_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {t : V} (ht : (T.neighborSet t).ncard = 1) :
    fixedTargetRandWinProb T t = 1 / 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  exact fixedTargetRand_leaf_ind (Fintype.card V) hT rfl ht

/-- If the fixed target `t` is a leaf vertex (`IsLeafVertex T t`) of a finite tree `T`, then the
all-random tree search game with fixed target `t` is fair (`fixedTargetRandWinProb T t = 1 / 2`). -/
theorem IsLeafVertex.fixedTargetRandWinProb_eq_half {V : Type*} [Finite V] {T : SimpleGraph V}
    {t : V} (ht : IsLeafVertex T t) (hT : T.IsTree) :
    fixedTargetRandWinProb T t = 1 / 2 :=
  fixedTargetRandWinProb_eq_half_of_ncard_neighborSet_eq_one hT (isLeafVertex_def T t |>.mp ht)

end Papers.arxiv_2008_11543
