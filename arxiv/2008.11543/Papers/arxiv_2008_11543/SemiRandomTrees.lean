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

public import Papers.arxiv_2008_11543.SemiRandomStarsPaths

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2008_11543.SemiRandomSuboptimalLeaves
import Papers.arxiv_2008_11543.SmallTrees

/-!
# General Tree Bounds and Extremal Conjecture in the Semi-Random Tree Search Game

This module formalizes, under standard Lean axioms, the general tree analysis for the semi-random
two-player tree search game (one optimal player versus one uniform-random player): the path-versus-
star extremal conjecture and its unconditional verification for trees of order at most five, the
universal upper bounds showing that star trees maximize both first- and second-player optimal win
probabilities among all trees of fixed order, and the universal $9 / 16$ lower bounds derived via
five-limb linear inequalities.

## Main declarations

- `Papers.arxiv_2008_11543.OptRandExtremaConjecture`,
  `Papers.arxiv_2008_11543.optRandExtremaConjecture_def`,
  `Papers.arxiv_2008_11543.optRandExtremaConjecture_iff_forall_isTree`,
  `Papers.arxiv_2008_11543.optRandWinProb_bounds_path_star_of_card_le_five`:
  the path-versus-star extremal conjecture and its unconditional verification for trees of order
  at most five.
- `Papers.arxiv_2008_11543.starOddCentralBinom_bridgeReachSet_add_le`,
  `Papers.arxiv_2008_11543.sum_tsum_starOddCentralBinom_le`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_le_starTree`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_le_starTree`,
  `Papers.arxiv_2008_11543.optRandWinProb_le_starTree`:
  edgewise central-binomial subadditivity and universal star upper bounds on general finite trees.
- `Papers.arxiv_2008_11543.optRandLowerDelta`, `Papers.arxiv_2008_11543.optRandLowerDelta_def`,
  `Papers.arxiv_2008_11543.twelve_le_five_limb_linear_comb`,
  `Papers.arxiv_2008_11543.optRandWinProb_refined_lower_bounds`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_gt_nine_sixteenths`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_ge_nine_sixteenths_sub`,
  `Papers.arxiv_2008_11543.optRandWinProb_lower_bounds`:
  refined and asymptotic $(9 / 16)$ lower bounds for general finite trees.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`), Section 4.3
(lines 927–1329):
- Conjecture 4.9 (, lines 934–943):
  `OptRandExtremaConjecture`, `optRandExtremaConjecture_def`,
  `optRandExtremaConjecture_iff_forall_isTree`, and
  `optRandWinProb_bounds_path_star_of_card_le_five`.
- Theorem 4.10 (, lines 945–952 and 1035–1131):
  `starOddCentralBinom_bridgeReachSet_add_le`, `sum_tsum_starOddCentralBinom_le`,
  `optRandFirstWinProb_le_starTree`, `optRandSecondWinProb_le_starTree`, and
  `optRandWinProb_le_starTree`.
- Theorem 4.12 (lines 1211–1328):
  `optRandLowerDelta`, `optRandLowerDelta_def`, `twelve_le_five_limb_linear_comb`,
  `optRandWinProb_refined_lower_bounds`, `optRandFirstWinProb_gt_nine_sixteenths`,
  `optRandSecondWinProb_ge_nine_sixteenths_sub`, and `optRandWinProb_lower_bounds`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Extremal Path-vs-Star Conjecture and Small-Order Verification ($n \le 5$) -/

section ExtremaConjecture

/-- Extremal conjecture for the semi-random tree search game: among all trees on `n` vertices,
`SimpleGraph.pathGraph n` minimizes and `starTree n` maximizes both `optRandFirstWinProb` and
`optRandSecondWinProb`. -/
@[expose] def OptRandExtremaConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (T : SimpleGraph (Fin n)), T.IsTree →
    optRandFirstWinProb (SimpleGraph.pathGraph n) ≤ optRandFirstWinProb T ∧
    optRandFirstWinProb T ≤ optRandFirstWinProb (starTree n) ∧
    optRandSecondWinProb (SimpleGraph.pathGraph n) ≤ optRandSecondWinProb T ∧
    optRandSecondWinProb T ≤ optRandSecondWinProb (starTree n)

/-- Definitional unfolding of `OptRandExtremaConjecture`. -/
theorem optRandExtremaConjecture_def :
    OptRandExtremaConjecture ↔
      ∀ ⦃n : ℕ⦄ (T : SimpleGraph (Fin n)), T.IsTree →
        optRandFirstWinProb (SimpleGraph.pathGraph n) ≤ optRandFirstWinProb T ∧
        optRandFirstWinProb T ≤ optRandFirstWinProb (starTree n) ∧
        optRandSecondWinProb (SimpleGraph.pathGraph n) ≤ optRandSecondWinProb T ∧
        optRandSecondWinProb T ≤ optRandSecondWinProb (starTree n) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `OptRandExtremaConjecture` across all finite vertex
types `V : Type u`. -/
theorem optRandExtremaConjecture_iff_forall_isTree.{u} :
    OptRandExtremaConjecture ↔
      ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
        optRandFirstWinProb (SimpleGraph.pathGraph (Fintype.card V)) ≤ optRandFirstWinProb T ∧
        optRandFirstWinProb T ≤ optRandFirstWinProb (starTree (Fintype.card V)) ∧
        optRandSecondWinProb (SimpleGraph.pathGraph (Fintype.card V)) ≤ optRandSecondWinProb T ∧
        optRandSecondWinProb T ≤ optRandSecondWinProb (starTree (Fintype.card V)) := by
  constructor
  · intro hconj V _ T hT
    let e := Fintype.equivFin V
    let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
    let φ : T ≃g T' :=
      { toEquiv := e, map_rel_iff' := by intro x y; simp only [T', SimpleGraph.comap_adj]; simp }
    rw [Iso.optRandFirstWinProb_eq φ, Iso.optRandSecondWinProb_eq φ]
    exact hconj T' (φ.isTree_iff.mp hT)
  · intro hall n T hT
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap ULift.down
    let ψ : T ≃g T' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := by intro x y; rfl }
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by
      rw [Fintype.card_ulift, Fintype.card_fin]
    have hb := hall (T := T') (ψ.isTree_iff.mp hT)
    rwa [hcard, ← Iso.optRandFirstWinProb_eq ψ, ← Iso.optRandSecondWinProb_eq ψ] at hb

/-- Unconditional verification of the path-versus-star extremal bounds for all finite trees of
order at most `5`. -/
theorem optRandWinProb_bounds_path_star_of_card_le_five {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V ≤ 5) :
    optRandFirstWinProb (SimpleGraph.pathGraph (Fintype.card V)) ≤ optRandFirstWinProb T ∧
    optRandFirstWinProb T ≤ optRandFirstWinProb (starTree (Fintype.card V)) ∧
    optRandSecondWinProb (SimpleGraph.pathGraph (Fintype.card V)) ≤ optRandSecondWinProb T ∧
    optRandSecondWinProb T ≤ optRandSecondWinProb (starTree (Fintype.card V)) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases hn3 : Fintype.card V ≤ 3
  · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three hT hn3
    rw [Iso.optRandFirstWinProb_eq e, Iso.optRandSecondWinProb_eq e]
    refine ⟨le_rfl, ?_, le_rfl, ?_⟩
    · by_cases h1 : Fintype.card V = 1
      · rw [h1, Iso.optRandFirstWinProb_eq pathGraphOneIsoStarTree]
      · by_cases h2 : Fintype.card V = 2
        · rw [h2, Iso.optRandFirstWinProb_eq pathGraphTwoIsoStarTree]
        · rw [show Fintype.card V = 3 by omega,
            Iso.optRandFirstWinProb_eq pathGraphThreeIsoStarTree]
    · by_cases h1 : Fintype.card V = 1
      · rw [h1, Iso.optRandSecondWinProb_eq pathGraphOneIsoStarTree]
      · by_cases h2 : Fintype.card V = 2
        · rw [h2, Iso.optRandSecondWinProb_eq pathGraphTwoIsoStarTree]
        · rw [show Fintype.card V = 3 by omega,
            Iso.optRandSecondWinProb_eq pathGraphThreeIsoStarTree]
  · by_cases hn4 : Fintype.card V = 4
    · have hp4 := optRandFirstWinProb_pathGraph (n := 4) (by decide)
      have hq4 := optRandSecondWinProb_pathGraph (n := 4) (by decide)
      simp only [pathOptFirstSeq_four, pathOptSecondSeq_four] at hp4 hq4
      rcases iso_of_isTree_card_eq_four hT hn4 with h | h <;> obtain ⟨e⟩ := h
      · rw [hn4, Iso.optRandFirstWinProb_eq e, Iso.optRandSecondWinProb_eq e, hp4, hq4,
          optRandFirstWinProb_starTree_four, optRandSecondWinProb_starTree_four]
        norm_num
      · rw [hn4, Iso.optRandFirstWinProb_eq e, Iso.optRandSecondWinProb_eq e, hp4, hq4,
          optRandFirstWinProb_starTree_four, optRandSecondWinProb_starTree_four]
        norm_num
    · have hn5 : Fintype.card V = 5 := by omega
      have hp5 := optRandFirstWinProb_pathGraph (n := 5) (by decide)
      have hq5 := optRandSecondWinProb_pathGraph (n := 5) (by decide)
      simp only [pathOptFirstSeq_five, pathOptSecondSeq_five] at hp5 hq5
      have hs1 : optRandFirstWinProb (starTree 5) = 13 / 20 := by
        rw [optRandFirstWinProb_starTree (by decide),
          ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Odd 5) h]
        norm_num [Nat.choose]
      have hs2 : optRandSecondWinProb (starTree 5) = 8 / 15 := by
        rw [optRandSecondWinProb_starTree (by decide),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬Even 5)]
        norm_num
      rcases iso_of_isTree_card_eq_five hT hn5 with h | h | h <;> obtain ⟨e⟩ := h
      · rw [hn5, Iso.optRandFirstWinProb_eq e, Iso.optRandSecondWinProb_eq e,
          hp5, hq5, hs1, hs2]
        norm_num
      · rw [hn5, Iso.optRandFirstWinProb_eq e, Iso.optRandSecondWinProb_eq e,
          optRandFirstWinProb_spiderGraph_two_one_one,
          optRandSecondWinProb_spiderGraph_two_one_one, hp5, hq5, hs1, hs2]
        norm_num
      · rw [hn5, Iso.optRandFirstWinProb_eq e, Iso.optRandSecondWinProb_eq e,
          hp5, hq5, hs1, hs2]
        norm_num

end ExtremaConjecture

/-! ### 2. Universal Star Upper Bounds on General Finite Trees -/

section StarUpperBounds

private lemma sum_mul_optRandSecondWinProb_starTree_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : ℝ) * optRandSecondWinProb (starTree (f i))) ≤
      ((∑ i ∈ s, f i : ℕ) : ℝ) * optRandSecondWinProb (starTree (∑ i ∈ s, f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_le_add_right ih _).trans
      (superadditive_mul_optRandSecondWinProb_starTree (f a) (∑ i ∈ s, f i))

/-- For any edge `{v, w}` of a finite tree `T`, the odd-index normalized central binomial values on
the two complementary subtrees satisfy
`C(|T_{v, w}|) + C(|T_{w, v}|) ≤ 1 + C(|V| - 1)`. -/
theorem starOddCentralBinom_bridgeReachSet_add_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v w : V} (hvw : T.Adj v w) :
    starOddCentralBinom (T.bridgeReachSet w v).ncard +
        starOddCentralBinom (T.bridgeReachSet v w).ncard ≤
      1 + starOddCentralBinom (Fintype.card V - 1) := by
  have hw_pos : 0 < (T.bridgeReachSet w v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, T.self_mem_bridgeReachSet w v⟩
  have hv_pos : 0 < (T.bridgeReachSet v w).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, T.self_mem_bridgeReachSet v w⟩
  have hsum := hT.ncard_bridgeReachSet_add_swap hvw
  have hle := starOddCentralBinom_add_le hw_pos hv_pos
  rwa [Nat.add_comm (T.bridgeReachSet w v).ncard, hsum] at hle

/-- Across all vertices `v : V` and connected components `C` of `T \ {v}` in a finite tree `T`,
the sum of `starOddCentralBinom (Nat.card C)` is at most
`(|V| - 1) * (1 + starOddCentralBinom (|V| - 1))`. -/
theorem sum_tsum_starOddCentralBinom_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      starOddCentralBinom (Nat.card C)) ≤
      ((Fintype.card V : ℝ) - 1) * (1 + starOddCentralBinom (Fintype.card V - 1)) := by
  rw [sum_tsum_comp_eq_sum_limbNumber_real T starOddCentralBinom]
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr hT.connected.nonempty
  set S := ∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ) * starOddCentralBinom k
  have hrefl : S = ∑ k ∈ Finset.Ico 1 n,
      (limbNumber T (k : ℤ) : ℝ) * starOddCentralBinom (n - k) := by
    refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun b hb ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk ⊢; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_Ico] at hb; exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hk
      rw [limbNumber_sub hT (k : ℤ), ← (show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega),
        Nat.sub_sub_self hk.2.le]
  have hpair : ∀ k ∈ Finset.Ico 1 n,
      starOddCentralBinom k + starOddCentralBinom (n - k) ≤
        1 + starOddCentralBinom (n - 1) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hle := starOddCentralBinom_add_le hk.1 (by omega : 0 < n - k)
    rwa [Nat.add_sub_of_le hk.2.le] at hle
  have hdouble : 2 * S ≤ 2 * (((n : ℝ) - 1) * (1 + starOddCentralBinom (n - 1))) := by
    calc
      2 * S = (∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ) * starOddCentralBinom k) +
            ∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ) * starOddCentralBinom (n - k) := by
          rw [two_mul, ← hrefl]
      _ = ∑ k ∈ Finset.Ico 1 n,
            (limbNumber T (k : ℤ) : ℝ) *
              (starOddCentralBinom k + starOddCentralBinom (n - k)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (mul_add _ _ _).symm
      _ ≤ ∑ k ∈ Finset.Ico 1 n,
            (limbNumber T (k : ℤ) : ℝ) * (1 + starOddCentralBinom (n - 1)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hpair k hk) (Nat.cast_nonneg _)
      _ = (∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ)) *
            (1 + starOddCentralBinom (n - 1)) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (((n : ℝ) - 1) * (1 + starOddCentralBinom (n - 1))) := by
          have hsum_limb := congrArg (Nat.cast (R := ℝ)) (sum_Ico_limbNumber hT)
          rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1,
            Nat.cast_one] at hsum_limb
          rw [hsum_limb]; ring
  linarith

private lemma natCard_compl_component_lt {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V)
    (C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    Nat.card C < Fintype.card V := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hsub : Subtype.val '' C.supp ⊆ ({v}ᶜ : Set V) := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hcompl : ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
    have hs := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hs; omega
  have hle_compl : Nat.card C ≤ Fintype.card V - 1 := by
    rw [← hcompl, ← C.ncard_supp,
      ← Set.ncard_image_of_injective C.supp Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

private lemma optRandWinProb_le_starTree_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      optRandFirstWinProb T ≤ optRandFirstWinProb (starTree (Fintype.card V)) ∧
      optRandSecondWinProb T ≤ optRandSecondWinProb (starTree (Fintype.card V)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hcard; classical
    have _ : Nonempty V := hT.connected.nonempty
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
    by_cases heq1 : Fintype.card V = 1
    · rw [optRandFirstWinProb_of_card_eq_one T heq1, optRandSecondWinProb_of_card_eq_one T heq1,
        heq1, optRandFirstWinProb_starTree_one, optRandSecondWinProb_starTree_one]
      exact ⟨le_rfl, le_rfl⟩
    · have hn2 : 2 ≤ Fintype.card V := by omega
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
      let Comp (v : V) := (T.induce ({v}ᶜ : Set V)).ConnectedComponent
      have hcomp_ih : ∀ (v : V) (C : Comp v),
          optRandFirstWinProb C.toSimpleGraph ≤ optRandFirstWinProb (starTree (Nat.card C)) ∧
          optRandSecondWinProb C.toSimpleGraph ≤ optRandSecondWinProb (starTree (Nat.card C)) :=
        fun v C ↦ by
          let _ : Fintype C := Fintype.ofFinite C
          have hC_eq : Fintype.card C = Nat.card C := (Nat.card_eq_fintype_card (α := C)).symm
          have hC_lt : Fintype.card C < n := by
            rw [hC_eq, ← hcard]; exact natCard_compl_component_lt T v C
          have hres :=
            ih (Fintype.card C) hC_lt (isTree_toSimpleGraph_connectedComponent_compl hT v C) rfl
          rwa [hC_eq] at hres
      refine ⟨?_, ?_⟩
      · rw [optRandFirstWinProb_eq_sup']
        refine Finset.sup'_le _ _ fun v _ ↦ ?_
        let _ : Fintype (Comp v) := Fintype.ofFinite _
        have hstep1 : (∑' C : Comp v, (Nat.card C : ℝ) * optRandSecondWinProb C.toSimpleGraph) ≤
            ((Fintype.card V - 1 : ℕ) : ℝ) *
              optRandSecondWinProb (starTree (Fintype.card V - 1)) := by
          rw [tsum_fintype]
          have hle1 : (∑ C : Comp v, (Nat.card C : ℝ) * optRandSecondWinProb C.toSimpleGraph) ≤
              ∑ C : Comp v, (Nat.card C : ℝ) * optRandSecondWinProb (starTree (Nat.card C)) :=
            Finset.sum_le_sum fun C _ ↦
              mul_le_mul_of_nonneg_left (hcomp_ih v C).2 (Nat.cast_nonneg _)
          have hle2 := sum_mul_optRandSecondWinProb_starTree_le (Finset.univ : Finset (Comp v))
            (fun C ↦ Nat.card C)
          have hsum_compl := tsum_card_connectedComponent_compl T v
          rw [tsum_fintype] at hsum_compl
          rw [hsum_compl] at hle2
          exact hle1.trans hle2
        rw [optRandFirstMoveWinProb_eq, optRandFirstWinProb_starTree_rec (by omega)]
        have hmul := mul_le_mul_of_nonneg_left hstep1
          (show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) by positivity)
        rw [Nat.cast_sub hn1, Nat.cast_one] at hmul
        linarith [show 1 / (Fintype.card V : ℝ) *
          (((Fintype.card V : ℝ) - 1) * optRandSecondWinProb (starTree (Fintype.card V - 1))) =
          ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
            optRandSecondWinProb (starTree (Fintype.card V - 1)) by ring]
      · have hcomp_P : ∀ (v : V) (C : Comp v),
            (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph ≤
              2 / 3 * (Nat.card C : ℝ) - 1 / 3 + 2 / 3 * starOddCentralBinom (Nat.card C) :=
          fun v C ↦ by
            have hC_pos : 0 < Nat.card C := by
              have _ : Nonempty C := C.connected_toSimpleGraph.nonempty; exact Nat.card_pos
            exact (mul_le_mul_of_nonneg_left (hcomp_ih v C).1 (Nat.cast_nonneg _)).trans_eq
              (mul_optRandFirstWinProb_starTree_eq hC_pos)
        have hsum_card : (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) =
            (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
          rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun k : ℕ ↦ (k : ℝ))]
          have hm := congrArg (Nat.cast (R := ℝ)) (sum_Ico_mul_limbNumber hT)
          rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hm
          rw [← hm]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        have hsum_one : (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
          rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun _ : ℕ ↦ (1 : ℝ))]
          have hm := congrArg (Nat.cast (R := ℝ)) (sum_Ico_limbNumber hT)
          rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one] at hm
          rw [← hm]; exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
        have hdsum_le :
            (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph) ≤
              (Fintype.card V : ℝ) *
                (2 / 3 * (Fintype.card V : ℝ) - 2 / 3 +
                  2 / 3 * starOddCentralBinom (Fintype.card V + 1)) := by
          have hstep :
              (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph) ≤
                ∑ v : V, ∑' C : Comp v,
                  (2 / 3 * (Nat.card C : ℝ) - 1 / 3 +
                    2 / 3 * starOddCentralBinom (Nat.card C)) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            let _ : Fintype (Comp v) := Fintype.ofFinite _
            rw [tsum_fintype, tsum_fintype]; exact Finset.sum_le_sum fun C _ ↦ hcomp_P v C
          have hexpand :
              (∑ v : V, ∑' C : Comp v,
                (2 / 3 * (Nat.card C : ℝ) - 1 / 3 +
                  2 / 3 * starOddCentralBinom (Nat.card C))) =
                2 / 3 * (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) -
                1 / 3 * (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) +
                2 / 3 * (∑ v : V, ∑' C : Comp v, starOddCentralBinom (Nat.card C)) := by
            simp_rw [tsum_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]; ring
          rw [hexpand, hsum_card, hsum_one] at hstep
          have hC_sum := sum_tsum_starOddCentralBinom_le hT
          have hshift := sub_one_mul_starOddCentralBinom hn1
          nlinarith
        rw [optRandSecondWinProb_eq_double_sum]
        have hstarQ := mul_optRandSecondWinProb_starTree_eq (m := Fintype.card V) (by omega)
        have hdiv := mul_le_mul_of_nonneg_left hdsum_le
          (show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) ^ 2 by positivity)
        rw [← hstarQ] at hdiv
        have hrhs : 1 / (Fintype.card V : ℝ) ^ 2 *
            ((Fintype.card V : ℝ) *
              ((Fintype.card V : ℝ) * optRandSecondWinProb (starTree (Fintype.card V)))) =
            optRandSecondWinProb (starTree (Fintype.card V)) := by
          field_simp [hn_pos.ne']
        rwa [hrhs] at hdiv

/-- Among all finite trees `T` on `n` vertices, `starTree n` maximizes the optimal first-player win
probability against a uniform-random opponent: $\mathcal{P}(T) \le \mathcal{P}(S_n)$. -/
theorem optRandFirstWinProb_le_starTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    optRandFirstWinProb T ≤ optRandFirstWinProb (starTree (Fintype.card V)) :=
  (optRandWinProb_le_starTree_ind (Fintype.card V) hT rfl).1

/-- Among all finite trees `T` on `n` vertices, `starTree n` maximizes the optimal second-player win
probability against a uniform-random opponent: $\mathcal{Q}(T) \le \mathcal{Q}(S_n)$. -/
theorem optRandSecondWinProb_le_starTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    optRandSecondWinProb T ≤ optRandSecondWinProb (starTree (Fintype.card V)) :=
  (optRandWinProb_le_starTree_ind (Fintype.card V) hT rfl).2

/-- Combined universal star upper bounds $\mathcal{P}(T) \le \mathcal{P}(S_n)$ and
$\mathcal{Q}(T) \le \mathcal{Q}(S_n)$ for every finite tree `T` on `n` vertices. -/
theorem optRandWinProb_le_starTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    optRandFirstWinProb T ≤ optRandFirstWinProb (starTree (Fintype.card V)) ∧
    optRandSecondWinProb T ≤ optRandSecondWinProb (starTree (Fintype.card V)) :=
  optRandWinProb_le_starTree_ind (Fintype.card V) hT rfl

end StarUpperBounds

/-! ### 3. General Lower Bounds ($9 / 16$) on Finite Trees -/

section GeneralLowerBounds

/-- Finite-order correction $\delta(n)$ for the inductive lower bounds on `optRandFirstWinProb` and
`optRandSecondWinProb`: `5 / 16` at `1`, `-1 / 4` at `2`, `3 / 16` at `3`, `-1 / 24` at `4`,
`1 / 16` at `5`, and `0` otherwise. -/
@[expose] noncomputable def optRandLowerDelta (n : ℕ) : ℝ :=
  if n = 1 then 5 / 16 else if n = 2 then -1 / 4 else if n = 3 then 3 / 16
  else if n = 4 then -1 / 24 else if n = 5 then 1 / 16 else 0

/-- Definitional unfolding of `optRandLowerDelta`. -/
theorem optRandLowerDelta_def (n : ℕ) :
    optRandLowerDelta n =
      if n = 1 then 5 / 16 else if n = 2 then -1 / 4 else if n = 3 then 3 / 16
      else if n = 4 then -1 / 24 else if n = 5 then 1 / 16 else 0 := rfl

/-- For `n ≥ 6`, `optRandLowerDelta n = 0`. -/
theorem optRandLowerDelta_of_six_le {n : ℕ} (hn : 6 ≤ n) : optRandLowerDelta n = 0 := by
  rw [optRandLowerDelta_def]; split_ifs <;> first | omega | rfl

/-- Five-limb linear inequality: every finite tree `T` of order `n ≥ 4` satisfies
`12 ≤ 15 * ℓ_1(T) - 12 * ℓ_2(T) + 9 * ℓ_3(T) - 2 * ℓ_4(T) + 3 * ℓ_5(T)`. -/
theorem twelve_le_five_limb_linear_comb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    (12 : ℤ) ≤ 15 * (limbNumber T 1 : ℤ) - 12 * (limbNumber T 2 : ℤ) +
      9 * (limbNumber T 3 : ℤ) - 2 * (limbNumber T 4 : ℤ) + 3 * (limbNumber T 5 : ℤ) := by
  by_cases hex : Nonempty (T ≃g spiderGraph [2, 2, 1])
  · obtain ⟨e⟩ := hex
    rw [Iso.limbNumber_eq e 1, Iso.limbNumber_eq e 2, Iso.limbNumber_eq e 3,
      Iso.limbNumber_eq e 4, Iso.limbNumber_eq e 5]
    obtain ⟨h1, h2, h3, h4, h5⟩ := limbNumber_spiderGraph_two_two_one; omega
  · have h24_le_13 := limbNumber_two_add_four_le_one_add_three hT hex
    have h1_ge2 := two_le_limbNumber_one hT (by omega)
    have h2_le1 := limbNumber_le_limbNumber_one hT 2
    by_cases hℓ1_eq2 : limbNumber T 1 = 2
    · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_limbNumber_one_eq_two hT hℓ1_eq2
      have hℓ2 := limbNumber_of_iso_pathGraph e (k := 2) (by omega) (by omega)
      have hℓ3 := limbNumber_of_iso_pathGraph e (k := 3) (by omega) (by omega)
      omega
    · by_cases hsat : 4 ≤ limbNumber T 1 ∨ limbNumber T 2 ≤ 2 ∨ 1 ≤ limbNumber T 3
      · omega
      · obtain ⟨e⟩ := nonempty_iso_spiderGraph_two_two_two hT (by omega) (by omega) (by omega)
        have hℓ4 := (Iso.limbNumber_eq e 4).trans limbNumber_spiderGraph_two_two_two.2.2.2.1
        have hℓ5 := (Iso.limbNumber_eq e 5).trans limbNumber_spiderGraph_two_two_two.2.2.2.2.1
        omega

private lemma sum_optRandLowerDelta_ge_quarter {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    (1 / 4 : ℝ) ≤ ∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      optRandLowerDelta (Nat.card C) := by
  rw [sum_tsum_comp_eq_sum_limbNumber_real T optRandLowerDelta]
  have heq_five : (∑ k ∈ Finset.Ico 1 (Fintype.card V),
      (limbNumber T (k : ℤ) : ℝ) * optRandLowerDelta k) =
      ∑ k ∈ Finset.Ico (1 : ℕ) 6, (limbNumber T (k : ℤ) : ℝ) * optRandLowerDelta k := by
    by_cases hc6 : 6 ≤ Fintype.card V
    · refine (Finset.sum_subset (Finset.Ico_subset_Ico_right hc6) fun k hk hnot ↦ ?_).symm
      rw [Finset.mem_Ico] at hk hnot
      rw [optRandLowerDelta_of_six_le (by omega), mul_zero]
    · refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Ico] at hk hnot
      rw [limbNumber_eq_zero_of_card_le T (by omega), Nat.cast_zero, zero_mul]
  rw [heq_five, show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hcomb_real : (12 : ℝ) ≤ 15 * (limbNumber T 1 : ℝ) - 12 * (limbNumber T 2 : ℝ) +
      9 * (limbNumber T 3 : ℝ) - 2 * (limbNumber T 4 : ℝ) + 3 * (limbNumber T 5 : ℝ) := by
    exact_mod_cast twelve_le_five_limb_linear_comb hT hn
  norm_num [optRandLowerDelta_def]; linarith

private lemma optRandWinProb_refined_lower_bounds_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      9 / 16 + 1 / (8 * (Fintype.card V : ℝ)) +
          optRandLowerDelta (Fintype.card V) / (Fintype.card V : ℝ) ≤
        optRandFirstWinProb T ∧
      9 / 16 - 5 / (16 * (Fintype.card V : ℝ)) +
          optRandLowerDelta (Fintype.card V + 1) / (Fintype.card V : ℝ) ≤
        optRandSecondWinProb T := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hcard; classical
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    by_cases hn4 : Fintype.card V ≤ 4
    · obtain ⟨hp_lo, -, hq_lo, -⟩ :=
        optRandWinProb_bounds_path_star_of_card_le_five hT (by omega)
      have hcases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 ∨
          Fintype.card V = 4 := by omega
      (rcases hcases with hc | hc | hc | hc <;> rw [hc] at hp_lo hq_lo ⊢)
      · rw [optRandFirstWinProb_pathGraph (by decide), pathOptFirstSeq_one] at hp_lo
        rw [optRandSecondWinProb_pathGraph (by decide), pathOptSecondSeq_one] at hq_lo
        norm_num [optRandLowerDelta_def] at hp_lo hq_lo ⊢; exact ⟨hp_lo, hq_lo⟩
      · rw [optRandFirstWinProb_pathGraph (by decide), pathOptFirstSeq_two] at hp_lo
        rw [optRandSecondWinProb_pathGraph (by decide), pathOptSecondSeq_two] at hq_lo
        norm_num [optRandLowerDelta_def] at hp_lo hq_lo ⊢; exact ⟨hp_lo, hq_lo⟩
      · rw [optRandFirstWinProb_pathGraph (by decide), pathOptFirstSeq_three] at hp_lo
        rw [optRandSecondWinProb_pathGraph (by decide), pathOptSecondSeq_three] at hq_lo
        norm_num [optRandLowerDelta_def] at hp_lo hq_lo ⊢; exact ⟨hp_lo, hq_lo⟩
      · rw [optRandFirstWinProb_pathGraph (by decide), pathOptFirstSeq_four] at hp_lo
        rw [optRandSecondWinProb_pathGraph (by decide), pathOptSecondSeq_four] at hq_lo
        norm_num [optRandLowerDelta_def] at hp_lo hq_lo ⊢; exact ⟨hp_lo, hq_lo⟩
    · have hn5 : 5 ≤ Fintype.card V := by omega
      have _ : Nonempty V := hT.connected.nonempty
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
      refine ⟨?_, ?_⟩
      · let _ : DecidableRel T.Adj := Classical.decRel T.Adj
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨vLeaf, hvLeaf_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
        have hvLeaf : (T.neighborSet vLeaf).ncard = 1 := by
          rw [T.ncard_neighborSet vLeaf, hvLeaf_deg]
        let H := T.induce ({vLeaf}ᶜ : Set V)
        have hH_tree : H.IsTree :=
          isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hT hvLeaf
        have hH_card : Fintype.card ↥({vLeaf}ᶜ : Set V) = Fintype.card V - 1 := by
          rw [Fintype.card_compl_set]
          have h1 : Fintype.card ↥({vLeaf} : Set V) = 1 := Fintype.card_unique
          rw [h1]
        have hH_lt : Fintype.card ↥({vLeaf}ᶜ : Set V) < n := by omega
        have hih_Q := (ih (Fintype.card ↥({vLeaf}ᶜ : Set V)) hH_lt hH_tree rfl).2
        rw [hH_card, show Fintype.card V - 1 + 1 = Fintype.card V by omega,
          Nat.cast_sub hn1, Nat.cast_one] at hih_Q
        have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
          have : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn5
          linarith
        have hmove_le : optRandFirstMoveWinProb T vLeaf ≤ optRandFirstWinProb T := by
          rw [optRandFirstWinProb_eq_sup']
          exact Finset.le_sup' (optRandFirstMoveWinProb T) (Finset.mem_univ vLeaf)
        rw [optRandFirstMoveWinProb_of_ncard_neighborSet_eq_one hT hvLeaf] at hmove_le
        have hmul := mul_le_mul_of_nonneg_left hih_Q
          (show (0 : ℝ) ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) by
            exact div_nonneg hsub_pos.le hn_pos.le)
        have halg : 1 / (Fintype.card V : ℝ) +
            ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
              (9 / 16 - 5 / (16 * ((Fintype.card V : ℝ) - 1)) +
                optRandLowerDelta (Fintype.card V) / ((Fintype.card V : ℝ) - 1)) =
            9 / 16 + 1 / (8 * (Fintype.card V : ℝ)) +
              optRandLowerDelta (Fintype.card V) / (Fintype.card V : ℝ) := by
          field_simp [hn_pos.ne', hsub_pos.ne']; ring
        linarith
      · let Comp (v : V) := (T.induce ({v}ᶜ : Set V)).ConnectedComponent
        have hcomp_P : ∀ (v : V) (C : Comp v),
            9 / 16 * (Nat.card C : ℝ) + 1 / 8 + optRandLowerDelta (Nat.card C) ≤
              (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph := fun v C ↦ by
          let _ : Fintype C := Fintype.ofFinite C
          have hC_eq : Fintype.card C = Nat.card C := (Nat.card_eq_fintype_card (α := C)).symm
          have hC_pos : 1 ≤ Nat.card C := by
            have _ : Nonempty C := C.connected_toSimpleGraph.nonempty; exact Nat.card_pos
          have hC_lt : Fintype.card C < n := by
            rw [hC_eq, ← hcard]; exact natCard_compl_component_lt T v C
          have hc_lo :=
            (ih (Fintype.card C) hC_lt
              (isTree_toSimpleGraph_connectedComponent_compl hT v C) rfl).1
          rw [hC_eq] at hc_lo
          have hC_real_pos : (0 : ℝ) < (Nat.card C : ℝ) := by exact_mod_cast hC_pos
          have hm := mul_le_mul_of_nonneg_left hc_lo hC_real_pos.le
          have hlhs : (Nat.card C : ℝ) * (9 / 16 + 1 / (8 * (Nat.card C : ℝ)) +
              optRandLowerDelta (Nat.card C) / (Nat.card C : ℝ)) =
              9 / 16 * (Nat.card C : ℝ) + 1 / 8 + optRandLowerDelta (Nat.card C) := by
            field_simp [hC_real_pos.ne']
          linarith
        have hsum_card : (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) =
            (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
          rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun k : ℕ ↦ (k : ℝ))]
          have hm := congrArg (Nat.cast (R := ℝ)) (sum_Ico_mul_limbNumber hT)
          rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hm
          rw [← hm]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        have hsum_one : (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
          rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun _ : ℕ ↦ (1 : ℝ))]
          have hm := congrArg (Nat.cast (R := ℝ)) (sum_Ico_limbNumber hT)
          rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one] at hm
          rw [← hm]; exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
        have hdsum_ge : 9 / 16 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) +
            1 / 8 * (2 * ((Fintype.card V : ℝ) - 1)) + 1 / 4 ≤
            ∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph := by
          have hstep : ∑ v : V, ∑' C : Comp v,
              (9 / 16 * (Nat.card C : ℝ) + 1 / 8 + optRandLowerDelta (Nat.card C)) ≤
              ∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            let _ : Fintype (Comp v) := Fintype.ofFinite _
            rw [tsum_fintype, tsum_fintype]; exact Finset.sum_le_sum fun C _ ↦ hcomp_P v C
          have hexpand : (∑ v : V, ∑' C : Comp v,
              (9 / 16 * (Nat.card C : ℝ) + 1 / 8 + optRandLowerDelta (Nat.card C))) =
              9 / 16 * (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) +
              1 / 8 * (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) +
              (∑ v : V, ∑' C : Comp v, optRandLowerDelta (Nat.card C)) := by
            simp_rw [tsum_fintype, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]; ring
          rw [hexpand, hsum_card, hsum_one] at hstep
          linarith [sum_optRandLowerDelta_ge_quarter hT (by omega)]
        rw [optRandSecondWinProb_eq_double_sum,
          optRandLowerDelta_of_six_le (show 6 ≤ Fintype.card V + 1 by omega), zero_div, add_zero]
        have hdiv := mul_le_mul_of_nonneg_left hdsum_ge
          (show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) ^ 2 by positivity)
        have hsimp : 1 / (Fintype.card V : ℝ) ^ 2 *
            (9 / 16 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) +
              1 / 8 * (2 * ((Fintype.card V : ℝ) - 1)) + 1 / 4) =
            9 / 16 - 5 / (16 * (Fintype.card V : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith

/-- Refined inductive lower bounds on `optRandFirstWinProb T` and `optRandSecondWinProb T`, valid
for every finite tree `T`. -/
theorem optRandWinProb_refined_lower_bounds {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    9 / 16 + 1 / (8 * (Fintype.card V : ℝ)) +
        optRandLowerDelta (Fintype.card V) / (Fintype.card V : ℝ) ≤
      optRandFirstWinProb T ∧
    9 / 16 - 5 / (16 * (Fintype.card V : ℝ)) +
        optRandLowerDelta (Fintype.card V + 1) / (Fintype.card V : ℝ) ≤
      optRandSecondWinProb T :=
  optRandWinProb_refined_lower_bounds_ind (Fintype.card V) hT rfl

/-- On every finite tree `T` with `n ≥ 4` vertices, the optimal first player wins against a
uniform-random opponent with probability strictly greater than `9 / 16`. -/
theorem optRandFirstWinProb_gt_nine_sixteenths {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    9 / 16 < optRandFirstWinProb T := by
  have hlo := (optRandWinProb_refined_lower_bounds hT).1
  by_cases hn4 : Fintype.card V = 4
  · rw [hn4] at hlo; norm_num [optRandLowerDelta_def] at hlo; linarith
  · by_cases hn5 : Fintype.card V = 5
    · rw [hn5] at hlo; norm_num [optRandLowerDelta_def] at hlo; linarith
    · rw [optRandLowerDelta_of_six_le (by omega), zero_div, add_zero] at hlo
      have hpos : (0 : ℝ) < 1 / (8 * (Fintype.card V : ℝ)) := by positivity
      linarith

/-- On every finite tree `T` with `n ≥ 4` vertices, the optimal second player wins against a
uniform-random opponent with probability at least `9 / 16 - 5 / (16 * n)`. -/
theorem optRandSecondWinProb_ge_nine_sixteenths_sub {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    9 / 16 - 5 / (16 * (Fintype.card V : ℝ)) ≤ optRandSecondWinProb T := by
  have hlo := (optRandWinProb_refined_lower_bounds hT).2
  by_cases hn4 : Fintype.card V = 4
  · rw [hn4] at hlo ⊢; norm_num [optRandLowerDelta_def] at hlo ⊢; linarith
  · rw [optRandLowerDelta_of_six_le (show 6 ≤ Fintype.card V + 1 by omega), zero_div,
      add_zero] at hlo
    exact hlo

/-- Combined lower bounds on `optRandFirstWinProb T` and `optRandSecondWinProb T` for every finite
tree `T` of order `n ≥ 4`: $\mathcal{P}(T) > 9 / 16$ and
$\mathcal{Q}(T) \ge 9 / 16 - 5 / (16 n)$. -/
theorem optRandWinProb_lower_bounds {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    9 / 16 < optRandFirstWinProb T ∧
    9 / 16 - 5 / (16 * (Fintype.card V : ℝ)) ≤ optRandSecondWinProb T :=
  ⟨optRandFirstWinProb_gt_nine_sixteenths hT hn, optRandSecondWinProb_ge_nine_sixteenths_sub hT hn⟩

end GeneralLowerBounds

end Papers.arxiv_2008_11543
