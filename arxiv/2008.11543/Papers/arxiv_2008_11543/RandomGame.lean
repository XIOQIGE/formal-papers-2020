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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2008_11543.GameDefs
public import Papers.arxiv_2008_11543.OptimalGame
public import Papers.arxiv_2008_11543.SmallTrees

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# All-Random Tree Search Game and Fixed-Target Fairness Bounds

This module formalizes, under standard Lean axioms, the two-player tree search game when both
players guess uniformly at random from the remaining candidate subtree, together with the
fixed-target random variant and its verification on all finite trees of order at most five.

## Main declarations

- **Star trees**: `randRandMoveWinProb_starTree_center`, `randRandMoveWinProb_starTree_leaf`,
  `randRandWinProb_starTree_rec`, `randRandWinProb_starTree`, `randRandWinProb_starTree_of_even`,
  `randRandWinProb_starTree_of_odd`, `randRandWinProb_starTree_one`, `randRandWinProb_starTree_two`,
  `randRandWinProb_starTree_three`, `randRandWinProb_starGraph`, `tendsto_randRandWinProb_starTree`.
- **Path graphs**: `randRandPathDelta`, `randRandPathDelta_def`,
  `randRandMoveWinProb_pathGraph_eq_sub`, `mul_randRandWinProb_pathGraph`,
  `randRandMoveWinProb_pathGraph`, `randRandWinProb_pathGraph`, `randRandWinProb_pathGraph_one`,
  `randRandWinProb_pathGraph_two`, `randRandWinProb_pathGraph_three`,
  `randRandWinProb_pathGraph_four`, `randRandWinProb_pathGraph_five`,
  `tendsto_randRandWinProb_pathGraph`.
- **Extremal conjecture and `n ≤ 5` verification**: `RandRandExtremaConjecture`,
  `randRandExtremaConjecture_def`, `randRandExtremaConjecture_iff_forall_isTree`,
  `half_le_randRandWinProb_of_conjecture`, `tendsto_randRandWinProb_of_conjecture`,
  `randRandWinProb_spiderGraph_two_one_one`, `randRandWinProb_bounds_star_path_of_card_le_five`.
- **General `(13 / 30, 17 / 30)` tree bounds**: `randRandLowerDelta`, `randRandLowerDelta_def`,
  `randRandUpperDelta`, `randRandUpperDelta_def`, `sum_tsum_inv_card_connectedComponent_compl_le`,
  `ten_le_five_limb_linear_comb`, `randRandWinProb_refined_bounds`, `randRandWinProb_gt_and_lt`,
  `secondPlayer_randRandWinProb_gt_and_lt`.
- **Fixed-target fairness (`n ≤ 5`)**: `FixedTargetHalfConjecture`, `fixedTargetHalfConjecture_def`,
  `fixedTargetHalfConjecture_iff_forall_isTree`,
  `half_le_randRandWinProb_of_fixedTargetHalfConjecture`,
  `fixedTargetRandWinProb_pathGraph_three_one`, `fixedTargetRandWinProb_starTree_four`,
  `fixedTargetRandWinProb_pathGraph_four_internal`, `fixedTargetRandWinProb_starTree_five_zero`,
  `fixedTargetRandWinProb_pathGraph_five_two`, `fixedTargetRandWinProb_pathGraph_five_one_three`,
  `fixedTargetRandWinProb_spiderGraph_two_one_one_leg`,
  `fixedTargetRandWinProb_spiderGraph_two_one_one_none`,
  `half_le_fixedTargetRandWinProb_of_card_le_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Section 5, Theorem 5.1 (, lines 1362–1430): star-tree move recurrences,
  closed form `randRandWinProb_starTree`, and `tendsto_randRandWinProb_starTree`.
- Section 5, Theorem 5.2 (, lines 1434–1470): `randRandPathDelta`,
  `mul_randRandWinProb_pathGraph`, `randRandMoveWinProb_pathGraph`, `randRandWinProb_pathGraph`,
  and `tendsto_randRandWinProb_pathGraph`.
- Section 5, Conjecture 5.3 (, lines 1475–1482):
  `RandRandExtremaConjecture`, conditional corollaries, `randRandWinProb_spiderGraph_two_one_one`,
  and `randRandWinProb_bounds_star_path_of_card_le_five`.
- Section 5, Theorem 5.4 (lines 1505–1705): `randRandLowerDelta`, `randRandUpperDelta`,
  `sum_tsum_inv_card_connectedComponent_compl_le`, `ten_le_five_limb_linear_comb`,
  `randRandWinProb_refined_bounds`, `randRandWinProb_gt_and_lt`, and
  `secondPlayer_randRandWinProb_gt_and_lt`.
- Section 6.4 (lines 1956–1966): `FixedTargetHalfConjecture`,
  `half_le_randRandWinProb_of_fixedTargetHalfConjecture`, and
  `half_le_fixedTargetRandWinProb_of_card_le_five`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Star Trees in the All-Random Game -/

section StarTrees

private lemma subsingleton_connectedComponent_starTree_center {n : ℕ} (hn : 0 < n)
    (C : ((starTree n).induce ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n))).ConnectedComponent) :
    Subsingleton C := by
  let H := (starTree n).induce ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n))
  have hno_adj : ∀ x y : ↥({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n)), ¬H.Adj x y := fun x y hxy ↦ by
    rcases (starTree_adj.mp hxy).2 with hx0 | hy0
    · exact x.2 (Fin.ext hx0)
    · exact y.2 (Fin.ext hy0)
  refine ⟨fun ⟨xa, hxa⟩ ⟨xb, hxb⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨p⟩ := C.reachable_of_mem_supp hxa hxb
  cases p with
  | nil => rfl
  | cons hadj _ => exact (hno_adj _ _ hadj).elim

/-- Guessing the center `⟨0, hn⟩` of `starTree n` (`0 < n`) first in the all-random game wins with
probability `1 / n`. -/
theorem randRandMoveWinProb_starTree_center {n : ℕ} (hn : 0 < n) :
    randRandMoveWinProb (starTree n) ⟨0, hn⟩ = 1 / (n : ℝ) := by
  rw [randRandMoveWinProb_eq, Fintype.card_fin]
  have hzero : ∀ C : ((starTree n).induce
      ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n))).ConnectedComponent,
      (Nat.card C : ℝ) / (n : ℝ) * (1 - randRandWinProb C.toSimpleGraph) = 0 := fun C ↦ by
    let _ : Fintype C := Fintype.ofFinite C
    have _ : Subsingleton C := subsingleton_connectedComponent_starTree_center hn C
    have _ : Nonempty C := C.connected_toSimpleGraph.nonempty
    have hcard1 : Fintype.card C = 1 :=
      Nat.le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
    rw [randRandWinProb_of_card_eq_one C.toSimpleGraph hcard1, sub_self, mul_zero]
  simp [hzero]

private lemma ncard_neighborSet_starTree_leaf {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    ((starTree n).neighborSet i).ncard = 1 := by
  let c : Fin n := ⟨0, Nat.zero_lt_of_lt i.2⟩
  have hset : (starTree n).neighborSet i = {c} := by
    ext j; simp only [SimpleGraph.mem_neighborSet, starTree_adj, Set.mem_singleton_iff,
      hi, false_or]
    exact ⟨fun ⟨_, hj0⟩ ↦ Fin.ext hj0,
      fun hjc ↦ ⟨fun hij ↦ hi (hij.trans hjc ▸ rfl), congrArg Fin.val hjc⟩⟩
  rw [hset, Set.ncard_singleton]

private noncomputable def starTreeLeafComplIso {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    (starTree n).induce ({i}ᶜ : Set (Fin n)) ≃g starTree (n - 1) := by
  classical
  let r₀ : ↥({i}ᶜ : Set (Fin n)) := ⟨⟨0, Nat.zero_lt_of_lt i.2⟩,
    fun h ↦ hi (congrArg Fin.val h).symm⟩
  let isoStar : (starTree n).induce ({i}ᶜ : Set (Fin n)) ≃g SimpleGraph.starGraph r₀ :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.refl_apply, SimpleGraph.induce_adj, starTree_adj,
          SimpleGraph.starGraph_adj, ne_eq, Subtype.ext_iff, Fin.ext_iff]; rfl }
  have hcard : Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_fin]
    have h1 : Fintype.card ↥({i} : Set (Fin n)) = 1 := Fintype.card_unique
    rw [h1]
  exact isoStar.trans (hcard ▸ starGraphIsoStarTree r₀)

/-- Guessing a leaf `i` (`(i : ℕ) ≠ 0`) of `starTree n` first in the all-random game reduces to
`starTree (n - 1)` with win probability `1 - ((n - 1) / n) * randRandWinProb (starTree (n - 1))`. -/
theorem randRandMoveWinProb_starTree_leaf {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    randRandMoveWinProb (starTree n) i =
      1 - ((n : ℝ) - 1) / (n : ℝ) * randRandWinProb (starTree (n - 1)) := by
  rw [randRandMoveWinProb_of_ncard_neighborSet_eq_one (isTree_starTree (Nat.zero_lt_of_lt i.2))
    (ncard_neighborSet_starTree_leaf hi), Fintype.card_fin,
    Iso.randRandWinProb_eq (starTreeLeafComplIso hi)]

/-- Weighted-average recurrence for `randRandWinProb (starTree n)` (`0 < n`) in terms of
`starTree (n - 1)`. -/
theorem randRandWinProb_starTree_rec {n : ℕ} (hn : 0 < n) :
    randRandWinProb (starTree n) =
      1 / (n : ℝ) * (1 / (n : ℝ) + ((n : ℝ) - 1) *
        (1 - ((n : ℝ) - 1) / (n : ℝ) * randRandWinProb (starTree (n - 1)))) := by
  let c : Fin n := ⟨0, hn⟩
  rw [randRandWinProb_eq_avg, Fintype.card_fin,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c), randRandMoveWinProb_starTree_center hn]
  congr 2
  have hleaf : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase c,
      randRandMoveWinProb (starTree n) i =
        1 - ((n : ℝ) - 1) / (n : ℝ) * randRandWinProb (starTree (n - 1)) := fun i hi ↦
    randRandMoveWinProb_starTree_leaf (fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))
  rw [Finset.sum_congr rfl hleaf, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hn, Nat.cast_one]

/-- Exact first-player win probability in the all-random game on `starTree n` (`0 < n`):
`1 / 2 + 1 / (2 * n ^ 2)` when `n` is odd, and `1 / 2` when `n` is even. -/
theorem randRandWinProb_starTree {n : ℕ} (hn : 0 < n) :
    randRandWinProb (starTree n) =
      1 / 2 + if Odd n then 1 / (2 * (n : ℝ) ^ 2) else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      rw [randRandWinProb_of_card_eq_one _ (Fintype.card_fin 1)]
      simp only [Nat.zero_add, show Odd 1 from ⟨0, rfl⟩, ↓reduceIte]; norm_num
    | succ m ih =>
      rw [randRandWinProb_starTree_rec (Nat.succ_pos (m + 1)), Nat.succ_sub_one,
        ih (Nat.succ_pos m)]
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      by_cases hodd : Odd (m + 1)
      · have ⟨k, hk⟩ := hodd
        have hnot : ¬Odd (m + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩
        simp only [hodd, hnot, ↓reduceIte, add_zero]
        field_simp [hm1_ne, hm2_ne]; push_cast; ring
      · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
        have hodd2 : Odd (m + 1 + 1) := ⟨k, by omega⟩
        simp only [hodd, hodd2, ↓reduceIte, add_zero]
        field_simp [hm2_ne]; push_cast; ring

/-- On `starTree n` of positive even order `n`, the all-random game is fair (`1 / 2`). -/
theorem randRandWinProb_starTree_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    randRandWinProb (starTree n) = 1 / 2 := by
  rw [randRandWinProb_starTree hn,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven)), add_zero]

/-- On `starTree n` of odd order `n`, the first player wins the all-random game with probability
`1 / 2 + 1 / (2 * n ^ 2)`. -/
theorem randRandWinProb_starTree_of_odd {n : ℕ} (hodd : Odd n) :
    randRandWinProb (starTree n) = 1 / 2 + 1 / (2 * (n : ℝ) ^ 2) := by
  obtain ⟨k, hk⟩ := hodd
  rw [randRandWinProb_starTree (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, hk⟩ h)]

/-- Base evaluation `randRandWinProb (starTree 1) = 1`. -/
theorem randRandWinProb_starTree_one : randRandWinProb (starTree 1) = 1 := by
  rw [randRandWinProb_starTree_of_odd (n := 1) ⟨0, rfl⟩]; norm_num

/-- Base evaluation `randRandWinProb (starTree 2) = 1 / 2`. -/
theorem randRandWinProb_starTree_two : randRandWinProb (starTree 2) = 1 / 2 :=
  randRandWinProb_starTree_of_even (by decide) ⟨1, rfl⟩

/-- Base evaluation `randRandWinProb (starTree 3) = 5 / 9`. -/
theorem randRandWinProb_starTree_three : randRandWinProb (starTree 3) = 5 / 9 := by
  rw [randRandWinProb_starTree_of_odd (n := 3) ⟨1, rfl⟩]; norm_num

/-- Exact first-player win probability in the all-random game on `SimpleGraph.starGraph r` on any
finite vertex type `V`. -/
theorem randRandWinProb_starGraph {V : Type*} [Fintype V] (r : V) :
    randRandWinProb (SimpleGraph.starGraph r) =
      1 / 2 + if Odd (Fintype.card V) then 1 / (2 * (Fintype.card V : ℝ) ^ 2) else 0 := by
  rw [Iso.randRandWinProb_eq (starGraphIsoStarTree r),
    randRandWinProb_starTree (Fintype.card_pos_iff.mpr ⟨r⟩)]

private lemma tendsto_inv_ge_natCast {f : ℕ → ℝ} (h0 : ∀ᶠ n in Filter.atTop, 0 ≤ f n)
    (hle : ∀ᶠ n in Filter.atTop, f n ≤ ((n : ℝ))⁻¹) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) h0 hle

/-- As `n → ∞`, `randRandWinProb (starTree n)` converges to `1 / 2`. -/
theorem tendsto_randRandWinProb_starTree :
    Filter.Tendsto (fun n : ℕ ↦ randRandWinProb (starTree n)) Filter.atTop (nhds (1 / 2)) := by
  have hrem : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    refine tendsto_inv_ge_natCast (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hup : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (n : ℝ) ^ 2))
      Filter.atTop (nhds (1 / 2)) := by simpa using tendsto_const_nhds.add hrem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [randRandWinProb_starTree hn]
    split_ifs <;> [linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2) by positivity]; norm_num]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [randRandWinProb_starTree hn]
    split_ifs <;> [exact le_rfl; linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2) by positivity]]

end StarTrees

/-! ### 2. Path Graphs in the All-Random Game -/

section PathGraphs

/-- Boundary-correction function `δ` for path win probabilities in the all-random game:
`-1 / 6` at `0`, `1 / 3` at `1`, `-1 / 6` at `2`, and `0` for `n ≥ 3`. -/
@[expose] noncomputable def randRandPathDelta (n : ℕ) : ℝ :=
  if n = 0 then -1 / 6 else if n = 1 then 1 / 3 else if n = 2 then -1 / 6 else 0

/-- Definitional unfolding of `randRandPathDelta`. -/
theorem randRandPathDelta_def (n : ℕ) :
    randRandPathDelta n =
      if n = 0 then -1 / 6 else if n = 1 then 1 / 3 else if n = 2 then -1 / 6 else 0 := rfl

/-- `randRandPathDelta 0 = -1 / 6`. -/
@[simp, grind =] theorem randRandPathDelta_zero : randRandPathDelta 0 = -1 / 6 := rfl

/-- `randRandPathDelta 1 = 1 / 3`. -/
@[simp, grind =] theorem randRandPathDelta_one : randRandPathDelta 1 = 1 / 3 := rfl

/-- `randRandPathDelta 2 = -1 / 6`. -/
@[simp, grind =] theorem randRandPathDelta_two : randRandPathDelta 2 = -1 / 6 := rfl

/-- For `n ≥ 3`, `randRandPathDelta n = 0`. -/
theorem randRandPathDelta_of_three_le {n : ℕ} (hn : 3 ≤ n) : randRandPathDelta n = 0 := by
  rw [randRandPathDelta_def]; split_ifs <;> first | omega | rfl

private lemma exists_clopen_piece_component {W : Type*} {G : SimpleGraph W} {S : Set W}
    (hclosed : ∀ ⦃x y : W⦄, x ∈ S → G.Adj x y → y ∈ S)
    {m : ℕ} (hm : 0 < m) (e : G.induce S ≃g SimpleGraph.pathGraph m) :
    ∃ C : G.ConnectedComponent,
      C.supp = S ∧ Nat.card C = m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m) := by
  let x₀ : ↥S := e.symm ⟨0, hm⟩
  let C : G.ConnectedComponent := G.connectedComponentMk x₀.1
  have hwalk : ∀ {a b : W}, G.Walk a b → a ∈ S → b ∈ S := by
    intro a b p ha
    induction p with | nil => exact ha | cons hadj _ ih => exact ih (hclosed ha hadj)
  have hreach : ∀ y : W, G.Reachable x₀.1 y ↔ y ∈ S := fun y ↦ by
    refine ⟨fun ⟨p⟩ ↦ hwalk p x₀.2, fun hy ↦ ?_⟩
    obtain ⟨q⟩ := (isTree_pathGraph hm).connected ⟨0, hm⟩ (e ⟨y, hy⟩)
    let f : SimpleGraph.pathGraph m →g G :=
      (SimpleGraph.Embedding.induce S).toHom.comp e.symm.toHom
    have hr : G.Reachable (f ⟨0, hm⟩) (f (e ⟨y, hy⟩)) := (q.map f).reachable
    have hf0 : f ⟨0, hm⟩ = x₀.1 := rfl
    have hfy : f (e ⟨y, hy⟩) = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
    rwa [hf0, hfy] at hr
  have hsupp : C.supp = S := by
    ext y; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun hr ↦ (hreach y).mp hr.symm, fun hy ↦ ((hreach y).mpr hy).symm⟩
  let eqvS : C ≃ ↥S :=
    { toFun := fun z ↦ ⟨z.1, hsupp ▸ (show z.1 ∈ C.supp from z.2)⟩
      invFun := fun z ↦ ⟨z.1, show z.1 ∈ C.supp by rw [hsupp]; exact z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  let iso0 : C.toSimpleGraph ≃g G.induce S := { toEquiv := eqvS, map_rel_iff' := Iff.rfl }
  let iso : C.toSimpleGraph ≃g SimpleGraph.pathGraph m := iso0.trans e
  exact ⟨C, hsupp, (Nat.card_congr iso.toEquiv).trans (Nat.card_fin m), ⟨iso⟩⟩

private def pathGraphLeftPieceIso {n : ℕ} (i : Fin n) :
    ((SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))).induce
        {x : ↥({i}ᶜ : Set (Fin n)) | (x.1 : ℕ) < (i : ℕ)} ≃g SimpleGraph.pathGraph (i : ℕ) where
  toEquiv :=
    { toFun := fun z ↦ ⟨(z.1.1 : ℕ), z.2⟩
      invFun := fun k ↦ ⟨⟨⟨k.1, k.2.trans i.2⟩, fun h ↦ by
        have hval := congrArg Fin.val h; dsimp at hval; omega⟩, k.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Fin.ext rfl))
      right_inv := fun _ ↦ Fin.ext rfl }
  map_rel_iff' := by intro a b; simp [SimpleGraph.pathGraph_adj]

private def pathGraphRightPieceIso {n : ℕ} (i : Fin n) :
    ((SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))).induce
        {x : ↥({i}ᶜ : Set (Fin n)) | (i : ℕ) < (x.1 : ℕ)} ≃g
      SimpleGraph.pathGraph (n - 1 - (i : ℕ)) where
  toEquiv :=
    { toFun := fun z ↦ ⟨(z.1.1 : ℕ) - ((i : ℕ) + 1), by
        have h1 : (i : ℕ) < (z.1.1 : ℕ) := z.2; have h2 := z.1.1.2; omega⟩
      invFun := fun k ↦ ⟨⟨⟨(i : ℕ) + 1 + k.1, by have hk := k.2; omega⟩, fun h ↦ by
        have hval := congrArg Fin.val h; dsimp at hval; omega⟩, by
        change (i : ℕ) < (i : ℕ) + 1 + k.1; omega⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (Fin.ext (by
        dsimp only; have h1 : (i : ℕ) < (z.1.1 : ℕ) := z.2; omega)))
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj, Equiv.coe_fn_mk]
    have ha : (i : ℕ) < (a.1.1 : ℕ) := a.2; have hb : (i : ℕ) < (b.1.1 : ℕ) := b.2; omega

private lemma tsum_card_mul_randRandWinProb_pathGraph_compl {n : ℕ} (i : Fin n) :
    (∑' C : ((SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))).ConnectedComponent,
        (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph) =
      ((i : ℕ) : ℝ) * randRandWinProb (SimpleGraph.pathGraph (i : ℕ)) +
        ((n - 1 - (i : ℕ) : ℕ) : ℝ) *
          randRandWinProb (SimpleGraph.pathGraph (n - 1 - (i : ℕ))) := by
  classical
  let H := (SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let SL : Set ↥({i}ᶜ : Set (Fin n)) := {x | (x.1 : ℕ) < (i : ℕ)}
  let SR : Set ↥({i}ᶜ : Set (Fin n)) := {x | (i : ℕ) < (x.1 : ℕ)}
  have hcl_L : ∀ ⦃x y : ↥({i}ᶜ : Set (Fin n))⦄, x ∈ SL → H.Adj x y → y ∈ SL := by
    rintro ⟨xv, _⟩ ⟨yv, hyv⟩ hx hxy; have := Fin.val_ne_of_ne hyv
    have : (xv : ℕ) + 1 = (yv : ℕ) ∨ (yv : ℕ) + 1 = (xv : ℕ) := SimpleGraph.pathGraph_adj.mp hxy
    change (xv : ℕ) < (i : ℕ) at hx; change (yv : ℕ) < (i : ℕ); omega
  have hcl_R : ∀ ⦃x y : ↥({i}ᶜ : Set (Fin n))⦄, x ∈ SR → H.Adj x y → y ∈ SR := by
    rintro ⟨xv, _⟩ ⟨yv, hyv⟩ hx hxy; have := Fin.val_ne_of_ne hyv
    have : (xv : ℕ) + 1 = (yv : ℕ) ∨ (yv : ℕ) + 1 = (xv : ℕ) := SimpleGraph.pathGraph_adj.mp hxy
    change (i : ℕ) < (xv : ℕ) at hx; change (i : ℕ) < (yv : ℕ); omega
  rw [tsum_fintype]
  by_cases hL : 0 < (i : ℕ)
  · obtain ⟨CL, hsuppL, hcardL, ⟨eL⟩⟩ :=
      exists_clopen_piece_component hcl_L hL (pathGraphLeftPieceIso i)
    by_cases hR : 0 < n - 1 - (i : ℕ)
    · obtain ⟨CR, hsuppR, hcardR, ⟨eR⟩⟩ :=
        exists_clopen_piece_component hcl_R hR (pathGraphRightPieceIso i)
      have hne_LR : CL ≠ CR := fun heq ↦ by
        obtain ⟨z, hz⟩ := CL.nonempty_supp
        have hzL : (z.1 : ℕ) < (i : ℕ) := by rwa [hsuppL] at hz
        have hzR : (i : ℕ) < (z.1 : ℕ) := by rwa [heq, hsuppR] at hz
        omega
      have huniv : (Finset.univ : Finset H.ConnectedComponent) = {CL, CR} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        refine C.ind fun y ↦ ?_; have := Fin.val_ne_of_ne y.2
        by_cases hy : (y.1 : ℕ) < (i : ℕ)
        · exact Or.inl ((SimpleGraph.ConnectedComponent.mem_supp_iff CL y).mp (hsuppL ▸ hy))
        · exact Or.inr ((SimpleGraph.ConnectedComponent.mem_supp_iff CR y).mp
            (hsuppR ▸ (show (i : ℕ) < (y.1 : ℕ) by omega)))
      rw [huniv, Finset.sum_pair hne_LR, hcardL, hcardR,
        Iso.randRandWinProb_eq eL, Iso.randRandWinProb_eq eR]
    · have huniv : (Finset.univ : Finset H.ConnectedComponent) = {CL} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        refine C.ind fun y ↦ (SimpleGraph.ConnectedComponent.mem_supp_iff CL y).mp
          (hsuppL ▸ (show (y.1 : ℕ) < (i : ℕ) by
            have := Fin.val_ne_of_ne y.2; have := y.1.2; omega))
      rw [huniv, Finset.sum_singleton, hcardL, Iso.randRandWinProb_eq eL,
        show n - 1 - (i : ℕ) = 0 by omega]; simp
  · have hi0 : (i : ℕ) = 0 := by omega
    by_cases hR : 0 < n - 1 - (i : ℕ)
    · obtain ⟨CR, hsuppR, hcardR, ⟨eR⟩⟩ :=
        exists_clopen_piece_component hcl_R hR (pathGraphRightPieceIso i)
      have huniv : (Finset.univ : Finset H.ConnectedComponent) = {CR} := by
        ext C; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        refine C.ind fun y ↦ (SimpleGraph.ConnectedComponent.mem_supp_iff CR y).mp
          (hsuppR ▸ (show (i : ℕ) < (y.1 : ℕ) by have := Fin.val_ne_of_ne y.2; omega))
      rw [huniv, Finset.sum_singleton, hcardR, Iso.randRandWinProb_eq eR, hi0]; simp
    · have hn1 : n = 1 := by have := i.2; omega
      have _ : IsEmpty H.ConnectedComponent := by
        have _ : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (by simp [hn1])
        exact SimpleGraph.isEmpty_connectedComponent_iff.mpr
          ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x i)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]; simp [hi0, hn1]

/-- Move-probability recurrence on `SimpleGraph.pathGraph n` after initial guess `i : Fin n`,
decomposing into prefix path `pathGraph i` and suffix path `pathGraph (n - 1 - i)`. -/
theorem randRandMoveWinProb_pathGraph_eq_sub {n : ℕ} (i : Fin n) :
    randRandMoveWinProb (SimpleGraph.pathGraph n) i =
      1 - (((i : ℕ) : ℝ) * randRandWinProb (SimpleGraph.pathGraph (i : ℕ)) +
        ((n - 1 - (i : ℕ) : ℕ) : ℝ) *
          randRandWinProb (SimpleGraph.pathGraph (n - 1 - (i : ℕ)))) / (n : ℝ) := by
  rw [randRandMoveWinProb_eq_one_sub, Fintype.card_fin,
    tsum_card_mul_randRandWinProb_pathGraph_compl, one_div_mul_eq_div]

private lemma sum_randRandPathDelta_fin {n : ℕ} (hn : 3 ≤ n) :
    (∑ i : Fin n, randRandPathDelta (i : ℕ)) = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  have hrest : ∀ i ∈ (((Finset.univ : Finset (Fin n)).erase i0).erase i1).erase i2,
      randRandPathDelta (i : ℕ) = 0 := fun i hi ↦ by
    have hne2 : (i : ℕ) ≠ 2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
    have hne1 : (i : ℕ) ≠ 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hne0 : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
    exact randRandPathDelta_of_three_le (by omega)
  have hm1 : i1 ∈ (Finset.univ : Finset (Fin n)).erase i0 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by norm_num), Finset.mem_univ i1⟩
  have hm2 : i2 ∈ ((Finset.univ : Finset (Fin n)).erase i0).erase i1 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by norm_num),
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by norm_num), Finset.mem_univ i2⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ hm1,
    ← Finset.add_sum_erase _ _ hm2, Finset.sum_eq_zero hrest]; norm_num [i0, i1, i2]

private lemma sum_randRandPathDelta_rev_fin {n : ℕ} (hn : 3 ≤ n) :
    (∑ i : Fin n, randRandPathDelta (n - 1 - (i : ℕ))) = 0 := by
  have hrev : (∑ i : Fin n, randRandPathDelta (n - 1 - (i : ℕ))) =
      ∑ i : Fin n, randRandPathDelta (i : ℕ) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
      have hi : (i : ℕ) < n := i.2; simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  rw [hrev, sum_randRandPathDelta_fin hn]

/-- Exact weighted path identity valid for every nonnegative integer `n : ℕ`:
`n * randRandWinProb (pathGraph n) = n / 2 + 1 / 6 + randRandPathDelta n`. -/
theorem mul_randRandWinProb_pathGraph (n : ℕ) :
    (n : ℝ) * randRandWinProb (SimpleGraph.pathGraph n) =
      (n : ℝ) / 2 + 1 / 6 + randRandPathDelta n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · norm_num
    · rw [randRandWinProb_of_card_eq_one _ (Fintype.card_fin 1)]; norm_num
    · rw [Iso.randRandWinProb_eq pathGraphTwoIsoStarTree, randRandWinProb_starTree_two]; norm_num
    · set n := m + 3
      have hn3 : 3 ≤ n := by omega
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hmove : ∀ i : Fin n,
          randRandMoveWinProb (SimpleGraph.pathGraph n) i =
            (1 / 2 + 1 / (6 * (n : ℝ))) - randRandPathDelta (i : ℕ) / (n : ℝ) -
              randRandPathDelta (n - 1 - (i : ℕ)) / (n : ℝ) := fun i ↦ by
        have hi_lt : (i : ℕ) < n := i.2
        rw [randRandMoveWinProb_pathGraph_eq_sub i, ih (i : ℕ) hi_lt,
          ih (n - 1 - (i : ℕ)) (by omega)]
        have hsum_idx : ((i : ℕ) : ℝ) + ((n - 1 - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have hc := congrArg (Nat.cast (R := ℝ))
            (show (i : ℕ) + (n - 1 - (i : ℕ)) = n - 1 by omega)
          rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
        field_simp [hn_ne]; linarith
      rw [randRandWinProb_eq_avg, Fintype.card_fin, Finset.sum_congr rfl (fun i _ ↦ hmove i),
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_div,
        sum_randRandPathDelta_fin hn3, sum_randRandPathDelta_rev_fin hn3,
        randRandPathDelta_of_three_le hn3]
      field_simp [hn_ne]; ring

/-- Exact initial-move win probability on `SimpleGraph.pathGraph n` for any `i : Fin n`. -/
theorem randRandMoveWinProb_pathGraph {n : ℕ} (i : Fin n) :
    randRandMoveWinProb (SimpleGraph.pathGraph n) i =
      1 / 2 + 1 / (6 * (n : ℝ)) -
        (randRandPathDelta (i : ℕ) + randRandPathDelta (n - 1 - (i : ℕ))) / (n : ℝ) := by
  have hi_lt : (i : ℕ) < n := i.2
  have hn_pos : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [randRandMoveWinProb_pathGraph_eq_sub i, mul_randRandWinProb_pathGraph (i : ℕ),
    mul_randRandWinProb_pathGraph (n - 1 - (i : ℕ))]
  have hsum_idx : ((i : ℕ) : ℝ) + ((n - 1 - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have hc := congrArg (Nat.cast (R := ℝ)) (show (i : ℕ) + (n - 1 - (i : ℕ)) = n - 1 by omega)
    rwa [Nat.cast_add, Nat.cast_sub hn_pos, Nat.cast_one] at hc
  field_simp [hn_ne]; linarith

/-- For every integer `n ≥ 3`, the first player wins the all-random game on `pathGraph n` with
exact probability `1 / 2 + 1 / (6 * n)`. -/
theorem randRandWinProb_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    randRandWinProb (SimpleGraph.pathGraph n) = 1 / 2 + 1 / (6 * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hmul := mul_randRandWinProb_pathGraph n
  rw [randRandPathDelta_of_three_le hn, add_zero] at hmul
  apply mul_left_cancel₀ hn_ne; rw [hmul]; field_simp [hn_ne]

/-- Base evaluation `randRandWinProb (SimpleGraph.pathGraph 1) = 1`. -/
theorem randRandWinProb_pathGraph_one : randRandWinProb (SimpleGraph.pathGraph 1) = 1 :=
  randRandWinProb_of_card_eq_one _ (Fintype.card_fin 1)

/-- Base evaluation `randRandWinProb (SimpleGraph.pathGraph 2) = 1 / 2`. -/
theorem randRandWinProb_pathGraph_two : randRandWinProb (SimpleGraph.pathGraph 2) = 1 / 2 := by
  rw [Iso.randRandWinProb_eq pathGraphTwoIsoStarTree, randRandWinProb_starTree_two]

/-- Base evaluation `randRandWinProb (SimpleGraph.pathGraph 3) = 5 / 9`. -/
theorem randRandWinProb_pathGraph_three : randRandWinProb (SimpleGraph.pathGraph 3) = 5 / 9 := by
  rw [randRandWinProb_pathGraph (by decide)]; norm_num

/-- Evaluation `randRandWinProb (SimpleGraph.pathGraph 4) = 13 / 24`. -/
theorem randRandWinProb_pathGraph_four : randRandWinProb (SimpleGraph.pathGraph 4) = 13 / 24 := by
  rw [randRandWinProb_pathGraph (by decide)]; norm_num

/-- Evaluation `randRandWinProb (SimpleGraph.pathGraph 5) = 8 / 15`. -/
theorem randRandWinProb_pathGraph_five : randRandWinProb (SimpleGraph.pathGraph 5) = 8 / 15 := by
  rw [randRandWinProb_pathGraph (by decide)]; norm_num

/-- As `n → ∞`, `randRandWinProb (SimpleGraph.pathGraph n)` converges to `1 / 2`. -/
theorem tendsto_randRandWinProb_pathGraph :
    Filter.Tendsto (fun n : ℕ ↦ randRandWinProb (SimpleGraph.pathGraph n))
      Filter.atTop (nhds (1 / 2)) := by
  have hrem : Filter.Tendsto (fun n : ℕ ↦ 1 / (6 * (n : ℝ))) Filter.atTop (nhds 0) := by
    refine tendsto_inv_ge_natCast (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / (6 * (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by simpa using tendsto_const_nhds.add hrem
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  exact (randRandWinProb_pathGraph hn).symm

end PathGraphs

/-! ### 3. Extremal Conjecture, Asymptotic Consequences, and Order `≤ 5` Verification -/

section ExtremaConjecture

/-- Extremal conjecture for the all-random tree search game: among all trees on `n` vertices,
`starTree n` minimizes and `SimpleGraph.pathGraph n` maximizes the first-player win probability. -/
@[expose] def RandRandExtremaConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (T : SimpleGraph (Fin n)), T.IsTree →
    randRandWinProb (starTree n) ≤ randRandWinProb T ∧
      randRandWinProb T ≤ randRandWinProb (SimpleGraph.pathGraph n)

/-- Definitional unfolding of `RandRandExtremaConjecture`. -/
theorem randRandExtremaConjecture_def :
    RandRandExtremaConjecture ↔
      ∀ ⦃n : ℕ⦄ (T : SimpleGraph (Fin n)), T.IsTree →
        randRandWinProb (starTree n) ≤ randRandWinProb T ∧
          randRandWinProb T ≤ randRandWinProb (SimpleGraph.pathGraph n) := Iff.rfl

/-- Universe-polymorphic characterization of `RandRandExtremaConjecture` across all finite vertex
types `V : Type u`. -/
theorem randRandExtremaConjecture_iff_forall_isTree.{u} :
    RandRandExtremaConjecture ↔
      ∀ {V : Type u} [Fintype V] {T : SimpleGraph V}, T.IsTree →
        randRandWinProb (starTree (Fintype.card V)) ≤ randRandWinProb T ∧
          randRandWinProb T ≤ randRandWinProb (SimpleGraph.pathGraph (Fintype.card V)) := by
  constructor
  · intro hconj V _ T hT
    let e := Fintype.equivFin V
    let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
    let φ : T ≃g T' :=
      { toEquiv := e, map_rel_iff' := by intro x y; simp only [T', SimpleGraph.comap_adj]; simp }
    rw [Iso.randRandWinProb_eq φ]; exact hconj T' (φ.isTree_iff.mp hT)
  · intro hall n T hT
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap ULift.down
    let ψ : T ≃g T' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := by intro x y; rfl }
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by
      rw [Fintype.card_ulift, Fintype.card_fin]
    have hb := hall (T := T') (ψ.isTree_iff.mp hT)
    rwa [hcard, ← Iso.randRandWinProb_eq ψ] at hb

/-- Assuming `RandRandExtremaConjecture`, the first player wins the all-random game with
probability at least `1 / 2` on every finite tree `T`. -/
theorem half_le_randRandWinProb_of_conjecture (hconj : RandRandExtremaConjecture)
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    1 / 2 ≤ randRandWinProb T := by
  cases nonempty_fintype V
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hle := (randRandExtremaConjecture_iff_forall_isTree.mp hconj hT).1
  rw [randRandWinProb_starTree hpos] at hle
  refine le_trans ?_ hle
  split_ifs <;>
    [linarith [show (0 : ℝ) ≤ 1 / (2 * (Fintype.card V : ℝ) ^ 2) by positivity]; norm_num]

/-- Assuming `RandRandExtremaConjecture`, `randRandWinProb (T k)` converges to `1 / 2` along any
sequence of finite trees `T k` whose orders tend to infinity. -/
theorem tendsto_randRandWinProb_of_conjecture (hconj : RandRandExtremaConjecture)
    {V : ℕ → Type*} [∀ k, Fintype (V k)] {T : ∀ k, SimpleGraph (V k)}
    (hT : ∀ k, (T k).IsTree)
    (hcard : Filter.Tendsto (fun k ↦ Fintype.card (V k)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ randRandWinProb (T k)) Filter.atTop (nhds (1 / 2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_randRandWinProb_starTree.comp hcard)
    (tendsto_randRandWinProb_pathGraph.comp hcard)
    (fun k ↦ (randRandExtremaConjecture_iff_forall_isTree.mp hconj (hT k)).1)
    (fun k ↦ (randRandExtremaConjecture_iff_forall_isTree.mp hconj (hT k)).2)

private lemma mul_randRandWinProb_of_isTree_card_le_two {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.IsTree) (hcard : Fintype.card W ≤ 2) :
    (Fintype.card W : ℝ) * randRandWinProb G = 1 := by
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hG.connected.nonempty
  obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three hG (by omega)
  by_cases h1 : Fintype.card W = 1
  · rw [Iso.randRandWinProb_eq e, h1, randRandWinProb_pathGraph_one]; norm_num
  · rw [Iso.randRandWinProb_eq e, show Fintype.card W = 2 by omega,
      randRandWinProb_pathGraph_two]; norm_num

private lemma mul_randRandWinProb_of_isTree_card_eq_three {W : Type*} [Fintype W]
    {G : SimpleGraph W} (hG : G.IsTree) (hcard : Fintype.card W = 3) :
    (Fintype.card W : ℝ) * randRandWinProb G = 5 / 3 := by
  obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three hG (by omega)
  rw [Iso.randRandWinProb_eq e, hcard, randRandWinProb_pathGraph_three]; norm_num

private lemma nonempty_iso_pathGraph_compl_leaf {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsTree) {v : W} (hv : G.degree v = 1)
    {m : ℕ} (hcard : Fintype.card ↥({v}ᶜ : Set W) = m)
    (hdeg : ∀ x : ↥({v}ᶜ : Set W), (G.induce ({v}ᶜ : Set W)).degree x ≤ 2) :
    Nonempty ((G.induce ({v}ᶜ : Set W)) ≃g SimpleGraph.pathGraph m) := by
  have hv_leaf : (G.neighborSet v).ncard = 1 := (SimpleGraph.ncard_neighborSet G v).trans hv
  have hH := isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hG hv_leaf
  obtain ⟨e⟩ := hH.nonempty_iso_pathGraph_of_degree_le_two hdeg
  exact ⟨hcard ▸ e⟩

private def spider211V0 : SpiderVert [2, 1, 1] := none
private def spider211V1 : SpiderVert [2, 1, 1] := some ⟨0, ⟨0, by decide⟩⟩
private def spider211V2 : SpiderVert [2, 1, 1] := some ⟨0, ⟨1, by decide⟩⟩
private def spider211V3 : SpiderVert [2, 1, 1] := some ⟨1, ⟨0, by decide⟩⟩
private def spider211V4 : SpiderVert [2, 1, 1] := some ⟨2, ⟨0, by decide⟩⟩

private lemma sum_spiderVert_two_one_one (f : SpiderVert [2, 1, 1] → ℝ) :
    (∑ x : SpiderVert [2, 1, 1], f x) =
      f spider211V0 + f spider211V1 + f spider211V2 + f spider211V3 + f spider211V4 := by
  have huniv : (Finset.univ : Finset (SpiderVert [2, 1, 1])) =
      {spider211V0, spider211V1, spider211V2, spider211V3, spider211V4} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma spiderTwoOneOne_compl_tip_iso_starTree :
    Nonempty (((spiderGraph [2, 1, 1]).induce
      ({spider211V2}ᶜ : Set (SpiderVert [2, 1, 1]))) ≃g starTree 4) := by
  let W := ↥({spider211V2}ᶜ : Set (SpiderVert [2, 1, 1]))
  let r₀ : W := ⟨spider211V0, by decide⟩
  let isoStar : (spiderGraph [2, 1, 1]).induce ({spider211V2}ᶜ : Set (SpiderVert [2, 1, 1])) ≃g
      SimpleGraph.starGraph r₀ :=
    { toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} ↦ by revert u v; decide }
  have hcard : Fintype.card W = 4 := by decide
  exact ⟨isoStar.trans (hcard ▸ starGraphIsoStarTree r₀)⟩

/-- Exact first-player win probability in the all-random game on the 5-vertex spider
`spiderGraph [2, 1, 1]`: `13 / 25`. -/
theorem randRandWinProb_spiderGraph_two_one_one :
    randRandWinProb (spiderGraph [2, 1, 1]) = 13 / 25 := by
  classical
  have hT : (spiderGraph [2, 1, 1]).IsTree := isTree_spiderGraph [2, 1, 1]
  have hm₀ : randRandMoveWinProb (spiderGraph [2, 1, 1]) spider211V0 = 2 / 5 := by
    let H₀ := (spiderGraph [2, 1, 1]).induce ({spider211V0}ᶜ : Set (SpiderVert [2, 1, 1]))
    let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite H₀.ConnectedComponent
    have hcard_comp : Fintype.card H₀.ConnectedComponent = 3 := by
      rw [Fintype.card_eq_nat_card, natCard_connectedComponent_compl_eq_ncard_neighborSet hT
        spider211V0, SimpleGraph.ncard_neighborSet]; decide
    have hterm₀ : ∀ C : H₀.ConnectedComponent,
        (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph = 1 := fun C ↦ by
      let _ : Fintype C := Fintype.ofFinite C
      have hC_le2 : Fintype.card C ≤ 2 := by
        obtain ⟨⟨x₀, hx₀⟩, hx₀C⟩ := C.nonempty_supp
        rcases x₀ with _ | ⟨i₀, _⟩
        · exact (hx₀ rfl).elim
        · have hwalk_leg : ∀ {a b : ↥({spider211V0}ᶜ : Set (SpiderVert [2, 1, 1]))},
              H₀.Reachable a b → ∀ {i' : Fin 3} {j' : Fin ([2, 1, 1].get i')},
                a.1 = some ⟨i', j'⟩ → ∃ q : Fin ([2, 1, 1].get i'), b.1 = some ⟨i', q⟩ := by
            intro a b ⟨p⟩; induction p with
            | nil => intro _ j' ha; exact ⟨j', ha⟩
            | @cons _ w _ huw _ ih =>
              intro i' j' hu; rcases w with ⟨_ | ⟨iw, jw⟩, hw⟩
              · exact (hw rfl).elim
              · have hadj : (spiderGraph [2, 1, 1]).Adj (some ⟨i', j'⟩) (some ⟨iw, jw⟩) := hu ▸ huw
                have hi_eq := (spiderGraph_adj_some_some [2, 1, 1] _ _ |>.mp hadj).1
                subst hi_eq; exact ih rfl
          let proj : C → Fin ([2, 1, 1].get i₀) := fun z ↦
            (hwalk_leg (C.reachable_of_mem_supp hx₀C z.2) rfl).choose
          have hproj_inj : Function.Injective proj := fun z₁ z₂ hz ↦ by
            have h1 := (hwalk_leg (C.reachable_of_mem_supp hx₀C z₁.2) rfl).choose_spec
            have h2 := (hwalk_leg (C.reachable_of_mem_supp hx₀C z₂.2) rfl).choose_spec
            have hp := congrArg (fun q : Fin ([2, 1, 1].get i₀) ↦
              (some ⟨i₀, q⟩ : SpiderVert [2, 1, 1])) hz
            exact Subtype.ext (Subtype.ext (h1.trans (hp.trans h2.symm)))
          have hle_all : ∀ k : Fin [2, 1, 1].length, [2, 1, 1].get k ≤ 2 := by decide
          have hle_get : [2, 1, 1].get i₀ ≤ 2 := hle_all i₀
          exact (Fintype.card_le_of_injective proj hproj_inj).trans
            (by rw [Fintype.card_fin]; omega)
      rw [Nat.card_eq_fintype_card]
      exact mul_randRandWinProb_of_isTree_card_le_two
        (isTree_toSimpleGraph_connectedComponent_compl hT spider211V0 C) hC_le2
    rw [randRandMoveWinProb_eq_one_sub, card_spiderVert, tsum_fintype,
      Finset.sum_congr rfl (fun C _ ↦ hterm₀ C), Finset.sum_const, Finset.card_univ,
      hcard_comp, nsmul_eq_mul]; norm_num
  have hm₁ : randRandMoveWinProb (spiderGraph [2, 1, 1]) spider211V1 = 7 / 15 := by
    let H₁ := (spiderGraph [2, 1, 1]).induce ({spider211V1}ᶜ : Set (SpiderVert [2, 1, 1]))
    let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite H₁.ConnectedComponent
    let xTip : ↥({spider211V1}ᶜ : Set (SpiderVert [2, 1, 1])) := ⟨spider211V2, by decide⟩
    let CTip := H₁.connectedComponentMk xTip
    have hno_tip : ∀ w : ↥({spider211V1}ᶜ : Set (SpiderVert [2, 1, 1])), ¬H₁.Adj xTip w := by
      decide
    have hTip_supp : CTip.supp = {xTip} := by
      ext y; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff,
        SimpleGraph.ConnectedComponent.eq]
      refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ .rfl⟩
      obtain ⟨p⟩ := hr.symm
      cases p with | nil => rfl | @cons _ w _ hadj _ => exact (hno_tip w hadj).elim
    have hcard_Tip : Nat.card CTip = 1 := by rw [← CTip.ncard_supp, hTip_supp, Set.ncard_singleton]
    let xRest : ↥({spider211V1}ᶜ : Set (SpiderVert [2, 1, 1])) := ⟨spider211V0, by decide⟩
    let CRest := H₁.connectedComponentMk xRest
    have hne_Tip_Rest : CTip ≠ CRest := fun heq ↦ by
      have hmem := (SimpleGraph.ConnectedComponent.mem_supp_iff CTip xRest).mpr heq.symm
      rw [hTip_supp, Set.mem_singleton_iff] at hmem
      exact absurd (congrArg Subtype.val hmem) (by decide)
    have hcard_H₁ : Fintype.card H₁.ConnectedComponent = 2 := by
      rw [Fintype.card_eq_nat_card, natCard_connectedComponent_compl_eq_ncard_neighborSet hT
        spider211V1, SimpleGraph.ncard_neighborSet]; decide
    have huniv₁ : (Finset.univ : Finset H₁.ConnectedComponent) = {CTip, CRest} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard_H₁, Finset.card_pair hne_Tip_Rest])).symm
    have hsum_cards := tsum_card_connectedComponent_compl (spiderGraph [2, 1, 1]) spider211V1
    rw [tsum_fintype, huniv₁, Finset.sum_pair hne_Tip_Rest, hcard_Tip,
      card_spiderVert] at hsum_cards
    have hcard_Rest : Nat.card CRest = 3 := by
      have h5 : 1 + [2, 1, 1].sum = 5 := by decide
      omega
    let _ : Fintype CTip := Fintype.ofFinite CTip
    let _ : Fintype CRest := Fintype.ofFinite CRest
    have hCTip_val : (Nat.card CTip : ℝ) * randRandWinProb CTip.toSimpleGraph = 1 := by
      rw [hcard_Tip, randRandWinProb_of_card_eq_one _
        ((Nat.card_eq_fintype_card (α := CTip)).symm.trans hcard_Tip)]; norm_num
    have hCRest_val : (Nat.card CRest : ℝ) * randRandWinProb CRest.toSimpleGraph = 5 / 3 := by
      rw [show (Nat.card CRest : ℝ) = Fintype.card CRest by rw [Nat.card_eq_fintype_card]]
      exact mul_randRandWinProb_of_isTree_card_eq_three
        (isTree_toSimpleGraph_connectedComponent_compl hT spider211V1 CRest)
        ((Nat.card_eq_fintype_card (α := CRest)).symm.trans hcard_Rest)
    rw [randRandMoveWinProb_eq_one_sub, card_spiderVert, tsum_fintype, huniv₁,
      Finset.sum_pair hne_Tip_Rest, hCTip_val, hCRest_val]; norm_num
  have hm₂ : randRandMoveWinProb (spiderGraph [2, 1, 1]) spider211V2 = 3 / 5 := by
    obtain ⟨e₂⟩ := spiderTwoOneOne_compl_tip_iso_starTree
    rw [randRandMoveWinProb_of_ncard_neighborSet_eq_one hT
      ((SimpleGraph.ncard_neighborSet _ _).trans (by decide)), card_spiderVert,
      Iso.randRandWinProb_eq e₂, randRandWinProb_starTree_of_even (by decide) ⟨2, rfl⟩]; norm_num
  have hm₃ : randRandMoveWinProb (spiderGraph [2, 1, 1]) spider211V3 = 17 / 30 := by
    obtain ⟨e₃⟩ := nonempty_iso_pathGraph_compl_leaf hT (v := spider211V3) (m := 4)
      (by decide) (by decide) (by decide)
    rw [randRandMoveWinProb_of_ncard_neighborSet_eq_one hT
      ((SimpleGraph.ncard_neighborSet _ _).trans (by decide)), card_spiderVert,
      Iso.randRandWinProb_eq e₃, randRandWinProb_pathGraph_four]; norm_num
  have hm₄ : randRandMoveWinProb (spiderGraph [2, 1, 1]) spider211V4 = 17 / 30 := by
    obtain ⟨e₄⟩ := nonempty_iso_pathGraph_compl_leaf hT (v := spider211V4) (m := 4)
      (by decide) (by decide) (by decide)
    rw [randRandMoveWinProb_of_ncard_neighborSet_eq_one hT
      ((SimpleGraph.ncard_neighborSet _ _).trans (by decide)), card_spiderVert,
      Iso.randRandWinProb_eq e₄, randRandWinProb_pathGraph_four]; norm_num
  rw [randRandWinProb_eq_avg, card_spiderVert, sum_spiderVert_two_one_one,
    hm₀, hm₁, hm₂, hm₃, hm₄]; norm_num

/-- Unconditional verification of `RandRandExtremaConjecture` for all finite trees of order at
most `5`. -/
theorem randRandWinProb_bounds_star_path_of_card_le_five {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V ≤ 5) :
    randRandWinProb (starTree (Fintype.card V)) ≤ randRandWinProb T ∧
      randRandWinProb T ≤ randRandWinProb (SimpleGraph.pathGraph (Fintype.card V)) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases hn3 : Fintype.card V ≤ 3
  · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three hT hn3
    rw [Iso.randRandWinProb_eq e]; refine ⟨?_, le_rfl⟩
    rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 by omega) with
      h | h | h
    · rw [h, Iso.randRandWinProb_eq pathGraphOneIsoStarTree]
    · rw [h, Iso.randRandWinProb_eq pathGraphTwoIsoStarTree]
    · rw [h, Iso.randRandWinProb_eq pathGraphThreeIsoStarTree]
  · by_cases hn4 : Fintype.card V = 4
    · rcases iso_of_isTree_card_eq_four hT hn4 with h | h <;> obtain ⟨e⟩ := h
      · rw [hn4, Iso.randRandWinProb_eq e,
          randRandWinProb_starTree_of_even (by decide) ⟨2, rfl⟩, randRandWinProb_pathGraph_four]
        exact ⟨by norm_num, le_rfl⟩
      · rw [hn4, Iso.randRandWinProb_eq e,
          randRandWinProb_starTree_of_even (by decide) ⟨2, rfl⟩, randRandWinProb_pathGraph_four]
        exact ⟨le_rfl, by norm_num⟩
    · have hn5 : Fintype.card V = 5 := by omega
      have hstar5 : randRandWinProb (starTree 5) = 13 / 25 := by
        rw [randRandWinProb_starTree_of_odd (n := 5) ⟨2, rfl⟩]; norm_num
      rcases iso_of_isTree_card_eq_five hT hn5 with h | h | h <;> obtain ⟨e⟩ := h
      · rw [hn5, Iso.randRandWinProb_eq e, hstar5, randRandWinProb_pathGraph_five]
        exact ⟨by norm_num, le_rfl⟩
      · rw [hn5, Iso.randRandWinProb_eq e, hstar5, randRandWinProb_spiderGraph_two_one_one,
          randRandWinProb_pathGraph_five]; exact ⟨le_rfl, by norm_num⟩
      · rw [hn5, Iso.randRandWinProb_eq e, hstar5, randRandWinProb_pathGraph_five]
        exact ⟨le_rfl, by norm_num⟩

end ExtremaConjecture

/-! ### 4. General Bounds `(13 / 30, 17 / 30)` on Finite Trees -/

section GeneralTreeBounds

/-- Lower-bound finite-order correction `δ(n)` for general trees in the all-random game:
`4 / 15` at `1`, `-1 / 6` at `2`, `1 / 15` at `3`, `-1 / 30` at `4`, `2 / 15` at `5`, and `0`
otherwise. -/
@[expose] noncomputable def randRandLowerDelta (n : ℕ) : ℝ :=
  if n = 1 then 4 / 15 else if n = 2 then -1 / 6 else if n = 3 then 1 / 15
  else if n = 4 then -1 / 30 else if n = 5 then 2 / 15 else 0

/-- Definitional unfolding of `randRandLowerDelta`. -/
theorem randRandLowerDelta_def (n : ℕ) :
    randRandLowerDelta n =
      if n = 1 then 4 / 15 else if n = 2 then -1 / 6 else if n = 3 then 1 / 15
      else if n = 4 then -1 / 30 else if n = 5 then 2 / 15 else 0 := rfl

/-- For `n ≥ 6`, `randRandLowerDelta n = 0`. -/
theorem randRandLowerDelta_of_six_le {n : ℕ} (hn : 6 ≤ n) : randRandLowerDelta n = 0 := by
  rw [randRandLowerDelta_def]; split_ifs <;> first | omega | rfl

/-- Upper-bound finite-order correction `Δ(n)` for general trees in the all-random game:
`1 / 3` at `1`, `2 / 45` at `3`, and `0` otherwise. -/
@[expose] noncomputable def randRandUpperDelta (n : ℕ) : ℝ :=
  if n = 1 then 1 / 3 else if n = 3 then 2 / 45 else 0

/-- Definitional unfolding of `randRandUpperDelta`. -/
theorem randRandUpperDelta_def (n : ℕ) :
    randRandUpperDelta n = if n = 1 then 1 / 3 else if n = 3 then 2 / 45 else 0 := rfl

/-- For `n ≥ 4`, `randRandUpperDelta n = 0`. -/
theorem randRandUpperDelta_of_four_le {n : ℕ} (hn : 4 ≤ n) : randRandUpperDelta n = 0 := by
  rw [randRandUpperDelta_def]; split_ifs <;> first | omega | rfl

/-- Harmonic limb-sum inequality: for every finite tree `T` on `V`, summing `1 / |C|` over all
vertices `v : V` and connected components `C` of `T \ {v}` never exceeds `|V|`. -/
theorem sum_tsum_inv_card_connectedComponent_compl_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      1 / (Nat.card C : ℝ)) ≤ (Fintype.card V : ℝ) := by
  rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun k ↦ 1 / (k : ℝ))]
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases hn_eq1 : n = 1
  · rw [hn_eq1]; norm_num
  · have hn2 : 2 ≤ n := by omega
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    set S := ∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ) * (1 / (k : ℝ))
    have hrefl : S = ∑ k ∈ Finset.Ico 1 n,
        (limbNumber T (k : ℤ) : ℝ) * (1 / ((n - k : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun b hb ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Ico] at hk ⊢; omega
      · rw [Finset.mem_Ico] at ha hb; omega
      · rw [Finset.mem_Ico] at hb; exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Ico] at hk
        rw [limbNumber_sub hT (k : ℤ), ← (show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega),
          Nat.sub_sub_self hk.2.le]
    have hpair : ∀ k ∈ Finset.Ico 1 n,
        1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hkn : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have hc := Nat.cast_le (α := ℝ).mpr (by omega : k ≤ n - 1)
        rwa [Nat.cast_sub hn1, Nat.cast_one] at hc
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by linarith
      rw [Nat.cast_sub hk.2.le, show 1 / (k : ℝ) + 1 / ((n : ℝ) - (k : ℝ)) =
          (n : ℝ) / ((k : ℝ) * ((n : ℝ) - (k : ℝ))) by field_simp [hk_pos.ne', hnk_pos.ne']; ring]
      have hprod_ge : (n : ℝ) - 1 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith)
          (show 0 ≤ (n : ℝ) - 1 - (k : ℝ) by linarith)]
      exact div_le_div_of_nonneg_left (by positivity) hn_sub_pos hprod_ge
    have hdouble : 2 * S ≤ 2 * (n : ℝ) := by
      calc
        2 * S = (∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ) * (1 / (k : ℝ))) +
              ∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ) * (1 / ((n - k : ℕ) : ℝ)) := by
            rw [two_mul, ← hrefl]
        _ = ∑ k ∈ Finset.Ico 1 n,
              (limbNumber T (k : ℤ) : ℝ) * (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ (mul_add _ _ _).symm
        _ ≤ ∑ k ∈ Finset.Ico 1 n,
              (limbNumber T (k : ℤ) : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hpair k hk) (Nat.cast_nonneg _)
        _ = (∑ k ∈ Finset.Ico 1 n, (limbNumber T (k : ℤ) : ℝ)) *
              ((n : ℝ) / ((n : ℝ) - 1)) := (Finset.sum_mul _ _ _).symm
        _ = 2 * ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 1)) := by
            have hsum_limb := congrArg (Nat.cast (R := ℝ)) (sum_Ico_limbNumber hT)
            rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1,
              Nat.cast_one] at hsum_limb; rw [hsum_limb]
        _ = 2 * (n : ℝ) := by field_simp [hn_sub_pos.ne']
    linarith

/-- Five-limb linear inequality: every finite tree `T` of order `n ≥ 6` satisfies
`10 ≤ 8 * ℓ_1(T) - 5 * ℓ_2(T) + 2 * ℓ_3(T) - ℓ_4(T) + 4 * ℓ_5(T)`. -/
theorem ten_le_five_limb_linear_comb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 6 ≤ Fintype.card V) :
    (10 : ℤ) ≤ 8 * (limbNumber T 1 : ℤ) - 5 * (limbNumber T 2 : ℤ) +
      2 * (limbNumber T 3 : ℤ) - (limbNumber T 4 : ℤ) + 4 * (limbNumber T 5 : ℤ) := by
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
      have hℓ4 := limbNumber_of_iso_pathGraph e (k := 4) (by omega) (by omega)
      have hℓ5 := limbNumber_of_iso_pathGraph e (k := 5) (by omega) (by omega); omega
    · by_cases hsat : 4 ≤ limbNumber T 1 ∨ limbNumber T 2 ≤ 2 ∨ 1 ≤ limbNumber T 3
      · omega
      · obtain ⟨e⟩ := nonempty_iso_spiderGraph_two_two_two hT (by omega) (by omega) (by omega)
        have hℓ4 := (Iso.limbNumber_eq e 4).trans limbNumber_spiderGraph_two_two_two.2.2.2.1
        have hℓ5 := (Iso.limbNumber_eq e 5).trans limbNumber_spiderGraph_two_two_two.2.2.2.2.1
        omega

private lemma sum_randRandLowerDelta_ge_third {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 6 ≤ Fintype.card V) :
    (1 / 3 : ℝ) ≤ ∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      randRandLowerDelta (Nat.card C) := by
  rw [sum_tsum_comp_eq_sum_limbNumber_real T randRandLowerDelta]
  have hzero : ∀ k ∈ Finset.Ico 1 (Fintype.card V), k ∉ Finset.Ico 1 6 →
      (limbNumber T (k : ℤ) : ℝ) * randRandLowerDelta k = 0 := fun k hk hnot ↦ by
    rw [Finset.mem_Ico] at hk hnot; rw [randRandLowerDelta_of_six_le (by omega), mul_zero]
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right hn) hzero,
    show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hcomb_real : (10 : ℝ) ≤ 8 * (limbNumber T 1 : ℝ) - 5 * (limbNumber T 2 : ℝ) +
      2 * (limbNumber T 3 : ℝ) - (limbNumber T 4 : ℝ) + 4 * (limbNumber T 5 : ℝ) := by
    exact_mod_cast ten_le_five_limb_linear_comb hT hn
  norm_num [randRandLowerDelta_def]; linarith

private lemma sum_randRandUpperDelta_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 6 ≤ Fintype.card V) :
    (∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      randRandUpperDelta (Nat.card C)) ≤ ((Fintype.card V : ℝ) - 1) / 3 := by
  set n := Fintype.card V
  rw [sum_tsum_comp_eq_sum_limbNumber_real T randRandUpperDelta]
  have hzero4 : ∀ k ∈ Finset.Ico 1 n, k ∉ Finset.Ico 1 4 →
      (limbNumber T (k : ℤ) : ℝ) * randRandUpperDelta k = 0 := fun k hk hnot ↦ by
    rw [Finset.mem_Ico] at hk hnot; rw [randRandUpperDelta_of_four_le (by omega), mul_zero]
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) hzero4,
    show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsub3 : ({1, 3, n - 1} : Finset ℕ) ⊆ Finset.Ico 1 n := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hk ⊢; omega
  have hle_sum : ∑ k ∈ ({1, 3, n - 1} : Finset ℕ), limbNumber T (k : ℤ) ≤ 2 * (n - 1) :=
    (Finset.sum_le_sum_of_subset hsub3).trans_eq (sum_Ico_limbNumber hT)
  have hne1 : (1 : ℕ) ∉ ({3, n - 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.sum_insert hne1, Finset.sum_pair (by omega : (3 : ℕ) ≠ n - 1)] at hle_sum
  have hsymm1 : limbNumber T (((n - 1 : ℕ) : ℤ)) = limbNumber T 1 := by
    rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, ← limbNumber_sub hT 1]
  rw [hsymm1] at hle_sum
  have hle_real : 2 * (limbNumber T 1 : ℝ) + (limbNumber T 3 : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have hc := Nat.cast_le (α := ℝ).mpr hle_sum
    push_cast at hc; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc; linarith
  have hℓ3_nonneg : (0 : ℝ) ≤ (limbNumber T 3 : ℝ) := Nat.cast_nonneg _
  norm_num [randRandUpperDelta_def]; linarith

private lemma randRandWinProb_refined_bounds_ind :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      13 / 30 + 3 / (10 * (Fintype.card V : ℝ)) +
          randRandLowerDelta (Fintype.card V) / (Fintype.card V : ℝ) ≤
        randRandWinProb T ∧
      randRandWinProb T ≤
        17 / 30 - 1 / (6 * (Fintype.card V : ℝ)) +
          4 / (15 * (Fintype.card V : ℝ) ^ 2) +
            randRandUpperDelta (Fintype.card V) / (Fintype.card V : ℝ) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hcard; classical
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    by_cases hn5 : Fintype.card V ≤ 5
    · obtain ⟨hlo, hhi⟩ := randRandWinProb_bounds_star_path_of_card_le_five hT hn5
      have hcases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 ∨
          Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
      (rcases hcases with hc | hc | hc | hc | hc <;> rw [hc] at hlo hhi ⊢)
      · rw [randRandWinProb_starTree_one] at hlo; rw [randRandWinProb_pathGraph_one] at hhi
        norm_num [randRandLowerDelta_def, randRandUpperDelta_def] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
      · rw [randRandWinProb_starTree_two] at hlo; rw [randRandWinProb_pathGraph_two] at hhi
        norm_num [randRandLowerDelta_def, randRandUpperDelta_def] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
      · rw [randRandWinProb_starTree_three] at hlo; rw [randRandWinProb_pathGraph_three] at hhi
        norm_num [randRandLowerDelta_def, randRandUpperDelta_def] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
      · rw [randRandWinProb_starTree_of_even (by decide) ⟨2, rfl⟩] at hlo
        rw [randRandWinProb_pathGraph_four] at hhi
        norm_num [randRandLowerDelta_def, randRandUpperDelta_def] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
      · rw [randRandWinProb_starTree_of_odd (n := 5) ⟨2, rfl⟩] at hlo
        rw [randRandWinProb_pathGraph_five] at hhi
        norm_num [randRandLowerDelta_def, randRandUpperDelta_def] at hlo hhi ⊢
        exact ⟨by linarith, by linarith⟩
    · have hn6 : 6 ≤ Fintype.card V := by omega
      have _ : Nonempty V := hT.connected.nonempty
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
      let Comp (v : V) := (T.induce ({v}ᶜ : Set V)).ConnectedComponent
      have hcomp_bounds : ∀ (v : V) (C : Comp v),
          13 / 30 * (Nat.card C : ℝ) + 3 / 10 + randRandLowerDelta (Nat.card C) ≤
            (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph ∧
          (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph ≤
            17 / 30 * (Nat.card C : ℝ) - 1 / 6 + 4 / (15 * (Nat.card C : ℝ)) +
              randRandUpperDelta (Nat.card C) := fun v C ↦ by
        let _ : Fintype C := Fintype.ofFinite C
        have hC_eq : Fintype.card C = Nat.card C := (Nat.card_eq_fintype_card (α := C)).symm
        have hC_pos : 1 ≤ Nat.card C := by
          have _ : Nonempty C := C.connected_toSimpleGraph.nonempty; exact Nat.card_pos
        have hC_lt : Fintype.card C < n := by
          have hsub : Subtype.val '' C.supp ⊆ ({v}ᶜ : Set V) := by rintro _ ⟨u, -, rfl⟩; exact u.2
          have hcompl : ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
            have hs := Set.ncard_add_ncard_compl ({v} : Set V)
            rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hs; omega
          have hle_compl : Nat.card C ≤ Fintype.card V - 1 := by
            rw [← hcompl, ← C.ncard_supp,
              ← Set.ncard_image_of_injective C.supp Subtype.val_injective]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
        obtain ⟨hc_lo, hc_hi⟩ :=
          ih (Fintype.card C) hC_lt (isTree_toSimpleGraph_connectedComponent_compl hT v C) rfl
        rw [hC_eq] at hc_lo hc_hi
        have hC_real_pos : (0 : ℝ) < (Nat.card C : ℝ) := by exact_mod_cast hC_pos
        have hC_ne : (Nat.card C : ℝ) ≠ 0 := hC_real_pos.ne'
        refine ⟨?_, ?_⟩
        · have hm := mul_le_mul_of_nonneg_left hc_lo hC_real_pos.le
          have hlhs : (Nat.card C : ℝ) * (13 / 30 + 3 / (10 * (Nat.card C : ℝ)) +
              randRandLowerDelta (Nat.card C) / (Nat.card C : ℝ)) =
              13 / 30 * (Nat.card C : ℝ) + 3 / 10 + randRandLowerDelta (Nat.card C) := by
            field_simp [hC_ne]
          linarith
        · have hm := mul_le_mul_of_nonneg_left hc_hi hC_real_pos.le
          have hrhs : (Nat.card C : ℝ) * (17 / 30 - 1 / (6 * (Nat.card C : ℝ)) +
              4 / (15 * (Nat.card C : ℝ) ^ 2) +
              randRandUpperDelta (Nat.card C) / (Nat.card C : ℝ)) =
              17 / 30 * (Nat.card C : ℝ) - 1 / 6 + 4 / (15 * (Nat.card C : ℝ)) +
                randRandUpperDelta (Nat.card C) := by field_simp [hC_ne]
          linarith
      have hsum_card : (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
        rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun k : ℕ ↦ (k : ℝ))]
        have hm := congrArg (Nat.cast (R := ℝ)) (sum_Ico_mul_limbNumber hT)
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hm
        rw [← hm]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      have hsum_one : (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
        rw [sum_tsum_comp_eq_sum_limbNumber_real T (fun _ : ℕ ↦ (1 : ℝ))]
        have hm := congrArg (Nat.cast (R := ℝ)) (sum_Ico_limbNumber hT)
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one] at hm
        rw [← hm]; exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
      have hdsum_ge : 13 / 30 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) +
          3 / 10 * (2 * ((Fintype.card V : ℝ) - 1)) + 1 / 3 ≤
          ∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph := by
        have hstep : ∑ v : V, ∑' C : Comp v,
            (13 / 30 * (Nat.card C : ℝ) + 3 / 10 + randRandLowerDelta (Nat.card C)) ≤
            ∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          let _ : Fintype (Comp v) := Fintype.ofFinite _
          rw [tsum_fintype, tsum_fintype]; exact Finset.sum_le_sum fun C _ ↦ (hcomp_bounds v C).1
        have hexpand : (∑ v : V, ∑' C : Comp v,
            (13 / 30 * (Nat.card C : ℝ) + 3 / 10 + randRandLowerDelta (Nat.card C))) =
            13 / 30 * (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) +
            3 / 10 * (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) +
            (∑ v : V, ∑' C : Comp v, randRandLowerDelta (Nat.card C)) := by
          simp_rw [tsum_fintype, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]; ring
        rw [hexpand, hsum_card, hsum_one] at hstep
        linarith [sum_randRandLowerDelta_ge_third hT hn6]
      have hdsum_le : (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph) ≤
          17 / 30 * (Fintype.card V : ℝ) ^ 2 - 3 / 10 * (Fintype.card V : ℝ) := by
        have hstep : (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph) ≤
            ∑ v : V, ∑' C : Comp v, (17 / 30 * (Nat.card C : ℝ) - 1 / 6 +
              4 / (15 * (Nat.card C : ℝ)) + randRandUpperDelta (Nat.card C)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          let _ : Fintype (Comp v) := Fintype.ofFinite _
          rw [tsum_fintype, tsum_fintype]; exact Finset.sum_le_sum fun C _ ↦ (hcomp_bounds v C).2
        have hexpand : (∑ v : V, ∑' C : Comp v, (17 / 30 * (Nat.card C : ℝ) - 1 / 6 +
            4 / (15 * (Nat.card C : ℝ)) + randRandUpperDelta (Nat.card C))) =
            17 / 30 * (∑ v : V, ∑' C : Comp v, (Nat.card C : ℝ)) -
            1 / 6 * (∑ v : V, ∑' _C : Comp v, (1 : ℝ)) +
            4 / 15 * (∑ v : V, ∑' C : Comp v, 1 / (Nat.card C : ℝ)) +
            (∑ v : V, ∑' C : Comp v, randRandUpperDelta (Nat.card C)) := by
          have h415 : ∀ k : ℕ, 4 / (15 * (k : ℝ)) = 4 / 15 * (1 / (k : ℝ)) := fun _ ↦ by ring
          simp_rw [h415, tsum_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]; ring
        rw [hexpand, hsum_card, hsum_one] at hstep
        nlinarith [sum_tsum_inv_card_connectedComponent_compl_le hT,
          sum_randRandUpperDelta_le hT hn6]
      rw [randRandWinProb_eq_double_sum, randRandLowerDelta_of_six_le hn6,
        randRandUpperDelta_of_four_le (by omega), zero_div, add_zero, add_zero]
      refine ⟨?_, ?_⟩
      · have hdiv_le := mul_le_mul_of_nonneg_left hdsum_le
          (show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) ^ 2 by positivity)
        have hsimp_lo : 1 - 1 / (Fintype.card V : ℝ) ^ 2 *
            (17 / 30 * (Fintype.card V : ℝ) ^ 2 - 3 / 10 * (Fintype.card V : ℝ)) =
            13 / 30 + 3 / (10 * (Fintype.card V : ℝ)) := by field_simp [hn_pos.ne']; ring
        linarith
      · have hdiv_ge := mul_le_mul_of_nonneg_left hdsum_ge
          (show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) ^ 2 by positivity)
        have hsimp_hi : 1 - 1 / (Fintype.card V : ℝ) ^ 2 *
            (13 / 30 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) +
              3 / 10 * (2 * ((Fintype.card V : ℝ) - 1)) + 1 / 3) =
            17 / 30 - 1 / (6 * (Fintype.card V : ℝ)) +
              4 / (15 * (Fintype.card V : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
        linarith

/-- Refined inductive lower and upper bounds on `randRandWinProb T` valid for every finite tree
`T`. -/
theorem randRandWinProb_refined_bounds {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    13 / 30 + 3 / (10 * (Fintype.card V : ℝ)) +
        randRandLowerDelta (Fintype.card V) / (Fintype.card V : ℝ) ≤
      randRandWinProb T ∧
    randRandWinProb T ≤
      17 / 30 - 1 / (6 * (Fintype.card V : ℝ)) +
        4 / (15 * (Fintype.card V : ℝ) ^ 2) +
          randRandUpperDelta (Fintype.card V) / (Fintype.card V : ℝ) :=
  randRandWinProb_refined_bounds_ind (Fintype.card V) hT rfl

/-- On every finite tree `T` with `n ≥ 2` vertices, the first player wins the all-random tree
search game with probability strictly between `13 / 30` and `17 / 30`. -/
theorem randRandWinProb_gt_and_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    13 / 30 < randRandWinProb T ∧ randRandWinProb T < 17 / 30 := by
  obtain ⟨hlo, hhi⟩ := randRandWinProb_refined_bounds hT
  by_cases hn5 : Fintype.card V ≤ 5
  · have hcases : Fintype.card V = 2 ∨ Fintype.card V = 3 ∨
        Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
    rcases hcases with hc | hc | hc | hc <;>
      · rw [hc] at hlo hhi
        norm_num [randRandLowerDelta_def, randRandUpperDelta_def] at hlo hhi
        exact ⟨by linarith, by linarith⟩
  · have hn6 : 6 ≤ Fintype.card V := by omega
    rw [randRandLowerDelta_of_six_le hn6, zero_div, add_zero] at hlo
    rw [randRandUpperDelta_of_four_le (by omega), zero_div, add_zero] at hhi
    have hn_real : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn6
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hpos_lo : (0 : ℝ) < 3 / (10 * (Fintype.card V : ℝ)) := by positivity
    have hlt_hi : 17 / 30 - 1 / (6 * (Fintype.card V : ℝ)) +
        4 / (15 * (Fintype.card V : ℝ) ^ 2) < 17 / 30 := by
      have hdiff : (17 / 30 - 1 / (6 * (Fintype.card V : ℝ)) +
          4 / (15 * (Fintype.card V : ℝ) ^ 2)) - 17 / 30 =
          -(5 * (Fintype.card V : ℝ) - 8) / (30 * (Fintype.card V : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      have hneg : -(5 * (Fintype.card V : ℝ) - 8) / (30 * (Fintype.card V : ℝ) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    exact ⟨by linarith, by linarith⟩

/-- On every finite tree `T` with `n ≥ 2` vertices, the second player's win probability
`1 - randRandWinProb T` in the all-random game also lies strictly between `13 / 30` and
`17 / 30`. -/
theorem secondPlayer_randRandWinProb_gt_and_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    13 / 30 < 1 - randRandWinProb T ∧ 1 - randRandWinProb T < 17 / 30 := by
  obtain ⟨hgt, hlt⟩ := randRandWinProb_gt_and_lt hT hn; exact ⟨by linarith, by linarith⟩

end GeneralTreeBounds

/-! ### 5. Fixed-Target Fairness Conjecture and Verification for Order `≤ 5` -/

section FixedTargetBounds

/-- Conjecture for the fixed-target random tree search game: for every finite tree `T` and target
vertex `t`, the first player wins with probability at least `1 / 2`. -/
@[expose] def FixedTargetHalfConjecture : Prop :=
  ∀ ⦃n : ℕ⦄ (T : SimpleGraph (Fin n)) (t : Fin n), T.IsTree →
    1 / 2 ≤ fixedTargetRandWinProb T t

/-- Definitional unfolding of `FixedTargetHalfConjecture`. -/
theorem fixedTargetHalfConjecture_def :
    FixedTargetHalfConjecture ↔
      ∀ ⦃n : ℕ⦄ (T : SimpleGraph (Fin n)) (t : Fin n), T.IsTree →
        1 / 2 ≤ fixedTargetRandWinProb T t := Iff.rfl

/-- Universe-polymorphic characterization of `FixedTargetHalfConjecture` across all finite vertex
types `V : Type u`. -/
theorem fixedTargetHalfConjecture_iff_forall_isTree.{u} :
    FixedTargetHalfConjecture ↔
      ∀ {V : Type u} [Fintype V] {T : SimpleGraph V} (t : V), T.IsTree →
        1 / 2 ≤ fixedTargetRandWinProb T t := by
  constructor
  · intro hconj V _ T t hT
    let e := Fintype.equivFin V
    let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
    let φ : T ≃g T' :=
      { toEquiv := e, map_rel_iff' := by intro x y; simp only [T', SimpleGraph.comap_adj]; simp }
    rw [Iso.fixedTargetRandWinProb_eq φ t]; exact hconj T' (φ t) (φ.isTree_iff.mp hT)
  · intro hall n T t hT
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap ULift.down
    let ψ : T ≃g T' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := by intro x y; rfl }
    rw [Iso.fixedTargetRandWinProb_eq ψ t]; exact hall (ψ t) (ψ.isTree_iff.mp hT)

/-- `FixedTargetHalfConjecture` implies `1 / 2 ≤ randRandWinProb T` for every finite tree `T` by
averaging over the uniformly chosen target. -/
theorem half_le_randRandWinProb_of_fixedTargetHalfConjecture
    (hconj : FixedTargetHalfConjecture) {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    1 / 2 ≤ randRandWinProb T := by
  cases nonempty_fintype V
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hT.connected.nonempty)
  rw [randRandWinProb_eq_avg_fixedTarget, le_div_iff₀ hpos]
  have hsum : (∑ _t : V, (1 / 2 : ℝ)) ≤ ∑ t : V, fixedTargetRandWinProb T t :=
    Finset.sum_le_sum fun t _ ↦ fixedTargetHalfConjecture_iff_forall_isTree.mp hconj t hT
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum; linarith

private lemma fixedTarget_of_deg_one {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsTree) {t : W} (ht : G.degree t = 1) :
    fixedTargetRandWinProb G t = 1 / 2 :=
  (isLeafVertex_iff_degree_eq_one.mpr ht).fixedTargetRandWinProb_eq_half hG

private lemma isLeafVertex_connectedComponentMk_of_isLeafVertex {W : Type*} {G : SimpleGraph W}
    {x : W} (hx : IsLeafVertex G x) :
    IsLeafVertex (G.connectedComponentMk x).toSimpleGraph ⟨x, rfl⟩ := by
  obtain ⟨y, hxy, huniq⟩ := isLeafVertex_iff_existsUnique_adj.mp hx
  refine isLeafVertex_iff_existsUnique_adj.mpr
    ⟨⟨y, SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable.symm⟩, hxy, ?_⟩
  rintro ⟨z, _⟩ hxz; exact Subtype.ext (huniq z hxz)

private lemma fixedTarget_compl_comp_of_deg_one {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {v t : W} (hvt : v ≠ t)
    [DecidableRel (G.induce ({v}ᶜ : Set W)).Adj]
    (hdeg : (G.induce ({v}ᶜ : Set W)).degree ⟨t, hvt.symm⟩ = 1) :
    fixedTargetRandWinProb
      ((G.induce ({v}ᶜ : Set W)).connectedComponentMk ⟨t, hvt.symm⟩).toSimpleGraph
      ⟨⟨t, hvt.symm⟩, rfl⟩ = 1 / 2 :=
  (isLeafVertex_connectedComponentMk_of_isLeafVertex
    (isLeafVertex_iff_degree_eq_one.mpr hdeg)).fixedTargetRandWinProb_eq_half
    (isTree_toSimpleGraph_connectedComponent_compl hG v _)

/-- On `SimpleGraph.pathGraph 3`, the central vertex `1` has fixed-target win probability `2 / 3`.
-/
theorem fixedTargetRandWinProb_pathGraph_three_one :
    fixedTargetRandWinProb (SimpleGraph.pathGraph 3) 1 = 2 / 3 := by
  have hT : (SimpleGraph.pathGraph 3).IsTree := isTree_pathGraph (by decide)
  have havg := randRandWinProb_eq_avg_fixedTarget (SimpleGraph.pathGraph 3)
  rw [randRandWinProb_pathGraph_three, Fintype.card_fin, Fin.sum_univ_three,
    fixedTarget_of_deg_one hT (t := 0) (by decide),
    fixedTarget_of_deg_one hT (t := 2) (by decide)] at havg; linarith

/-- On `starTree 4`, every target vertex `t : Fin 4` has fixed-target win probability `1 / 2`. -/
theorem fixedTargetRandWinProb_starTree_four (t : Fin 4) :
    fixedTargetRandWinProb (starTree 4) t = 1 / 2 := by
  have hT : (starTree 4).IsTree := isTree_starTree (by decide)
  have h1 := fixedTarget_of_deg_one hT (t := 1) (by decide)
  have h2 := fixedTarget_of_deg_one hT (t := 2) (by decide)
  have h3 := fixedTarget_of_deg_one hT (t := 3) (by decide)
  have havg := randRandWinProb_eq_avg_fixedTarget (starTree 4)
  rw [randRandWinProb_starTree_of_even (by decide) ⟨2, rfl⟩, Fintype.card_fin,
    Fin.sum_univ_four, h1, h2, h3] at havg
  have h0 : fixedTargetRandWinProb (starTree 4) 0 = 1 / 2 := by linarith
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by revert t; decide) with rfl | rfl | rfl | rfl <;>
    assumption

/-- On `SimpleGraph.pathGraph 4`, both internal vertices `1` and `2` have fixed-target win
probability `7 / 12`. -/
theorem fixedTargetRandWinProb_pathGraph_four_internal :
    fixedTargetRandWinProb (SimpleGraph.pathGraph 4) 1 = 7 / 12 ∧
      fixedTargetRandWinProb (SimpleGraph.pathGraph 4) 2 = 7 / 12 := by
  have hT : (SimpleGraph.pathGraph 4).IsTree := isTree_pathGraph (by decide)
  have hsym : fixedTargetRandWinProb (SimpleGraph.pathGraph 4) 1 =
      fixedTargetRandWinProb (SimpleGraph.pathGraph 4) 2 := by
    simpa using Iso.fixedTargetRandWinProb_eq (TauCeti.pathGraphRevIso 4) 1
  have havg := randRandWinProb_eq_avg_fixedTarget (SimpleGraph.pathGraph 4)
  rw [randRandWinProb_pathGraph_four, Fintype.card_fin, Fin.sum_univ_four,
    fixedTarget_of_deg_one hT (t := 0) (by decide),
    fixedTarget_of_deg_one hT (t := 3) (by decide), hsym] at havg
  have h2 : fixedTargetRandWinProb (SimpleGraph.pathGraph 4) 2 = 7 / 12 := by linarith
  exact ⟨hsym.trans h2, h2⟩

private lemma fixedTarget_compl_leaf_iso_pathGraph_four {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsTree) {v t : W} (hv : G.degree v = 1)
    (hvt : v ≠ t) (hcard : Fintype.card ↥({v}ᶜ : Set W) = 4)
    (hdeg : ∀ x : ↥({v}ᶜ : Set W), (G.induce ({v}ᶜ : Set W)).degree x ≤ 2)
    (ht_deg : (G.induce ({v}ᶜ : Set W)).degree ⟨t, hvt.symm⟩ ≠ 1) :
    fixedTargetRandWinProb
      ((G.induce ({v}ᶜ : Set W)).connectedComponentMk ⟨t, hvt.symm⟩).toSimpleGraph
      ⟨⟨t, hvt.symm⟩, rfl⟩ = 7 / 12 := by
  rw [fixedTargetRandWinProb_toSimpleGraph_of_ncard_neighborSet_eq_one hG
    ((SimpleGraph.ncard_neighborSet G v).trans hv) hvt]
  obtain ⟨e⟩ := nonempty_iso_pathGraph_compl_leaf hG hv hcard hdeg
  have hnot_leaf : ¬IsLeafVertex (SimpleGraph.pathGraph 4) (e ⟨t, hvt.symm⟩) := by
    rw [Iso.isLeafVertex_iff e, isLeafVertex_iff_degree_eq_one]; exact ht_deg
  rw [Iso.fixedTargetRandWinProb_eq e ⟨t, hvt.symm⟩]
  obtain ⟨h1, h2⟩ := fixedTargetRandWinProb_pathGraph_four_internal
  have hall : ∀ k : Fin 4, ¬IsLeafVertex (SimpleGraph.pathGraph 4) k →
      fixedTargetRandWinProb (SimpleGraph.pathGraph 4) k = 7 / 12 := fun k ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by revert k; decide) with
      rfl | rfl | rfl | rfl <;> intro hk
    · exact absurd (isLeafVertex_iff_degree_eq_one.mpr (by decide)) hk
    · exact h1
    · exact h2
    · exact absurd (isLeafVertex_iff_degree_eq_one.mpr (by decide)) hk
  exact hall (e ⟨t, hvt.symm⟩) hnot_leaf

/-- On `starTree 5`, the center vertex `0` has fixed-target win probability `3 / 5`. -/
theorem fixedTargetRandWinProb_starTree_five_zero :
    fixedTargetRandWinProb (starTree 5) 0 = 3 / 5 := by
  have hT : (starTree 5).IsTree := isTree_starTree (by decide)
  have havg := randRandWinProb_eq_avg_fixedTarget (starTree 5)
  rw [randRandWinProb_starTree_of_odd (n := 5) ⟨2, rfl⟩, Fintype.card_fin, Fin.sum_univ_five,
    fixedTarget_of_deg_one hT (t := 1) (by decide), fixedTarget_of_deg_one hT (t := 2) (by decide),
    fixedTarget_of_deg_one hT (t := 3) (by decide),
    fixedTarget_of_deg_one hT (t := 4) (by decide)] at havg; linarith

/-- On `SimpleGraph.pathGraph 5`, the middle vertex `2` has fixed-target win probability
`17 / 30`. -/
theorem fixedTargetRandWinProb_pathGraph_five_two :
    fixedTargetRandWinProb (SimpleGraph.pathGraph 5) 2 = 17 / 30 := by
  have hT : (SimpleGraph.pathGraph 5).IsTree := isTree_pathGraph (by decide)
  rw [fixedTargetRandWinProb_eq_compl, Fintype.card_fin, Fin.sum_univ_five]
  have hv0 := fixedTarget_compl_leaf_iso_pathGraph_four hT (v := 0) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv4 := fixedTarget_compl_leaf_iso_pathGraph_four hT (v := 4) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv1 := fixedTarget_compl_comp_of_deg_one hT (v := 1) (t := 2) (by decide) (by decide)
  have hv3 := fixedTarget_compl_comp_of_deg_one hT (v := 3) (t := 2) (by decide) (by decide)
  simp only [show (0 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 2 by decide,
    show (3 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceDIte,
    hv0, hv1, hv3, hv4]; norm_num

/-- On `SimpleGraph.pathGraph 5`, vertices `1` and `3` each have fixed-target win probability
`11 / 20`. -/
theorem fixedTargetRandWinProb_pathGraph_five_one_three :
    fixedTargetRandWinProb (SimpleGraph.pathGraph 5) 1 = 11 / 20 ∧
      fixedTargetRandWinProb (SimpleGraph.pathGraph 5) 3 = 11 / 20 := by
  have hT : (SimpleGraph.pathGraph 5).IsTree := isTree_pathGraph (by decide)
  have hsym : fixedTargetRandWinProb (SimpleGraph.pathGraph 5) 1 =
      fixedTargetRandWinProb (SimpleGraph.pathGraph 5) 3 := by
    simpa using Iso.fixedTargetRandWinProb_eq (TauCeti.pathGraphRevIso 5) 1
  have havg := randRandWinProb_eq_avg_fixedTarget (SimpleGraph.pathGraph 5)
  rw [randRandWinProb_pathGraph_five, Fintype.card_fin, Fin.sum_univ_five,
    fixedTarget_of_deg_one hT (t := 0) (by decide), fixedTargetRandWinProb_pathGraph_five_two,
    fixedTarget_of_deg_one hT (t := 4) (by decide), hsym] at havg
  have h3 : fixedTargetRandWinProb (SimpleGraph.pathGraph 5) 3 = 11 / 20 := by linarith
  exact ⟨hsym.trans h3, h3⟩

/-- On the 5-vertex spider `spiderGraph [2, 1, 1]`, the degree-2 vertex `some ⟨0, ⟨0, _⟩⟩` on the
length-2 leg has fixed-target win probability `17 / 30`. -/
theorem fixedTargetRandWinProb_spiderGraph_two_one_one_leg :
    fixedTargetRandWinProb (spiderGraph [2, 1, 1]) (some ⟨0, ⟨0, by decide⟩⟩) = 17 / 30 := by
  change fixedTargetRandWinProb (spiderGraph [2, 1, 1]) spider211V1 = 17 / 30
  have hT : (spiderGraph [2, 1, 1]).IsTree := isTree_spiderGraph [2, 1, 1]
  have hv₀ := fixedTarget_compl_comp_of_deg_one hT (v := spider211V0) (t := spider211V1)
    (by decide) (by decide)
  have hv₂ : fixedTargetRandWinProb
      (((spiderGraph [2, 1, 1]).induce
        ({spider211V2}ᶜ : Set (SpiderVert [2, 1, 1]))).connectedComponentMk
        ⟨spider211V1, by decide⟩).toSimpleGraph ⟨⟨spider211V1, by decide⟩, rfl⟩ = 1 / 2 := by
    rw [fixedTargetRandWinProb_toSimpleGraph_of_ncard_neighborSet_eq_one hT
      ((SimpleGraph.ncard_neighborSet _ _).trans (by decide)) (by decide)]
    obtain ⟨e₂⟩ := spiderTwoOneOne_compl_tip_iso_starTree
    rw [Iso.fixedTargetRandWinProb_eq e₂, fixedTargetRandWinProb_starTree_four]
  have hv₃ := fixedTarget_compl_leaf_iso_pathGraph_four hT (v := spider211V3) (t := spider211V1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv₄ := fixedTarget_compl_leaf_iso_pathGraph_four hT (v := spider211V4) (t := spider211V1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [fixedTargetRandWinProb_eq_compl, card_spiderVert, sum_spiderVert_two_one_one]
  simp only [show spider211V0 ≠ spider211V1 by decide, show spider211V2 ≠ spider211V1 by decide,
    show spider211V3 ≠ spider211V1 by decide, show spider211V4 ≠ spider211V1 by decide,
    ↓reduceDIte, hv₀, hv₂, hv₃, hv₄]; norm_num

/-- On the 5-vertex spider `spiderGraph [2, 1, 1]`, the head vertex `none` has fixed-target win
probability `8 / 15`. -/
theorem fixedTargetRandWinProb_spiderGraph_two_one_one_none :
    fixedTargetRandWinProb (spiderGraph [2, 1, 1]) none = 8 / 15 := by
  have hT : (spiderGraph [2, 1, 1]).IsTree := isTree_spiderGraph [2, 1, 1]
  have havg := randRandWinProb_eq_avg_fixedTarget (spiderGraph [2, 1, 1])
  have hleg : fixedTargetRandWinProb (spiderGraph [2, 1, 1]) spider211V1 = 17 / 30 :=
    fixedTargetRandWinProb_spiderGraph_two_one_one_leg
  rw [randRandWinProb_spiderGraph_two_one_one, card_spiderVert, sum_spiderVert_two_one_one,
    hleg, fixedTarget_of_deg_one hT (t := spider211V2) (by decide),
    fixedTarget_of_deg_one hT (t := spider211V3) (by decide),
    fixedTarget_of_deg_one hT (t := spider211V4) (by decide)] at havg
  rw [show ((1 + [2, 1, 1].sum : ℕ) : ℝ) = 5 by norm_num] at havg
  simpa [spider211V0] using (by linarith :
    fixedTargetRandWinProb (spiderGraph [2, 1, 1]) spider211V0 = 8 / 15)

/-- Unconditional verification of `FixedTargetHalfConjecture` for all finite trees `T` of order at
most `5` and all target vertices `t : V`. -/
theorem half_le_fixedTargetRandWinProb_of_card_le_five {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V ≤ 5) (t : V) :
    1 / 2 ≤ fixedTargetRandWinProb T t := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hp2 : ∀ i : Fin 2, 1 / 2 ≤ fixedTargetRandWinProb (SimpleGraph.pathGraph 2) i := fun i ↦ by
    rw [fixedTarget_of_deg_one (isTree_pathGraph (by decide)) (by revert i; decide)]
  have hp3 : ∀ i : Fin 3, 1 / 2 ≤ fixedTargetRandWinProb (SimpleGraph.pathGraph 3) i := fun i ↦ by
    by_cases hi : i = 1
    · rw [hi, fixedTargetRandWinProb_pathGraph_three_one]; norm_num
    · rw [fixedTarget_of_deg_one (isTree_pathGraph (by decide)) (by revert i hi; decide)]
  have hp4 : ∀ i : Fin 4, 1 / 2 ≤ fixedTargetRandWinProb (SimpleGraph.pathGraph 4) i := fun i ↦ by
    obtain ⟨h1, h2⟩ := fixedTargetRandWinProb_pathGraph_four_internal
    by_cases hi1 : i = 1
    · rw [hi1, h1]; norm_num
    · by_cases hi2 : i = 2
      · rw [hi2, h2]; norm_num
      · rw [fixedTarget_of_deg_one (isTree_pathGraph (by decide)) (by revert i hi1 hi2; decide)]
  have hp5 : ∀ i : Fin 5, 1 / 2 ≤ fixedTargetRandWinProb (SimpleGraph.pathGraph 5) i := fun i ↦ by
    obtain ⟨h1, h3⟩ := fixedTargetRandWinProb_pathGraph_five_one_three
    by_cases hi1 : i = 1
    · rw [hi1, h1]; norm_num
    · by_cases hi2 : i = 2
      · rw [hi2, fixedTargetRandWinProb_pathGraph_five_two]; norm_num
      · by_cases hi3 : i = 3
        · rw [hi3, h3]; norm_num
        · rw [fixedTarget_of_deg_one (isTree_pathGraph (by decide))
            (by revert i hi1 hi2 hi3; decide)]
  have hs5 : ∀ i : Fin 5, 1 / 2 ≤ fixedTargetRandWinProb (starTree 5) i := fun i ↦ by
    by_cases hi0 : i = 0
    · rw [hi0, fixedTargetRandWinProb_starTree_five_zero]; norm_num
    · rw [fixedTarget_of_deg_one (isTree_starTree (by decide)) (by revert i hi0; decide)]
  have hsp : ∀ s : SpiderVert [2, 1, 1],
      1 / 2 ≤ fixedTargetRandWinProb (spiderGraph [2, 1, 1]) s := fun s ↦ by
    by_cases hs0 : s = none
    · rw [hs0, fixedTargetRandWinProb_spiderGraph_two_one_one_none]; norm_num
    · by_cases hs1 : s = spider211V1
      · rw [hs1, show spider211V1 = some ⟨0, ⟨0, by decide⟩⟩ from rfl,
          fixedTargetRandWinProb_spiderGraph_two_one_one_leg]; norm_num
      · rw [fixedTarget_of_deg_one (isTree_spiderGraph [2, 1, 1]) (by revert s hs0 hs1; decide)]
  by_cases hn1 : Fintype.card V = 1
  · rw [fixedTargetRandWinProb_of_card_eq_one T hn1 t]; norm_num
  · by_cases hn2 : Fintype.card V = 2
    · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three hT (by omega)
      let e2 : T ≃g SimpleGraph.pathGraph 2 := hn2 ▸ e
      rw [Iso.fixedTargetRandWinProb_eq e2 t]; exact hp2 (e2 t)
    · by_cases hn3 : Fintype.card V = 3
      · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three hT (by omega)
        let e3 : T ≃g SimpleGraph.pathGraph 3 := hn3 ▸ e
        rw [Iso.fixedTargetRandWinProb_eq e3 t]; exact hp3 (e3 t)
      · by_cases hn4 : Fintype.card V = 4
        · rcases iso_of_isTree_card_eq_four hT hn4 with h | h <;> obtain ⟨e⟩ := h
          · rw [Iso.fixedTargetRandWinProb_eq e t]; exact hp4 (e t)
          · rw [Iso.fixedTargetRandWinProb_eq e t, fixedTargetRandWinProb_starTree_four]
        · rcases iso_of_isTree_card_eq_five hT (by omega) with h | h | h <;> obtain ⟨e⟩ := h
          · rw [Iso.fixedTargetRandWinProb_eq e t]; exact hp5 (e t)
          · rw [Iso.fixedTargetRandWinProb_eq e t]; exact hsp (e t)
          · rw [Iso.fixedTargetRandWinProb_eq e t]; exact hs5 (e t)

end FixedTargetBounds

end Papers.arxiv_2008_11543
