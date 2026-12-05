module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santana, Jonathan Mousley, David
   Brown, Leroy Beasley, "(2,3) Cordial Trees and Paths", arXiv:2012.10591v1,
   https://arxiv.org/abs/2012.10591v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10591.Preliminaries
public import PaperLib.Combinatorics.Caterpillar.Parameterized

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Resolutions for $(2,3)$-Cordial Path and Tree Conjectures

This module formalizes under standard Lean axioms the negative resolutions of two conjectures of
Beasley on $(2,3)$-cordial orientations of paths and maximum-degree-$3$ trees, together with
infinite counterexample families, uniqueness classifications, and complementary positive witnesses:

1. **Alternating path orientations and path conjecture refutation**:
   - `alternatingPathOrientation n` orients `SimpleGraph.pathGraph n` by directing even-indexed
     steps forward (`2m → 2m + 1`) and odd-indexed steps backward (`2m + 2 → 2m + 1`).
   - `tenPathCounterexample` specializes `alternatingPathOrientation` to `10` vertices, matching
     all nine directed arcs `0 → 1 ← 2 → 3 ← 4 → 5 ← 6 → 7 ← 8 → 9` and admitting an explicit
     reversal self-isomorphism `tenPathCounterexampleRevIso` via `Fin.revPerm`.
   - `not_isTwoThreeCordialDigraph_alternatingPathOrientation` proves by a parity and telescoping
     double-count argument that `alternatingPathOrientation (12 * k + 10)` is never $(2,3)$-cordial
     for any `k : ℕ`, uniformly covering `n = 10` (`k = 0`) and `n = 22` (`k = 1`) and refuting
     the conjecture that every orientation of a path on `n ≥ 6` (or `n ≠ 4`) vertices is
     $(2,3)$-cordial.
   - Four-vertex and ten-vertex benchmarks: `SimpleGraph.pathGraph 4` admits a non-$(2,3)$-cordial
     orientation (`0 → 1 ← 2 ← 3`) while remaining $(2,3)$-orientable, and
     `SimpleGraph.pathGraph 10` is likewise $(2,3)$-orientable.
   - `not_isTwoThreeCordialDigraph_pathGraph_ten_iff` classifies the non-$(2,3)$-cordial
     orientations of `SimpleGraph.pathGraph 10`: an orientation `D` fails to be $(2,3)$-cordial if
     and only if `D = tenPathCounterexample` or `D = tenPathCounterexample.reverse`.

2. **Ten-vertex caterpillar counterexample and maximum-degree-$3$ tree conjecture refutation**:
   - `fig2Tree` defines the $10$-vertex undirected tree with $6$-vertex spine
     `0 - 1 - 2 - 3 - 4 - 5` and pendant leaves `1 - 6`, `2 - 7`, `3 - 8`, `4 - 9`, together with
     `fig2TreeIsoCaterpillar : fig2Tree ≃g SimpleGraph.caterpillarGraph ![0, 1, 1, 1, 1, 0]`.
   - Every vertex of `fig2Tree` has odd degree (`1` or `3`), `fig2Tree.maxDegree = 3`, and
     `fig2Tree.edgeSet.ncard = 9`; combining the monochromatic-edge orientability criterion with
     odd-degree monochromatic parity proves `not_isTwoThreeOrientable_fig2Tree`, refuting the
     conjecture that every tree of maximum degree `3` (or `≤ 3`) is $(2,3)$-orientable.
   - Positive witnesses (`doubleStarTwoTree` on `Fin 6` and `SimpleGraph.caterpillarGraph ![2, 2]`)
     establish that genuine trees of maximum degree `3` can be $(2,3)$-orientable.

## Main declarations

- `Papers.arxiv_2012_10591.alternatingPathOrientation`,
  `Papers.arxiv_2012_10591.isOrientationOf_alternatingPathOrientation`,
  `Papers.arxiv_2012_10591.tenPathCounterexample`,
  `Papers.arxiv_2012_10591.tenPathCounterexampleRevIso`
- `Papers.arxiv_2012_10591.not_isTwoThreeCordialDigraph_alternatingPathOrientation`,
  `Papers.arxiv_2012_10591.not_isTwoThreeCordialDigraph_tenPathCounterexample`,
  `Papers.arxiv_2012_10591.not_isTwoThreeCordialDigraph_alternatingPath_twentyTwo`,
  `Papers.arxiv_2012_10591.not_forall_pathGraph_orientation_isTwoThreeCordial_of_six_le`,
  `Papers.arxiv_2012_10591.not_forall_pathGraph_orientation_isTwoThreeCordial_of_ne_four`
- `Papers.arxiv_2012_10591.exists_orientation_pathGraph_four_not_isTwoThreeCordial`,
  `Papers.arxiv_2012_10591.isTwoThreeOrientable_pathGraph_four`,
  `Papers.arxiv_2012_10591.isTwoThreeOrientable_pathGraph_ten`,
  `Papers.arxiv_2012_10591.not_isTwoThreeCordialDigraph_pathGraph_ten_iff`,
  `Papers.arxiv_2012_10591.nonempty_iso_tenPathCounterexample_of_not_isTwoThreeCordialDigraph`
- `Papers.arxiv_2012_10591.fig2Tree`, `Papers.arxiv_2012_10591.fig2TreeIsoCaterpillar`,
  `Papers.arxiv_2012_10591.isTree_fig2Tree`, `Papers.arxiv_2012_10591.maxDegree_fig2Tree`,
  `Papers.arxiv_2012_10591.edgeSet_ncard_fig2Tree`,
  `Papers.arxiv_2012_10591.odd_neighborSet_ncard_fig2Tree`,
  `Papers.arxiv_2012_10591.not_isTwoThreeOrientable_fig2Tree`
- `Papers.arxiv_2012_10591.not_forall_tree_maxDegree_eq_three_isTwoThreeOrientable`,
  `Papers.arxiv_2012_10591.not_forall_tree_maxDegree_le_three_isTwoThreeOrientable`,
  `Papers.arxiv_2012_10591.doubleStarTwoTree`,
  `Papers.arxiv_2012_10591.isTwoThreeOrientable_doubleStarTwoTree`,
  `Papers.arxiv_2012_10591.exists_tree_maxDegree_eq_three_isTwoThreeOrientable`,
  `Papers.arxiv_2012_10591.isTwoThreeOrientable_caterpillarGraph_two_two`

## Source correspondence

- `ConjectureResolution.tex`:
  - Section 3, Conjecture 1 and Figure 1 (, lines 182–244):
    `alternatingPathOrientation`, `tenPathCounterexample`,
    `not_isTwoThreeCordialDigraph_alternatingPathOrientation`,
    `not_isTwoThreeCordialDigraph_tenPathCounterexample`,
    `not_isTwoThreeCordialDigraph_alternatingPath_twentyTwo`,
    `not_forall_pathGraph_orientation_isTwoThreeCordial_of_six_le`,
    `not_forall_pathGraph_orientation_isTwoThreeCordial_of_ne_four`,
    `exists_orientation_pathGraph_four_not_isTwoThreeCordial`,
    `isTwoThreeOrientable_pathGraph_four`, `tenPathCounterexampleRevIso`,
    `not_isTwoThreeCordialDigraph_pathGraph_ten_iff`.
  - Section 3, Conjecture 2 and Figures 2–5 (lines 246–385):
    `fig2Tree`, `fig2TreeIsoCaterpillar`, `isTree_fig2Tree`, `maxDegree_fig2Tree`,
    `edgeSet_ncard_fig2Tree`, `odd_neighborSet_ncard_fig2Tree`,
    `not_isTwoThreeOrientable_fig2Tree`,
    `not_forall_tree_maxDegree_eq_three_isTwoThreeOrientable`,
    `not_forall_tree_maxDegree_le_three_isTwoThreeOrientable`,
    `doubleStarTwoTree`, `isTwoThreeOrientable_doubleStarTwoTree`,
    `isTwoThreeOrientable_caterpillarGraph_two_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2012_10591

/-! ### 1. Alternating Path Orientations and the Ten-Vertex Counterexample -/

/-- The alternating orientation of `SimpleGraph.pathGraph n` on `Fin n`, directing each even step
`2m → 2m + 1` forward and each odd step `2m + 2 → 2m + 1` backward. -/
def alternatingPathOrientation (n : ℕ) : Digraph (Fin n) where
  Adj i j := (Even i.val ∧ i.val + 1 = j.val) ∨ (Odd j.val ∧ j.val + 1 = i.val)

/-- Definitional unfolding of `alternatingPathOrientation`. -/
lemma alternatingPathOrientation_def (n : ℕ) :
    alternatingPathOrientation n =
      ⟨fun i j ↦ (Even i.val ∧ i.val + 1 = j.val) ∨ (Odd j.val ∧ j.val + 1 = i.val)⟩ := rfl

/-- Adjacency characterization for `alternatingPathOrientation`. -/
@[simp, grind =] theorem alternatingPathOrientation_adj {n : ℕ} (i j : Fin n) :
    (alternatingPathOrientation n).Adj i j ↔
      (Even i.val ∧ i.val + 1 = j.val) ∨ (Odd j.val ∧ j.val + 1 = i.val) := .rfl

/-- Decidable adjacency instance for `alternatingPathOrientation n`. -/
instance instDecidableRelAlternatingPathOrientationAdj (n : ℕ) :
    DecidableRel (alternatingPathOrientation n).Adj :=
  fun i j ↦ decidable_of_iff' _ (alternatingPathOrientation_adj i j)

/-- For every `n : ℕ`, `alternatingPathOrientation n` is an orientation of
`SimpleGraph.pathGraph n`. -/
theorem isOrientationOf_alternatingPathOrientation (n : ℕ) :
    (alternatingPathOrientation n).IsOrientationOf (SimpleGraph.pathGraph n) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Digraph.inf_adj, Digraph.reverse_adj, alternatingPathOrientation_adj,
      Digraph.bot_adj, iff_false, Nat.even_iff, Nat.odd_iff]
    rintro ⟨h1, h2⟩; omega
  · ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Digraph.sup_adj, Digraph.reverse_adj, alternatingPathOrientation_adj,
      SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj, Nat.even_iff, Nat.odd_iff]
    constructor <;> intro h <;> omega

/-- The alternating orientation of the $10$-vertex path `SimpleGraph.pathGraph 10`, with directed
arcs `0 → 1 ← 2 → 3 ← 4 → 5 ← 6 → 7 ← 8 → 9`. -/
def tenPathCounterexample : Digraph (Fin 10) := alternatingPathOrientation 10

/-- Definitional unfolding of `tenPathCounterexample`. -/
lemma tenPathCounterexample_def : tenPathCounterexample = alternatingPathOrientation 10 := rfl

/-- Adjacency characterization for `tenPathCounterexample`. -/
@[simp, grind =] theorem tenPathCounterexample_adj (i j : Fin 10) :
    tenPathCounterexample.Adj i j ↔
      (Even i.val ∧ i.val + 1 = j.val) ∨ (Odd j.val ∧ j.val + 1 = i.val) := .rfl

/-- Decidable adjacency instance for `tenPathCounterexample`. -/
instance instDecidableRelTenPathCounterexampleAdj : DecidableRel tenPathCounterexample.Adj :=
  instDecidableRelAlternatingPathOrientationAdj 10

/-- `tenPathCounterexample` is an orientation of `SimpleGraph.pathGraph 10`. -/
theorem isOrientationOf_tenPathCounterexample :
    tenPathCounterexample.IsOrientationOf (SimpleGraph.pathGraph 10) :=
  isOrientationOf_alternatingPathOrientation 10

/-- Explicit characterization of the nine directed arcs of `tenPathCounterexample`:
`(0, 1)`, `(2, 1)`, `(2, 3)`, `(4, 3)`, `(4, 5)`, `(6, 5)`, `(6, 7)`, `(8, 7)`, and `(8, 9)`. -/
theorem tenPathCounterexample_adj_iff_mem_arcs (i j : Fin 10) :
    tenPathCounterexample.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨
      (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 5) ∨
      (i = 6 ∧ j = 7) ∨ (i = 8 ∧ j = 7) ∨ (i = 8 ∧ j = 9) := by
  revert i j; decide

/-- Conjunction verifying all nine directed arcs `0 → 1`, `2 → 1`, `2 → 3`, `4 → 3`, `4 → 5`,
`6 → 5`, `6 → 7`, `8 → 7`, and `8 → 9` of `tenPathCounterexample`. -/
theorem tenPathCounterexample_nine_arcs :
    tenPathCounterexample.Adj 0 1 ∧ tenPathCounterexample.Adj 2 1 ∧
      tenPathCounterexample.Adj 2 3 ∧ tenPathCounterexample.Adj 4 3 ∧
      tenPathCounterexample.Adj 4 5 ∧ tenPathCounterexample.Adj 6 5 ∧
      tenPathCounterexample.Adj 6 7 ∧ tenPathCounterexample.Adj 8 7 ∧
      tenPathCounterexample.Adj 8 9 := by decide

/-- Reversing the vertex order via `Fin.revPerm` gives an explicit digraph isomorphism from
`tenPathCounterexample.reverse` onto `tenPathCounterexample`. -/
def tenPathCounterexampleRevIso :
    Digraph.Iso tenPathCounterexample.reverse tenPathCounterexample where
  toEquiv := Fin.revPerm
  map_rel_iff' {i j} := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    simp only [Digraph.reverse_adj, tenPathCounterexample_adj, Fin.revPerm_apply, Fin.val_rev,
      Nat.even_iff, Nat.odd_iff]
    constructor <;> intro h <;> omega

/-- Pointwise evaluation of `tenPathCounterexampleRevIso` as `Fin.rev`. -/
@[simp] theorem tenPathCounterexampleRevIso_apply (i : Fin 10) :
    tenPathCounterexampleRevIso i = i.rev := rfl

/-- `tenPathCounterexample` and its arc-reversal `tenPathCounterexample.reverse` are distinct
digraphs on `Fin 10`. -/
theorem tenPathCounterexample_ne_reverse :
    tenPathCounterexample ≠ tenPathCounterexample.reverse := by
  intro heq
  have h01 : tenPathCounterexample.Adj 0 1 := by decide
  exact absurd ((Digraph.reverse_adj tenPathCounterexample 0 1).mp (heq ▸ h01)) (by decide)

/-! ### 2. General Parity Disproof on $12k + 10$ Vertices and Path Conjecture Refutations -/

private lemma sum_coe_fin2_eq_ncard_preimage_one {V : Type*} [Fintype V] (f : V → Fin 2) :
    ∑ v : V, (f v : ℤ) = ((f ⁻¹' {1}).ncard : ℤ) := by
  classical
  have hpre : (f ⁻¹' {1}).ncard = #(Finset.univ.filter fun v ↦ f v = 1) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hpre]
  have hterm : ∀ v : V, (f v : ℤ) = if f v = 1 then 1 else 0 := fun v ↦ by
    generalize f v = a; fin_cases a <;> decide
  calc
    ∑ v : V, (f v : ℤ) = ∑ v : V, if f v = 1 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun v _ ↦ hterm v
    _ = ∑ _v ∈ Finset.univ.filter (fun v ↦ f v = 1), (1 : ℤ) := (Finset.sum_filter _ _).symm
    _ = (#(Finset.univ.filter fun v ↦ f v = 1) : ℤ) := by simp

private lemma alternating_sum_identities (G : ℕ → ℤ) (t : ℕ) :
    (∑ i ∈ Finset.range (2 * t + 1),
        (if i % 2 = 0 then G (i + 1) - G i else G i - G (i + 1))) =
      -G 0 + G (2 * t + 1) +
        2 * ∑ r ∈ Finset.range t, (G (2 * r + 1) - G (2 * r + 2)) ∧
    (∑ j ∈ Finset.range (2 * t + 2), G j) =
      G 0 + G (2 * t + 1) +
        ∑ r ∈ Finset.range t, (G (2 * r + 1) + G (2 * r + 2)) := by
  induction t with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_mod, ↓reduceIte,
      Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    refine ⟨by ring, ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
  | succ t ih =>
    obtain ⟨ihA, ihV⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ihA, Finset.sum_range_succ]
      simp only [show (2 * t + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
        show (2 * t + 1 + 1) % 2 = 0 by omega]
      rw [show 2 * t + 1 + 1 + 1 = 2 * t + 3 by omega, show 2 * t + 1 + 1 = 2 * t + 2 by omega]
      ring
    · rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ihV, Finset.sum_range_succ,
        show 2 * (t + 1) + 1 = 2 * t + 3 by omega, show 2 * t + 2 + 1 = 2 * t + 3 by omega]
      ring

private lemma sum_add_sub_sum_sub_even (G : ℕ → ℤ) (t : ℕ) :
    (∑ r ∈ Finset.range t, (G (2 * r + 1) + G (2 * r + 2))) -
      (∑ r ∈ Finset.range t, (G (2 * r + 1) - G (2 * r + 2))) =
    2 * ∑ r ∈ Finset.range t, G (2 * r + 2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def altArcStep {N : ℕ} (i : Fin (N - 1)) : Fin N × Fin N :=
  if i.val % 2 = 0 then (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  else (⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩)

private lemma sum_arcDiff_alternatingPathOrientation {N : ℕ} (f : Fin N → Fin 2) :
    let G : ℕ → ℤ := fun j ↦ if h : j < N then (f ⟨j, h⟩ : ℤ) else 0
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ (alternatingPathOrientation N).Adj p.1 p.2),
        ((f p.2 : ℤ) - (f p.1 : ℤ)) =
      ∑ i ∈ Finset.range (N - 1),
        (if i % 2 = 0 then G (i + 1) - G i else G i - G (i + 1)) := by
  intro G
  have hbij :
      ∑ i : Fin (N - 1), ((f (altArcStep i).2 : ℤ) - (f (altArcStep i).1 : ℤ)) =
        ∑ p ∈ Finset.univ.filter
            (fun p : Fin N × Fin N ↦ (alternatingPathOrientation N).Adj p.1 p.2),
          ((f p.2 : ℤ) - (f p.1 : ℤ)) := by
    refine Finset.sum_bij (fun (i : Fin (N - 1)) _ ↦ altArcStep i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, hi⟩ _
      dsimp only [altArcStep]
      by_cases hmod : i % 2 = 0
      · simp only [hmod, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [alternatingPathOrientation_adj, Nat.even_iff, Nat.odd_iff]
        exact .inl ⟨hmod, rfl⟩
      · simp only [hmod, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [alternatingPathOrientation_adj, Nat.even_iff, Nat.odd_iff]
        exact .inr ⟨by dsimp; omega, rfl⟩
    · rintro ⟨i, hi⟩ _ ⟨j, hj⟩ _ heq
      apply Fin.ext; dsimp only [altArcStep] at heq ⊢
      split_ifs at heq <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at heq <;> omega
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, alternatingPathOrientation_adj,
        Nat.even_iff, Nat.odd_iff] at hp
      rcases hp with ⟨he, huv⟩ | ⟨ho, hvu⟩
      · refine ⟨⟨u, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [altArcStep]
        simp only [he, ↓reduceIte]; ext <;> dsimp; omega
      · refine ⟨⟨v, by omega⟩, Finset.mem_univ _, ?_⟩
        have hne : ¬ v % 2 = 0 := by omega
        dsimp only [altArcStep]
        simp only [hne, ↓reduceIte]; ext <;> dsimp; omega
  rw [← hbij, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi0 : i.val < N := by omega
  have hi1 : i.val + 1 < N := by omega
  have hG0 : G i.val = (f ⟨i.val, hi0⟩ : ℤ) := by dsimp [G]; split_ifs; rfl
  have hG1 : G (i.val + 1) = (f ⟨i.val + 1, hi1⟩ : ℤ) := by dsimp [G]; split_ifs; rfl
  dsimp only [altArcStep]; rw [hG0, hG1]; split_ifs <;> rfl

/-- For every `k : ℕ`, the alternating orientation of the path on `12 * k + 10` vertices is not
$(2,3)$-cordial. -/
theorem not_isTwoThreeCordialDigraph_alternatingPathOrientation (k : ℕ) :
    ¬ IsTwoThreeCordialDigraph (alternatingPathOrientation (12 * k + 10)) := by
  set t : ℕ := 6 * k + 4
  rw [show 12 * k + 10 = 2 * t + 2 by omega]
  set N : ℕ := 2 * t + 2
  set D : Digraph (Fin N) := alternatingPathOrientation N
  intro hcord
  obtain ⟨f, hf⟩ := isTwoThreeCordialDigraph_iff.mp hcord
  have hD : D.IsOrientationOf (SimpleGraph.pathGraph N) :=
    isOrientationOf_alternatingPathOrientation N
  have harc : D.arcCount = 3 * (4 * k + 3) := by
    rw [hD.arcCount_eq_card_edgeFinset]
    have htree := (SimpleGraph.isTree_pathGraph_add_one (2 * t + 1)).card_edgeFinset
    simp only [Fintype.card_fin] at htree
    change #(SimpleGraph.pathGraph N).edgeFinset + 1 = 2 * t + 1 + 1 at htree
    have ht_def : t = 6 * k + 4 := rfl
    omega
  obtain ⟨hc1, hcneg1, _⟩ := hf.counts_eq_of_arcCount_eq_three_mul harc
  have hdiff_zero : (arcOneCount D f : ℤ) - (arcNegOneCount D f : ℤ) = 0 := by
    rw [hc1, hcneg1]; ring
  rw [arcOneCount_sub_arcNegOneCount_eq_sum D f,
    sum_arcDiff_alternatingPathOrientation f] at hdiff_zero
  let G : ℕ → ℤ := fun j ↦ if h : j < N then (f ⟨j, h⟩ : ℤ) else 0
  change (∑ i ∈ Finset.range (N - 1),
      (if i % 2 = 0 then G (i + 1) - G i else G i - G (i + 1))) = 0 at hdiff_zero
  rw [show N - 1 = 2 * t + 1 by omega] at hdiff_zero
  obtain ⟨hA_id, hV_id⟩ := alternating_sum_identities G t
  rw [hA_id] at hdiff_zero
  have hG0_bounds : 0 ≤ G 0 ∧ G 0 ≤ 1 := by
    have h0 : 0 < N := by omega
    have hval : G 0 = (f ⟨0, h0⟩ : ℤ) := by dsimp [G]; split_ifs; rfl
    have hlt := (f ⟨0, h0⟩).isLt; rw [hval]; omega
  have hGend_bounds : 0 ≤ G (2 * t + 1) ∧ G (2 * t + 1) ≤ 1 := by
    have hend : 2 * t + 1 < N := by omega
    have hval : G (2 * t + 1) = (f ⟨2 * t + 1, hend⟩ : ℤ) := by dsimp [G]; split_ifs; rfl
    have hlt := (f ⟨2 * t + 1, hend⟩).isLt; rw [hval]; omega
  set P : ℤ := ∑ r ∈ Finset.range t, (G (2 * r + 1) - G (2 * r + 2))
  set Q : ℤ := ∑ r ∈ Finset.range t, (G (2 * r + 1) + G (2 * r + 2))
  have hG_ends_eq : G (2 * t + 1) = G 0 := by omega
  have hP_zero : P = 0 := by omega
  have hQ_even : Q = 2 * ∑ r ∈ Finset.range t, G (2 * r + 2) := by
    have hQP := sum_add_sub_sum_sub_even G t
    change Q - P = 2 * ∑ r ∈ Finset.range t, G (2 * r + 2) at hQP; omega
  have hV_val : ∑ j ∈ Finset.range (2 * t + 2), G j = (t + 1 : ℤ) := by
    have hrange : ∑ j ∈ Finset.range N, G j = ∑ v : Fin N, (f v : ℤ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have _ := v.isLt; dsimp [G]; split_ifs; rfl
    have hcard_even : Fintype.card (Fin N) = 2 * (t + 1) := by simp [N]; omega
    have hones := (hf.1.ncard_preimage_eq_of_even hcard_even).2
    rw [hrange, sum_coe_fin2_eq_ncard_preimage_one, hones]; push_cast; rfl
  rw [hV_val, hG_ends_eq, hQ_even] at hV_id
  have ht_def : t = 6 * k + 4 := rfl
  omega

/-- The alternating orientation `tenPathCounterexample` on `10` vertices has no $(2,3)$-cordial
labeling. -/
theorem not_isTwoThreeCordialDigraph_tenPathCounterexample :
    ¬ IsTwoThreeCordialDigraph tenPathCounterexample := by
  rw [tenPathCounterexample_def]
  exact not_isTwoThreeCordialDigraph_alternatingPathOrientation 0

/-- The alternating orientation `alternatingPathOrientation 22` on `22` vertices is not
$(2,3)$-cordial. -/
theorem not_isTwoThreeCordialDigraph_alternatingPath_twentyTwo :
    ¬ IsTwoThreeCordialDigraph (alternatingPathOrientation 22) :=
  not_isTwoThreeCordialDigraph_alternatingPathOrientation 1

/-- Refutation of the conjecture that every orientation of every path of length at least `5`
(i.e. on `n ≥ 6` vertices) is $(2,3)$-cordial. -/
theorem not_forall_pathGraph_orientation_isTwoThreeCordial_of_six_le :
    ¬ ∀ n : ℕ, 6 ≤ n → ∀ D : Digraph (Fin n),
        D.IsOrientationOf (SimpleGraph.pathGraph n) → IsTwoThreeCordialDigraph D := by
  intro hall
  exact not_isTwoThreeCordialDigraph_tenPathCounterexample
    (hall 10 (by decide) tenPathCounterexample isOrientationOf_tenPathCounterexample)

/-- Refutation of the conjecture that every orientation of `SimpleGraph.pathGraph n` for `n ≠ 4`
is $(2,3)$-cordial. -/
theorem not_forall_pathGraph_orientation_isTwoThreeCordial_of_ne_four :
    ¬ ∀ n : ℕ, n ≠ 4 → ∀ D : Digraph (Fin n),
        D.IsOrientationOf (SimpleGraph.pathGraph n) → IsTwoThreeCordialDigraph D := by
  intro hall
  exact not_isTwoThreeCordialDigraph_tenPathCounterexample
    (hall 10 (by decide) tenPathCounterexample isOrientationOf_tenPathCounterexample)

/-! ### 3. Four-Vertex Path Exception and Path Orientability Benchmarks -/

private lemma ncard_inducedArcLabeling_eq_card_filter {n : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] (f : Fin n → Fin 2) (c : ℤ) :
    (inducedArcLabeling D f ⁻¹' {c}).ncard =
      #(Finset.univ.filter fun p : Fin n × Fin n ↦
        D.Adj p.1 p.2 ∧ (f p.2 : ℤ) - (f p.1 : ℤ) = c) := by
  classical
  have hpre : (inducedArcLabeling D f ⁻¹' {c}).ncard =
      #(Finset.univ.filter fun e : D.arcSet ↦ inducedArcLabeling D f e = c) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [hpre]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [inducedArcLabeling_def] at he
      exact ⟨Digraph.mem_arcSet_iff.mp e.2, he⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, Digraph.mem_arcSet_iff.mpr hp.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [inducedArcLabeling_def]; exact hp.2⟩,
        rfl⟩)

private def ltOrientation {n : ℕ} (G : SimpleGraph (Fin n)) : Digraph (Fin n) where
  Adj u v := G.Adj u v ∧ u < v

private instance instDecidableRelLtOrientationAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : DecidableRel (ltOrientation G).Adj :=
  fun u v ↦ by dsimp [ltOrientation]; infer_instance

private lemma isOrientationOf_ltOrientation {n : ℕ} (G : SimpleGraph (Fin n)) :
    (ltOrientation G).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, ltOrientation, Digraph.bot_adj, iff_false]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact lt_asymm h1 h2
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    change (G.Adj u v ∧ u < v) ∨ (G.Adj v u ∧ v < u) ↔ G.Adj u v
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hadj ↦
      (lt_or_gt_of_ne hadj.ne).imp (fun hlt ↦ ⟨hadj, hlt⟩) (fun hgt ↦ ⟨hadj.symm, hgt⟩)⟩

private def pathFourBadOrientation : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2)

private instance instDecidableRelPathFourBadOrientationAdj :
    DecidableRel pathFourBadOrientation.Adj :=
  fun u v ↦ by dsimp [pathFourBadOrientation]; infer_instance

private lemma isOrientationOf_pathFourBadOrientation :
    pathFourBadOrientation.IsOrientationOf (SimpleGraph.pathGraph 4) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, pathFourBadOrientation]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [pathFourBadOrientation, SimpleGraph.pathGraph_adj]

/-- There exists an orientation of `SimpleGraph.pathGraph 4` (namely `0 → 1 ← 2 ← 3`) that is not
$(2,3)$-cordial. -/
theorem exists_orientation_pathGraph_four_not_isTwoThreeCordial :
    ∃ D : Digraph (Fin 4),
      D.IsOrientationOf (SimpleGraph.pathGraph 4) ∧ ¬ IsTwoThreeCordialDigraph D := by
  refine ⟨pathFourBadOrientation, isOrientationOf_pathFourBadOrientation, ?_⟩
  intro hcord
  obtain ⟨f, hf⟩ := isTwoThreeCordialDigraph_iff.mp hcord
  have harc : pathFourBadOrientation.arcCount = 3 * 1 := by
    rw [Digraph.arcCount_eq_card_filter]; decide
  obtain ⟨hc1, hcneg1, _⟩ := hf.counts_eq_of_arcCount_eq_three_mul harc
  have hdiff : (arcOneCount pathFourBadOrientation f : ℤ) -
      (arcNegOneCount pathFourBadOrientation f : ℤ) = 0 := by rw [hc1, hcneg1]; ring
  rw [arcOneCount_sub_arcNegOneCount_eq_sum pathFourBadOrientation f] at hdiff
  have hfilter : Finset.univ.filter
      (fun p : Fin 4 × Fin 4 ↦ pathFourBadOrientation.Adj p.1 p.2) =
      {(0, 1), (2, 1), (3, 2)} := by decide
  rw [hfilter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hdiff
  dsimp only at hdiff
  have h0_lt := (f 0).isLt; have h1_lt := (f 1).isLt; have h3_lt := (f 3).isLt
  have heq01 : f 0 = f 1 := Fin.ext (by omega)
  have heq31 : f 3 = f 1 := Fin.ext (by omega)
  have hfib := hf.1.ncard_preimage_eq_of_even (k := 2) (by decide)
  have hsub : ({0, 1, 3} : Set (Fin 4)) ⊆ f ⁻¹' {f 1} := by
    intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl; exacts [heq01, rfl, heq31]
  have h3le : (3 : ℕ) ≤ (f ⁻¹' {f 1}).ncard := by
    have hcard3 : ({0, 1, 3} : Set (Fin 4)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), Set.ncard_singleton]
    exact le_of_eq_of_le hcard3.symm (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hf1_cases : f 1 = 0 ∨ f 1 = 1 := by generalize f 1 = a; fin_cases a <;> simp
  rcases hf1_cases with h0 | h1 <;> [rw [h0] at h3le; rw [h1] at h3le] <;> omega

/-- The four-vertex path `SimpleGraph.pathGraph 4` is $(2,3)$-orientable, witnessed by the friendly
labeling `![0, 1, 1, 0]` on `alternatingPathOrientation 4`. -/
theorem isTwoThreeOrientable_pathGraph_four :
    IsTwoThreeOrientable (SimpleGraph.pathGraph 4) := by
  rw [isTwoThreeOrientable_iff_exists_orientation]
  set f : Fin 4 → Fin 2 := ![0, 1, 1, 0]
  have h0 : (f ⁻¹' {0}).ncard = 2 := by
    have heq : f ⁻¹' {0} = (↑(Finset.univ.filter fun v : Fin 4 ↦ f v = 0) : Set (Fin 4)) := by
      ext v; simp
    rw [heq, Set.ncard_coe_finset]; decide
  have hf : IsFriendly f := by
    rw [isFriendly_iff_abs_sub_le_one (by decide)]
    have hsum := ncard_preimage_zero_add_ncard_preimage_one f
    simp only [Fintype.card_fin] at hsum; rw [abs_le]; omega
  refine ⟨alternatingPathOrientation 4, isOrientationOf_alternatingPathOrientation 4, ?_⟩
  rw [isTwoThreeCordialDigraph_iff]
  refine ⟨f, isTwoThreeCordialLabeling_iff_counts.mpr ⟨hf, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [arcOneCount_def, arcNegOneCount_def, arcZeroCount_def,
      ncard_inducedArcLabeling_eq_card_filter]
    decide

/-! ### 4. Uniqueness of the Non-Cordial Orientation on `SimpleGraph.pathGraph 10` -/

private def pathTenOrientationOfBits (b : Fin 9 → Bool) : Digraph (Fin 10) where
  Adj i j :=
    (∃ hi : i.val < 9, i.val + 1 = j.val ∧ b ⟨i.val, hi⟩ = false) ∨
    (∃ hj : j.val < 9, j.val + 1 = i.val ∧ b ⟨j.val, hj⟩ = true)

private lemma isOrientationOf_pathTenOrientationOfBits (b : Fin 9 → Bool) :
    (pathTenOrientationOfBits b).IsOrientationOf (SimpleGraph.pathGraph 10) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Digraph.inf_adj, Digraph.reverse_adj, pathTenOrientationOfBits, Digraph.bot_adj,
      iff_false, not_and]
    rintro (⟨hi, hij, hbf⟩ | ⟨hj, hji, hbt⟩) (⟨hj', hji', hbf'⟩ | ⟨hi', hij', hbt'⟩)
    · omega
    · have heq : (⟨i.val, hi⟩ : Fin 9) = ⟨i.val, hi'⟩ := rfl
      rw [heq, hbt'] at hbf; exact Bool.noConfusion hbf
    · have heq : (⟨j.val, hj⟩ : Fin 9) = ⟨j.val, hj'⟩ := rfl
      rw [heq, hbf'] at hbt; exact Bool.noConfusion hbt
    · omega
  · ext i j
    simp only [Digraph.sup_adj, Digraph.reverse_adj, pathTenOrientationOfBits,
      SimpleGraph.toDigraph_adj, SimpleGraph.pathGraph_adj]
    have hi := i.isLt; have hj := j.isLt
    constructor
    · rintro ((⟨_, hij, _⟩ | ⟨_, hji, _⟩) | (⟨_, hji, _⟩ | ⟨_, hij, _⟩)) <;> omega
    · rintro (hij | hji)
      · have hi9 : i.val < 9 := by omega
        cases hbi : b ⟨i.val, hi9⟩
        · exact .inl (.inl ⟨hi9, hij, hbi⟩)
        · exact .inr (.inr ⟨hi9, hij, hbi⟩)
      · have hj9 : j.val < 9 := by omega
        cases hbj : b ⟨j.val, hj9⟩
        · exact .inr (.inl ⟨hj9, hji, hbj⟩)
        · exact .inl (.inr ⟨hj9, hji, hbj⟩)

private lemma reverse_pathTenOrientationOfBits (b : Fin 9 → Bool) :
    (pathTenOrientationOfBits b).reverse = pathTenOrientationOfBits (fun k ↦ !b k) := by
  ext i j
  simp only [Digraph.reverse_adj, pathTenOrientationOfBits, Bool.not_eq_false', Bool.not_eq_true']
  exact or_comm

private def altBits (k : Fin 9) : Bool := decide (k.val % 2 = 1)

private lemma pathTenOrientationOfBits_altBits :
    pathTenOrientationOfBits altBits = tenPathCounterexample := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [pathTenOrientationOfBits, altBits, tenPathCounterexample_adj, Nat.even_iff,
    Nat.odd_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hij, he⟩ ↦ .inl ⟨by omega, hij⟩)
    (fun ⟨_, hji, ho⟩ ↦ .inr ⟨ho, hji⟩),
    fun h ↦ h.elim (fun ⟨he, hij⟩ ↦ .inl ⟨by omega, hij, by omega⟩)
      (fun ⟨ho, hji⟩ ↦ .inr ⟨by omega, hji, ho⟩)⟩

private lemma pathTenOrientationOfBits_not_altBits :
    pathTenOrientationOfBits (fun k ↦ !altBits k) = tenPathCounterexample.reverse := by
  rw [← reverse_pathTenOrientationOfBits, pathTenOrientationOfBits_altBits]

private lemma exists_bits_of_isOrientationOf_pathGraph_ten {D : Digraph (Fin 10)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph 10)) :
    ∃ b : Fin 9 → Bool, D = pathTenOrientationOfBits b := by
  classical
  let b : Fin 9 → Bool := fun k ↦ decide (D.Adj ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩)
  refine ⟨b, ?_⟩
  ext i j
  simp only [pathTenOrientationOfBits, b, decide_eq_false_iff_not, decide_eq_true_eq]
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i.val + 1 = j.val
  · have hi9 : i.val < 9 := by omega
    have hadjG : (SimpleGraph.pathGraph 10).Adj i j := SimpleGraph.pathGraph_adj.mpr (.inl hij)
    have hji_eq : (⟨i.val + 1, by omega⟩ : Fin 10) = j := Fin.ext hij
    have hii_eq : (⟨i.val, by omega⟩ : Fin 10) = i := rfl
    refine ⟨fun hd ↦ .inl ⟨hi9, hij, ?_⟩, ?_⟩
    · rw [hji_eq, hii_eq]; exact hD.isOriented.not_adj_symm hd
    · rintro (⟨_, _, hnot⟩ | ⟨_, hji, _⟩)
      · rw [hji_eq, hii_eq] at hnot; exact (hD.adj_or_adj_of_adj hadjG).resolve_right hnot
      · omega
  · by_cases hji : j.val + 1 = i.val
    · have hj9 : j.val < 9 := by omega
      have hij_eq : (⟨j.val + 1, by omega⟩ : Fin 10) = i := Fin.ext hji
      have hjj_eq : (⟨j.val, by omega⟩ : Fin 10) = j := rfl
      refine ⟨fun hd ↦ .inr ⟨hj9, hji, by rwa [hij_eq, hjj_eq]⟩, ?_⟩
      rintro (⟨_, hij', _⟩ | ⟨_, _, hd⟩)
      · exact absurd hij' hij
      · rwa [hij_eq, hjj_eq] at hd
    · refine ⟨fun hd ↦ ?_, ?_⟩
      · have hadjG := hD.adj_of_adj hd
        rw [SimpleGraph.pathGraph_adj] at hadjG; omega
      · rintro (⟨_, hij', _⟩ | ⟨_, hji', _⟩) <;> omega

private def stepArc (b : Fin 9 → Bool) (k : Fin 9) : Fin 10 × Fin 10 :=
  if b k then (⟨k.val + 1, by omega⟩, ⟨k.val, by omega⟩)
  else (⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)

private lemma stepArc_mem_arcSet (b : Fin 9 → Bool) (k : Fin 9) :
    stepArc b k ∈ (pathTenOrientationOfBits b).arcSet := by
  rw [Digraph.mem_arcSet_iff]; dsimp only [stepArc, pathTenOrientationOfBits]
  split_ifs with hbk
  · exact .inr ⟨k.isLt, rfl, hbk⟩
  · exact .inl ⟨k.isLt, rfl, Bool.eq_false_iff.mpr hbk⟩

private def stepArcEquiv (b : Fin 9 → Bool) :
    Fin 9 ≃ (pathTenOrientationOfBits b).arcSet where
  toFun k := ⟨stepArc b k, stepArc_mem_arcSet b k⟩
  invFun e := ⟨min e.1.1.val e.1.2.val, by
    rcases e with ⟨⟨⟨u, hu'⟩, ⟨v, hv'⟩⟩, he⟩
    have he' := Digraph.mem_arcSet_iff.mp he
    dsimp only [pathTenOrientationOfBits] at he'
    rcases he' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> dsimp <;> omega⟩
  left_inv k := by
    apply Fin.ext; dsimp only [stepArc]; split_ifs <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨⟨u, hu'⟩, ⟨v, hv'⟩⟩, he⟩
    apply Subtype.ext
    have he' : (∃ hi : u < 9, u + 1 = v ∧ b ⟨u, hi⟩ = false) ∨
        (∃ hj : v < 9, v + 1 = u ∧ b ⟨v, hj⟩ = true) := Digraph.mem_arcSet_iff.mp he
    dsimp only [stepArc]
    rcases he' with ⟨hu, huv, hbf⟩ | ⟨hv, hvu, hbt⟩
    · have hfin : (⟨min u v, by omega⟩ : Fin 9) = ⟨u, hu⟩ := Fin.ext (by dsimp; omega)
      have hb_eq : b ⟨min u v, by omega⟩ = false := (congrArg b hfin).trans hbf
      simp only [hb_eq, Bool.false_eq_true, ↓reduceIte]
      ext <;> dsimp <;> omega
    · have hfin : (⟨min u v, by omega⟩ : Fin 9) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
      have hb_eq : b ⟨min u v, by omega⟩ = true := (congrArg b hfin).trans hbt
      simp only [hb_eq, ↓reduceIte]
      ext <;> dsimp <;> omega

private def bitAt (M i : ℕ) : ℕ := (M / 2 ^ i) % 2
private def stepOneNat (bk a c : ℕ) : ℕ := (1 - bk) * (1 - a) * c + bk * a * (1 - c)
private def stepZeroNat (a c : ℕ) : ℕ := (1 - a) * (1 - c) + a * c
private def maskLabeling (M : ℕ) (v : Fin 10) : Fin 2 := ⟨bitAt M v.val, Nat.mod_lt _ (by decide)⟩

private def sumVertexMask (M : ℕ) : ℕ :=
  bitAt M 0 + bitAt M 1 + bitAt M 2 + bitAt M 3 + bitAt M 4 +
  bitAt M 5 + bitAt M 6 + bitAt M 7 + bitAt M 8 + bitAt M 9

private def countZeroMask (M : ℕ) : ℕ :=
  stepZeroNat (bitAt M 0) (bitAt M 1) + stepZeroNat (bitAt M 1) (bitAt M 2) +
  stepZeroNat (bitAt M 2) (bitAt M 3) + stepZeroNat (bitAt M 3) (bitAt M 4) +
  stepZeroNat (bitAt M 4) (bitAt M 5) + stepZeroNat (bitAt M 5) (bitAt M 6) +
  stepZeroNat (bitAt M 6) (bitAt M 7) + stepZeroNat (bitAt M 7) (bitAt M 8) +
  stepZeroNat (bitAt M 8) (bitAt M 9)

private def countOneCodeMask (b1 m M : ℕ) : ℕ :=
  stepOneNat 0 (bitAt M 0) (bitAt M 1) + stepOneNat b1 (bitAt M 1) (bitAt M 2) +
  stepOneNat (bitAt m 0) (bitAt M 2) (bitAt M 3) +
  stepOneNat (bitAt m 1) (bitAt M 3) (bitAt M 4) +
  stepOneNat (bitAt m 2) (bitAt M 4) (bitAt M 5) +
  stepOneNat (bitAt m 3) (bitAt M 5) (bitAt M 6) +
  stepOneNat (bitAt m 4) (bitAt M 6) (bitAt M 7) +
  stepOneNat (bitAt m 5) (bitAt M 7) (bitAt M 8) +
  stepOneNat (bitAt m 6) (bitAt M 8) (bitAt M 9)

private def witnessMask : Fin 11 → ℕ
  | 0 => 468 | 1 => 436 | 2 => 358 | 3 => 466 | 4 => 428 | 5 => 186
  | 6 => 314 | 7 => 348 | 8 => 364 | 9 => 434 | _ => 458

private lemma witnessMask_valid (idx : Fin 11) :
    sumVertexMask (witnessMask idx) = 5 ∧ countZeroMask (witnessMask idx) = 3 := by
  fin_cases idx <;> decide

private lemma isFriendly_maskLabeling {M : ℕ} (hsum : sumVertexMask M = 5) :
    IsFriendly (maskLabeling M) := by
  set f := maskLabeling M
  have h1_sum : (f ⁻¹' {1}).ncard = ∑ v : Fin 10, (f v).val := by
    have hpre : (f ⁻¹' {1}).ncard = #(Finset.univ.filter fun v : Fin 10 ↦ f v = 1) := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [hpre]
    have hterm : ∀ v : Fin 10, (if f v = 1 then 1 else 0) = (f v).val := fun v ↦ by
      generalize f v = a; fin_cases a <;> rfl
    calc
      #(Finset.univ.filter fun v : Fin 10 ↦ f v = 1)
          = ∑ _v ∈ Finset.univ.filter (fun v : Fin 10 ↦ f v = 1), 1 := by simp
      _ = ∑ v : Fin 10, if f v = 1 then 1 else 0 := Finset.sum_filter _ _
      _ = ∑ v : Fin 10, (f v).val := Finset.sum_congr rfl fun v _ ↦ hterm v
  have hsum10 : ∑ v : Fin 10, (f v).val = sumVertexMask M := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
    dsimp [f, maskLabeling, sumVertexMask]; omega
  have h1 : (f ⁻¹' {1}).ncard = 5 := by rw [h1_sum, hsum10, hsum]
  have htot := ncard_preimage_zero_add_ncard_preimage_one f
  simp only [Fintype.card_fin] at htot
  rw [isFriendly_iff_abs_sub_le_one (by decide), abs_le]; omega

private lemma sum_fin9_eq (g : Fin 9 → ℕ) :
    ∑ k : Fin 9, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; dsimp; omega

private lemma ncard_arcLabel_eq_sum_steps (b : Fin 9 → Bool) (f : Fin 10 → Fin 2) (c : ℤ) :
    (inducedArcLabeling (pathTenOrientationOfBits b) f ⁻¹' {c}).ncard =
      ∑ k : Fin 9,
        if (if b k then (f ⟨k.val, by omega⟩ : ℤ) - (f ⟨k.val + 1, by omega⟩ : ℤ)
            else (f ⟨k.val + 1, by omega⟩ : ℤ) - (f ⟨k.val, by omega⟩ : ℤ)) = c
        then 1 else 0 := by
  let stepL : Fin 9 → ℤ := fun k ↦
    if b k then (f ⟨k.val, by omega⟩ : ℤ) - (f ⟨k.val + 1, by omega⟩ : ℤ)
    else (f ⟨k.val + 1, by omega⟩ : ℤ) - (f ⟨k.val, by omega⟩ : ℤ)
  have hcomp_k (k : Fin 9) :
      inducedArcLabeling (pathTenOrientationOfBits b) f (stepArcEquiv b k) = stepL k := by
    rw [inducedArcLabeling_def]
    change (f (stepArc b k).2 : ℤ) - (f (stepArc b k).1 : ℤ) = stepL k
    dsimp only [stepArc, stepL]; split_ifs <;> rfl
  have himg : inducedArcLabeling (pathTenOrientationOfBits b) f ⁻¹' {c} =
      stepArcEquiv b '' (stepL ⁻¹' {c}) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    refine ⟨fun he ↦ ⟨(stepArcEquiv b).symm e, ?_, (stepArcEquiv b).apply_symm_apply e⟩, ?_⟩
    · rwa [← hcomp_k, (stepArcEquiv b).apply_symm_apply e]
    · rintro ⟨k, hk, rfl⟩; rwa [hcomp_k]
  rw [himg, Set.ncard_image_of_injective _ (stepArcEquiv b).injective]
  have hfinset : (stepL ⁻¹' {c}).ncard = #(Finset.univ.filter fun k : Fin 9 ↦ stepL k = c) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext k; simp
  rw [hfinset]
  calc
    #(Finset.univ.filter fun k : Fin 9 ↦ stepL k = c)
        = ∑ _k ∈ Finset.univ.filter (fun k : Fin 9 ↦ stepL k = c), 1 := by simp
    _ = ∑ k : Fin 9, if stepL k = c then 1 else 0 := Finset.sum_filter _ _

private def bitsOfCode (b1 : Bool) (m : Fin 128) (k : Fin 9) : Bool :=
  if k.val = 0 then false
  else if k.val = 1 then b1
  else decide (bitAt m.val (k.val - 2) = 1)

private lemma bool_toNat_decide_bitAt (M i : ℕ) :
    (decide (bitAt M i = 1)).toNat = bitAt M i := by
  have hlt : bitAt M i < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : bitAt M i = 1
  · simp [h1]
  · have h0 : bitAt M i = 0 := by omega
    simp [h0]

private lemma arcCounts_maskLabeling (b1 : Bool) (m : Fin 128) (M : ℕ) :
    arcOneCount (pathTenOrientationOfBits (bitsOfCode b1 m)) (maskLabeling M) =
      countOneCodeMask b1.toNat m.val M ∧
    arcZeroCount (pathTenOrientationOfBits (bitsOfCode b1 m)) (maskLabeling M) =
      countZeroMask M := by
  have h1_term (bk : Bool) (u v : Fin 2) :
      (if (if bk then (u : ℤ) - (v : ℤ) else (v : ℤ) - (u : ℤ)) = 1 then 1 else 0) =
        stepOneNat bk.toNat u.val v.val := by
    cases bk <;> fin_cases u <;> fin_cases v <;> decide
  have h0_term (bk : Bool) (u v : Fin 2) :
      (if (if bk then (u : ℤ) - (v : ℤ) else (v : ℤ) - (u : ℤ)) = 0 then 1 else 0) =
        stepZeroNat u.val v.val := by
    cases bk <;> fin_cases u <;> fin_cases v <;> decide
  have hk0 : (0 : Fin 9).val = 0 := rfl; have hk1 : (1 : Fin 9).val = 1 := rfl
  have hk2 : (2 : Fin 9).val = 2 := rfl; have hk3 : (3 : Fin 9).val = 3 := rfl
  have hk4 : (4 : Fin 9).val = 4 := rfl; have hk5 : (5 : Fin 9).val = 5 := rfl
  have hk6 : (6 : Fin 9).val = 6 := rfl; have hk7 : (7 : Fin 9).val = 7 := rfl
  have hk8 : (8 : Fin 9).val = 8 := rfl
  refine ⟨?_, ?_⟩
  · rw [arcOneCount_def, ncard_arcLabel_eq_sum_steps]
    have hcongr : ∑ k : Fin 9,
        (if (if bitsOfCode b1 m k then
              (maskLabeling M ⟨k.val, by omega⟩ : ℤ) - (maskLabeling M ⟨k.val + 1, by omega⟩ : ℤ)
            else
              (maskLabeling M ⟨k.val + 1, by omega⟩ : ℤ) - (maskLabeling M ⟨k.val, by omega⟩ : ℤ)) =
            1 then 1 else 0) =
        ∑ k : Fin 9, stepOneNat (bitsOfCode b1 m k).toNat (bitAt M k.val) (bitAt M (k.val + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ h1_term _ _ _
    rw [hcongr, sum_fin9_eq]
    simp only [bitsOfCode, countOneCodeMask, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8,
      ↓reduceIte, Nat.reduceEqDiff, Bool.toNat_false, bool_toNat_decide_bitAt]
  · rw [arcZeroCount_def, ncard_arcLabel_eq_sum_steps]
    have hcongr : ∑ k : Fin 9,
        (if (if bitsOfCode b1 m k then
              (maskLabeling M ⟨k.val, by omega⟩ : ℤ) - (maskLabeling M ⟨k.val + 1, by omega⟩ : ℤ)
            else
              (maskLabeling M ⟨k.val + 1, by omega⟩ : ℤ) - (maskLabeling M ⟨k.val, by omega⟩ : ℤ)) =
            0 then 1 else 0) =
        ∑ k : Fin 9, stepZeroNat (bitAt M k.val) (bitAt M (k.val + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ h0_term _ _ _
    rw [hcongr, sum_fin9_eq]; rfl

private def anyMaskCordialNat (b1 m : ℕ) : Bool :=
  (countOneCodeMask b1 m 468 == 3) || (countOneCodeMask b1 m 436 == 3) ||
  (countOneCodeMask b1 m 358 == 3) || (countOneCodeMask b1 m 466 == 3) ||
  (countOneCodeMask b1 m 428 == 3) || (countOneCodeMask b1 m 186 == 3) ||
  (countOneCodeMask b1 m 314 == 3) || (countOneCodeMask b1 m 348 == 3) ||
  (countOneCodeMask b1 m 364 == 3) || (countOneCodeMask b1 m 434 == 3) ||
  (countOneCodeMask b1 m 458 == 3)

private lemma anyMaskCordialNat_false :
    ∀ m : Fin 128, anyMaskCordialNat 0 m.val = true := by decide

private lemma anyMaskCordialNat_true :
    ∀ m : Fin 128, m.val = 42 ∨ anyMaskCordialNat 1 m.val = true := by decide

private lemma isTwoThreeCordialDigraph_of_countOneCodeMask {b1 : Bool} {m : Fin 128}
    {idx : Fin 11} (hone : countOneCodeMask b1.toNat m.val (witnessMask idx) = 3) :
    IsTwoThreeCordialDigraph (pathTenOrientationOfBits (bitsOfCode b1 m)) := by
  obtain ⟨hsum5, hzero3⟩ := witnessMask_valid idx
  obtain ⟨hc1, hc0⟩ := arcCounts_maskLabeling b1 m (witnessMask idx)
  rw [hone] at hc1; rw [hzero3] at hc0
  set D := pathTenOrientationOfBits (bitsOfCode b1 m)
  set f := maskLabeling (witnessMask idx)
  change arcOneCount D f = 3 at hc1
  change arcZeroCount D f = 3 at hc0
  have harc9 : D.arcCount = 9 := by
    rw [(isOrientationOf_pathTenOrientationOfBits (bitsOfCode b1 m)).arcCount_eq_card_edgeFinset]
    have htree := (SimpleGraph.isTree_pathGraph_add_one 9).card_edgeFinset
    simp only [Fintype.card_fin] at htree
    change #(SimpleGraph.pathGraph 10).edgeFinset + 1 = 10 at htree; omega
  have htot := arcOneCount_add_arcNegOneCount_add_arcZeroCount D f
  have hcneg1 : arcNegOneCount D f = 3 := by omega
  rw [isTwoThreeCordialDigraph_iff]
  refine ⟨f, isTwoThreeCordialLabeling_iff_counts.mpr ⟨isFriendly_maskLabeling hsum5, ?_⟩⟩
  rw [hc1, hcneg1, hc0]; simp

private lemma isTwoThreeCordialDigraph_of_anyMaskCordialNat {b1 : Bool} {m : Fin 128}
    (h : anyMaskCordialNat b1.toNat m.val = true) :
    IsTwoThreeCordialDigraph (pathTenOrientationOfBits (bitsOfCode b1 m)) := by
  dsimp only [anyMaskCordialNat] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 0) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 1) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 2) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 3) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 4) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 5) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 6) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 7) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 8) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 9) h
  · exact isTwoThreeCordialDigraph_of_countOneCodeMask (idx := 10) h

/-- Although `tenPathCounterexample` is not $(2,3)$-cordial, the underlying $10$-vertex path
`SimpleGraph.pathGraph 10` is $(2,3)$-orientable. -/
theorem isTwoThreeOrientable_pathGraph_ten :
    IsTwoThreeOrientable (SimpleGraph.pathGraph 10) :=
  isTwoThreeOrientable_iff_exists_orientation.mpr
    ⟨pathTenOrientationOfBits (bitsOfCode false 0),
      isOrientationOf_pathTenOrientationOfBits _,
      isTwoThreeCordialDigraph_of_anyMaskCordialNat (anyMaskCordialNat_false 0)⟩

private def codeOfBits (b : Fin 9 → Bool) : Fin 128 :=
  ⟨(b 2).toNat + 2 * (b 3).toNat + 4 * (b 4).toNat + 8 * (b 5).toNat +
      16 * (b 6).toNat + 32 * (b 7).toNat + 64 * (b 8).toNat, by
    have := Bool.toNat_le (b 2); have := Bool.toNat_le (b 3); have := Bool.toNat_le (b 4)
    have := Bool.toNat_le (b 5); have := Bool.toNat_le (b 6); have := Bool.toNat_le (b 7)
    have := Bool.toNat_le (b 8); omega⟩

private lemma bool_eq_decide_iff (c : Bool) (P : Prop) [Decidable P] :
    decide P = c ↔ (P ↔ c.toNat = 1) := by cases c <;> simp

private lemma bitsOfCode_codeOfBits {b : Fin 9 → Bool} (hb0 : b 0 = false) :
    bitsOfCode (b 1) (codeOfBits b) = b := by
  have h2 := Bool.toNat_le (b 2); have h3 := Bool.toNat_le (b 3); have h4 := Bool.toNat_le (b 4)
  have h5 := Bool.toNat_le (b 5); have h6 := Bool.toNat_le (b 6); have h7 := Bool.toNat_le (b 7)
  have h8 := Bool.toNat_le (b 8)
  ext k
  fin_cases k
  · exact hb0.symm
  · rfl
  all_goals
    dsimp only [bitsOfCode]
    simp only [↓reduceIte, Nat.reduceEqDiff, bool_eq_decide_iff]
    dsimp [bitAt, codeOfBits]
    omega

private lemma eq_altBits_of_codeOfBits_eq_42 {b : Fin 9 → Bool} (hb0 : b 0 = false)
    (hb1 : b 1 = true) (h42 : (codeOfBits b).val = 42) :
    b = altBits := by
  have h2 := Bool.toNat_le (b 2); have h3 := Bool.toNat_le (b 3); have h4 := Bool.toNat_le (b 4)
  have h5 := Bool.toNat_le (b 5); have h6 := Bool.toNat_le (b 6); have h7 := Bool.toNat_le (b 7)
  have h8 := Bool.toNat_le (b 8)
  dsimp only [codeOfBits] at h42
  have htoNat_zero (c : Bool) (h : c.toNat = 0) : c = false := by cases c <;> simp_all
  have htoNat_one (c : Bool) (h : c.toNat = 1) : c = true := by cases c <;> simp_all
  ext k; fin_cases k
  · exact hb0
  · exact hb1
  · dsimp; exact htoNat_zero (b 2) (by omega)
  · dsimp; exact htoNat_one (b 3) (by omega)
  · dsimp; exact htoNat_zero (b 4) (by omega)
  · dsimp; exact htoNat_one (b 5) (by omega)
  · dsimp; exact htoNat_zero (b 6) (by omega)
  · dsimp; exact htoNat_one (b 7) (by omega)
  · dsimp; exact htoNat_zero (b 8) (by omega)

private lemma eq_altBits_or_cordial_of_false {b : Fin 9 → Bool} (hb0 : b 0 = false)
    (hnot : ¬ IsTwoThreeCordialDigraph (pathTenOrientationOfBits b)) :
    b = altBits := by
  rw [← bitsOfCode_codeOfBits hb0] at hnot
  cases hb1 : b 1
  · rw [hb1] at hnot
    exact absurd (isTwoThreeCordialDigraph_of_anyMaskCordialNat (b1 := false)
      (anyMaskCordialNat_false (codeOfBits b))) hnot
  · rw [hb1] at hnot
    rcases anyMaskCordialNat_true (codeOfBits b) with h42 | hgood
    · exact eq_altBits_of_codeOfBits_eq_42 hb0 hb1 h42
    · exact absurd (isTwoThreeCordialDigraph_of_anyMaskCordialNat (b1 := true) hgood) hnot

/-- Among all $2^9 = 512$ orientations of `SimpleGraph.pathGraph 10`, an orientation `D` fails to
be $(2,3)$-cordial if and only if `D = tenPathCounterexample` or
`D = tenPathCounterexample.reverse`. -/
theorem not_isTwoThreeCordialDigraph_pathGraph_ten_iff {D : Digraph (Fin 10)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph 10)) :
    ¬ IsTwoThreeCordialDigraph D ↔
      D = tenPathCounterexample ∨ D = tenPathCounterexample.reverse := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := exists_bits_of_isOrientationOf_pathGraph_ten hD
    cases hb0 : b 0
    · left; rw [eq_altBits_or_cordial_of_false hb0 hnot, pathTenOrientationOfBits_altBits]
    · right
      let b' : Fin 9 → Bool := fun k ↦ !b k
      have hb'0 : b' 0 = false := by simp [b', hb0]
      have hnot' : ¬ IsTwoThreeCordialDigraph (pathTenOrientationOfBits b') := by
        rw [← reverse_pathTenOrientationOfBits, isTwoThreeCordialDigraph_reverse_iff]; exact hnot
      have hb'_eq : b' = altBits := eq_altBits_or_cordial_of_false hb'0 hnot'
      have hb_eq : b = fun k ↦ !altBits k :=
        funext fun k ↦ (Bool.not_not (b k)).symm.trans (congrArg Bool.not (congrFun hb'_eq k))
      rw [hb_eq, pathTenOrientationOfBits_not_altBits]
  · rintro (rfl | rfl)
    · exact not_isTwoThreeCordialDigraph_tenPathCounterexample
    · rw [isTwoThreeCordialDigraph_reverse_iff]
      exact not_isTwoThreeCordialDigraph_tenPathCounterexample

/-- Up to digraph isomorphism, `tenPathCounterexample` is the unique orientation of
`SimpleGraph.pathGraph 10` that is not $(2,3)$-cordial. -/
theorem nonempty_iso_tenPathCounterexample_of_not_isTwoThreeCordialDigraph {D : Digraph (Fin 10)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph 10))
    (hnot : ¬ IsTwoThreeCordialDigraph D) :
    Nonempty (Digraph.Iso D tenPathCounterexample) := by
  rcases (not_isTwoThreeCordialDigraph_pathGraph_ten_iff hD).mp hnot with rfl | rfl
  · exact ⟨RelIso.refl _⟩
  · exact ⟨tenPathCounterexampleRevIso⟩

/-! ### 5. Ten-Vertex Caterpillar Counterexample and Tree Conjecture Refutations -/

/-- The $10$-vertex undirected tree of maximum degree `3` with spine `0 - 1 - 2 - 3 - 4 - 5` and
pendant edges `1 - 6`, `2 - 7`, `3 - 8`, and `4 - 9`. -/
def fig2Tree : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val < 5 ∧ u.val + 1 = v.val) ∨ (v.val < 5 ∧ v.val + 1 = u.val) ∨
    (1 ≤ u.val ∧ u.val ≤ 4 ∧ u.val + 5 = v.val) ∨
    (1 ≤ v.val ∧ v.val ≤ 4 ∧ v.val + 5 = u.val)
  symm.symm _ _ h := by omega
  loopless.irrefl _ h := by omega

/-- Definitional unfolding of `fig2Tree`. -/
lemma fig2Tree_def :
    fig2Tree.Adj = fun u v ↦
      (u.val < 5 ∧ u.val + 1 = v.val) ∨ (v.val < 5 ∧ v.val + 1 = u.val) ∨
      (1 ≤ u.val ∧ u.val ≤ 4 ∧ u.val + 5 = v.val) ∨
      (1 ≤ v.val ∧ v.val ≤ 4 ∧ v.val + 5 = u.val) := rfl

/-- Adjacency characterization for `fig2Tree`. -/
@[simp, grind =] theorem fig2Tree_adj (u v : Fin 10) :
    fig2Tree.Adj u v ↔
      (u.val < 5 ∧ u.val + 1 = v.val) ∨ (v.val < 5 ∧ v.val + 1 = u.val) ∨
      (1 ≤ u.val ∧ u.val ≤ 4 ∧ u.val + 5 = v.val) ∨
      (1 ≤ v.val ∧ v.val ≤ 4 ∧ v.val + 5 = u.val) := .rfl

/-- Decidable adjacency instance for `fig2Tree`. -/
instance instDecidableRelFig2TreeAdj : DecidableRel fig2Tree.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig2Tree_adj u v)

/-- Explicit characterization of the nine undirected edges of `fig2Tree`:
`s(0, 1)`, `s(1, 2)`, `s(2, 3)`, `s(3, 4)`, `s(4, 5)`, `s(1, 6)`, `s(2, 7)`, `s(3, 8)`, and
`s(4, 9)`. -/
theorem fig2Tree_adj_iff_mem_edges (u v : Fin 10) :
    fig2Tree.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(1, 6) ∨
      s(u, v) = s(2, 7) ∨ s(u, v) = s(3, 8) ∨ s(u, v) = s(4, 9) := by
  revert u v; decide

/-- Explicit graph isomorphism from `fig2Tree` onto the parameterized caterpillar
`SimpleGraph.caterpillarGraph ![0, 1, 1, 1, 1, 0]`. -/
def fig2TreeIsoCaterpillar :
    fig2Tree ≃g SimpleGraph.caterpillarGraph ![0, 1, 1, 1, 1, 0] where
  toFun
    | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inl 1 | ⟨2, _⟩ => .inl 2
    | ⟨3, _⟩ => .inl 3 | ⟨4, _⟩ => .inl 4 | ⟨5, _⟩ => .inl 5
    | ⟨6, _⟩ => .inr ⟨1, ⟨0, by decide⟩⟩ | ⟨7, _⟩ => .inr ⟨2, ⟨0, by decide⟩⟩
    | ⟨8, _⟩ => .inr ⟨3, ⟨0, by decide⟩⟩ | ⟨9, _⟩ => .inr ⟨4, ⟨0, by decide⟩⟩
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr ⟨0, k⟩ => k.elim0 | .inr ⟨1, _⟩ => 6 | .inr ⟨2, _⟩ => 7
    | .inr ⟨3, _⟩ => 8 | .inr ⟨4, _⟩ => 9 | .inr ⟨5, k⟩ => k.elim0
  left_inv u := by fin_cases u <;> rfl
  right_inv := by
    rintro (i | ⟨i, k⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [fig2Tree_adj, SimpleGraph.pathGraph_adj]

/-- `fig2Tree` is a tree. -/
theorem isTree_fig2Tree : fig2Tree.IsTree :=
  fig2TreeIsoCaterpillar.isTree_iff.mpr (SimpleGraph.isTree_caterpillarGraph _ (by decide))

/-- `fig2Tree` has maximum degree `3`. -/
theorem maxDegree_fig2Tree : fig2Tree.maxDegree = 3 := by
  refine le_antisymm
    (fig2Tree.maxDegree_le_of_forall_degree_le 3 fun v ↦ by fin_cases v <;> decide) ?_
  have h1 : fig2Tree.degree 1 = 3 := by decide
  exact h1 ▸ fig2Tree.degree_le_maxDegree 1

/-- `fig2Tree` has `9` undirected edges. -/
theorem edgeSet_ncard_fig2Tree : fig2Tree.edgeSet.ncard = 9 := by
  rw [← fig2Tree.coe_edgeFinset, Set.ncard_coe_finset]
  have h := isTree_fig2Tree.card_edgeFinset
  simp only [Fintype.card_fin] at h; omega

/-- Every vertex of `fig2Tree` has odd degree (`1` or `3`). -/
theorem odd_neighborSet_ncard_fig2Tree (v : Fin 10) :
    Odd (fig2Tree.neighborSet v).ncard := by
  rw [SimpleGraph.ncard_neighborSet]
  have hdeg : fig2Tree.degree v = 1 ∨ fig2Tree.degree v = 3 := by fin_cases v <;> decide
  rcases hdeg with h | h <;> rw [h] <;> decide

/-- The $10$-vertex maximum-degree-$3$ tree `fig2Tree` is not $(2,3)$-orientable. -/
theorem not_isTwoThreeOrientable_fig2Tree : ¬ IsTwoThreeOrientable fig2Tree := by
  intro hor
  obtain ⟨f, hf, hmono⟩ := (isTwoThreeOrientable_iff fig2Tree).mp hor
  rw [edgeSet_ncard_fig2Tree, natCeil_div_three, natFloor_div_three] at hmono
  have hm3 : monochromaticEdgeCount fig2Tree f = 3 := by omega
  have hones_eq : (f ⁻¹' {1}).ncard = 5 :=
    (hf.ncard_preimage_eq_of_even (k := 5) (by simp)).2
  have hones_odd : Odd (f ⁻¹' {1}).ncard := by rw [hones_eq]; exact ⟨2, rfl⟩
  have hedges_odd : Odd fig2Tree.edgeSet.ncard := by rw [edgeSet_ncard_fig2Tree]; exact ⟨4, rfl⟩
  have heven := even_monochromaticEdgeCount_of_forall_odd_degree fig2Tree f
    odd_neighborSet_ncard_fig2Tree hones_odd hedges_odd
  rw [hm3] at heven; obtain ⟨r, hr⟩ := heven; omega

/-- Refutation of the conjecture that every tree of maximum degree equal to `3` is
$(2,3)$-orientable. -/
theorem not_forall_tree_maxDegree_eq_three_isTwoThreeOrientable :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTree → G.maxDegree = 3 → IsTwoThreeOrientable G := by
  intro hall
  exact not_isTwoThreeOrientable_fig2Tree
    (hall 10 fig2Tree isTree_fig2Tree maxDegree_fig2Tree)

/-- Refutation of the conjecture that every tree of maximum degree at most `3` is
$(2,3)$-orientable. -/
theorem not_forall_tree_maxDegree_le_three_isTwoThreeOrientable :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTree → G.maxDegree ≤ 3 → IsTwoThreeOrientable G := by
  intro hall
  exact not_isTwoThreeOrientable_fig2Tree
    (hall 10 fig2Tree isTree_fig2Tree (by rw [maxDegree_fig2Tree]))

/-! ### 6. Positive Witnesses of $(2,3)$-Orientable Trees of Maximum Degree $3$ -/

/-- Six-vertex double-star tree on `Fin 6` with central edge `0 - 1`, pendant leaves `0 - 2` and
`0 - 3` at `0`, and pendant leaves `1 - 4` and `1 - 5` at `1`. -/
def doubleStarTwoTree : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5))
  symm.symm _ _ h := by tauto
  loopless.irrefl u h := by fin_cases u <;> simp_all

/-- Definitional unfolding of `doubleStarTwoTree`. -/
lemma doubleStarTwoTree_def :
    doubleStarTwoTree.Adj = fun u v ↦
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) := rfl

/-- Adjacency characterization for `doubleStarTwoTree`. -/
@[simp, grind =] theorem doubleStarTwoTree_adj (u v : Fin 6) :
    doubleStarTwoTree.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) := .rfl

/-- Decidable adjacency instance for `doubleStarTwoTree`. -/
instance instDecidableRelDoubleStarTwoTreeAdj : DecidableRel doubleStarTwoTree.Adj :=
  fun u v ↦ decidable_of_iff' _ (doubleStarTwoTree_adj u v)

/-- Explicit graph isomorphism from `doubleStarTwoTree` onto
`SimpleGraph.caterpillarGraph ![2, 2]`. -/
def doubleStarTwoTreeIsoCaterpillar :
    doubleStarTwoTree ≃g SimpleGraph.caterpillarGraph ![2, 2] where
  toFun
    | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inl 1
    | ⟨2, _⟩ => .inr ⟨0, ⟨0, by decide⟩⟩ | ⟨3, _⟩ => .inr ⟨0, ⟨1, by decide⟩⟩
    | ⟨4, _⟩ => .inr ⟨1, ⟨0, by decide⟩⟩ | ⟨5, _⟩ => .inr ⟨1, ⟨1, by decide⟩⟩
  invFun
    | .inl 0 => 0 | .inl 1 => 1
    | .inr ⟨0, ⟨0, _⟩⟩ => 2 | .inr ⟨0, ⟨1, _⟩⟩ => 3
    | .inr ⟨1, ⟨0, _⟩⟩ => 4 | .inr ⟨1, ⟨1, _⟩⟩ => 5
  left_inv u := by fin_cases u <;> rfl
  right_inv := by
    rintro (i | ⟨i, k⟩)
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [doubleStarTwoTree_adj, SimpleGraph.pathGraph_adj]

/-- `doubleStarTwoTree` is a tree. -/
theorem isTree_doubleStarTwoTree : doubleStarTwoTree.IsTree :=
  doubleStarTwoTreeIsoCaterpillar.isTree_iff.mpr
    (SimpleGraph.isTree_caterpillarGraph _ (by decide))

/-- `doubleStarTwoTree` has maximum degree `3`. -/
theorem maxDegree_doubleStarTwoTree : doubleStarTwoTree.maxDegree = 3 := by
  refine le_antisymm
    (doubleStarTwoTree.maxDegree_le_of_forall_degree_le 3 fun v ↦ by fin_cases v <;> decide) ?_
  have h0 : doubleStarTwoTree.degree 0 = 3 := by decide
  exact h0 ▸ doubleStarTwoTree.degree_le_maxDegree 0

/-- `doubleStarTwoTree` is $(2,3)$-orientable, witnessed by the friendly labeling
`![0, 1, 0, 1, 1, 0]` having `2 = ⌈5 / 3⌉₊` monochromatic edges. -/
theorem isTwoThreeOrientable_doubleStarTwoTree :
    IsTwoThreeOrientable doubleStarTwoTree := by
  rw [isTwoThreeOrientable_iff]
  set f : Fin 6 → Fin 2 := ![0, 1, 0, 1, 1, 0]
  have h0 : (f ⁻¹' {0}).ncard = 3 := by
    have heq : f ⁻¹' {0} = (↑(Finset.univ.filter fun v : Fin 6 ↦ f v = 0) : Set (Fin 6)) := by
      ext v; simp
    rw [heq, Set.ncard_coe_finset]; decide
  have hf : IsFriendly f := by
    rw [isFriendly_iff_abs_sub_le_one (by decide)]
    have hsum := ncard_preimage_zero_add_ncard_preimage_one f
    simp only [Fintype.card_fin] at hsum; rw [abs_le]; omega
  refine ⟨f, hf, .inl ?_⟩
  have hedge : doubleStarTwoTree.edgeSet.ncard = 5 := by
    rw [← doubleStarTwoTree.coe_edgeFinset, Set.ncard_coe_finset]
    have h := isTree_doubleStarTwoTree.card_edgeFinset
    simp only [Fintype.card_fin] at h; omega
  rw [hedge, natCeil_div_three,
    ← arcZeroCount_eq_monochromaticEdgeCount (isOrientationOf_ltOrientation doubleStarTwoTree) f,
    arcZeroCount_def, ncard_inducedArcLabeling_eq_card_filter]
  decide

/-- Positive intended-domain witness: there exists a tree `G` on `Fin 6` of maximum degree `3`
that is $(2,3)$-orientable. -/
theorem exists_tree_maxDegree_eq_three_isTwoThreeOrientable :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsTree ∧ G.maxDegree = 3 ∧ IsTwoThreeOrientable G :=
  ⟨6, doubleStarTwoTree, inferInstance, isTree_doubleStarTwoTree,
    maxDegree_doubleStarTwoTree, isTwoThreeOrientable_doubleStarTwoTree⟩

/-- The parameterized caterpillar `SimpleGraph.caterpillarGraph ![2, 2]` has maximum degree `3`. -/
theorem maxDegree_caterpillarGraph_two_two :
    (SimpleGraph.caterpillarGraph (![2, 2] : Fin 2 → ℕ)).maxDegree = 3 := by
  let p : Fin 2 → ℕ := ![2, 2]
  refine le_antisymm
    ((SimpleGraph.caterpillarGraph p).maxDegree_le_of_forall_degree_le 3 ?_) ?_
  · rintro (i | ⟨i, k⟩)
    · fin_cases i
      · rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (.inl rfl)]; decide
      · rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (.inr rfl)]; decide
    · rw [SimpleGraph.degree_caterpillarGraph_inr p i k]; decide
  · have h0 : (SimpleGraph.caterpillarGraph p).degree (.inl 0) = 3 := by
      rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p (by decide) (.inl rfl)]; decide
    exact h0 ▸ (SimpleGraph.caterpillarGraph p).degree_le_maxDegree (.inl 0)

/-- The parameterized caterpillar `SimpleGraph.caterpillarGraph ![2, 2]` is $(2,3)$-orientable. -/
theorem isTwoThreeOrientable_caterpillarGraph_two_two :
    IsTwoThreeOrientable (SimpleGraph.caterpillarGraph (![2, 2] : Fin 2 → ℕ)) :=
  (isTwoThreeOrientable_iff_of_iso doubleStarTwoTreeIsoCaterpillar).mp
    isTwoThreeOrientable_doubleStarTwoTree

end Papers.arxiv_2012_10591
