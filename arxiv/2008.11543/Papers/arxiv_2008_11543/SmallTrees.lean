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

public import Papers.arxiv_2008_11543.Spiders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Star Limb Formulas, Small-Order Tree Classifications, and Prescribed $(\ell_2, \ell_3)$ Pairs

This module formalizes, under standard Lean axioms, star recognition from leaf counts, exact
limb-number formulas for star trees $S_n$, exhaustive isomorphism classifications of finite trees
on $4$, $5$, and $6$ vertices (together with the six-vertex double-star tree and all
$(\ell_1, \ell_2, \ell_3, \ell_4)$ limb tuples on six vertices), and the central-root branched tree
family realizing arbitrary positive pairs $(\ell_2(T), \ell_3(T)) = (a, b)$.

## Main declarations

- `Papers.arxiv_2008_11543.nonempty_iso_starTree_of_limbNumber_one_eq_sub_one`,
  `Papers.arxiv_2008_11543.limbNumber_starTree`,
  `Papers.arxiv_2008_11543.limbNumber_starTree_one`,
  `Papers.arxiv_2008_11543.limbNumber_starTree_of_between`: star recognition from
  $\ell_1(T) = |V| - 1$ and exact limb numbers of `starTree n`.
- `Papers.arxiv_2008_11543.iso_of_isTree_card_eq_four`,
  `Papers.arxiv_2008_11543.iso_of_isTree_card_eq_five`,
  `Papers.arxiv_2008_11543.doubleStarSix`,
  `Papers.arxiv_2008_11543.isTree_doubleStarSix`,
  `Papers.arxiv_2008_11543.starTreeSixIsoSpiderGraph`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph_three_one_one`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph_two_one_one_one`,
  `Papers.arxiv_2008_11543.limbNumber_starTree_six`,
  `Papers.arxiv_2008_11543.limbNumber_spiderGraph_five_ones`,
  `Papers.arxiv_2008_11543.limbNumber_doubleStarSix`,
  `Papers.arxiv_2008_11543.limbNumber_pathGraph_six`,
  `Papers.arxiv_2008_11543.iso_of_isTree_card_eq_six`: exhaustive isomorphism classifications of
  trees on $4$, $5$, and $6$ vertices, the six-vertex double-star `doubleStarSix`, and the exact
  limb-number tuples on six vertices.
- `Papers.arxiv_2008_11543.limbNumber_spiderGraph_two_one_one`,
  `Papers.arxiv_2008_11543.Fig6Vert`, `Papers.arxiv_2008_11543.fig6Graph`,
  `Papers.arxiv_2008_11543.isTree_fig6Graph`,
  `Papers.arxiv_2008_11543.limbNumber_fig6Graph_two`,
  `Papers.arxiv_2008_11543.limbNumber_fig6Graph_three`,
  `Papers.arxiv_2008_11543.exists_isTree_limbNumber_two_three`: construction of finite trees
  realizing any positive pair $(\ell_2(T), \ell_3(T)) = (a, b)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Section 2, Figure 3 (, lines 303–361) and line 455:
  `doubleStarSix`, `isTree_doubleStarSix`, `starTreeSixIsoSpiderGraph`,
  `limbNumber_spiderGraph_three_one_one`, `limbNumber_spiderGraph_two_one_one_one`,
  `limbNumber_starTree_six`, `limbNumber_spiderGraph_five_ones`, `limbNumber_doubleStarSix`,
  `limbNumber_pathGraph_six`, and `iso_of_isTree_card_eq_six`.
- Small-order tree exhaustiveness and star limb numbers used in Sections 4.1, 4.3, 5, and 6.4:
  `nonempty_iso_starTree_of_limbNumber_one_eq_sub_one`, `limbNumber_starTree`,
  `limbNumber_starTree_one`, `limbNumber_starTree_of_between`, `iso_of_isTree_card_eq_four`, and
  `iso_of_isTree_card_eq_five`.
- Section 6.6 (lines 1981–2033) and Figure 7:
  `limbNumber_spiderGraph_two_one_one`, `Fig6Vert`, `card_fig6Vert`, `fig6Graph`,
  `fig6Graph_adj_iff`, `isTree_fig6Graph`, `limbNumber_fig6Graph_two`,
  `limbNumber_fig6Graph_three`, and `exists_isTree_limbNumber_two_three`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Star Recognition and Exact Star Limb Numbers -/

section StarLimbs

/-- Every finite tree `T` satisfying $\ell_1(T) = |V| - 1$ is isomorphic to
`starTree (Fintype.card V)`. -/
theorem nonempty_iso_starTree_of_limbNumber_one_eq_sub_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hℓ : limbNumber T 1 = Fintype.card V - 1) :
    Nonempty (T ≃g starTree (Fintype.card V)) := by
  classical
  have hpart := T.card_leaves_add_card_internalNodes
  rw [← limbNumber_one_eq_card_leaves hT, hℓ] at hpart
  have hclaw : T.IsClawTree := hT.isClawTree_iff_card_internalNodes_le_one.mpr (by omega)
  obtain ⟨c, rfl⟩ := SimpleGraph.isClawTree_iff_exists_eq_starGraph.mp hclaw
  exact ⟨starGraphIsoStarTree c⟩

/-- Exact formula for the limb numbers $\ell_k(S_n)$ of `starTree n` when $n \ge 1$. -/
theorem limbNumber_starTree {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    limbNumber (starTree n) k =
      (if k = 1 then n - 1 else 0) + (if k = (n : ℤ) - 1 then n - 1 else 0) := by
  let r : Fin n := ⟨0, hn⟩
  let parent : Fin n → Fin n := fun _ ↦ r
  let depth : Fin n → ℕ := fun v ↦ if v = r then 0 else 1
  have hr : parent r = r := rfl
  have hdepth : ∀ v : Fin n, v ≠ r → depth (parent v) < depth v := fun v hv ↦ by
    simp [parent, depth, hv]
  have hadj : ∀ u v : Fin n, (starTree n).Adj u v ↔
      (v ≠ r ∧ u = parent v) ∨ (u ≠ r ∧ v = parent u) := by
    intro u v
    rw [starTree_adj]
    have hu : (u : ℕ) = 0 ↔ u = r := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    have hv : (v : ℕ) = 0 ↔ v = r := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    rw [hu, hv]
    constructor
    · rintro ⟨huv, rfl | rfl⟩
      · exact Or.inl ⟨huv.symm, rfl⟩
      · exact Or.inr ⟨huv, rfl⟩
    · rintro (⟨hvr, rfl⟩ | ⟨hur, rfl⟩)
      · exact ⟨hvr.symm, Or.inl rfl⟩
      · exact ⟨hur, Or.inr rfl⟩
  have hsub_ncard : ∀ v : {v : Fin n // v ≠ r}, (parentSubtree parent v.1).ncard = 1 := by
    rintro ⟨v, hv⟩
    have hset : parentSubtree parent v = {v} := by
      ext z
      rw [mem_parentSubtree_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, hm⟩
        cases m with
        | zero => exact hm
        | succ m =>
          rw [Function.iterate_succ_apply'] at hm
          exact (hv hm.symm).elim
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hset, Set.ncard_singleton]
  have hcard_compl : Fintype.card {v : Fin n // v ≠ r} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [limbNumber_of_parent_depth r parent depth hr hdepth hadj k]
  simp_rw [hsub_ncard, Fintype.card_fin]
  simp only [Nat.cast_one, Finset.sum_const, Finset.card_univ, hcard_compl, smul_eq_mul]
  congr 1 <;>
    · split_ifs <;> omega

/-- For $n \ge 2$, the first limb number of `starTree n` equals $2$ when $n = 2$ and $n - 1$ when
$n \ge 3$. -/
theorem limbNumber_starTree_one {n : ℕ} (hn : 2 ≤ n) :
    limbNumber (starTree n) 1 = if n = 2 then 2 else n - 1 := by
  rw [limbNumber_starTree (by omega) 1]
  split_ifs <;> omega

/-- For $1 < k < n - 1$, the limb number $\ell_k(S_n)$ of `starTree n` vanishes. -/
theorem limbNumber_starTree_of_between {n : ℕ} {k : ℤ} (hk₁ : 1 < k) (hk₂ : k < (n : ℤ) - 1) :
    limbNumber (starTree n) k = 0 := by
  rw [limbNumber_starTree (by omega) k]
  split_ifs <;> omega

end StarLimbs

/-! ### 2. Small-Order Tree Classifications ($n = 4, 5, 6$) and Six-Vertex Limb Tuples -/

section SmallOrderClassifications

private lemma limbNumber_one_le_sub_one_of_three_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) : limbNumber T 1 ≤ Fintype.card V - 1 := by
  classical
  have hpart := T.card_leaves_add_card_internalNodes
  rw [← limbNumber_one_eq_card_leaves hT] at hpart
  by_contra hgt
  have hint_zero : T.internalNodes.card = 0 := by omega
  have hsum := sum_internalNodes_degree_sub_two hT (by omega)
  rw [Finset.card_eq_zero.mp hint_zero, Finset.sum_empty] at hsum
  omega

/-- Exhaustive classification of trees of order `4`: every 4-vertex tree is isomorphic to either
`SimpleGraph.pathGraph 4` or `starTree 4`. -/
theorem iso_of_isTree_card_eq_four {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : Fintype.card V = 4) :
    Nonempty (T ≃g SimpleGraph.pathGraph 4) ∨ Nonempty (T ≃g starTree 4) := by
  have := two_le_limbNumber_one hT (by omega)
  have := limbNumber_one_le_sub_one_of_three_le hT (by omega)
  by_cases h2 : limbNumber T 1 = 2
  · left
    have hp := nonempty_iso_pathGraph_of_limbNumber_one_eq_two hT h2
    rwa [hn] at hp
  · right
    have hs := nonempty_iso_starTree_of_limbNumber_one_eq_sub_one hT (by omega)
    rwa [hn] at hs

/-- Exhaustive classification of trees of order `5`: every 5-vertex tree is isomorphic to
`SimpleGraph.pathGraph 5`, `spiderGraph [2, 1, 1]`, or `starTree 5`. -/
theorem iso_of_isTree_card_eq_five {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : Fintype.card V = 5) :
    Nonempty (T ≃g SimpleGraph.pathGraph 5) ∨ Nonempty (T ≃g spiderGraph [2, 1, 1]) ∨
      Nonempty (T ≃g starTree 5) := by
  have := two_le_limbNumber_one hT (by omega)
  have := limbNumber_one_le_sub_one_of_three_le hT (by omega)
  by_cases h2 : limbNumber T 1 = 2
  · left
    have hp := nonempty_iso_pathGraph_of_limbNumber_one_eq_two hT h2
    rwa [hn] at hp
  by_cases h3 : limbNumber T 1 = 3
  · right
    left
    obtain ⟨-, legs, hlen, hpos, ⟨e⟩⟩ := isSpider_of_limbNumber_one_eq_three hT h3
    rcases legs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hcard_eq : Fintype.card V = 1 + (a + b + c) := by
      have hc_iso := Fintype.card_congr e.toEquiv
      rw [card_spiderVert] at hc_iso
      simpa [Nat.add_assoc] using hc_iso
    have hcases : (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 2) := by omega
    have hperm : ([a, b, c] : List ℕ).Perm [2, 1, 1] := by
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    exact ⟨e.trans (spiderGraphPermIso hperm)⟩
  · right
    right
    have hs := nonempty_iso_starTree_of_limbNumber_one_eq_sub_one hT (by omega)
    rwa [hn] at hs

/-- The six-vertex double-star tree on `Fin 6` joining vertex `1` to `0`, `2`, `3` and vertex `3`
to `4`, `5`. -/
@[expose] def doubleStarSix : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨ (u = 3 ∧ (v = 4 ∨ v = 5))

/-- Definitional unfolding of `doubleStarSix`. -/
theorem doubleStarSix_def :
    doubleStarSix = SimpleGraph.fromRel fun u v : Fin 6 ↦
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨ (u = 3 ∧ (v = 4 ∨ v = 5)) :=
  rfl

/-- Adjacency characterization of `doubleStarSix`. -/
@[simp, grind =]
theorem doubleStarSix_adj {u v : Fin 6} :
    doubleStarSix.Adj u v ↔
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨ (v = 1 ∧ (u = 0 ∨ u = 2 ∨ u = 3)) ∨
      (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ (v = 3 ∧ (u = 4 ∨ u = 5)) := by
  rw [doubleStarSix, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Decidability of adjacency in `doubleStarSix`. -/
instance instDecidableRelDoubleStarSixAdj : DecidableRel doubleStarSix.Adj :=
  fun _ _ ↦ decidable_of_iff' _ doubleStarSix_adj

private def doubleStarSixParent (v : Fin 6) : Fin 6 :=
  if (v : ℕ) ≤ 3 then 1 else 3

private def doubleStarSixDepth (v : Fin 6) : ℕ :=
  if v = 1 then 0 else if (v : ℕ) ≤ 3 then 1 else 2

private lemma doubleStarSixDepth_parent_lt (v : Fin 6) (hv : v ≠ 1) :
    doubleStarSixDepth (doubleStarSixParent v) < doubleStarSixDepth v := by
  fin_cases v <;> simp_all [doubleStarSixParent, doubleStarSixDepth]

private lemma doubleStarSix_adj_iff_parent (u v : Fin 6) :
    doubleStarSix.Adj u v ↔
      (v ≠ 1 ∧ u = doubleStarSixParent v) ∨ (u ≠ 1 ∧ v = doubleStarSixParent u) := by
  fin_cases u <;> fin_cases v <;> decide

/-- The six-vertex double-star `doubleStarSix` is a tree. -/
theorem isTree_doubleStarSix : doubleStarSix.IsTree :=
  isTree_of_parent_depth 1 doubleStarSixParent doubleStarSixDepth rfl
    doubleStarSixDepth_parent_lt doubleStarSix_adj_iff_parent

/-- Graph isomorphism between `starTree 6` and the five-legged unit spider
`spiderGraph [1, 1, 1, 1, 1]`. -/
def starTreeSixIsoSpiderGraph : starTree 6 ≃g spiderGraph [1, 1, 1, 1, 1] where
  toEquiv :=
    { toFun := fun v ↦
        if hv : (v : ℕ) = 0 then none
        else some ⟨⟨(v : ℕ) - 1, by simp; omega⟩, ⟨0, by
          have hlt : (v : ℕ) - 1 < 5 := by omega
          have hget : ∀ i : Fin 5, ([1, 1, 1, 1, 1] : List ℕ).get i = 1 := by decide
          rw [hget ⟨(v : ℕ) - 1, hlt⟩]
          exact Nat.zero_lt_one⟩⟩
      invFun := fun
        | none => 0
        | some ⟨i, _⟩ => ⟨(i : ℕ) + 1, by
            have hi := i.2
            have hlen : ([1, 1, 1, 1, 1] : List ℕ).length = 5 := rfl
            omega⟩
      left_inv := fun v ↦ by fin_cases v <;> rfl
      right_inv := by
        rintro (_ | ⟨i, j⟩)
        · rfl
        · fin_cases i <;> fin_cases j <;> rfl }
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- Limb-number tuple $(\ell_1, \ell_2, \ell_3, \ell_4) = (3, 1, 2, 1)$ of the six-vertex spider
`spiderGraph [3, 1, 1]`. -/
theorem limbNumber_spiderGraph_three_one_one :
    limbNumber (spiderGraph [3, 1, 1]) 1 = 3 ∧
    limbNumber (spiderGraph [3, 1, 1]) 2 = 1 ∧
    limbNumber (spiderGraph [3, 1, 1]) 3 = 2 ∧
    limbNumber (spiderGraph [3, 1, 1]) 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [limbNumber_spiderGraph (by decide) (by decide)]; decide

/-- Limb-number tuple $(\ell_1, \ell_2, \ell_3, \ell_4) = (4, 1, 0, 1)$ of the six-vertex spider
`spiderGraph [2, 1, 1, 1]`. -/
theorem limbNumber_spiderGraph_two_one_one_one :
    limbNumber (spiderGraph [2, 1, 1, 1]) 1 = 4 ∧
    limbNumber (spiderGraph [2, 1, 1, 1]) 2 = 1 ∧
    limbNumber (spiderGraph [2, 1, 1, 1]) 3 = 0 ∧
    limbNumber (spiderGraph [2, 1, 1, 1]) 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [limbNumber_spiderGraph (by decide) (by decide)]; decide

/-- Limb-number tuple $(\ell_1, \ell_2, \ell_3, \ell_4) = (5, 0, 0, 0)$ of `starTree 6`. -/
theorem limbNumber_starTree_six :
    limbNumber (starTree 6) 1 = 5 ∧
    limbNumber (starTree 6) 2 = 0 ∧
    limbNumber (starTree 6) 3 = 0 ∧
    limbNumber (starTree 6) 4 = 0 :=
  ⟨by simpa using limbNumber_starTree_one (n := 6) (by decide),
   limbNumber_starTree_of_between (by decide) (by decide),
   limbNumber_starTree_of_between (by decide) (by decide),
   limbNumber_starTree_of_between (by decide) (by decide)⟩

/-- Limb-number tuple $(\ell_1, \ell_2, \ell_3, \ell_4) = (5, 0, 0, 0)$ of the five-legged unit
spider `spiderGraph [1, 1, 1, 1, 1]`. -/
theorem limbNumber_spiderGraph_five_ones :
    limbNumber (spiderGraph [1, 1, 1, 1, 1]) 1 = 5 ∧
    limbNumber (spiderGraph [1, 1, 1, 1, 1]) 2 = 0 ∧
    limbNumber (spiderGraph [1, 1, 1, 1, 1]) 3 = 0 ∧
    limbNumber (spiderGraph [1, 1, 1, 1, 1]) 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [limbNumber_spiderGraph (by decide) (by decide)]; decide

/-- Limb-number tuple $(\ell_1, \ell_2, \ell_3, \ell_4) = (4, 0, 2, 0)$ of the six-vertex
double-star `doubleStarSix`. -/
theorem limbNumber_doubleStarSix :
    limbNumber doubleStarSix 1 = 4 ∧
    limbNumber doubleStarSix 2 = 0 ∧
    limbNumber doubleStarSix 3 = 2 ∧
    limbNumber doubleStarSix 4 = 0 := by
  have hiter2 : ∀ z : Fin 6, doubleStarSixParent^[2] z = 1 := fun z ↦ by
    fin_cases z <;> rfl
  have hmem : ∀ (v z : Fin 6), v ≠ 1 →
      (z ∈ parentSubtree doubleStarSixParent v ↔ z = v ∨ doubleStarSixParent z = v) := by
    intro v z hv
    rw [mem_parentSubtree_iff]
    constructor
    · rintro ⟨m, hm⟩
      rcases m with _ | _ | m
      · exact Or.inl hm
      · exact Or.inr hm
      · have h2 : doubleStarSixParent^[m + 2] z =
            doubleStarSixParent^[m] (doubleStarSixParent^[2] z) :=
          Function.iterate_add_apply doubleStarSixParent m 2 z
        rw [hiter2 z, iterate_parent_root (parent := doubleStarSixParent) (r := 1) rfl m] at h2
        exact (hv (hm.symm.trans h2)).elim
    · rintro (rfl | h1)
      · exact ⟨0, rfl⟩
      · exact ⟨1, h1⟩
  have hncard : ∀ v : {v : Fin 6 // v ≠ 1},
      (parentSubtree doubleStarSixParent v.1).ncard = if v.1 = 3 then 3 else 1 := by
    rintro ⟨v, hv⟩
    dsimp only
    have hset : parentSubtree doubleStarSixParent v =
        ((Finset.univ.filter fun z : Fin 6 ↦ z = v ∨ doubleStarSixParent z = v) : Set (Fin 6)) := by
      ext z
      simp [hmem v z hv]
    rw [hset, Set.ncard_coe_finset]
    have hcard_fin : ∀ u : Fin 6, u ≠ 1 →
        (Finset.univ.filter fun z : Fin 6 ↦ z = u ∨ doubleStarSixParent z = u).card =
          if u = 3 then 3 else 1 := by decide
    exact hcard_fin v hv
  have hcalc : ∀ k : ℤ, limbNumber doubleStarSix k =
      (∑ v : {v : Fin 6 // v ≠ 1},
        if ((if v.1 = 3 then (3 : ℕ) else 1 : ℕ) : ℤ) = k then 1 else 0) +
      (∑ v : {v : Fin 6 // v ≠ 1},
        if ((6 : ℕ) : ℤ) - ((if v.1 = 3 then (3 : ℕ) else 1 : ℕ) : ℤ) = k then 1 else 0) := by
    intro k
    rw [limbNumber_of_parent_depth 1 doubleStarSixParent doubleStarSixDepth rfl
      doubleStarSixDepth_parent_lt doubleStarSix_adj_iff_parent k]
    simp_rw [hncard, Fintype.card_fin]
  exact ⟨by rw [hcalc 1]; decide, by rw [hcalc 2]; decide,
    by rw [hcalc 3]; decide, by rw [hcalc 4]; decide⟩

/-- Limb-number tuple $(\ell_1, \ell_2, \ell_3, \ell_4) = (2, 2, 2, 2)$ of the six-vertex path
`SimpleGraph.pathGraph 6`. -/
theorem limbNumber_pathGraph_six :
    limbNumber (SimpleGraph.pathGraph 6) 1 = 2 ∧
    limbNumber (SimpleGraph.pathGraph 6) 2 = 2 ∧
    limbNumber (SimpleGraph.pathGraph 6) 3 = 2 ∧
    limbNumber (SimpleGraph.pathGraph 6) 4 = 2 :=
  ⟨limbNumber_pathGraph (by decide) (by decide),
   limbNumber_pathGraph (by decide) (by decide),
   limbNumber_pathGraph (by decide) (by decide),
   limbNumber_pathGraph (by decide) (by decide)⟩

private lemma iso_doubleStarSix_of_two_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hn : Fintype.card V = 6) {u w : V} (huw_ne : u ≠ w)
    (hint_eq : T.internalNodes = {u, w}) (hdu : T.degree u = 3) (hdw : T.degree w = 3) :
    Nonempty (T ≃g doubleStarSix) := by
  have hdeg_one : ∀ z : V, z ≠ u → z ≠ w → T.degree z = 1 := fun z hzu hzw ↦ by
    by_contra hne1
    have hz : z ∈ T.internalNodes := SimpleGraph.mem_internalNodes_iff.mpr hne1
    rw [hint_eq] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hzu rfl
    · exact hzw (Finset.mem_singleton.mp hz)
  have hadj_of_deg_one : ∀ {x c : V}, T.degree x = 1 → T.Adj x c →
      ∀ y : V, T.Adj x y ↔ y = c := by
    intro x c hdeg hxc y
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdeg
    have hcz : c = z :=
      Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset T x c).mpr hxc)
    subst hcz
    rw [← SimpleGraph.mem_neighborFinset, hz, Finset.mem_singleton]
  have huw : T.Adj u w := by
    by_contra hnot
    let Nu := T.neighborFinset u
    let Nw := T.neighborFinset w
    have hsub : Nu ∪ Nw ⊆ (Finset.univ.erase u).erase w := by
      intro z hz
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ z⟩
      · intro hzw
        subst z
        rcases Finset.mem_union.mp hz with hwu | hww
        · exact hnot ((SimpleGraph.mem_neighborFinset T u w).mp hwu)
        · exact T.loopless.irrefl w ((SimpleGraph.mem_neighborFinset T w w).mp hww)
      · intro hzu
        subst z
        rcases Finset.mem_union.mp hz with huu | huw_in
        · exact T.loopless.irrefl u ((SimpleGraph.mem_neighborFinset T u u).mp huu)
        · exact hnot ((SimpleGraph.mem_neighborFinset T w u).mp huw_in).symm
    have hcard_er : ((Finset.univ : Finset V).erase u |>.erase w).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn]
    have hle4 : (Nu ∪ Nw).card ≤ 4 := (Finset.card_le_card hsub).trans hcard_er.le
    have hsum_inter := Finset.card_union_add_card_inter Nu Nw
    have hNu : Nu.card = 3 := (T.card_neighborFinset_eq_degree u).trans hdu
    have hNw : Nw.card = 3 := (T.card_neighborFinset_eq_degree w).trans hdw
    have hinter_pos : 0 < (Nu ∩ Nw).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
    have hzu : T.Adj u z :=
      (SimpleGraph.mem_neighborFinset T u z).mp (Finset.mem_of_mem_inter_left hz)
    have hzw : T.Adj w z :=
      (SimpleGraph.mem_neighborFinset T w z).mp (Finset.mem_of_mem_inter_right hz)
    have hdeg_z : T.degree z = 1 := hdeg_one z hzu.ne' hzw.ne'
    exact huw_ne (hadj_of_deg_one hdeg_z hzu.symm w |>.mp hzw.symm).symm
  have hAu_card : ((T.neighborFinset u).erase w).card = 2 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T u w).mpr huw),
      SimpleGraph.card_neighborFinset_eq_degree, hdu]
  have hBw_card : ((T.neighborFinset w).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset T w u).mpr huw.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdw]
  obtain ⟨a₀, a₂, ha_ne, hAu⟩ := Finset.card_eq_two.mp hAu_card
  obtain ⟨b₄, b₅, hb_ne, hBw⟩ := Finset.card_eq_two.mp hBw_card
  have ha₀_mem : a₀ ∈ (T.neighborFinset u).erase w := hAu ▸ Finset.mem_insert_self a₀ {a₂}
  have ha₂_mem : a₂ ∈ (T.neighborFinset u).erase w :=
    hAu ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have hb₄_mem : b₄ ∈ (T.neighborFinset w).erase u := hBw ▸ Finset.mem_insert_self b₄ {b₅}
  have hb₅_mem : b₅ ∈ (T.neighborFinset w).erase u :=
    hBw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₅)
  have ha₀_w : a₀ ≠ w := (Finset.mem_erase.mp ha₀_mem).1
  have ha₂_w : a₂ ≠ w := (Finset.mem_erase.mp ha₂_mem).1
  have hb₄_u : b₄ ≠ u := (Finset.mem_erase.mp hb₄_mem).1
  have hb₅_u : b₅ ≠ u := (Finset.mem_erase.mp hb₅_mem).1
  have hua₀ : T.Adj u a₀ :=
    (SimpleGraph.mem_neighborFinset T u a₀).mp (Finset.mem_of_mem_erase ha₀_mem)
  have hua₂ : T.Adj u a₂ :=
    (SimpleGraph.mem_neighborFinset T u a₂).mp (Finset.mem_of_mem_erase ha₂_mem)
  have hwb₄ : T.Adj w b₄ :=
    (SimpleGraph.mem_neighborFinset T w b₄).mp (Finset.mem_of_mem_erase hb₄_mem)
  have hwb₅ : T.Adj w b₅ :=
    (SimpleGraph.mem_neighborFinset T w b₅).mp (Finset.mem_of_mem_erase hb₅_mem)
  have ha₀_u : a₀ ≠ u := hua₀.ne'
  have ha₂_u : a₂ ≠ u := hua₂.ne'
  have hb₄_w : b₄ ≠ w := hwb₄.ne'
  have hb₅_w : b₅ ≠ w := hwb₅.ne'
  have hadj_a₀ : ∀ y : V, T.Adj a₀ y ↔ y = u :=
    hadj_of_deg_one (hdeg_one a₀ ha₀_u ha₀_w) hua₀.symm
  have hadj_a₂ : ∀ y : V, T.Adj a₂ y ↔ y = u :=
    hadj_of_deg_one (hdeg_one a₂ ha₂_u ha₂_w) hua₂.symm
  have hadj_b₄ : ∀ y : V, T.Adj b₄ y ↔ y = w :=
    hadj_of_deg_one (hdeg_one b₄ hb₄_u hb₄_w) hwb₄.symm
  have hadj_b₅ : ∀ y : V, T.Adj b₅ y ↔ y = w :=
    hadj_of_deg_one (hdeg_one b₅ hb₅_u hb₅_w) hwb₅.symm
  have hadj_u : ∀ y : V, T.Adj u y ↔ y = w ∨ y = a₀ ∨ y = a₂ := by
    intro y
    rw [← SimpleGraph.mem_neighborFinset]
    have hins : T.neighborFinset u = insert w ((T.neighborFinset u).erase w) :=
      (Finset.insert_erase ((SimpleGraph.mem_neighborFinset T u w).mpr huw)).symm
    rw [hins, hAu]
    simp
  have hadj_w : ∀ y : V, T.Adj w y ↔ y = u ∨ y = b₄ ∨ y = b₅ := by
    intro y
    rw [← SimpleGraph.mem_neighborFinset]
    have hins : T.neighborFinset w = insert u ((T.neighborFinset w).erase u) :=
      (Finset.insert_erase ((SimpleGraph.mem_neighborFinset T w u).mpr huw.symm)).symm
    rw [hins, hBw]
    simp
  have ha₀_b₄ : a₀ ≠ b₄ := fun h ↦ huw_ne ((hadj_a₀ w).mp (h ▸ hwb₄.symm)).symm
  have ha₀_b₅ : a₀ ≠ b₅ := fun h ↦ huw_ne ((hadj_a₀ w).mp (h ▸ hwb₅.symm)).symm
  have ha₂_b₄ : a₂ ≠ b₄ := fun h ↦ huw_ne ((hadj_a₂ w).mp (h ▸ hwb₄.symm)).symm
  have ha₂_b₅ : a₂ ≠ b₅ := fun h ↦ huw_ne ((hadj_a₂ w).mp (h ▸ hwb₅.symm)).symm
  let f : Fin 6 → V := ![a₀, u, a₂, w, b₄, b₅]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
      first
      | rfl
      | exact (ha₀_u hij).elim
      | exact (ha₀_u hij.symm).elim
      | exact (ha_ne hij).elim
      | exact (ha_ne hij.symm).elim
      | exact (ha₀_w hij).elim
      | exact (ha₀_w hij.symm).elim
      | exact (ha₀_b₄ hij).elim
      | exact (ha₀_b₄ hij.symm).elim
      | exact (ha₀_b₅ hij).elim
      | exact (ha₀_b₅ hij.symm).elim
      | exact (ha₂_u hij).elim
      | exact (ha₂_u hij.symm).elim
      | exact (huw_ne hij).elim
      | exact (huw_ne hij.symm).elim
      | exact (hb₄_u hij).elim
      | exact (hb₄_u hij.symm).elim
      | exact (hb₅_u hij).elim
      | exact (hb₅_u hij.symm).elim
      | exact (ha₂_w hij).elim
      | exact (ha₂_w hij.symm).elim
      | exact (ha₂_b₄ hij).elim
      | exact (ha₂_b₄ hij.symm).elim
      | exact (ha₂_b₅ hij).elim
      | exact (ha₂_b₅ hij.symm).elim
      | exact (hb₄_w hij).elim
      | exact (hb₄_w hij.symm).elim
      | exact (hb₅_w hij).elim
      | exact (hb₅_w hij.symm).elim
      | exact (hb_ne hij).elim
      | exact (hb_ne hij.symm).elim
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hn]⟩
  let isoRev : doubleStarSix ≃g T :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := by
        intro i j
        change T.Adj (f i) (f j) ↔ doubleStarSix.Adj i j
        fin_cases i <;> fin_cases j <;>
          simp [f, hadj_a₀, hadj_a₂, hadj_b₄, hadj_b₅, hadj_u, hadj_w,
            ha₀_u, ha₂_u, ha₀_w, ha₀_w.symm, ha₂_w, ha₂_w.symm,
            hb₄_u, hb₄_u.symm, hb₅_u, hb₅_u.symm, hb₄_w, hb₅_w,
            ha_ne, ha_ne.symm, hb_ne, hb_ne.symm, huw_ne, huw_ne.symm,
            ha₀_b₄, ha₀_b₄.symm, ha₀_b₅, ha₀_b₅.symm, ha₂_b₄, ha₂_b₄.symm, ha₂_b₅, ha₂_b₅.symm] }
  exact ⟨isoRev.symm⟩

/-- Exhaustive classification of trees of order `6`: every 6-vertex tree is isomorphic to
`spiderGraph [2, 2, 1]`, `spiderGraph [3, 1, 1]`, `spiderGraph [2, 1, 1, 1]`, `starTree 6`,
`doubleStarSix`, or `SimpleGraph.pathGraph 6`. -/
theorem iso_of_isTree_card_eq_six {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : Fintype.card V = 6) :
    Nonempty (T ≃g spiderGraph [2, 2, 1]) ∨
    Nonempty (T ≃g spiderGraph [3, 1, 1]) ∨
    Nonempty (T ≃g spiderGraph [2, 1, 1, 1]) ∨
    Nonempty (T ≃g starTree 6) ∨
    Nonempty (T ≃g doubleStarSix) ∨
    Nonempty (T ≃g SimpleGraph.pathGraph 6) := by
  classical
  have hge2 : 2 ≤ limbNumber T 1 := two_le_limbNumber_one hT (by omega)
  have hle5 : limbNumber T 1 ≤ 5 := by
    have := limbNumber_one_le_sub_one_of_three_le hT (by omega)
    omega
  by_cases h2 : limbNumber T 1 = 2
  · right; right; right; right; right
    have hp := nonempty_iso_pathGraph_of_limbNumber_one_eq_two hT h2
    rwa [hn] at hp
  by_cases h3 : limbNumber T 1 = 3
  · obtain ⟨-, legs, hlen, hpos, ⟨e⟩⟩ := isSpider_of_limbNumber_one_eq_three hT h3
    rcases legs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hcard_eq : Fintype.card V = 1 + (a + b + c) := by
      have hc_iso := Fintype.card_congr e.toEquiv
      rw [card_spiderVert] at hc_iso
      simpa [Nat.add_assoc] using hc_iso
    have hsum5 : a + b + c = 5 := by omega
    by_cases hle2 : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2
    · left
      have hcases : (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
          (a = 1 ∧ b = 2 ∧ c = 2) := by omega
      have hperm : ([a, b, c] : List ℕ).Perm [2, 2, 1] := by
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
      exact ⟨e.trans (spiderGraphPermIso hperm)⟩
    · right; left
      have hcases3 : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
          (a = 1 ∧ b = 1 ∧ c = 3) := by omega
      have hperm3 : ([a, b, c] : List ℕ).Perm [3, 1, 1] := by
        rcases hcases3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
      exact ⟨e.trans (spiderGraphPermIso hperm3)⟩
  by_cases h5 : limbNumber T 1 = 5
  · right; right; right; left
    have hs := nonempty_iso_starTree_of_limbNumber_one_eq_sub_one hT (by omega)
    rwa [hn] at hs
  · have h4 : limbNumber T 1 = 4 := by omega
    have hpart := T.card_leaves_add_card_internalNodes
    rw [← limbNumber_one_eq_card_leaves hT, h4, hn] at hpart
    have hint_card : T.internalNodes.card = 2 := by omega
    obtain ⟨u, w, huw_ne, hint_eq⟩ := Finset.card_eq_two.mp hint_card
    have hu_mem : u ∈ T.internalNodes := hint_eq ▸ Finset.mem_insert_self u {w}
    have hw_mem : w ∈ T.internalNodes :=
      hint_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    have hu_ge2 : 2 ≤ T.degree u := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hu_mem
    have hw_ge2 : 2 ≤ T.degree w := (hT.mem_internalNodes_iff_two_le_degree (by omega)).mp hw_mem
    have hsum := sum_internalNodes_degree_sub_two hT (by omega)
    rw [hint_eq, Finset.sum_pair huw_ne, h4] at hsum
    by_cases hboth3 : T.degree u = 3 ∧ T.degree w = 3
    · right; right; right; right; left
      exact iso_doubleStarSix_of_two_deg_three hn huw_ne hint_eq hboth3.1 hboth3.2
    · right; right; left
      obtain ⟨c, d, hdc, hdd, hint_cd⟩ :
          ∃ c d : V, T.degree c = 4 ∧ T.degree d = 2 ∧ T.internalNodes = {c, d} := by
        rcases (by omega : (T.degree u = 4 ∧ T.degree w = 2) ∨
            (T.degree u = 2 ∧ T.degree w = 4)) with ⟨hu4, hw2⟩ | ⟨hu2, hw4⟩
        · exact ⟨u, w, hu4, hw2, hint_eq⟩
        · exact ⟨w, u, hw4, hu2, Finset.pair_comm u w ▸ hint_eq⟩
      have hS : IsSpider T := by
        refine ⟨hT, c, ?_, fun v hv ↦ ?_⟩
        · change 2 < (T.neighborSet c).ncard
          rw [SimpleGraph.ncard_neighborSet, hdc]
          omega
        · change 2 < (T.neighborSet v).ncard at hv
          rw [SimpleGraph.ncard_neighborSet] at hv
          have hv_int : v ∈ T.internalNodes := SimpleGraph.mem_internalNodes_iff.mpr (by omega)
          rw [hint_cd] at hv_int
          rcases Finset.mem_insert.mp hv_int with rfl | hv_d
          · rfl
          · rw [Finset.mem_singleton.mp hv_d, hdd] at hv
            omega
      have hhead_eq : hS.head = c :=
        (hS.eq_head_of_two_lt_ncard_neighborSet (by rw [SimpleGraph.ncard_neighborSet]; omega)).symm
      obtain ⟨legs, hlen, hpos, ⟨e⟩⟩ := hS.exists_iso_spiderGraph
      rw [hhead_eq, SimpleGraph.ncard_neighborSet, hdc] at hlen
      rcases legs with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, _ | _⟩⟩⟩⟩ <;> simp at hlen
      have hl₁ : 0 < l₁ := hpos l₁ (by simp)
      have hl₂ : 0 < l₂ := hpos l₂ (by simp)
      have hl₃ : 0 < l₃ := hpos l₃ (by simp)
      have hl₄ : 0 < l₄ := hpos l₄ (by simp)
      have hcard_eq : Fintype.card V = 1 + (l₁ + l₂ + l₃ + l₄) := by
        have hc_iso := Fintype.card_congr e.toEquiv
        rw [card_spiderVert] at hc_iso
        simpa [Nat.add_assoc] using hc_iso
      have hcases : (l₁ = 2 ∧ l₂ = 1 ∧ l₃ = 1 ∧ l₄ = 1) ∨
          (l₁ = 1 ∧ l₂ = 2 ∧ l₃ = 1 ∧ l₄ = 1) ∨
          (l₁ = 1 ∧ l₂ = 1 ∧ l₃ = 2 ∧ l₄ = 1) ∨
          (l₁ = 1 ∧ l₂ = 1 ∧ l₃ = 1 ∧ l₄ = 2) := by omega
      have hperm : ([l₁, l₂, l₃, l₄] : List ℕ).Perm [2, 1, 1, 1] := by
        rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
      exact ⟨e.trans (spiderGraphPermIso hperm)⟩

end SmallOrderClassifications

/-! ### 3. Realizing Arbitrary Positive Pairs $(\ell_2, \ell_3)$ -/

section PrescribedLimbTwoThree

/-- Limb numbers $(\ell_2, \ell_3) = (1, 1)$ of the five-vertex spider `spiderGraph [2, 1, 1]`. -/
theorem limbNumber_spiderGraph_two_one_one :
    limbNumber (spiderGraph [2, 1, 1]) 2 = 1 ∧ limbNumber (spiderGraph [2, 1, 1]) 3 = 1 :=
  ⟨by rw [limbNumber_spiderGraph (by decide) (by decide)]; decide,
   by rw [limbNumber_spiderGraph (by decide) (by decide)]; decide⟩

/-- Vertex carrier for the central-root branched tree with `a` two-vertex path branches and `b`
three-vertex claw branches: `none` is the root, `some (.inl (i, s))` lies on the `i`-th path
branch, and `some (.inr (j, t))` lies on the `j`-th claw branch. -/
abbrev Fig6Vert (a b : ℕ) : Type := Option ((Fin a × Fin 2) ⊕ (Fin b × Fin 3))

/-- The order of `Fig6Vert a b` is `1 + 2 * a + 3 * b`. -/
theorem card_fig6Vert (a b : ℕ) : Fintype.card (Fig6Vert a b) = 1 + 2 * a + 3 * b := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def fig6Parent (a b : ℕ) : Fig6Vert a b → Fig6Vert a b
  | none => none
  | some (.inl (i, s)) => if (s : ℕ) = 0 then none else some (.inl (i, 0))
  | some (.inr (j, t)) => if (t : ℕ) = 0 then none else some (.inr (j, 0))

private def fig6Depth (a b : ℕ) : Fig6Vert a b → ℕ
  | none => 0
  | some (.inl (_, s)) => if (s : ℕ) = 0 then 1 else 2
  | some (.inr (_, t)) => if (t : ℕ) = 0 then 1 else 2

private lemma fig6Depth_parent_lt (a b : ℕ) (v : Fig6Vert a b) (hv : v ≠ none) :
    fig6Depth a b (fig6Parent a b v) < fig6Depth a b v := by
  rcases v with _ | (⟨i, s⟩ | ⟨j, t⟩)
  · exact (hv rfl).elim
  · dsimp [fig6Parent, fig6Depth]
    split_ifs <;> simp
  · dsimp [fig6Parent, fig6Depth]
    split_ifs <;> simp

private def fig6StepRel (a b : ℕ) : Fig6Vert a b → Fig6Vert a b → Prop
  | _, none => False
  | u, some (.inl (i, s)) => if (s : ℕ) = 0 then u = none else u = some (.inl (i, 0))
  | u, some (.inr (j, t)) => if (t : ℕ) = 0 then u = none else u = some (.inr (j, 0))

private lemma fig6StepRel_iff_parent (a b : ℕ) (u v : Fig6Vert a b) :
    fig6StepRel a b u v ↔ v ≠ none ∧ u = fig6Parent a b v := by
  rcases v with _ | (⟨i, s⟩ | ⟨j, t⟩)
  · simp [fig6StepRel]
  · dsimp [fig6StepRel, fig6Parent]
    split_ifs <;> simp
  · dsimp [fig6StepRel, fig6Parent]
    split_ifs <;> simp

/-- Branched tree on `Fig6Vert a b` joining the root `none` to the base vertex `0` of each of the
`a` length-2 path branches and each of the `b` three-vertex claw branches. -/
def fig6Graph (a b : ℕ) : SimpleGraph (Fig6Vert a b) := SimpleGraph.fromRel (fig6StepRel a b)

/-- Definitional adjacency characterization of `fig6Graph`. -/
theorem fig6Graph_adj_iff (a b : ℕ) (u v : Fig6Vert a b) :
    (fig6Graph a b).Adj u v ↔ u ≠ v ∧
      ((match v with
        | none => False
        | some (.inl (i, s)) => if (s : ℕ) = 0 then u = none else u = some (.inl (i, 0))
        | some (.inr (j, t)) => if (t : ℕ) = 0 then u = none else u = some (.inr (j, 0))) ∨
       (match u with
        | none => False
        | some (.inl (i, s)) => if (s : ℕ) = 0 then v = none else v = some (.inl (i, 0))
        | some (.inr (j, t)) => if (t : ℕ) = 0 then v = none else v = some (.inr (j, 0)))) := by
  rw [fig6Graph, SimpleGraph.fromRel_adj]
  have hr : ∀ x y : Fig6Vert a b, fig6StepRel a b x y ↔
      match y with
      | none => False
      | some (.inl (i, s)) => if (s : ℕ) = 0 then x = none else x = some (.inl (i, 0))
      | some (.inr (j, t)) => if (t : ℕ) = 0 then x = none else x = some (.inr (j, 0)) := by
    intro x y
    rcases y with _ | (_ | _) <;> rfl
  rw [hr u v, hr v u]
  rfl

private lemma fig6Graph_adj_iff_parent (a b : ℕ) (u v : Fig6Vert a b) :
    (fig6Graph a b).Adj u v ↔
      (v ≠ none ∧ u = fig6Parent a b v) ∨ (u ≠ none ∧ v = fig6Parent a b u) := by
  rw [fig6Graph, SimpleGraph.fromRel_adj, fig6StepRel_iff_parent, fig6StepRel_iff_parent]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨hv, hp⟩ | ⟨hu, hp⟩ <;>
    · have hlt := fig6Depth_parent_lt a b u ‹_›
      rw [← hp] at hlt
      exact lt_irrefl _ hlt

/-- Decidability of adjacency in `fig6Graph a b`. -/
instance instDecidableRelFig6GraphAdj (a b : ℕ) : DecidableRel (fig6Graph a b).Adj :=
  fun u v ↦ by
    refine @decidable_of_iff' _ _ (fig6Graph_adj_iff a b u v) ?_
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> dsimp <;> infer_instance

/-- For all `a, b : ℕ`, `fig6Graph a b` is a tree. -/
theorem isTree_fig6Graph (a b : ℕ) : (fig6Graph a b).IsTree :=
  isTree_of_parent_depth none (fig6Parent a b) (fig6Depth a b) rfl
    (fig6Depth_parent_lt a b) (fig6Graph_adj_iff_parent a b)

private lemma fig6Parent_two_eq_none (a b : ℕ) (z : Fig6Vert a b) :
    (fig6Parent a b)^[2] z = none := by
  rcases z with _ | (⟨_, s⟩ | ⟨_, t⟩)
  · rfl
  · fin_cases s <;> rfl
  · fin_cases t <;> rfl

private lemma mem_parentSubtree_fig6_iff (a b : ℕ) (v z : Fig6Vert a b) (hv : v ≠ none) :
    z ∈ parentSubtree (fig6Parent a b) v ↔ z = v ∨ fig6Parent a b z = v := by
  rw [mem_parentSubtree_iff]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · exact Or.inl hk
    · exact Or.inr hk
    · have h2 : (fig6Parent a b)^[k + 2] z =
          (fig6Parent a b)^[k] ((fig6Parent a b)^[2] z) :=
        Function.iterate_add_apply (fig6Parent a b) k 2 z
      rw [fig6Parent_two_eq_none,
        iterate_parent_root (parent := fig6Parent a b) (r := none) rfl k] at h2
      exact (hv (hk.symm.trans h2)).elim
  · rintro (rfl | h1)
    · exact ⟨0, rfl⟩
    · exact ⟨1, h1⟩

private lemma ncard_parentSubtree_fig6_inl (a b : ℕ) (i : Fin a) (s : Fin 2) :
    (parentSubtree (fig6Parent a b) (some (.inl (i, s)))).ncard =
      if (s : ℕ) = 0 then 2 else 1 := by
  by_cases hs : (s : ℕ) = 0
  · have hs0 : s = 0 := Fin.ext hs
    subst hs0
    have hset : parentSubtree (fig6Parent a b) (some (.inl (i, 0))) =
        {some (.inl (i, 0)), some (.inl (i, 1))} := by
      ext z
      rw [mem_parentSubtree_fig6_iff a b _ z (by simp), Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases z with _ | (⟨i', s'⟩ | ⟨j', t'⟩)
      · simp [fig6Parent]
      · fin_cases s' <;> simp [fig6Parent, eq_comm]
      · fin_cases t' <;> simp [fig6Parent]
    rw [hset, Set.ncard_pair (by simp)]
    simp
  · have hs1 : s = 1 := Fin.ext (by omega)
    subst hs1
    have hset : parentSubtree (fig6Parent a b) (some (.inl (i, 1))) = {some (.inl (i, 1))} := by
      ext z
      rw [mem_parentSubtree_fig6_iff a b _ z (by simp), Set.mem_singleton_iff]
      rcases z with _ | (⟨i', s'⟩ | ⟨j', t'⟩)
      · simp [fig6Parent]
      · fin_cases s' <;> simp [fig6Parent]
      · fin_cases t' <;> simp [fig6Parent]
    rw [hset, Set.ncard_singleton]
    simp

private lemma ncard_parentSubtree_fig6_inr (a b : ℕ) (j : Fin b) (t : Fin 3) :
    (parentSubtree (fig6Parent a b) (some (.inr (j, t)))).ncard =
      if (t : ℕ) = 0 then 3 else 1 := by
  by_cases ht : (t : ℕ) = 0
  · have ht0 : t = 0 := Fin.ext ht
    subst ht0
    have hset : parentSubtree (fig6Parent a b) (some (.inr (j, 0))) =
        (fun u : Fin 3 ↦ (some (.inr (j, u)) : Fig6Vert a b)) '' Set.univ := by
      ext z
      rw [mem_parentSubtree_fig6_iff a b _ z (by simp)]
      rcases z with _ | (⟨i', s'⟩ | ⟨j', t'⟩)
      · simp [fig6Parent]
      · fin_cases s' <;> simp [fig6Parent]
      · constructor
        · intro hz
          have hj_eq : j' = j := by
            by_cases ht' : (t' : ℕ) = 0
            · have ht0' : t' = 0 := Fin.ext ht'
              subst ht0'
              simp only [fig6Parent, Fin.val_zero, ↓reduceIte, reduceCtorEq, or_false,
                Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true] at hz
              exact hz
            · simp only [fig6Parent, ht', ↓reduceIte, Option.some.injEq, Sum.inr.injEq,
                Prod.mk.injEq, and_true] at hz
              exact hz.resolve_left fun h ↦ ht' (congrArg Fin.val h.2)
          exact ⟨t', Set.mem_univ _, by simp [hj_eq]⟩
        · rintro ⟨u, -, hu⟩
          simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          fin_cases u <;> simp [fig6Parent]
    have hinj : Function.Injective (fun u : Fin 3 ↦ (some (.inr (j, u)) : Fig6Vert a b)) :=
      fun _ _ h ↦ by simpa using h
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    simp
  · have hset : parentSubtree (fig6Parent a b) (some (.inr (j, t))) = {some (.inr (j, t))} := by
      ext z
      rw [mem_parentSubtree_fig6_iff a b _ z (by simp), Set.mem_singleton_iff, or_iff_left_iff_imp]
      intro hz
      exfalso
      rcases z with _ | (⟨i', s'⟩ | ⟨j', t'⟩)
      · simp [fig6Parent] at hz
      · fin_cases s' <;> simp [fig6Parent] at hz
      · by_cases ht' : (t' : ℕ) = 0
        · simp [fig6Parent, ht'] at hz
        · simp only [fig6Parent, ht', ↓reduceIte, Option.some.injEq, Sum.inr.injEq,
            Prod.mk.injEq] at hz
          exact ht (congrArg Fin.val hz.2.symm)
    rw [hset, Set.ncard_singleton, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]

private lemma limbNumber_fig6Graph_eq {a b : ℕ} (hcard : 7 ≤ 1 + 2 * a + 3 * b)
    {k : ℤ} (hk : k = 2 ∨ k = 3) :
    limbNumber (fig6Graph a b) k = if k = 2 then a else b := by
  rw [limbNumber_of_parent_depth none (fig6Parent a b) (fig6Depth a b) rfl
    (fig6Depth_parent_lt a b) (fig6Graph_adj_iff_parent a b) k]
  let eqv : ((Fin a × Fin 2) ⊕ (Fin b × Fin 3)) ≃ {v : Fig6Vert a b // v ≠ none} :=
    { toFun := fun p ↦ ⟨some p, by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ Option.get v (Option.isSome_iff_ne_none.mpr hv)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by cases v with | none => exact (hv rfl).elim | some _ => rfl }
  rw [← eqv.sum_comp, ← eqv.sum_comp]
  have hup_zero : (∑ p : (Fin a × Fin 2) ⊕ (Fin b × Fin 3),
      if (Fintype.card (Fig6Vert a b) : ℤ) -
        ((parentSubtree (fig6Parent a b) (eqv p).1).ncard : ℤ) = k then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hle3 : (parentSubtree (fig6Parent a b) (eqv p).1).ncard ≤ 3 := by
      rcases p with ⟨i, s⟩ | ⟨j, t⟩
      · change (parentSubtree (fig6Parent a b) (some (.inl (i, s)))).ncard ≤ 3
        rw [ncard_parentSubtree_fig6_inl]
        split_ifs <;> omega
      · change (parentSubtree (fig6Parent a b) (some (.inr (j, t)))).ncard ≤ 3
        rw [ncard_parentSubtree_fig6_inr]
        split_ifs <;> omega
    rw [card_fig6Vert]
    split_ifs with heq
    · rcases hk with rfl | rfl <;> omega
    · rfl
  rw [hup_zero, add_zero, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [eqv, Equiv.coe_fn_mk, ncard_parentSubtree_fig6_inl, ncard_parentSubtree_fig6_inr,
    Fin.sum_univ_two, Fin.sum_univ_three]
  rcases hk with rfl | rfl <;> simp

/-- Whenever `2 < a + b`, the branched tree `fig6Graph a b` satisfies
$\ell_2(\mathrm{fig6Graph}\ a\ b) = a$. -/
theorem limbNumber_fig6Graph_two {a b : ℕ} (hab : 2 < a + b) :
    limbNumber (fig6Graph a b) 2 = a := by
  simpa using limbNumber_fig6Graph_eq (a := a) (b := b) (by omega) (Or.inl rfl)

/-- Whenever `2 < a + b`, the branched tree `fig6Graph a b` satisfies
$\ell_3(\mathrm{fig6Graph}\ a\ b) = b$. -/
theorem limbNumber_fig6Graph_three {a b : ℕ} (hab : 2 < a + b) :
    limbNumber (fig6Graph a b) 3 = b := by
  simpa using limbNumber_fig6Graph_eq (a := a) (b := b) (by omega) (Or.inr rfl)

private noncomputable def transportToFin {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Σ n : ℕ, Σ' T : SimpleGraph (Fin n), G ≃g T :=
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  ⟨Fintype.card W, G.comap e.symm, { toEquiv := e, map_rel_iff' := by intro _ _; simp }⟩

/-- For any positive integers `a` and `b`, there exists a finite tree `T` on `Fin n` such that
$\ell_2(T) = a$ and $\ell_3(T) = b$. -/
theorem exists_isTree_limbNumber_two_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree ∧ limbNumber T 2 = a ∧ limbNumber T 3 = b := by
  by_cases hab : a = 1 ∧ b = 1
  · rcases hab with ⟨rfl, rfl⟩
    let pkg := transportToFin (spiderGraph [2, 1, 1])
    refine ⟨pkg.1, pkg.2.1, pkg.2.2.isTree_iff.mp (isTree_spiderGraph [2, 1, 1]), ?_, ?_⟩
    · rw [← Iso.limbNumber_eq pkg.2.2 2, limbNumber_spiderGraph_two_one_one.1]
    · rw [← Iso.limbNumber_eq pkg.2.2 3, limbNumber_spiderGraph_two_one_one.2]
  · have hgt : 2 < a + b := by omega
    let pkg := transportToFin (fig6Graph a b)
    refine ⟨pkg.1, pkg.2.1, pkg.2.2.isTree_iff.mp (isTree_fig6Graph a b), ?_, ?_⟩
    · rw [← Iso.limbNumber_eq pkg.2.2 2, limbNumber_fig6Graph_two hgt]
    · rw [← Iso.limbNumber_eq pkg.2.2 3, limbNumber_fig6Graph_three hgt]

end PrescribedLimbTwoThree

end Papers.arxiv_2008_11543
