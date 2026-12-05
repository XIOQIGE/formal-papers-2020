module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca, Yan
   Gerard, "Efficient Algorithms for Battleship", arXiv:2004.07354,
   https://arxiv.org/abs/2004.07354. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07354.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Preliminaries and Parallelogram-Free Shapes (Section 2)

This module formalizes Section 2 of *Efficient Algorithms for Battleship* (`arXiv:2004.07354`):

* Every finite lattice shape `S` of `n` points satisfies `c(S) ≤ n - 1`
  (`battleshipComplexity_le_card_sub_one`), via a general splitting tree on arbitrary candidate
  subsets `P ⊆ S` (`exists_tree_of_subset`).
* Every shape with `|S| > 1` satisfies `1 ≤ c(S)` (`battleshipComplexity_ge_one`), and every
  horizontal line segment of length `n ≥ 2` (in particular the length-4 toy example of Section 2)
  has exact complexity `c(S) = 1` (`battleshipComplexity_horizSegment`).
* **Theorem (Section 2.2, `main.tex:204-206`)**: If `S` is a parallelogram-free finite shape (in
  particular, a parallelogram-free polyomino) of `n` points, then `c(S) = n - 1`
  (`battleshipComplexity_eq_card_sub_one_of_isParallelogramFree`).
-/

public section

namespace Papers.arxiv_2004_07354

open Cslib

/-! ### General splitting algorithm and `c(S) ≤ n - 1` -/

/-- Strict lexicographic comparison on `ℤ × ℤ`. -/
private def lexLt (a b : ℤ × ℤ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private theorem lexLt_irrefl (a : ℤ × ℤ) : ¬lexLt a a := by
  rintro (h | ⟨_, h⟩) <;> omega

private theorem lexLt_trans {a b c : ℤ × ℤ} (hab : lexLt a b) (hbc : lexLt b c) :
    lexLt a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem lexLt_trichotomy (a b : ℤ × ℤ) : lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem exists_lexMax {A : Finset (ℤ × ℤ)} (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ a ∈ A, a = m ∨ lexLt a m := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨x, Finset.mem_singleton_self x, fun a ha ↦ Or.inl (Finset.mem_singleton.mp ha)⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases lexLt_trichotomy x m with hxm | rfl | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact Or.inr hxm
        · exact hmax a has
      · refine ⟨x, Finset.mem_insert_self _ _, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact Or.inl rfl
        · exact hmax a has
      · refine ⟨x, Finset.mem_insert_self _ _, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact Or.inl rfl
        · rcases hmax a has with rfl | ham
          · exact Or.inr hmx
          · exact Or.inr (lexLt_trans ham hmx)

/-- For any nonempty finite shape `S` and any subset `P ⊆ S` with `|P| ≥ 2`, there exists a shot
`x` splitting `P` into two nonempty subsets (hits and misses). -/
theorem exists_splitting_shot {S P : Finset (ℤ × ℤ)} (hPS : P ⊆ S) (hP : 2 ≤ P.card) :
    ∃ x : ℤ × ℤ,
      (P.filter (fun p ↦ p + x ∈ S)).Nonempty ∧ (P.filter (fun p ↦ p + x ∉ S)).Nonempty := by
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hSne : S.Nonempty := hPne.mono hPS
  obtain ⟨mS, hmS, hmaxS⟩ := exists_lexMax hSne
  obtain ⟨mP, hmP, hmaxP⟩ := exists_lexMax hPne
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ P, q ≠ mP := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    by_cases ha' : a = mP
    · exact ⟨b, hb, by rw [← ha']; exact hab.symm⟩
    · exact ⟨a, ha, ha'⟩
  have hqlt : lexLt q mP := (hmaxP q hq).resolve_left hqne
  let x : ℤ × ℤ := mS - q
  refine ⟨x, ?_, ?_⟩
  · refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
    have hsum : q + x = mS := by simp [x]
    rw [hsum]
    exact hmS
  · refine ⟨mP, Finset.mem_filter.mpr ⟨hmP, ?_⟩⟩
    intro hmem
    have hlt : lexLt mS (mP + x) := by
      rcases hqlt with h1 | ⟨h1, h2⟩
      · exact Or.inl (by dsimp [x]; omega)
      · exact Or.inr ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
    rcases hmaxS (mP + x) hmem with heq | hgt
    · exact lexLt_irrefl mS (heq ▸ hlt)
    · exact lexLt_irrefl mS (lexLt_trans hlt hgt)

/-- For any finite shape `S` and any candidate subset `P ⊆ S`, there exists a decision tree
determining `P` with at most `|P| - 1` misses in the worst case. -/
theorem exists_tree_of_subset (S P : Finset (ℤ × ℤ)) (hPS : P ⊆ S) :
    ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
      DeterminesOn S P T ∧ treeComplexityOn S P T ≤ P.card - 1 := by
  classical
  induction hcard : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hn : n ≤ 1
    · rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
      · refine ⟨.leaf (0, 0), determinesOn_iff.mpr (fun p hp ↦ absurd hp (Finset.notMem_empty p)),
          ?_⟩
        simp
      · refine ⟨.leaf p₀, determinesOn_iff.mpr ?_, ?_⟩
        · intro p hp
          have hP1 : P.card ≤ 1 := by omega
          have hsub : P = {p₀} := by
            ext q
            simp only [Finset.mem_singleton]
            exact ⟨fun hq ↦ Finset.card_le_one.mp hP1 q hq p₀ hp₀, fun hq ↦ hq ▸ hp₀⟩
          rw [hsub] at hp
          exact (Finset.mem_singleton.mp hp).symm
        · rw [treeComplexityOn_le_iff]
          intro p _
          simp
    · have h2 : 2 ≤ P.card := by omega
      obtain ⟨x, hhit_ne, hmiss_ne⟩ := exists_splitting_shot hPS h2
      let Phit := P.filter (fun p ↦ p + x ∈ S)
      let Pmiss := P.filter (fun p ↦ p + x ∉ S)
      have hdisj : Disjoint Phit Pmiss := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2
        exact h2 h1
      have hunion : Phit ∪ Pmiss = P := by
        ext p
        simp only [Phit, Pmiss, Finset.mem_union, Finset.mem_filter]
        tauto
      have hsum : Phit.card + Pmiss.card = P.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hhit_pos : 0 < Phit.card := Finset.card_pos.mpr hhit_ne
      have hmiss_pos : 0 < Pmiss.card := Finset.card_pos.mpr hmiss_ne
      have hhit_lt : Phit.card < n := by omega
      have hmiss_lt : Pmiss.card < n := by omega
      obtain ⟨tHit, hdetHit, hcompHit⟩ :=
        ih Phit.card hhit_lt Phit ((Finset.filter_subset _ P).trans hPS) rfl
      obtain ⟨tMiss, hdetMiss, hcompMiss⟩ :=
        ih Pmiss.card hmiss_lt Pmiss ((Finset.filter_subset _ P).trans hPS) rfl
      refine ⟨.node x tMiss tHit, determinesOn_iff.mpr ?_, ?_⟩
      · intro p hp
        simp only [DecisionTree.eval_node]
        by_cases hpx : p + x ∈ S
        · have htrue : hitOracle S p x = true := (hitOracle_eq_true_iff S p x).mpr hpx
          rw [htrue, Bool.cond_true]
          exact hdetHit.eval (Finset.mem_filter.mpr ⟨hp, hpx⟩)
        · have hfalse : hitOracle S p x = false := (hitOracle_eq_false_iff S p x).mpr hpx
          rw [hfalse, Bool.cond_false]
          exact hdetMiss.eval (Finset.mem_filter.mpr ⟨hp, hpx⟩)
      · rw [treeComplexityOn_le_iff]
        intro p hp
        simp only [misses_node]
        by_cases hpx : p + x ∈ S
        · have htrue : hitOracle S p x = true := (hitOracle_eq_true_iff S p x).mpr hpx
          rw [htrue, Bool.cond_true]
          have := (treeComplexityOn_le_iff.mp hcompHit) p (Finset.mem_filter.mpr ⟨hp, hpx⟩)
          omega
        · have hfalse : hitOracle S p x = false := (hitOracle_eq_false_iff S p x).mpr hpx
          rw [hfalse, Bool.cond_false]
          have := (treeComplexityOn_le_iff.mp hcompMiss) p (Finset.mem_filter.mpr ⟨hp, hpx⟩)
          omega

/-- **General upper bound** (Section 1 & Section 2, `main.tex:114, 173`):
for every finite lattice shape `S` of `n` points, `c(S) ≤ n - 1`. -/
theorem battleshipComplexity_le_card_sub_one (S : Finset (ℤ × ℤ)) :
    battleshipComplexity S ≤ S.card - 1 := by
  obtain ⟨T, hdet, hcomp⟩ := exists_tree_of_subset S S (Finset.Subset.refl S)
  rw [← treeComplexity_eq_treeComplexityOn] at hcomp
  exact battleshipComplexity_le_of_determines (determines_iff_determinesOn.mpr hdet) hcomp

/-- A shape with at most `1` point has Battleship complexity `0`. -/
theorem battleshipComplexity_eq_zero_of_card_le_one {S : Finset (ℤ × ℤ)} (h : S.card ≤ 1) :
    battleshipComplexity S = 0 := by
  have hle := battleshipComplexity_le_card_sub_one S
  omega

/-- Every decision tree determining a finite shape `S` has complexity at least `c(S)`, and there
exists an optimal decision tree attaining `c(S)`. -/
theorem exists_optimal_tree (S : Finset (ℤ × ℤ)) :
    ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
      Determines S T ∧ treeComplexity S T = battleshipComplexity S := by
  obtain ⟨T₀, hdet₀, _⟩ := exists_tree_of_subset S S (Finset.Subset.refl S)
  exact exists_tree_eq_battleshipComplexity ⟨T₀, determines_iff_determinesOn.mpr hdet₀⟩

/-- Lower-bound characterization of Battleship complexity. -/
theorem le_battleshipComplexity_iff {S : Finset (ℤ × ℤ)} {k : ℕ} :
    k ≤ battleshipComplexity S ↔
      ∀ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ), Determines S T → k ≤ treeComplexity S T := by
  constructor
  · intro hk T hdet
    exact hk.trans (battleshipComplexity_le_treeComplexity hdet)
  · intro h
    obtain ⟨T, hdet, heq⟩ := exists_optimal_tree S
    exact heq ▸ h T hdet

/-- **Lower bound for nontrivial shapes** (Section 2, `main.tex:146`):
for any shape `S` with `|S| > 1`, `c(S) ≥ 1`. -/
theorem battleshipComplexity_ge_one {S : Finset (ℤ × ℤ)} (hS : 1 < S.card) :
    1 ≤ battleshipComplexity S := by
  rw [le_battleshipComplexity_iff]
  intro T hdet
  suffices h : ∀ (P : Finset (ℤ × ℤ)), P ⊆ S → 1 < P.card → DeterminesOn S P T →
      ∃ p ∈ P, 1 ≤ misses T (hitOracle S p) by
    obtain ⟨p, hp, hm⟩ := h S (Finset.Subset.refl S) hS hdet.determinesOn
    exact hm.trans (misses_le_treeComplexity hp)
  clear hdet
  induction T with
  | leaf q =>
    intro P _ hP hdetP
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hP
    have h1 := hdetP.eval ha
    have h2 := hdetP.eval hb
    simp only [DecisionTree.eval_leaf] at h1 h2
    exact absurd (h1.symm.trans h2) hab
  | node x tMiss tHit _ ihHit =>
    intro P hPS hP hdetP
    by_cases hmiss : ∃ p ∈ P, p + x ∉ S
    · obtain ⟨p, hp, hpx⟩ := hmiss
      refine ⟨p, hp, ?_⟩
      simp only [misses_node, (hitOracle_eq_false_iff S p x).mpr hpx, Bool.cond_false]
      omega
    · push Not at hmiss
      have hdetHit : DeterminesOn S P tHit := determinesOn_iff.mpr fun p hp ↦ by
        have h1 := hdetP.eval hp
        simp only [DecisionTree.eval_node, (hitOracle_eq_true_iff S p x).mpr (hmiss p hp),
          Bool.cond_true] at h1
        exact h1
      obtain ⟨p, hp, hm⟩ := ihHit P hPS hP hdetHit
      refine ⟨p, hp, ?_⟩
      simp only [misses_node, (hitOracle_eq_true_iff S p x).mpr (hmiss p hp), Bool.cond_true]
      exact hm

/-! ### Horizontal line segment toy example (Section 1 & Section 2, `main.tex:105-108, 144-146`) -/

/-- Horizontal line segment `{(0, 0), (1, 0), ..., (n - 1, 0)}` of `n` lattice points. -/
def horizSegment (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image (fun k : ℕ ↦ ((k : ℤ), (0 : ℤ)))

theorem card_horizSegment (n : ℕ) : (horizSegment n).card = n := by
  rw [horizSegment, Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro a b h
    have : (a : ℤ) = (b : ℤ) := congrArg Prod.fst h
    exact Int.ofNat.inj this

theorem mem_horizSegment {n : ℕ} {p : ℤ × ℤ} :
    p ∈ horizSegment n ↔ 0 ≤ p.1 ∧ p.1 < n ∧ p.2 = 0 := by
  simp only [horizSegment, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hk, rfl⟩
  · rintro ⟨h0, hlt, hy⟩
    refine ⟨p.1.toNat, ?_, ?_⟩
    · omega
    · ext
      · exact Int.toNat_of_nonneg h0
      · exact hy.symm

/-- Right-marching decision tree for the horizontal segment of length `n`. -/
private def horizTree (n : ℕ) : ℕ → DecisionTree (ℤ × ℤ) (ℤ × ℤ)
  | 0 => .leaf (0, 0)
  | k + 1 =>
    .node (((n : ℤ) - 1 - (k : ℤ)), 0)
      (.leaf (((k + 1 : ℕ) : ℤ), 0))
      (horizTree n k)

private theorem horizTree_spec (n : ℕ) : ∀ (k : ℕ), k < n →
    ∀ i : ℕ, i ≤ k →
      (horizTree n k).eval (hitOracle (horizSegment n) ((i : ℤ), 0)) = ((i : ℤ), 0) ∧
        misses (horizTree n k) (hitOracle (horizSegment n) ((i : ℤ), 0)) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [horizTree]
  | succ k ih =>
    intro hkn i hi
    by_cases hik : i = k + 1
    · subst hik
      have hmiss : (((k + 1 : ℕ) : ℤ), (0 : ℤ)) + (((n : ℤ) - 1 - (k : ℤ)), 0) ∉
          horizSegment n := by
        rw [mem_horizSegment]
        simp only [Prod.fst_add, Prod.snd_add]
        omega
      have hfalse := (hitOracle_eq_false_iff _ _ _).mpr hmiss
      simp only [horizTree, DecisionTree.eval_node, misses_node, hfalse, Bool.cond_false,
        DecisionTree.eval_leaf, misses_leaf, zero_add, le_rfl, and_self]
    · have hile : i ≤ k := by omega
      have hhit : ((i : ℤ), (0 : ℤ)) + (((n : ℤ) - 1 - (k : ℤ)), 0) ∈ horizSegment n := by
        rw [mem_horizSegment]
        simp only [Prod.fst_add, Prod.snd_add, add_zero]
        exact ⟨by omega, by omega, trivial⟩
      have htrue := (hitOracle_eq_true_iff _ _ _).mpr hhit
      simp only [horizTree, DecisionTree.eval_node, misses_node, htrue, Bool.cond_true]
      exact ih (by omega) i hile

/-- **Horizontal segment complexity** (`main.tex:108, 146`): any horizontal line segment of length
`n ≥ 2` (in particular `n = 4`) has Battleship complexity `c(S) = 1`. -/
theorem battleshipComplexity_horizSegment {n : ℕ} (hn : 2 ≤ n) :
    battleshipComplexity (horizSegment n) = 1 := by
  apply le_antisymm
  · refine battleshipComplexity_le_of_determines (T := horizTree n (n - 1))
      ((determines_iff _ _).mpr ?_) ?_
    · intro p hp
      obtain ⟨h0, hlt, hy⟩ := mem_horizSegment.mp hp
      have hp_eq : p = ((p.1.toNat : ℤ), 0) := Prod.ext (Int.toNat_of_nonneg h0).symm hy
      rw [hp_eq]
      exact (horizTree_spec n (n - 1) (by omega) p.1.toNat (by omega)).1
    · rw [treeComplexity_le_iff]
      intro p hp
      obtain ⟨h0, hlt, hy⟩ := mem_horizSegment.mp hp
      have hp_eq : p = ((p.1.toNat : ℤ), 0) := Prod.ext (Int.toNat_of_nonneg h0).symm hy
      rw [hp_eq]
      exact (horizTree_spec n (n - 1) (by omega) p.1.toNat (by omega)).2
  · exact battleshipComplexity_ge_one (by rw [card_horizSegment]; omega)

/-! ### Parallelogram-free shapes (Section 2.2, `main.tex:204-213`) -/

/-- In a parallelogram-free shape `S`, any nonzero shot `x ≠ 0` hits at most one candidate
position in `S`. -/
theorem card_filter_hit_le_one_of_isParallelogramFree {S P : Finset (ℤ × ℤ)}
    (hfree : IsParallelogramFree S) (hPS : P ⊆ S) {x : ℤ × ℤ} (hx : x ≠ 0) :
    (P.filter (fun p ↦ p + x ∈ S)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro y hy y' hy'
  obtain ⟨hyP, hyx⟩ := Finset.mem_filter.mp hy
  obtain ⟨hy'P, hy'x⟩ := Finset.mem_filter.mp hy'
  have h1 : y ≠ y + x := fun heq ↦ hx (by
    have : y + x - y = 0 := by rw [← heq, sub_self]
    simpa using this)
  have h2 : y' ≠ y' + x := fun heq ↦ hx (by
    have : y' + x - y' = 0 := by rw [← heq, sub_self]
    simpa using this)
  have hdiff : (y + x) - y = (y' + x) - y' := by simp
  exact (hfree.eq_of_sub_eq (hPS hyP) hyx (hPS hy'P) hy'x h1 h2 hdiff).1

/-- Any decision tree determining a subset `P ⊆ S` of a parallelogram-free shape `S` incurs at
least `|P| - 1` misses on some position `p ∈ P`. -/
private theorem parallelogramFree_lower_aux {S : Finset (ℤ × ℤ)} (hfree : IsParallelogramFree S)
    (T : DecisionTree (ℤ × ℤ) (ℤ × ℤ)) :
    ∀ P : Finset (ℤ × ℤ), P ⊆ S → P.Nonempty → DeterminesOn S P T →
      ∃ p ∈ P, P.card - 1 ≤ misses T (hitOracle S p) := by
  induction T with
  | leaf q =>
    intro P _ hPne hdet
    obtain ⟨p₀, hp₀⟩ := hPne
    have hcard : P.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      have ha' := hdet.eval ha
      have hb' := hdet.eval hb
      simp only [DecisionTree.eval_leaf] at ha' hb'
      exact ha'.symm.trans hb'
    exact ⟨p₀, hp₀, by omega⟩
  | node x tMiss tHit ihMiss ihHit =>
    intro P hPS hPne hdet
    by_cases hx : x = 0
    · subst hx
      have hdetHit : DeterminesOn S P tHit := determinesOn_iff.mpr fun p hp ↦ by
        have h1 := hdet.eval hp
        have hpS : p + (0 : ℤ × ℤ) ∈ S := by simpa using hPS hp
        simp only [DecisionTree.eval_node, (hitOracle_eq_true_iff S p 0).mpr hpS,
          Bool.cond_true] at h1
        exact h1
      obtain ⟨p, hp, hm⟩ := ihHit P hPS hPne hdetHit
      refine ⟨p, hp, ?_⟩
      have hpS : p + (0 : ℤ × ℤ) ∈ S := by simpa using hPS hp
      simp only [misses_node, (hitOracle_eq_true_iff S p 0).mpr hpS, Bool.cond_true]
      exact hm
    · let Phit := P.filter (fun p ↦ p + x ∈ S)
      let Pmiss := P.filter (fun p ↦ p + x ∉ S)
      have hhit_le : Phit.card ≤ 1 := card_filter_hit_le_one_of_isParallelogramFree hfree hPS hx
      have hdisj : Disjoint Phit Pmiss := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2
        exact h2 h1
      have hunion : Phit ∪ Pmiss = P := by
        ext p
        simp only [Phit, Pmiss, Finset.mem_union, Finset.mem_filter]
        tauto
      have hsum : Phit.card + Pmiss.card = P.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rcases Pmiss.eq_empty_or_nonempty with hme | hmne
      · have hcard : P.card ≤ 1 := by
          rw [hme, Finset.card_empty] at hsum
          omega
        obtain ⟨p₀, hp₀⟩ := hPne
        exact ⟨p₀, hp₀, by omega⟩
      · have hdetMiss : DeterminesOn S Pmiss tMiss := determinesOn_iff.mpr fun p hp ↦ by
          obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
          have h1 := hdet.eval hpP
          simp only [DecisionTree.eval_node, (hitOracle_eq_false_iff S p x).mpr hpx,
            Bool.cond_false] at h1
          exact h1
        obtain ⟨p, hp, hm⟩ := ihMiss Pmiss ((Finset.filter_subset _ P).trans hPS) hmne hdetMiss
        obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
        refine ⟨p, hpP, ?_⟩
        simp only [misses_node, (hitOracle_eq_false_iff S p x).mpr hpx, Bool.cond_false]
        omega

/-- **Theorem (Section 2.2, `main.tex:204-206`)** (general form for arbitrary finite shapes):
if `S` is a parallelogram-free finite shape of `n` points, then `c(S) = n - 1`. -/
theorem battleshipComplexity_eq_card_sub_one_of_isParallelogramFree {S : Finset (ℤ × ℤ)}
    (hfree : IsParallelogramFree S) :
    battleshipComplexity S = S.card - 1 := by
  apply le_antisymm (battleshipComplexity_le_card_sub_one S)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · rw [le_battleshipComplexity_iff]
    intro T hdet
    obtain ⟨p, hp, hm⟩ :=
      parallelogramFree_lower_aux hfree T S (Finset.Subset.refl S) hSne hdet.determinesOn
    exact hm.trans (misses_le_treeComplexity hp)

/-! ### Bidirectional ray-shooting decision tree combinator -/

/-- Points `p ∈ P` whose first positive miss along direction `u` occurs at step `k ≥ 1`. -/
def posRaySlice (S P : Finset (ℤ × ℤ)) (u : ℤ × ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  P.filter (fun p ↦ (∀ j : ℕ, 1 ≤ j → j < k → p + (j : ℤ) • u ∈ S) ∧ p + (k : ℤ) • u ∉ S)

/-- Points `p ∈ P` whose first positive miss along `u` is at `kPos ≥ 1` and first negative miss
along `-u` is at `-kNeg` (`kNeg ≥ 1`). -/
noncomputable def bidirRaySlice (S P : Finset (ℤ × ℤ)) (u : ℤ × ℤ) (kPos kNeg : ℕ) :
    Finset (ℤ × ℤ) := by
  classical
  exact P.filter (fun p ↦
    (∀ j : ℤ, -(kNeg : ℤ) < j → j < (kPos : ℤ) → p + j • u ∈ S) ∧
    p + (kPos : ℤ) • u ∉ S ∧ p + (-(kNeg : ℤ)) • u ∉ S)

theorem mem_bidirRaySlice {S P : Finset (ℤ × ℤ)} {u : ℤ × ℤ} {kPos kNeg : ℕ} {p : ℤ × ℤ} :
    p ∈ bidirRaySlice S P u kPos kNeg ↔
      p ∈ P ∧
      (∀ j : ℤ, -(kNeg : ℤ) < j → j < (kPos : ℤ) → p + j • u ∈ S) ∧
      p + (kPos : ℤ) • u ∉ S ∧ p + (-(kNeg : ℤ)) • u ∉ S := by
  classical
  simp only [bidirRaySlice, Finset.mem_filter]

theorem bidirRaySlice_subset (S P : Finset (ℤ × ℤ)) (u : ℤ × ℤ) (kPos kNeg : ℕ) :
    bidirRaySlice S P u kPos kNeg ⊆ P := fun _ hp ↦ (mem_bidirRaySlice.mp hp).1

private theorem exists_ray_miss_le_card_add_one {S : Finset (ℤ × ℤ)} {p u : ℤ × ℤ} (hu : u ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ S.card + 1 ∧ p + (k : ℤ) • u ∉ S := by
  by_contra h
  push Not at h
  let f : ℕ → ℤ × ℤ := fun j ↦ p + ((j + 1 : ℕ) : ℤ) • u
  have hinj : Function.Injective f := by
    intro a b hab
    have hsub : (((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ)) • u = 0 := by
      have : ((a + 1 : ℕ) : ℤ) • u = ((b + 1 : ℕ) : ℤ) • u := add_left_cancel hab
      rw [sub_smul, this, sub_self]
    have hcoeff : ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = 0 := by
      by_contra hne
      apply hu
      ext
      · have h1 := congrArg Prod.fst hsub
        simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero] at h1
        exact h1.resolve_left hne
      · have h2 := congrArg Prod.snd hsub
        simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_eq_zero] at h2
        exact h2.resolve_left hne
    omega
  have hsub : (Finset.range (S.card + 1)).image f ⊆ S := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hjlt : j < S.card + 1 := Finset.mem_range.mp hj
    exact h (j + 1) (by omega) (by omega)
  have hcard : S.card + 1 ≤ S.card := by
    calc S.card + 1 = (Finset.range (S.card + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (S.card + 1)).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  omega

private def posRayChain (u : ℤ × ℤ) (cont : ℕ → DecisionTree (ℤ × ℤ) (ℤ × ℤ)) :
    ℕ → ℕ → DecisionTree (ℤ × ℤ) (ℤ × ℤ)
  | _, 0 => .leaf (0, 0)
  | k, rem + 1 => .node ((k : ℤ) • u) (cont k) (posRayChain u cont (k + 1) rem)

private theorem posRayChain_spec (S : Finset (ℤ × ℤ)) (u : ℤ × ℤ)
    (cont : ℕ → DecisionTree (ℤ × ℤ) (ℤ × ℤ)) (p : ℤ × ℤ) (kStar : ℕ) :
    ∀ (rem k : ℕ), k ≤ kStar → kStar < k + rem →
      (∀ j : ℕ, k ≤ j → j < kStar → p + (j : ℤ) • u ∈ S) →
      p + (kStar : ℤ) • u ∉ S →
      (posRayChain u cont k rem).eval (hitOracle S p) = (cont kStar).eval (hitOracle S p) ∧
        misses (posRayChain u cont k rem) (hitOracle S p) =
          misses (cont kStar) (hitOracle S p) + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro k hk hlt
    omega
  | succ rem ih =>
    intro k hk hlt hhits hmiss
    by_cases heq : k = kStar
    · subst heq
      have hf := (hitOracle_eq_false_iff S p ((k : ℤ) • u)).mpr hmiss
      simp only [posRayChain, DecisionTree.eval_node, misses_node, hf, Bool.cond_false, and_self]
    · have hlt' : k < kStar := by omega
      have hhit : p + (k : ℤ) • u ∈ S := hhits k le_rfl hlt'
      have ht := (hitOracle_eq_true_iff S p ((k : ℤ) • u)).mpr hhit
      simp only [posRayChain, DecisionTree.eval_node, misses_node, ht, Bool.cond_true]
      exact ih (k + 1) (by omega) (by omega) (fun j hj1 hj2 ↦ hhits j (by omega) hj2) hmiss

/-- Single-direction ray shooting: shooting `1 • u, 2 • u, ...` until the first miss incurs `1`
miss and reduces `P` to `posRaySlice S P u k` for some `k ≥ 1`. -/
theorem exists_posRay_tree {S P : Finset (ℤ × ℤ)} {u : ℤ × ℤ} (hu : u ≠ 0) {B : ℕ}
    (hcont : ∀ k : ℕ, 1 ≤ k →
      ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
        DeterminesOn S (posRaySlice S P u k) T ∧ treeComplexityOn S (posRaySlice S P u k) T ≤ B) :
    ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
      DeterminesOn S P T ∧ treeComplexityOn S P T ≤ B + 1 := by
  classical
  let cont : ℕ → DecisionTree (ℤ × ℤ) (ℤ × ℤ) := fun k ↦
    if h : 1 ≤ k then (hcont k h).choose else .leaf (0, 0)
  refine ⟨posRayChain u cont 1 (S.card + 1), determinesOn_iff.mpr ?_, ?_⟩
  · intro p hp
    have hex : ∃ k : ℕ, 1 ≤ k ∧ p + (k : ℤ) • u ∉ S := by
      obtain ⟨k, hk1, _, hkmiss⟩ := exists_ray_miss_le_card_add_one (S := S) (p := p) hu
      exact ⟨k, hk1, hkmiss⟩
    let kStar := Nat.find hex
    have hkStar_spec : 1 ≤ kStar ∧ p + (kStar : ℤ) • u ∉ S := Nat.find_spec hex
    have hkStar_le : kStar ≤ S.card + 1 := by
      obtain ⟨k, hk1, hkle, hkmiss⟩ := exists_ray_miss_le_card_add_one (S := S) (p := p) hu
      exact (Nat.find_min' hex ⟨hk1, hkmiss⟩).trans hkle
    have hhits : ∀ j : ℕ, 1 ≤ j → j < kStar → p + (j : ℤ) • u ∈ S := by
      intro j hj1 hjlt
      by_contra hmiss
      exact Nat.find_min hex hjlt ⟨hj1, hmiss⟩
    have hspec := posRayChain_spec S u cont p kStar (S.card + 1) 1 hkStar_spec.1 (by omega)
      hhits hkStar_spec.2
    rw [hspec.1]
    have hmem : p ∈ posRaySlice S P u kStar :=
      Finset.mem_filter.mpr ⟨hp, hhits, hkStar_spec.2⟩
    have hdet : DeterminesOn S (posRaySlice S P u kStar) (cont kStar) := by
      simp only [cont, hkStar_spec.1, ↓reduceDIte]
      exact (hcont kStar hkStar_spec.1).choose_spec.1
    exact hdet.eval hmem
  · rw [treeComplexityOn_le_iff]
    intro p hp
    have hex : ∃ k : ℕ, 1 ≤ k ∧ p + (k : ℤ) • u ∉ S := by
      obtain ⟨k, hk1, _, hkmiss⟩ := exists_ray_miss_le_card_add_one (S := S) (p := p) hu
      exact ⟨k, hk1, hkmiss⟩
    let kStar := Nat.find hex
    have hkStar_spec : 1 ≤ kStar ∧ p + (kStar : ℤ) • u ∉ S := Nat.find_spec hex
    have hkStar_le : kStar ≤ S.card + 1 := by
      obtain ⟨k, hk1, hkle, hkmiss⟩ := exists_ray_miss_le_card_add_one (S := S) (p := p) hu
      exact (Nat.find_min' hex ⟨hk1, hkmiss⟩).trans hkle
    have hhits : ∀ j : ℕ, 1 ≤ j → j < kStar → p + (j : ℤ) • u ∈ S := by
      intro j hj1 hjlt
      by_contra hmiss
      exact Nat.find_min hex hjlt ⟨hj1, hmiss⟩
    have hspec := posRayChain_spec S u cont p kStar (S.card + 1) 1 hkStar_spec.1 (by omega)
      hhits hkStar_spec.2
    rw [hspec.2]
    have hmem : p ∈ posRaySlice S P u kStar :=
      Finset.mem_filter.mpr ⟨hp, hhits, hkStar_spec.2⟩
    have hcomp : treeComplexityOn S (posRaySlice S P u kStar) (cont kStar) ≤ B := by
      simp only [cont, hkStar_spec.1, ↓reduceDIte]
      exact (hcont kStar hkStar_spec.1).choose_spec.2
    have hle := (treeComplexityOn_le_iff.mp hcomp) p hmem
    omega

/-- Bidirectional ray shooting: shooting `1 • u, 2 • u, ...` until a miss at `kPos • u` and
`-1 • u, -2 • u, ...` until a miss at `(-kNeg) • u` incurs `2` misses and reduces `P ⊆ S` to
`bidirRaySlice S P u kPos kNeg`. -/
theorem exists_bidirRay_tree {S P : Finset (ℤ × ℤ)} (hPS : P ⊆ S) {u : ℤ × ℤ} (hu : u ≠ 0)
    {B : ℕ}
    (hcont : ∀ kPos kNeg : ℕ, 1 ≤ kPos → 1 ≤ kNeg →
      ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
        DeterminesOn S (bidirRaySlice S P u kPos kNeg) T ∧
        treeComplexityOn S (bidirRaySlice S P u kPos kNeg) T ≤ B) :
    ∃ T : DecisionTree (ℤ × ℤ) (ℤ × ℤ),
      DeterminesOn S P T ∧ treeComplexityOn S P T ≤ B + 2 := by
  have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
  have h1 := exists_posRay_tree (S := S) (P := P) hu (B := B + 1) (fun kPos hkPos ↦ by
    refine exists_posRay_tree (S := S) (P := posRaySlice S P u kPos) hneg (B := B)
      (fun kNeg hkNeg ↦ ?_)
    obtain ⟨T, hdet, hcomp⟩ := hcont kPos kNeg hkPos hkNeg
    have hsub : posRaySlice S (posRaySlice S P u kPos) (-u) kNeg ⊆
        bidirRaySlice S P u kPos kNeg := by
      intro p hp
      obtain ⟨hp1, hneghits, hnegmiss⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP, hposhits, hposmiss⟩ := Finset.mem_filter.mp hp1
      rw [mem_bidirRaySlice]
      refine ⟨hpP, ?_, hposmiss, ?_⟩
      · intro j hj1 hj2
        rcases lt_trichotomy j 0 with hjlt | rfl | hjgt
        · have hjpos : 1 ≤ (-j).toNat := by omega
          have hjlt' : (-j).toNat < kNeg := by omega
          have hmem := hneghits (-j).toNat hjpos hjlt'
          have hjeq : (((-j).toNat : ℤ) • (-u)) = j • u := by
            rw [Int.toNat_of_nonneg (by omega), neg_smul, smul_neg, neg_neg]
          rwa [hjeq] at hmem
        · simpa using hPS hpP
        · have hjpos : 1 ≤ j.toNat := by omega
          have hjlt' : j.toNat < kPos := by omega
          have hmem := hposhits j.toNat hjpos hjlt'
          rwa [Int.toNat_of_nonneg (by omega)] at hmem
      · have heq : (-(kNeg : ℤ)) • u = (kNeg : ℤ) • (-u) := by rw [neg_smul, smul_neg]
        rwa [heq]
    refine ⟨T, determinesOn_iff.mpr (fun p hp ↦ hdet.eval (hsub hp)), ?_⟩
    rw [treeComplexityOn_le_iff]
    intro p hp
    exact (treeComplexityOn_le_iff.mp hcomp) p (hsub hp))
  obtain ⟨T, hdet, hcomp⟩ := h1
  exact ⟨T, hdet, by omega⟩

end Papers.arxiv_2004_07354
