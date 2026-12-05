module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Alex Alochukwu, "Wiener
   index in graphs with given minimum degree and maximum degree", arXiv:2011.13970,
   https://arxiv.org/abs/2011.13970, DOI: https://doi.org/10.46298/dmtcs.6956. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MeanDistance
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Construction for Maximum-Degree Mean-Distance Bounds

This module formalizes under standard Lean axioms the sharpness family $G_{n, \Delta, \delta}$
and asymptotic lower bound for the maximum-degree mean-distance theorem in `arXiv:2011.13970`
(Section ).

## Main declarations

* `Papers.arxiv_2011_13970.sharpnessGraph1`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_def`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_adj_inl_inl`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_adj_inl_inr`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_adj_inr_inl`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_adj_inr_inr`,
  `Papers.arxiv_2011_13970.instDecidableRelSharpnessGraph1Adj`.
* `Papers.arxiv_2011_13970.sharpnessGraph1_connected`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_minDegree`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_maxDegree`,
  `Papers.arxiv_2011_13970.sharpnessGraph1_meanDist_gt`,
  `Papers.arxiv_2011_13970.theo1_maxDegree_sharpness`.

## Source correspondence

Corresponds to Section 4 (sharpness construction `G_{n, Δ, δ}` following Theorem
) of `7375_Final_updated.tex`.

## Formalization Notes

In Section 4 (`theo1_maxDegree_sharpness` and `sharpnessGraph1`), the source states
$\Delta \ge \delta$ for the construction $G_{n, \Delta, \delta}$. When $\Delta = \delta \ge 3$
and $\ell \ge 2$, the clique $G_1 \cong K_\Delta$ has $\Delta - 1 = \delta - 1 < \delta$
vertices of degree $\delta - 1$ and the vertex $u_\ell \in G_\ell$ has degree $\delta + 1 >
\Delta$, so `theo1_maxDegree_sharpness` assumes $\delta + 1 \le \Delta$.
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

/-! ### Sharpness Graph `G_{n, Δ, δ}` and Lower Bound -/

section Sharpness

/-- The sharpness graph `G_{n, Δ, δ}` on `Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))`, consisting of
a clique `K_Δ` on `Sum.inl _` and `ℓ - 1` cliques `K_{δ + 1}` on `Sum.inr (j, _)`, deleting the
edges `s((j, 0), (j, 1))` for `j + 1 < ℓ - 1` and adding the bridge edges
`Sum.inl 1 ↔ Sum.inr (0, 0)` and `Sum.inr (j, 1) ↔ Sum.inr (j + 1, 0)`. -/
def sharpnessGraph1 (Δ δ ℓ : ℕ) :
    SimpleGraph (Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr p => a.val = 1 ∧ p.1.val = 0 ∧ p.2.val = 0
    | .inr p, .inl a => p.1.val = 0 ∧ p.2.val = 0 ∧ a.val = 1
    | .inr p, .inr q =>
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧
        ¬ (p.1.val + 1 < ℓ - 1 ∧
          ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0)))) ∨
      (p.1.val + 1 = q.1.val ∧ p.2.val = 1 ∧ q.2.val = 0) ∨
      (q.1.val + 1 = p.1.val ∧ q.2.val = 1 ∧ p.2.val = 0)
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · exact ⟨h.2.1, h.2.2, h.1⟩
    · exact ⟨h.2.2, h.1, h.2.1⟩
    · rcases h with ⟨h1, h2, hdel⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; refine ⟨h1.symm, h2.symm, ?_⟩; rw [← h1]; tauto
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun u h ↦ by
    cases u
    · exact h rfl
    · rcases h with ⟨_, hne, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne rfl
      · omega
      · omega⟩

/-- Definitional expansion of `sharpnessGraph1`. -/
theorem sharpnessGraph1_def (Δ δ ℓ : ℕ) :
    sharpnessGraph1 Δ δ ℓ =
      { Adj := fun u v ↦
          match u, v with
          | .inl a, .inl b => a ≠ b
          | .inl a, .inr p => a.val = 1 ∧ p.1.val = 0 ∧ p.2.val = 0
          | .inr p, .inl a => p.1.val = 0 ∧ p.2.val = 0 ∧ a.val = 1
          | .inr p, .inr q =>
            (p.1 = q.1 ∧ p.2 ≠ q.2 ∧
              ¬ (p.1.val + 1 < ℓ - 1 ∧
                ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0)))) ∨
            (p.1.val + 1 = q.1.val ∧ p.2.val = 1 ∧ q.2.val = 0) ∨
            (q.1.val + 1 = p.1.val ∧ q.2.val = 1 ∧ p.2.val = 0)
        symm := (sharpnessGraph1 Δ δ ℓ).symm
        loopless := (sharpnessGraph1 Δ δ ℓ).loopless } := rfl

@[simp, grind =] theorem sharpnessGraph1_adj_inl_inl {Δ δ ℓ : ℕ} (a b : Fin Δ) :
    (sharpnessGraph1 Δ δ ℓ).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] theorem sharpnessGraph1_adj_inl_inr {Δ δ ℓ : ℕ}
    (a : Fin Δ) (p : Fin (ℓ - 1) × Fin (δ + 1)) :
    (sharpnessGraph1 Δ δ ℓ).Adj (.inl a) (.inr p) ↔
      a.val = 1 ∧ p.1.val = 0 ∧ p.2.val = 0 := Iff.rfl

@[simp, grind =] theorem sharpnessGraph1_adj_inr_inl {Δ δ ℓ : ℕ}
    (p : Fin (ℓ - 1) × Fin (δ + 1)) (a : Fin Δ) :
    (sharpnessGraph1 Δ δ ℓ).Adj (.inr p) (.inl a) ↔
      p.1.val = 0 ∧ p.2.val = 0 ∧ a.val = 1 := Iff.rfl

@[simp, grind =] theorem sharpnessGraph1_adj_inr_inr {Δ δ ℓ : ℕ}
    (p q : Fin (ℓ - 1) × Fin (δ + 1)) :
    (sharpnessGraph1 Δ δ ℓ).Adj (.inr p) (.inr q) ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧
        ¬ (p.1.val + 1 < ℓ - 1 ∧
          ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0)))) ∨
      (p.1.val + 1 = q.1.val ∧ p.2.val = 1 ∧ q.2.val = 0) ∨
      (q.1.val + 1 = p.1.val ∧ q.2.val = 1 ∧ p.2.val = 0) := Iff.rfl

/-- Decidable adjacency instance for `sharpnessGraph1`. -/
instance instDecidableRelSharpnessGraph1Adj (Δ δ ℓ : ℕ) :
    DecidableRel (sharpnessGraph1 Δ δ ℓ).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr p => inferInstanceAs (Decidable (a.val = 1 ∧ p.1.val = 0 ∧ p.2.val = 0))
  | .inr p, .inl a => inferInstanceAs (Decidable (p.1.val = 0 ∧ p.2.val = 0 ∧ a.val = 1))
  | .inr p, .inr q => inferInstanceAs (Decidable (
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧
        ¬ (p.1.val + 1 < ℓ - 1 ∧
          ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0)))) ∨
      (p.1.val + 1 = q.1.val ∧ p.2.val = 1 ∧ q.2.val = 0) ∨
      (q.1.val + 1 = p.1.val ∧ q.2.val = 1 ∧ p.2.val = 0)))

/-- For `3 ≤ δ`, `δ + 1 ≤ Δ`, and `2 ≤ ℓ`, `sharpnessGraph1 Δ δ ℓ` is connected. -/
theorem sharpnessGraph1_connected {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph1 Δ δ ℓ).Connected := by
  let G := sharpnessGraph1 Δ δ ℓ
  let v₁ : Fin Δ := ⟨1, by omega⟩
  have hreach_in_block : ∀ (j : Fin (ℓ - 1)) (x y : Fin (δ + 1)),
      G.Reachable (.inr (j, x)) (.inr (j, y)) := fun j x y ↦ by
    let z₂ : Fin (δ + 1) := ⟨2, by omega⟩
    have hz : ∀ t : Fin (δ + 1), G.Reachable (.inr (j, t)) (.inr (j, z₂)) := fun t ↦ by
      by_cases ht : t = z₂
      · subst ht; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, ht, by dsimp [z₂]; omega⟩)
    exact (hz x).trans (hz y).symm
  have hreach_chain : ∀ m (hm : m < ℓ - 1),
      G.Reachable (.inl v₁) (.inr (⟨m, hm⟩, ⟨0, by omega⟩)) := fun m ↦ by
    induction m with
    | zero =>
      intro hm
      exact SimpleGraph.Adj.reachable (show G.Adj (.inl v₁) (.inr (⟨0, hm⟩, ⟨0, by omega⟩)) by
        simp [G, v₁])
    | succ r ih =>
      intro hm
      have hr : r < ℓ - 1 := by omega
      have h3 : G.Adj (.inr (⟨r, hr⟩, ⟨1, by omega⟩)) (.inr (⟨r + 1, hm⟩, ⟨0, by omega⟩)) := by
        simp [G]
      exact (ih hr).trans ((hreach_in_block ⟨r, hr⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).trans h3.reachable)
  have hto : ∀ u, G.Reachable (.inl v₁) u := fun u ↦ by
    cases u with
    | inl a =>
      by_cases ha : a = v₁
      · subst ha; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show G.Adj (.inl v₁) (.inl a) from Ne.symm ha)
    | inr p =>
      exact (hreach_chain p.1.val p.1.isLt).trans (hreach_in_block p.1 ⟨0, by omega⟩ p.2)
  exact SimpleGraph.connected_iff _ |>.mpr ⟨fun u v ↦ (hto u).symm.trans (hto v), ⟨.inl v₁⟩⟩

private lemma card_filter_fin_eq {m k : ℕ} (hk : k < m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.val = k)).card = 1 := by
  have heq : Finset.univ.filter (fun i : Fin m ↦ i.val = k) = {⟨k, hk⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma card_filter_prod_eq {m₁ m₂ k₁ k₂ : ℕ} (h₁ : k₁ < m₁) (h₂ : k₂ < m₂) :
    (Finset.univ.filter (fun p : Fin m₁ × Fin m₂ ↦ p.1.val = k₁ ∧ p.2.val = k₂)).card = 1 := by
  rw [show Finset.univ.filter (fun p : Fin m₁ × Fin m₂ ↦ p.1.val = k₁ ∧ p.2.val = k₂) =
      {(⟨k₁, h₁⟩, ⟨k₂, h₂⟩)} by ext ⟨a, b⟩; simp [Prod.ext_iff, Fin.ext_iff],
    Finset.card_singleton]

private lemma sharpnessGraph1_degree_inl {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ) (a : Fin Δ) :
    (sharpnessGraph1 Δ δ ℓ).degree (.inl a) = if a.val = 1 then Δ else Δ - 1 := by
  let G := sharpnessGraph1 Δ δ ℓ
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  have h1 : ∑ b : Fin Δ, (if G.Adj (.inl a) (.inl b) then 1 else 0) = Δ - 1 := by
    simp only [G, sharpnessGraph1_adj_inl_inl, ← Finset.card_filter]
    rw [show Finset.univ.filter (fun b : Fin Δ ↦ a ≠ b) = Finset.univ.erase a by
      ext b; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  have h2 : ∑ p : Fin (ℓ - 1) × Fin (δ + 1),
      (if G.Adj (.inl a) (.inr p) then 1 else 0) = if a.val = 1 then 1 else 0 := by
    simp only [G, sharpnessGraph1_adj_inl_inr, ← Finset.card_filter]
    split_ifs with ha
    · simp only [ha, true_and]; exact card_filter_prod_eq (by omega) (by omega)
    · rw [show Finset.univ.filter (fun p : Fin (ℓ - 1) × Fin (δ + 1) ↦
          a.val = 1 ∧ p.1.val = 0 ∧ p.2.val = 0) = ∅ by ext p; simp [ha], Finset.card_empty]
  rw [h1, h2]; split_ifs <;> omega

private lemma sharpnessGraph1_degree_inr {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ)
    (j : Fin (ℓ - 1)) (x : Fin (δ + 1)) :
    (sharpnessGraph1 Δ δ ℓ).degree (.inr (j, x)) =
      if ¬ (j.val + 1 < ℓ - 1) ∧ x.val = 0 then δ + 1 else δ := by
  let G := sharpnessGraph1 Δ δ ℓ
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Fintype.sum_sum_type]
  have h1 : ∑ a : Fin Δ, (if G.Adj (.inr (j, x)) (.inl a) then 1 else 0) =
      if j.val = 0 ∧ x.val = 0 then 1 else 0 := by
    simp only [G, sharpnessGraph1_adj_inr_inl, ← Finset.card_filter]
    split_ifs with hjx
    · simp only [hjx, true_and]; exact card_filter_fin_eq (by omega)
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ by tauto)]
  have h2_split : ∀ q : Fin (ℓ - 1) × Fin (δ + 1),
      (if G.Adj (.inr (j, x)) (.inr q) then 1 else 0) =
      (if j = q.1 ∧ x ≠ q.2 ∧ ¬ (j.val + 1 < ℓ - 1 ∧
        ((x.val = 0 ∧ q.2.val = 1) ∨ (x.val = 1 ∧ q.2.val = 0))) then 1 else 0) +
      (if j.val + 1 = q.1.val ∧ x.val = 1 ∧ q.2.val = 0 then 1 else 0) +
      (if q.1.val + 1 = j.val ∧ q.2.val = 1 ∧ x.val = 0 then 1 else 0) := fun q ↦ by
    simp only [G, sharpnessGraph1_adj_inr_inr]; split_ifs <;> omega
  have h2a : ∑ q : Fin (ℓ - 1) × Fin (δ + 1),
      (if j = q.1 ∧ x ≠ q.2 ∧ ¬ (j.val + 1 < ℓ - 1 ∧
        ((x.val = 0 ∧ q.2.val = 1) ∨ (x.val = 1 ∧ q.2.val = 0))) then 1 else 0) =
      δ - (if j.val + 1 < ℓ - 1 ∧ (x.val = 0 ∨ x.val = 1) then 1 else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j
      (fun j' _ hj' ↦ by simp [hj'.symm]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [true_and]
    have hfull : ∑ y : Fin (δ + 1), (if x ≠ y then 1 else 0) = δ := by
      rw [← Finset.card_filter, show Finset.univ.filter (fun y : Fin (δ + 1) ↦ x ≠ y) =
        Finset.univ.erase x by ext y; simp [ne_comm],
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]; omega
    have hsub : ∀ y : Fin (δ + 1),
        (if x ≠ y ∧ ¬ (j.val + 1 < ℓ - 1 ∧
          ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0))) then 1 else 0) +
        (if j.val + 1 < ℓ - 1 ∧
          ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)) then 1 else 0) =
        if x ≠ y then 1 else 0 := fun y ↦ by
      by_cases hxy : x = y
      · subst hxy; split_ifs with h1 h2 <;> omega
      · split_ifs with h1 h2 h3 <;> omega
    have hdel : ∑ y : Fin (δ + 1), (if j.val + 1 < ℓ - 1 ∧
        ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)) then 1 else 0) =
        if j.val + 1 < ℓ - 1 ∧ (x.val = 0 ∨ x.val = 1) then 1 else 0 := by
      rw [← Finset.card_filter]; split_ifs with h
      · let y₀ : Fin (δ + 1) := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hfy : Finset.univ.filter (fun y : Fin (δ + 1) ↦ j.val + 1 < ℓ - 1 ∧
            ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0))) = {y₀} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, y₀]
          by_cases hx0 : x.val = 0 <;> [simp [hx0, h.1]; simp [h.1, h.2.resolve_left hx0]]
        rw [hfy, Finset.card_singleton]
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ ↦ by omega)]
    have hsum_eq := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦ hsub y
    rw [Finset.sum_add_distrib, hdel, hfull] at hsum_eq; omega
  have h2b : ∑ q : Fin (ℓ - 1) × Fin (δ + 1),
      (if j.val + 1 = q.1.val ∧ x.val = 1 ∧ q.2.val = 0 then 1 else 0) =
      if j.val + 1 < ℓ - 1 ∧ x.val = 1 then 1 else 0 := by
    rw [← Finset.card_filter]; split_ifs with hc
    · rw [show Finset.univ.filter (fun q : Fin (ℓ - 1) × Fin (δ + 1) ↦
          j.val + 1 = q.1.val ∧ x.val = 1 ∧ q.2.val = 0) =
          Finset.univ.filter (fun q : Fin (ℓ - 1) × Fin (δ + 1) ↦
            q.1.val = j.val + 1 ∧ q.2.val = 0) by ext q; simp [hc.2, eq_comm]]
      exact card_filter_prod_eq hc.1 (by omega)
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ ↦ by
        rintro ⟨hjq, hx1, _⟩; exact hc ⟨hjq ▸ q.1.isLt, hx1⟩)
  have h2c : ∑ q : Fin (ℓ - 1) × Fin (δ + 1),
      (if q.1.val + 1 = j.val ∧ q.2.val = 1 ∧ x.val = 0 then 1 else 0) =
      if 0 < j.val ∧ x.val = 0 then 1 else 0 := by
    rw [← Finset.card_filter]; split_ifs with hc
    · rw [show Finset.univ.filter (fun q : Fin (ℓ - 1) × Fin (δ + 1) ↦
          q.1.val + 1 = j.val ∧ q.2.val = 1 ∧ x.val = 0) =
          Finset.univ.filter (fun q : Fin (ℓ - 1) × Fin (δ + 1) ↦
            q.1.val = j.val - 1 ∧ q.2.val = 1) by ext q; simp [hc.2]; omega]
      exact card_filter_prod_eq (by have := j.isLt; omega) (by omega)
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ ↦ by
        rintro ⟨hqj, _, hx0⟩; exact hc ⟨by omega, hx0⟩)
  have h2 : ∑ q : Fin (ℓ - 1) × Fin (δ + 1), (if G.Adj (.inr (j, x)) (.inr q) then 1 else 0) =
      (δ - (if j.val + 1 < ℓ - 1 ∧ (x.val = 0 ∨ x.val = 1) then 1 else 0)) +
      (if j.val + 1 < ℓ - 1 ∧ x.val = 1 then 1 else 0) +
      (if 0 < j.val ∧ x.val = 0 then 1 else 0) := by
    simp_rw [h2_split, Finset.sum_add_distrib]; rw [h2a, h2b, h2c]
  rw [h1, h2]; have := j.isLt; split_ifs <;> omega

/-- Minimum degree of `sharpnessGraph1 Δ δ ℓ` equals `δ` when `3 ≤ δ`, `δ + 1 ≤ Δ`, `2 ≤ ℓ`. -/
theorem sharpnessGraph1_minDegree {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph1 Δ δ ℓ).minDegree = δ := by
  let G := sharpnessGraph1 Δ δ ℓ
  let v₀ : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)) := .inr (⟨ℓ - 2, by omega⟩, ⟨1, by omega⟩)
  have hge : δ ≤ G.minDegree := by
    have : Nonempty (Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))) := ⟨v₀⟩
    refine SimpleGraph.le_minDegree_of_forall_le_degree G δ fun u ↦ ?_
    cases u with
    | inl a => rw [sharpnessGraph1_degree_inl hδ hℓ]; split_ifs <;> omega
    | inr p => rw [sharpnessGraph1_degree_inr hδ hΔ hℓ]; split_ifs <;> omega
  exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq
    (by rw [sharpnessGraph1_degree_inr hδ hΔ hℓ]; simp)) hge

/-- Maximum degree of `sharpnessGraph1 Δ δ ℓ` equals `Δ` when `3 ≤ δ`, `δ + 1 ≤ Δ`, `2 ≤ ℓ`. -/
theorem sharpnessGraph1_maxDegree {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph1 Δ δ ℓ).maxDegree = Δ := by
  let G := sharpnessGraph1 Δ δ ℓ
  let v₁ : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)) := .inl ⟨1, by omega⟩
  have hle : G.maxDegree ≤ Δ := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le G Δ fun u ↦ ?_
    cases u with
    | inl a => rw [sharpnessGraph1_degree_inl hδ hℓ]; split_ifs <;> omega
    | inr p => rw [sharpnessGraph1_degree_inr hδ hΔ hℓ]; split_ifs <;> omega
  exact le_antisymm hle
    ((by rw [sharpnessGraph1_degree_inl hδ hℓ]; simp : G.degree v₁ = Δ).symm.le.trans
      (G.degree_le_maxDegree v₁))

private def sharpnessPotential1 (Δ δ ℓ : ℕ) :
    Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)) → ℤ
  | .inl _ => 0
  | .inr (j, x) =>
    if j.val + 1 < ℓ - 1 then
      if x.val = 0 then 3 * (j.val : ℤ) + 1
      else if x.val = 1 then 3 * (j.val : ℤ) + 3 else 3 * (j.val : ℤ) + 2
    else 3 * (j.val : ℤ) + 1

private lemma sharpnessPotential1_le_walk {Δ δ ℓ : ℕ}
    {u v : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))}
    (w : (sharpnessGraph1 Δ δ ℓ).Walk u v) :
    Int.natAbs (sharpnessPotential1 Δ δ ℓ u - sharpnessPotential1 Δ δ ℓ v) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy _ ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hstep : Int.natAbs (sharpnessPotential1 Δ δ ℓ x - sharpnessPotential1 Δ δ ℓ y) ≤ 1 := by
      cases x with
      | inl a => cases y with
        | inl b => simp [sharpnessPotential1]
        | inr p =>
          rw [sharpnessGraph1_adj_inl_inr] at hxy; dsimp [sharpnessPotential1]; split_ifs <;> omega
      | inr p => cases y with
        | inl a =>
          rw [sharpnessGraph1_adj_inr_inl] at hxy; dsimp [sharpnessPotential1]; split_ifs <;> omega
        | inr q =>
          rw [sharpnessGraph1_adj_inr_inr] at hxy; dsimp [sharpnessPotential1]
          rcases hxy with ⟨h1, h2, hdel⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · have hval : p.1.val = q.1.val := congrArg Fin.val h1; split_ifs <;> omega
          · have hlt : p.1.val + 1 < ℓ - 1 := h1 ▸ q.1.isLt; split_ifs <;> omega
          · have hlt : q.1.val + 1 < ℓ - 1 := h1 ▸ p.1.isLt; split_ifs <;> omega
    omega

private lemma sharpnessPotential1_le_dist {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ)
    (hℓ : 2 ≤ ℓ) (u v : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))) :
    Int.natAbs (sharpnessPotential1 Δ δ ℓ u - sharpnessPotential1 Δ δ ℓ v) ≤
      (sharpnessGraph1 Δ δ ℓ).dist u v := by
  obtain ⟨w, hw⟩ := (sharpnessGraph1_connected hδ hΔ hℓ).exists_walk_length_eq_dist u v
  exact hw ▸ sharpnessPotential1_le_walk w

private lemma two_mul_sum_range_linear_add (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (3 * j + 1) + m = 3 * m ^ 2 := by
  induction m with | zero => simp | succ r ih => rw [Finset.sum_range_succ]; linarith

private lemma two_mul_sum_range_pairs_add (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, (3 * (j - i) - 2) + 5 * (m + 1) ^ 2 + 4 =
      (m + 1) ^ 3 + 8 * (m + 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hinner : 2 * ∑ i ∈ Finset.range r, (3 * (r - i) - 2) + r = 3 * r ^ 2 := by
      have hsub : ∀ i ∈ Finset.range r, 3 * (r - i) - 2 = 3 * (r - 1 - i) + 1 := fun i hi ↦ by
        rw [Finset.mem_range] at hi; omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_range_reflect (fun k ↦ 3 * k + 1) r]
      exact two_mul_sum_range_linear_add r
    linarith [show (r + 1) ^ 3 + 8 * (r + 1) + 3 * r ^ 2 + 5 * (r + 1 + 1) ^ 2 =
      (r + 1 + 1) ^ 3 + 8 * (r + 1 + 1) + 5 * (r + 1) ^ 2 + r by ring]

/-- Mean-distance lower bound for `sharpnessGraph1 Δ δ ℓ` when `3 ≤ δ`, `δ + 1 ≤ Δ`, `2 ≤ ℓ`.
-/
theorem sharpnessGraph1_meanDist_gt {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    let nr : ℝ := (Δ + (ℓ - 1) * (δ + 1) : ℕ)
    let δr : ℝ := δ
    let Δr : ℝ := Δ
    let N : ℝ := nr - Δr + δr
    N * (N - 1) / (nr * (nr - 1)) * ((nr + 2 * Δr) / (δr + 1)) - 14 <
      (sharpnessGraph1 Δ δ ℓ).meanDist := by
  intro nr δr Δr N
  let G := sharpnessGraph1 Δ δ ℓ
  have hdist_inl_inr : ∀ (a : Fin Δ) (j : Fin (ℓ - 1)) (x : Fin (δ + 1)),
      3 * j.val + 1 ≤ G.dist (.inl a) (.inr (j, x)) := fun a j x ↦ by
    have h := sharpnessPotential1_le_dist hδ hΔ hℓ (.inl a) (.inr (j, x))
    dsimp only [sharpnessPotential1] at h; change _ ≤ G.dist _ _ at h; split_ifs at h <;> omega
  have hdist_inr_inr : ∀ (i j : Fin (ℓ - 1)) (x y : Fin (δ + 1)),
      i.val < j.val → 3 * (j.val - i.val) - 2 ≤ G.dist (.inr (i, x)) (.inr (j, y)) :=
    fun i j x y hij ↦ by
      have h := sharpnessPotential1_le_dist hδ hΔ hℓ (.inr (i, x)) (.inr (j, y))
      have hil : i.val + 1 < ℓ - 1 := lt_of_le_of_lt hij j.isLt
      dsimp only [sharpnessPotential1] at h; change _ ≤ G.dist _ _ at h
      simp only [hil, ↓reduceIte] at h; split_ifs at h <;> omega
  let S₁ := 2 * ∑ j ∈ Finset.range (ℓ - 1), (3 * j + 1)
  let S₂ := 2 * ∑ j ∈ Finset.range (ℓ - 1), ∑ i ∈ Finset.range j, (3 * (j - i) - 2)
  have hsum_inl_inr : Δ * (δ + 1) * S₁ ≤
      ∑ a : Fin Δ, ∑ p : Fin (ℓ - 1) × Fin (δ + 1), G.dist (.inl a) (.inr p) +
        ∑ p : Fin (ℓ - 1) × Fin (δ + 1), ∑ a : Fin Δ, G.dist (.inr p) (.inl a) := by
    have hcomm : ∑ p : Fin (ℓ - 1) × Fin (δ + 1), ∑ a : Fin Δ, G.dist (.inr p) (.inl a) =
        ∑ a : Fin Δ, ∑ p : Fin (ℓ - 1) × Fin (δ + 1), G.dist (.inl a) (.inr p) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ G.dist_comm
    have h1 : Δ * (δ + 1) * ∑ j ∈ Finset.range (ℓ - 1), (3 * j + 1) ≤
        ∑ a : Fin Δ, ∑ p : Fin (ℓ - 1) × Fin (δ + 1), G.dist (.inl a) (.inr p) := by
      rw [show Δ * (δ + 1) * ∑ j ∈ Finset.range (ℓ - 1), (3 * j + 1) =
          ∑ _a : Fin Δ, ∑ j : Fin (ℓ - 1), ∑ _x : Fin (δ + 1), (3 * j.val + 1) by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ _x : Fin (δ + 1), (3 * j + 1)) (ℓ - 1)]
        simp [Finset.mul_sum, mul_assoc]]
      simp_rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum fun x _ ↦ hdist_inl_inr a j x
    rw [hcomm, ← two_mul, show Δ * (δ + 1) * S₁ =
      2 * (Δ * (δ + 1) * ∑ j ∈ Finset.range (ℓ - 1), (3 * j + 1)) by dsimp [S₁]; ring]
    exact Nat.mul_le_mul_left 2 h1
  have hsum_inr_inr : (δ + 1) ^ 2 * S₂ ≤
      ∑ p : Fin (ℓ - 1) × Fin (δ + 1), ∑ q : Fin (ℓ - 1) × Fin (δ + 1),
        G.dist (.inr p) (.inr q) := by
    have hsplit : ∑ p : Fin (ℓ - 1) × Fin (δ + 1), ∑ q : Fin (ℓ - 1) × Fin (δ + 1),
        G.dist (.inr p) (.inr q) =
        ∑ i : Fin (ℓ - 1), ∑ j : Fin (ℓ - 1), ∑ x : Fin (δ + 1), ∑ y : Fin (δ + 1),
          G.dist (.inr (i, x)) (.inr (j, y)) := by
      simp_rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    let f : ℕ → ℕ → ℕ := fun x y ↦ if x < y then (δ + 1) ^ 2 * (3 * (y - x) - 2) else 0
    have hlow : ∀ i j : Fin (ℓ - 1), f i.val j.val + f j.val i.val ≤
        ∑ x : Fin (δ + 1), ∑ y : Fin (δ + 1), G.dist (.inr (i, x)) (.inr (j, y)) := fun i j ↦ by
      dsimp only [f]
      by_cases hij : i.val < j.val
      · have hnot : ¬ j.val < i.val := by omega
        simp only [hij, hnot, ↓reduceIte, add_zero]
        exact (show (δ + 1) ^ 2 * (3 * (j.val - i.val) - 2) =
            ∑ _x : Fin (δ + 1), ∑ _y : Fin (δ + 1), (3 * (j.val - i.val) - 2) by
          simp [sq, mul_assoc]).trans_le (Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun y _ ↦ hdist_inr_inr i j x y hij)
      · by_cases hji : j.val < i.val
        · simp only [hij, hji, ↓reduceIte, zero_add]
          exact (show (δ + 1) ^ 2 * (3 * (i.val - j.val) - 2) =
              ∑ _x : Fin (δ + 1), ∑ _y : Fin (δ + 1), (3 * (i.val - j.val) - 2) by
            simp [sq, mul_assoc]).trans_le (Finset.sum_le_sum fun x _ ↦
              Finset.sum_le_sum fun y _ ↦ by rw [G.dist_comm]; exact hdist_inr_inr j i y x hji)
        · simp [hij, hji]
    have hdiag_sum : (δ + 1) ^ 2 * S₂ =
        ∑ i : Fin (ℓ - 1), ∑ j : Fin (ℓ - 1), (f i.val j.val + f j.val i.val) := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j : Fin (ℓ - 1) ↦ f i.val j.val), ← two_mul]
      have hinner : ∀ j : Fin (ℓ - 1), ∑ i : Fin (ℓ - 1), f i.val j.val =
          (δ + 1) ^ 2 * ∑ i ∈ Finset.range j.val, (3 * (j.val - i) - 2) := fun j ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i j.val) (ℓ - 1)]
        dsimp only [f]; rw [← Finset.sum_filter, Finset.mul_sum]
        rw [show (Finset.range (ℓ - 1)).filter (fun i ↦ i < j.val) = Finset.range j.val by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := j.isLt; omega]
      simp_rw [hinner, ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i ∈ Finset.range j, (3 * (j - i) - 2)) (ℓ - 1)]
      dsimp [S₂]; ring
    rw [hsplit, hdiag_sum]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hlow i j
  have hS_real : Δr * (δr + 1) * (3 * ((ℓ : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1)) +
      (δr + 1) ^ 2 * ((ℓ : ℝ) ^ 3 - 5 * (ℓ : ℝ) ^ 2 + 8 * (ℓ : ℝ) - 4) ≤
      ∑ u : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)),
        ∑ v : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)), (G.dist u v : ℝ) := by
    have hnat_sum : Δ * (δ + 1) * S₁ + (δ + 1) ^ 2 * S₂ ≤
        ∑ u : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)),
          ∑ v : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)), G.dist u v := by
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have := hsum_inl_inr; have := hsum_inr_inr; omega
    have hS₁_r : (S₁ : ℝ) = 3 * ((ℓ : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1) := by
      have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_range_linear_add (ℓ - 1))
      have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by zify [show 1 ≤ ℓ by omega]
      change ((S₁ + (ℓ - 1) : ℕ) : ℝ) = ((3 * (ℓ - 1) ^ 2 : ℕ) : ℝ) at h
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub] at h; linarith
    have hS₂_r : (S₂ : ℝ) = (ℓ : ℝ) ^ 3 - 5 * (ℓ : ℝ) ^ 2 + 8 * (ℓ : ℝ) - 4 := by
      have h := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_range_pairs_add (ℓ - 1))
      change ((S₂ + 5 * ((ℓ - 1) + 1) ^ 2 + 4 : ℕ) : ℝ) =
        ((((ℓ - 1) + 1) ^ 3 + 8 * ((ℓ - 1) + 1) : ℕ) : ℝ) at h
      rw [show (ℓ - 1) + 1 = ℓ by omega] at h; push_cast at h; linarith
    have hcast : ((Δ * (δ + 1) * S₁ + (δ + 1) ^ 2 * S₂ : ℕ) : ℝ) ≤
        ∑ u : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)),
          ∑ v : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)), (G.dist u v : ℝ) := by exact_mod_cast hnat_sum
    push_cast at hcast; rw [hS₁_r, hS₂_r] at hcast; exact hcast
  let a : ℝ := ((δ - 3 : ℕ) : ℝ); let b : ℝ := ((Δ - δ - 1 : ℕ) : ℝ); let c : ℝ := ((ℓ - 2 : ℕ) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hδ_eq : δr = a + 3 := by dsimp only [δr, a]; zify [hδ]; ring
  have hΔ_eq : Δr = a + b + 4 := by
    have h1 : (Δ : ℝ) = ((δ + 1 + (Δ - δ - 1) : ℕ) : ℝ) := by congr 1; omega
    dsimp only [Δr, b]; rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    change δr + 1 + _ = _; linarith
  have hℓ_eq : (ℓ : ℝ) = c + 2 := by dsimp only [c]; zify [hℓ]; ring
  have hnr_eq : nr = (a + b + 4) + (c + 1) * (a + 4) := by
    dsimp only [nr]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ)]
    push_cast; change Δr + ((ℓ : ℝ) - 1) * (δr + 1) = _; rw [hδ_eq, hΔ_eq, hℓ_eq]; ring
  have hN_eq : N = (c + 1) * (a + 4) + a + 3 := by
    dsimp only [N]; rw [hnr_eq, hδ_eq, hΔ_eq]; ring
  have hpoly_pos : 0 < (δr + 1) * (Δr * (δr + 1) * (3 * ((ℓ : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1)) +
      (δr + 1) ^ 2 * ((ℓ : ℝ) ^ 3 - 5 * (ℓ : ℝ) ^ 2 + 8 * (ℓ : ℝ) - 4)) -
      (N * (N - 1) * (nr + 2 * Δr) - 14 * nr * (nr - 1) * (δr + 1)) := by
    rw [show (δr + 1) * (Δr * (δr + 1) * (3 * ((ℓ : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1)) +
        (δr + 1) ^ 2 * ((ℓ : ℝ) ^ 3 - 5 * (ℓ : ℝ) ^ 2 + 8 * (ℓ : ℝ) - 4)) -
        (N * (N - 1) * (nr + 2 * Δr) - 14 * nr * (nr - 1) * (δr + 1)) =
        2592 + 2680 * c + 688 * c ^ 2 + 746 * b + 372 * b * c + 56 * b ^ 2 + 1976 * a +
          1998 * a * c + 504 * a * c ^ 2 + 372 * a * b + 177 * a * b * c + 14 * a * b ^ 2 +
          500 * a ^ 2 + 496 * a ^ 2 * c + 123 * a ^ 2 * c ^ 2 + 46 * a ^ 2 * b +
          21 * a ^ 2 * b * c + 42 * a ^ 3 + 41 * a ^ 3 * c + 10 * a ^ 3 * c ^ 2 by
      rw [hδ_eq, hΔ_eq, hℓ_eq, hnr_eq, hN_eq]; ring]
    positivity
  have hδ1 : 0 < δr + 1 := by linarith
  have hnr_ge : 8 ≤ nr := by rw [hnr_eq]; nlinarith
  have hnr1 : 0 < nr - 1 := by linarith
  have hden_nr : 0 < nr * (nr - 1) := by positivity
  have hmean : G.meanDist = (∑ u : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)),
      ∑ v : Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1)), (G.dist u v : ℝ)) / (nr * (nr - 1)) := by
    rw [SimpleGraph.meanDist_eq_sum_univ_div]
    simp [nr, Fintype.card_sum, Fintype.card_prod]
  have hmul_S := mul_le_mul_of_nonneg_left hS_real hδ1.le
  rw [hmean, lt_div_iff₀ hden_nr]
  have hd : δr + 1 ≠ 0 := hδ1.ne'
  have hnr_ne : nr ≠ 0 := by linarith
  have hnr1_ne : nr - 1 ≠ 0 := hnr1.ne'
  rw [show (N * (N - 1) / (nr * (nr - 1)) * ((nr + 2 * Δr) / (δr + 1)) - 14) * (nr * (nr - 1)) =
      N * (N - 1) * (nr + 2 * Δr) / (δr + 1) - 14 * (nr * (nr - 1)) by field_simp,
    sub_lt_iff_lt_add, div_lt_iff₀ hδ1]
  linarith

/-- Sharpness witness for the maximum-degree mean-distance upper bound when `3 ≤ δ`,
`δ + 1 ≤ Δ`, `Δ + δ + 1 ≤ n`, and `(δ + 1) ∣ (n - Δ)`. -/
theorem theo1_maxDegree_sharpness {n Δ δ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ)
    (hn : Δ + δ + 1 ≤ n) (hdvd : (δ + 1) ∣ (n - Δ)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = δ ∧ G.maxDegree = Δ ∧
      let nr : ℝ := n
      let δr : ℝ := δ
      let Δr : ℝ := Δ
      let N : ℝ := nr - Δr + δr
      N * (N - 1) / (nr * (nr - 1)) * ((nr + 2 * Δr) / (δr + 1)) - 14 < G.meanDist := by
  let q : ℕ := (n - Δ) / (δ + 1)
  have hq_mul : q * (δ + 1) = n - Δ := Nat.div_mul_cancel hdvd
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega : δ + 1 ≤ n - Δ) (by omega)
  let ℓ : ℕ := q + 1; have hℓ : 2 ≤ ℓ := by omega
  have hcard_eq : Fintype.card (Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hℓ1 : ℓ - 1 = q := by omega
    rw [hℓ1, hq_mul]; omega
  let e : (Fin Δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))) ≃ Fin n := Fintype.equivFinOfCardEq hcard_eq
  let G : SimpleGraph (Fin n) := (sharpnessGraph1 Δ δ ℓ).comap e.symm
  let instDec : DecidableRel G.Adj := inferInstance
  let φ : sharpnessGraph1 Δ δ ℓ ≃g G := ⟨e, fun {u v} ↦ by simp [G]⟩
  refine ⟨G, instDec, φ.connected_iff.mp (sharpnessGraph1_connected hδ hΔ hℓ),
    φ.minDegree_eq.symm.trans (sharpnessGraph1_minDegree hδ hΔ hℓ),
    φ.maxDegree_eq.symm.trans (sharpnessGraph1_maxDegree hδ hΔ hℓ), ?_⟩
  intro nr δr Δr N; rw [← φ.meanDist_eq]
  have hgt := sharpnessGraph1_meanDist_gt hδ hΔ hℓ
  have hnr_eq : ((Δ + (ℓ - 1) * (δ + 1) : ℕ) : ℝ) = nr := by
    dsimp only [nr]
    exact_mod_cast (by simpa [Fintype.card_sum, Fintype.card_prod] using hcard_eq :
      Δ + (ℓ - 1) * (δ + 1) = n)
  simpa [nr, δr, Δr, N, hnr_eq] using hgt

end Sharpness

end Papers.arxiv_2011_13970
