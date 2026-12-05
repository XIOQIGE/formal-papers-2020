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

public import PaperLib.Combinatorics.SimpleGraph.WeightedDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Construction for Triangle-Free Mean-Distance Bounds

This module formalizes under standard Lean axioms the triangle-free bipartite chain graph
$G_{n, \Delta, \delta}$ and its asymptotic mean-distance lower bound from `arXiv:2011.13970`.

## Main declarations

* `Papers.arxiv_2011_13970.sharpnessGraph2`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_def`,
  `Papers.arxiv_2011_13970.instDecidableRelSharpnessGraph2Adj`.
* `Papers.arxiv_2011_13970.sharpnessGraph2_cliqueFree_three`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_connected`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_degree_inl_inl`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_degree_inl_inr`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_degree_inr_bounds`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_minDegree`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_maxDegree`,
  `Papers.arxiv_2011_13970.sharpnessGraph2_meanDist_ge`,
  `Papers.arxiv_2011_13970.theo2_triangleFree_sharpness`.

## Source correspondence

Corresponds to Section 5 (sharpness construction `G_{n, Δ, δ}` following Theorem
, lines 824–844) of
`7375_Final_updated.tex`.

## Formalization Notes

In the compiled source construction (`arXiv:2011.13970`, lines 825–839), the boundary case
`Δ = δ` with `ℓ ≥ 2` leaves both `v₁ ∈ G₁` and `u_ℓ ∈ G_ℓ` with degree `δ + 1 > Δ`, so the
maximum degree is `δ + 1` rather than `Δ`. Accordingly, `theo2_triangleFree_sharpness` assumes
the repaired condition `δ + 1 ≤ Δ`.
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

open SimpleGraph

/-! ### Sharpness Graph `G_{n, Δ, δ}` for Triangle-Free Graphs -/

section Sharpness

/-- Bipartite chain graph constructed by attaching `K_{δ, Δ}` to `ℓ - 1` copies of `K_{δ, δ}`
with bridge edges `(0, inr 0) ↔ (0, inl 0)` and `(j, inr 0) ↔ (j + 1, inl 0)`, and with the
internal edge `s(inl 0, inr 0)` deleted in blocks `j` satisfying `j + 1 < ℓ - 1`. -/
def sharpnessGraph2 (Δ δ ℓ : ℕ) :
    SimpleGraph ((Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))) where
  Adj u v := match u, v with
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => True
    | Sum.inl (Sum.inr b), Sum.inr (j, Sum.inl a) => b.val = 0 ∧ j.val = 0 ∧ a.val = 0
    | Sum.inr (j, Sum.inl a), Sum.inl (Sum.inr b) => b.val = 0 ∧ j.val = 0 ∧ a.val = 0
    | Sum.inr (j, Sum.inl a), Sum.inr (k, Sum.inr b) =>
        (j = k ∧ ¬ (j.val + 1 < ℓ - 1 ∧ a.val = 0 ∧ b.val = 0)) ∨
        (k.val + 1 = j.val ∧ a.val = 0 ∧ b.val = 0)
    | Sum.inr (j, Sum.inr b), Sum.inr (k, Sum.inl a) =>
        (j = k ∧ ¬ (j.val + 1 < ℓ - 1 ∧ a.val = 0 ∧ b.val = 0)) ∨
        (j.val + 1 = k.val ∧ b.val = 0 ∧ a.val = 0)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with (a | b) | ⟨j, a | b⟩ <;> rcases v with (c | d) | ⟨k, c | d⟩ <;> try exact h
    · rcases h with ⟨rfl, h⟩ | ⟨h1, h2, h3⟩; exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨h1, h3, h2⟩]
    · rcases h with ⟨rfl, h⟩ | ⟨h1, h2, h3⟩; exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨h1, h3, h2⟩]⟩
  loopless := ⟨by intro u h; rcases u with (a | b) | ⟨j, a | b⟩ <;> exact h⟩

/-- Definitional expansion of `sharpnessGraph2`. -/
theorem sharpnessGraph2_def (Δ δ ℓ : ℕ) :
    sharpnessGraph2 Δ δ ℓ =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _)
          | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => True
          | Sum.inl (Sum.inr b), Sum.inr (j, Sum.inl a) => b.val = 0 ∧ j.val = 0 ∧ a.val = 0
          | Sum.inr (j, Sum.inl a), Sum.inl (Sum.inr b) => b.val = 0 ∧ j.val = 0 ∧ a.val = 0
          | Sum.inr (j, Sum.inl a), Sum.inr (k, Sum.inr b) =>
              (j = k ∧ ¬ (j.val + 1 < ℓ - 1 ∧ a.val = 0 ∧ b.val = 0)) ∨
              (k.val + 1 = j.val ∧ a.val = 0 ∧ b.val = 0)
          | Sum.inr (j, Sum.inr b), Sum.inr (k, Sum.inl a) =>
              (j = k ∧ ¬ (j.val + 1 < ℓ - 1 ∧ a.val = 0 ∧ b.val = 0)) ∨
              (j.val + 1 = k.val ∧ b.val = 0 ∧ a.val = 0)
          | _, _ => False
        symm := (sharpnessGraph2 Δ δ ℓ).symm
        loopless := (sharpnessGraph2 Δ δ ℓ).loopless } := rfl

@[simp, grind =] theorem sharpnessGraph2_adj_inl_inl_inl_inr {Δ δ ℓ : ℕ}
    (a : Fin δ) (b : Fin Δ) :
    (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inl a)) (.inl (.inr b)) ↔ True := Iff.rfl

@[simp, grind =] theorem sharpnessGraph2_adj_inl_inr_inl_inl {Δ δ ℓ : ℕ}
    (b : Fin Δ) (a : Fin δ) :
    (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inr b)) (.inl (.inl a)) ↔ True := Iff.rfl

@[simp, grind =] theorem sharpnessGraph2_adj_inl_inr_inr_inl {Δ δ ℓ : ℕ}
    (b : Fin Δ) (j : Fin (ℓ - 1)) (a : Fin δ) :
    (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inr b)) (.inr (j, .inl a)) ↔
      b.val = 0 ∧ j.val = 0 ∧ a.val = 0 := Iff.rfl

@[simp, grind =] theorem sharpnessGraph2_adj_inr_inl_inl_inr {Δ δ ℓ : ℕ}
    (j : Fin (ℓ - 1)) (a : Fin δ) (b : Fin Δ) :
    (sharpnessGraph2 Δ δ ℓ).Adj (.inr (j, .inl a)) (.inl (.inr b)) ↔
      b.val = 0 ∧ j.val = 0 ∧ a.val = 0 := Iff.rfl

@[simp, grind =] theorem sharpnessGraph2_adj_inr_inl_inr_inr {Δ δ ℓ : ℕ}
    (j k : Fin (ℓ - 1)) (a b : Fin δ) :
    (sharpnessGraph2 Δ δ ℓ).Adj (.inr (j, .inl a)) (.inr (k, .inr b)) ↔
      (j = k ∧ ¬ (j.val + 1 < ℓ - 1 ∧ a.val = 0 ∧ b.val = 0)) ∨
      (k.val + 1 = j.val ∧ a.val = 0 ∧ b.val = 0) := Iff.rfl

@[simp, grind =] theorem sharpnessGraph2_adj_inr_inr_inr_inl {Δ δ ℓ : ℕ}
    (j k : Fin (ℓ - 1)) (b a : Fin δ) :
    (sharpnessGraph2 Δ δ ℓ).Adj (.inr (j, .inr b)) (.inr (k, .inl a)) ↔
      (j = k ∧ ¬ (j.val + 1 < ℓ - 1 ∧ a.val = 0 ∧ b.val = 0)) ∨
      (j.val + 1 = k.val ∧ b.val = 0 ∧ a.val = 0) := Iff.rfl

@[simp] theorem not_sharpnessGraph2_adj_inl_inl_inl_inl {Δ δ ℓ : ℕ} (a₁ a₂ : Fin δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inl a₁)) (.inl (.inl a₂)) := fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inl_inr_inl_inr {Δ δ ℓ : ℕ} (b₁ b₂ : Fin Δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inr b₁)) (.inl (.inr b₂)) := fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inl_inl_inr {Δ δ ℓ : ℕ}
    (a : Fin δ) (p : Fin (ℓ - 1) × (Fin δ ⊕ Fin δ)) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inl a)) (.inr p) := by
  rcases p with ⟨j, c | d⟩ <;> exact fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inr_inl_inl {Δ δ ℓ : ℕ}
    (p : Fin (ℓ - 1) × (Fin δ ⊕ Fin δ)) (a : Fin δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inr p) (.inl (.inl a)) := by
  rcases p with ⟨j, c | d⟩ <;> exact fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inl_inr_inr_inr {Δ δ ℓ : ℕ}
    (b : Fin Δ) (j : Fin (ℓ - 1)) (c : Fin δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inl (.inr b)) (.inr (j, .inr c)) := fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inr_inr_inl_inr {Δ δ ℓ : ℕ}
    (j : Fin (ℓ - 1)) (c : Fin δ) (b : Fin Δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inr (j, .inr c)) (.inl (.inr b)) := fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inr_inl_inr_inl {Δ δ ℓ : ℕ}
    (j k : Fin (ℓ - 1)) (a₁ a₂ : Fin δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inr (j, .inl a₁)) (.inr (k, .inl a₂)) := fun h ↦ h

@[simp] theorem not_sharpnessGraph2_adj_inr_inr_inr_inr {Δ δ ℓ : ℕ}
    (j k : Fin (ℓ - 1)) (b₁ b₂ : Fin δ) :
    ¬ (sharpnessGraph2 Δ δ ℓ).Adj (.inr (j, .inr b₁)) (.inr (k, .inr b₂)) := fun h ↦ h

/-- Decidable adjacency instance for `sharpnessGraph2`. -/
instance instDecidableRelSharpnessGraph2Adj (Δ δ ℓ : ℕ) :
    DecidableRel (sharpnessGraph2 Δ δ ℓ).Adj := fun u v ↦ by
  dsimp only [sharpnessGraph2]
  rcases u with (a | b) | ⟨j, a | b⟩ <;> rcases v with (c | d) | ⟨k, c | d⟩ <;> exact inferInstance

/-- `sharpnessGraph2 Δ δ ℓ` is bipartite and hence triangle-free for all parameters `Δ, δ, ℓ`. -/
theorem sharpnessGraph2_cliqueFree_three (Δ δ ℓ : ℕ) :
    (sharpnessGraph2 Δ δ ℓ).CliqueFree 3 := by
  let col : ((Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))) → Bool
    | Sum.inl (Sum.inl _) | Sum.inr (_, Sum.inl _) => false
    | Sum.inl (Sum.inr _) | Sum.inr (_, Sum.inr _) => true
  have hcol : ∀ u v, (sharpnessGraph2 Δ δ ℓ).Adj u v → col u ≠ col v := fun u v hadj ↦ by
    rcases u with (a | b) | ⟨j, a | b⟩ <;> rcases v with (c | d) | ⟨k, c | d⟩ <;>
      first | exact False.elim hadj | (dsimp [col]; decide)
  intro s hs; obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have := hcol u v (hs.isClique (by simp) (by simp) huv)
  have := hcol u w (hs.isClique (by simp) (by simp) huw)
  have := hcol v w (hs.isClique (by simp) (by simp) hvw)
  cases hu : col u <;> cases hv : col v <;> cases hw : col w <;> simp_all

/-- `sharpnessGraph2 Δ δ ℓ` is connected whenever `3 ≤ δ` and `1 ≤ Δ`. -/
theorem sharpnessGraph2_connected {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : 1 ≤ Δ) :
    (sharpnessGraph2 Δ δ ℓ).Connected := by
  let G := sharpnessGraph2 Δ δ ℓ
  let v0 : (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ)) := Sum.inl (Sum.inr ⟨0, by omega⟩)
  let z0 : Fin δ := ⟨0, by omega⟩; let z1 : Fin δ := ⟨1, by omega⟩
  have hblock0 : ∀ x : Fin δ ⊕ Fin Δ, G.Reachable (Sum.inl x) v0 := fun x ↦ by
    rcases x with a | b
    · exact Adj.reachable (show G.Adj (Sum.inl (Sum.inl a)) v0 from trivial)
    · exact (Adj.reachable (show G.Adj (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl z0)) from
        trivial)).trans (Adj.reachable (show G.Adj (Sum.inl (Sum.inl z0)) v0 from trivial))
  have hblock_in : ∀ (j : Fin (ℓ - 1)) (x : Fin δ ⊕ Fin δ),
      G.Reachable (Sum.inr (j, x)) (Sum.inr (j, Sum.inl z0)) := fun j x ↦ by
    have h1 : G.Adj (Sum.inr (j, Sum.inl z1)) (Sum.inr (j, Sum.inr z1)) :=
      Or.inl ⟨rfl, by simp [z1]⟩
    have h2 : G.Adj (Sum.inr (j, Sum.inr z1)) (Sum.inr (j, Sum.inl z0)) :=
      Or.inl ⟨rfl, by simp [z1]⟩
    rcases x with a | b
    · exact (Adj.reachable (Or.inl ⟨rfl, by simp [z1]⟩ :
        G.Adj (Sum.inr (j, Sum.inl a)) (Sum.inr (j, Sum.inr z1)))).trans h2.reachable
    · by_cases hb : b.val = 0
      · exact (Adj.reachable (Or.inl ⟨rfl, by simp [z1]⟩ :
          G.Adj (Sum.inr (j, Sum.inr b)) (Sum.inr (j, Sum.inl z1)))).trans
          (h1.reachable.trans h2.reachable)
      · exact Adj.reachable (Or.inl ⟨rfl, by simp [hb]⟩)
  have hchain : ∀ k (hk : k < ℓ - 1), G.Reachable (Sum.inr (⟨k, hk⟩, Sum.inl z0)) v0 := by
    intro k; induction k with
    | zero => intro hk; exact Adj.reachable ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      intro hk; exact (Adj.reachable (Or.inr ⟨rfl, rfl, rfl⟩ :
        G.Adj (Sum.inr (⟨k + 1, hk⟩, Sum.inl z0)) (Sum.inr (⟨k, by omega⟩, Sum.inr z0)))).trans
        ((hblock_in ⟨k, by omega⟩ (Sum.inr z0)).trans (ih (by omega)))
  have : Nonempty ((Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))) := ⟨v0⟩
  exact ⟨fun u v ↦ by
    have hto : ∀ w, G.Reachable w v0 := fun w ↦ by
      rcases w with x | ⟨j, x⟩; exacts [hblock0 x, (hblock_in j x).trans (hchain j.val j.isLt)]
    exact (hto u).trans (hto v).symm⟩

/-- Degree of a `Fin δ`-side vertex in `G₁` of `sharpnessGraph2 Δ δ ℓ` equals `Δ`. -/
theorem sharpnessGraph2_degree_inl_inl {Δ δ ℓ : ℕ} (a : Fin δ) :
    (sharpnessGraph2 Δ δ ℓ).degree (Sum.inl (Sum.inl a)) = Δ := by
  let G := sharpnessGraph2 Δ δ ℓ
  let V := (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inl (Sum.inl a)) =
      Finset.univ.image (fun b : Fin Δ ↦ (Sum.inl (Sum.inr b) : V)) by
    ext w; simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rcases w with (a' | b') | ⟨k, a' | b'⟩ <;> simp [G, sharpnessGraph2],
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]

/-- Degree of a `Fin Δ`-side vertex `b` in `G₁` of `sharpnessGraph2 Δ δ ℓ` equals `δ + 1`
when `b.val = 0` and `δ` otherwise (assuming `1 ≤ δ` and `2 ≤ ℓ`). -/
theorem sharpnessGraph2_degree_inl_inr {Δ δ ℓ : ℕ} (hδ : 1 ≤ δ) (hℓ : 2 ≤ ℓ) (b : Fin Δ) :
    (sharpnessGraph2 Δ δ ℓ).degree (Sum.inl (Sum.inr b)) =
      δ + if b.val = 0 then 1 else 0 := by
  let G := sharpnessGraph2 Δ δ ℓ
  let V := (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))
  rw [← G.card_neighborFinset_eq_degree]
  let A : Finset V := Finset.univ.image (fun a : Fin δ ↦ (Sum.inl (Sum.inl a) : V))
  have hA : A.card = δ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]
  by_cases hb : b.val = 0
  · let z : V := Sum.inr (⟨0, by omega⟩, Sum.inl ⟨0, by omega⟩)
    rw [show G.neighborFinset (Sum.inl (Sum.inr b)) = insert z A by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, A, z]
      rcases w with (a' | b') | ⟨k, a' | c'⟩ <;>
        simp [G, sharpnessGraph2, hb, Fin.ext_iff],
      Finset.card_insert_of_notMem (by simp [A, z]), hA]; simp [hb]
  · rw [show G.neighborFinset (Sum.inl (Sum.inr b)) = A by
      ext w; simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, A]
      rcases w with (a' | b') | ⟨k, a' | c'⟩ <;> simp [G, sharpnessGraph2, hb], hA]; simp [hb]

/-- Every vertex in the `K_{δ, δ}` chain blocks `G₂, ..., G_ℓ` has degree `δ` or `δ + 1`
when `3 ≤ δ`, `1 ≤ Δ`, and `2 ≤ ℓ`. -/
theorem sharpnessGraph2_degree_inr_bounds {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : 1 ≤ Δ) (hℓ : 2 ≤ ℓ)
    (j : Fin (ℓ - 1)) (x : Fin δ ⊕ Fin δ) :
    δ ≤ (sharpnessGraph2 Δ δ ℓ).degree (Sum.inr (j, x)) ∧
      (sharpnessGraph2 Δ δ ℓ).degree (Sum.inr (j, x)) ≤ δ + 1 := by
  let G := sharpnessGraph2 Δ δ ℓ
  let V := (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))
  have hdeg_bounds : ∀ (S : Finset V) (extra : V) (f : Fin δ → V), Function.Injective f →
      S ⊆ insert extra (Finset.univ.image f) → (∀ c : Fin δ, c.val ≠ 0 → f c ∈ S) →
      (∃ c : Fin δ, f c ∈ S ∧ c.val = 0) ∨ (extra ∈ S ∧ ∀ c : Fin δ, c.val ≠ 0 → f c ≠ extra) →
      δ ≤ S.card ∧ S.card ≤ δ + 1 := fun S extra f hfinj hsub hnz hcov ↦ by
    refine ⟨?_, (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]))⟩
    rcases hcov with ⟨c0, hc0, hc0z⟩ | ⟨hw₀, hne⟩
    · simpa [Finset.card_image_of_injective _ hfinj] using
        Finset.card_le_card (s := Finset.univ.image f) fun w hw ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hw; by_cases hcz : c.val = 0
        · exact (Fin.ext (hcz.trans hc0z.symm)) ▸ hc0
        · exact hnz c hcz
    · let rest : Finset V := (Finset.univ.erase ⟨0, by omega⟩).image f
      have hnmem : extra ∉ rest := by
        simp only [rest, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        rintro ⟨c, hc0, rfl⟩; exact hne c (fun h ↦ hc0 (Fin.ext h)) rfl
      have hcard : (insert extra rest).card = δ := by
        rw [Finset.card_insert_of_notMem hnmem, Finset.card_image_of_injective _ hfinj,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      exact hcard ▸ Finset.card_le_card fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hrest' <;> [exact hw₀;
          (obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hrest'
           exact hnz c (fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)))]
  rw [← G.card_neighborFinset_eq_degree]; rcases x with a | b
  · let f : Fin δ → V := fun c ↦ Sum.inr (j, Sum.inr c)
    let leftV : V := if hj0 : j.val = 0 then Sum.inl (Sum.inr ⟨0, by omega⟩)
      else Sum.inr (⟨j.val - 1, by omega⟩, Sum.inr ⟨0, by omega⟩)
    refine hdeg_bounds _ leftV f (fun _ _ h ↦ by cases h; rfl) (fun v hv ↦ ?_)
      (fun c hc0 ↦ by rw [mem_neighborFinset]; exact Or.inl ⟨rfl, by simp [hc0]⟩) ?_
    · rw [mem_neighborFinset] at hv
      rcases v with (a' | b') | ⟨k, a' | b'⟩ <;> try exact False.elim hv
      · obtain ⟨hb0, hj0, _⟩ := hv
        rw [show leftV = Sum.inl (Sum.inr b') by
          simp only [leftV, hj0, ↓reduceDIte]; congr 2; exact Fin.ext hb0.symm]
        exact Finset.mem_insert_self _ _
      · rcases hv with ⟨rfl, _⟩ | ⟨hk1, _, hb0⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩)
        · rw [show leftV = Sum.inr (k, Sum.inr b') by
            simp only [leftV, show j.val ≠ 0 by omega, ↓reduceDIte, (Fin.ext
              (Nat.sub_eq_of_eq_add hk1.symm) : (⟨j.val - 1, by omega⟩ : Fin (ℓ - 1)) = k),
              (Fin.ext hb0.symm : (⟨0, by omega⟩ : Fin δ) = b')]]
          exact Finset.mem_insert_self _ _
    · by_cases ha0 : a.val = 0 ∧ j.val + 1 < ℓ - 1
      · refine Or.inr ⟨?_, fun c hc0 hce ↦ ?_⟩
        · rw [mem_neighborFinset]
          by_cases hj0 : j.val = 0 <;> simp only [leftV, hj0, ↓reduceDIte]
          exacts [⟨rfl, hj0, ha0.1⟩, Or.inr ⟨show j.val - 1 + 1 = j.val by omega, ha0.1, rfl⟩]
        · by_cases hj0 : j.val = 0 <;> simp only [leftV, hj0, ↓reduceDIte] at hce
          · cases hce
          · injection hce with hce'; simp [Prod.ext_iff, Fin.ext_iff] at hce'; omega
      · exact Or.inl ⟨⟨0, by omega⟩, by simp [mem_neighborFinset, f]; tauto, rfl⟩
  · let f : Fin δ → V := fun a ↦ Sum.inr (j, Sum.inl a)
    let nextV : V := if h : j.val + 1 < ℓ - 1 then Sum.inr (⟨j.val + 1, h⟩, Sum.inl ⟨0, by omega⟩)
      else f ⟨0, by omega⟩
    refine hdeg_bounds _ nextV f (fun _ _ h ↦ by cases h; rfl) (fun v hv ↦ ?_)
      (fun a ha0 ↦ by rw [mem_neighborFinset]; exact Or.inl ⟨rfl, by simp [ha0]⟩) ?_
    · rw [mem_neighborFinset] at hv
      rcases v with (a' | b') | ⟨k, a' | b'⟩ <;> try exact False.elim hv
      rcases hv with ⟨rfl, _⟩ | ⟨hj1, _, ha0⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩)
      · rw [show nextV = Sum.inr (k, Sum.inl a') by
          simp only [nextV, show j.val + 1 < ℓ - 1 by omega, ↓reduceDIte,
            (Fin.ext hj1 : (⟨j.val + 1, by omega⟩ : Fin (ℓ - 1)) = k),
            (Fin.ext ha0.symm : (⟨0, by omega⟩ : Fin δ) = a')]]
        exact Finset.mem_insert_self _ _
    · by_cases hb0 : b.val = 0 ∧ j.val + 1 < ℓ - 1
      · refine Or.inr ⟨?_, fun a _ hae ↦ ?_⟩
        · rw [mem_neighborFinset]; simp only [nextV, hb0.2, ↓reduceDIte]
          exact Or.inr ⟨rfl, hb0.1, rfl⟩
        · simp only [f, nextV, hb0.2, ↓reduceDIte] at hae
          injection hae with hae'; simp [Prod.ext_iff, Fin.ext_iff] at hae'
      · exact Or.inl ⟨⟨0, by omega⟩, by simp [mem_neighborFinset, f]; tauto, rfl⟩

/-- Minimum degree of `sharpnessGraph2 Δ δ ℓ` equals `δ` when `3 ≤ δ`, `δ + 1 ≤ Δ`, `2 ≤ ℓ`. -/
theorem sharpnessGraph2_minDegree {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph2 Δ δ ℓ).minDegree = δ := by
  let G := sharpnessGraph2 Δ δ ℓ
  let V := (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))
  have : Nonempty V := ⟨Sum.inl (Sum.inl ⟨0, by omega⟩)⟩
  have h1 : 1 ≤ δ := by omega
  have hΔ1 : 1 ≤ Δ := by omega
  refine le_antisymm (by simpa [G, sharpnessGraph2_degree_inl_inr h1 hℓ] using
      G.minDegree_le_degree (Sum.inl (Sum.inr ⟨1, by omega⟩)))
    (le_minDegree_of_forall_le_degree G δ fun v ↦ by
      rcases v with (a | b) | ⟨j, x⟩
      · rw [sharpnessGraph2_degree_inl_inl]; omega
      · rw [sharpnessGraph2_degree_inl_inr h1 hℓ]; omega
      · exact (sharpnessGraph2_degree_inr_bounds hδ hΔ1 hℓ j x).1)

/-- Maximum degree of `sharpnessGraph2 Δ δ ℓ` equals `Δ` when `3 ≤ δ`, `δ + 1 ≤ Δ`, `2 ≤ ℓ`. -/
theorem sharpnessGraph2_maxDegree {Δ δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph2 Δ δ ℓ).maxDegree = Δ := by
  let G := sharpnessGraph2 Δ δ ℓ
  have h1 : 1 ≤ δ := by omega
  have hΔ1 : 1 ≤ Δ := by omega
  exact le_antisymm (maxDegree_le_of_forall_degree_le G Δ fun v ↦ by
      rcases v with (a | b) | ⟨j, x⟩
      · rw [sharpnessGraph2_degree_inl_inl]
      · rw [sharpnessGraph2_degree_inl_inr h1 hℓ]; split_ifs <;> omega
      · exact (sharpnessGraph2_degree_inr_bounds hδ hΔ1 hℓ j x).2.trans (by omega))
    (by simpa [G, sharpnessGraph2_degree_inl_inl] using
      G.degree_le_maxDegree (Sum.inl (Sum.inl ⟨0, by omega⟩)))

private def sharpness2Pot (Δ δ ℓ : ℕ) :
    ((Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (j, x) =>
      if j.val + 1 < ℓ - 1 then
        match x with
        | Sum.inl a => if a.val = 0 then 4 * j.val + 1 else 4 * j.val + 3
        | Sum.inr b => if b.val = 0 then 4 * j.val + 4 else 4 * j.val + 2
      else 4 * (ℓ - 2) + 1

private lemma sharpness2Pot_lip {Δ δ ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {u v : (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))}
    (huv : (sharpnessGraph2 Δ δ ℓ).Adj u v) :
    Nat.dist (sharpness2Pot Δ δ ℓ u) (sharpness2Pot Δ δ ℓ v) ≤ 1 := by
  rcases u with (a | b) | ⟨j, a | b⟩ <;> rcases v with (c | d) | ⟨k, c | d⟩ <;>
    try exact False.elim huv
  · simp [sharpness2Pot, Nat.dist]
  · simp [sharpness2Pot, Nat.dist]
  · obtain ⟨_, _, _⟩ := huv; dsimp [sharpness2Pot]; split_ifs <;> (unfold Nat.dist; omega)
  · obtain ⟨_, _, _⟩ := huv; dsimp [sharpness2Pot]; split_ifs <;> (unfold Nat.dist; omega)
  · rcases huv with ⟨rfl, hj⟩ | ⟨hk1, ha0, hd0⟩
    · dsimp [sharpness2Pot]; split_ifs with hj' ha hd <;>
        first | exact (hj ⟨hj', ha, hd⟩).elim | (unfold Nat.dist; omega)
    · have := j.isLt; have := k.isLt; dsimp [sharpness2Pot]
      simp only [show k.val + 1 < ℓ - 1 by omega, ↓reduceIte, hd0]
      split_ifs <;> (unfold Nat.dist; omega)
  · rcases huv with ⟨rfl, hj⟩ | ⟨hj1, hb0, hc0⟩
    · dsimp [sharpness2Pot]; split_ifs with hj' hb hc <;>
        first | exact (hj ⟨hj', hc, hb⟩).elim | (unfold Nat.dist; omega)
    · have := j.isLt; have := k.isLt; dsimp [sharpness2Pot]
      simp only [show j.val + 1 < ℓ - 1 by omega, ↓reduceIte, hb0]
      split_ifs <;> (unfold Nat.dist; omega)

private lemma sharpness2Pot_le_dist {Δ δ ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {u v : (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))}
    (hconn : (sharpnessGraph2 Δ δ ℓ).Connected) :
    Nat.dist (sharpness2Pot Δ δ ℓ u) (sharpness2Pot Δ δ ℓ v) ≤
      (sharpnessGraph2 Δ δ ℓ).dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v; rw [← hp]; clear hp; induction p with
  | nil => simp [Nat.dist]
  | @cons a b c hab q ih =>
    have := sharpness2Pot_lip hℓ hab; rw [Walk.length_cons]; unfold Nat.dist at *; omega

private lemma sharpness2Pot_bounds {Δ δ ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (j : Fin (ℓ - 1)) (x : Fin δ ⊕ Fin δ) :
    4 * j.val + 1 ≤ sharpness2Pot Δ δ ℓ (Sum.inr (j, x)) ∧
      sharpness2Pot Δ δ ℓ (Sum.inr (j, x)) ≤ 4 * j.val + 4 := by
  dsimp only [sharpness2Pot]; split_ifs with hj
  · rcases x with a | b <;> dsimp <;> split_ifs <;> omega
  · have : j.val = ℓ - 2 := (by omega); rw [this]; exact ⟨by omega, by omega⟩

private lemma sharpness2_sum_cross_blocks_real (r : ℕ) :
    (∑ j : Fin r, (4 * (j.val : ℝ) + 1)) = 2 * (r : ℝ) ^ 2 - (r : ℝ) ∧
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i.val < j.val),
        (4 * ((j.val : ℝ) - (i.val : ℝ)) - 3)) =
        (r : ℝ) * ((r : ℝ) - 1) * (4 * (r : ℝ) - 5) / 6 := by
  have h1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, (4 * (j : ℝ) + 1) = 2 * (n : ℝ) ^ 2 - (n : ℝ) := fun n ↦
    by induction n with | zero => simp | succ m h => rw [Finset.sum_range_succ, h]; push_cast; ring
  have hid : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := fun n ↦ by
    induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).filter (fun j ↦ i < j),
      (4 * ((j : ℝ) - (i : ℝ)) - 3) = (n : ℝ) * ((n : ℝ) - 1) * (4 * (n : ℝ) - 5) / 6 := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.filter_eq_empty_iff.mpr fun j hj ↦ by
          rw [Finset.mem_range] at hj; omega, Finset.sum_empty, add_zero,
        show ∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range (m + 1)).filter (fun j ↦ i < j),
            (4 * ((j : ℝ) - (i : ℝ)) - 3) = (∑ i ∈ Finset.range m, ∑ j ∈ (Finset.range m).filter
              (fun j ↦ i < j), (4 * ((j : ℝ) - (i : ℝ)) - 3)) +
            ∑ i ∈ Finset.range m, (4 * ((m : ℝ) - (i : ℝ)) - 3) by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi; rw [show (Finset.range (m + 1)).filter (fun j ↦ i < j) =
            insert m ((Finset.range m).filter (fun j ↦ i < j)) by ext j; simp only
            [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), add_comm], ih,
        show ∑ i ∈ Finset.range m, (4 * ((m : ℝ) - (i : ℝ)) - 3) = 2 * (m : ℝ) ^ 2 - (m : ℝ) by
          rw [show ∑ i ∈ Finset.range m, (4 * ((m : ℝ) - (i : ℝ)) - 3) =
              (∑ _i ∈ Finset.range m, (4 * (m : ℝ) - 3)) - 4 * ∑ i ∈ Finset.range m, (i : ℝ) by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
              by ring, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hid m]; ring]
      push_cast; ring
  refine ⟨by rw [Fin.sum_univ_eq_sum_range (fun j ↦ 4 * (j : ℝ) + 1) r, h1 r], ?_⟩
  rw [← h2 r]; refine (Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.univ.filter
    (fun j : Fin r ↦ i < j.val), (4 * ((j.val : ℝ) - (i : ℝ)) - 3)) r).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp
        (Finset.mem_filter.mp hj).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hj).2⟩, rfl⟩) (fun _ _ ↦ rfl))

private lemma sharpness2_poly_nonneg {δ Δ ℓ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    let n : ℝ := (Δ : ℝ) + (δ : ℝ) + ((ℓ : ℝ) - 1) * (2 * (δ : ℝ))
    let N : ℝ := n - (Δ : ℝ) + (δ : ℝ); let r : ℝ := (ℓ : ℝ) - 1
    let W_low : ℝ := (Δ + δ : ℝ) * (2 * (δ : ℝ)) * (2 * r ^ 2 - r) +
      4 * (δ : ℝ) ^ 2 * (r * (r - 1) * (4 * r - 5) / 6)
    N * (N - 1) * (n + 2 * (Δ : ℝ)) ≤ 3 * (δ : ℝ) * W_low + 12 * (δ : ℝ) * n * (n - 1) := by
  intro n N r W_low
  let s : ℝ := ((δ - 3 : ℕ) : ℝ); let t : ℝ := ((Δ - (δ + 1) : ℕ) : ℝ)
  let m : ℝ := ((ℓ - 2 : ℕ) : ℝ)
  have hδ' : (δ : ℝ) = s + 3 := by dsimp [s]; rw [Nat.cast_sub hδ]; push_cast; ring
  have hΔ' : (Δ : ℝ) = s + t + 4 := by
    dsimp [s, t]; rw [Nat.cast_sub hδ, Nat.cast_sub hΔ]; push_cast; ring
  have hℓ' : (ℓ : ℝ) = m + 2 := by dsimp [m]; rw [Nat.cast_sub hℓ]; push_cast; ring
  have hid : 3 * (δ : ℝ) * W_low + 12 * (δ : ℝ) * n * (n - 1) - N * (N - 1) * (n + 2 * (Δ : ℝ)) =
      3222 + 2790 * m + 630 * m ^ 2 + 558 * t + 180 * t * m + 36 * t ^ 2 + 3108 * s +
        2736 * s * m + 618 * s * m ^ 2 + 348 * s * t + 114 * s * t * m + 12 * s * t ^ 2 +
        1002 * s ^ 2 + 896 * s ^ 2 * m + 202 * s ^ 2 * m ^ 2 + 54 * s ^ 2 * t +
        18 * s ^ 2 * t * m + 108 * s ^ 3 + 98 * s ^ 3 * m + 22 * s ^ 3 * m ^ 2 := by
    simp only [W_low, n, N, r, hδ', hΔ', hℓ']; ring
  have hnn : 0 ≤ 3 * (δ : ℝ) * W_low + 12 * (δ : ℝ) * n * (n - 1) -
      N * (N - 1) * (n + 2 * (Δ : ℝ)) := by rw [hid]; positivity
  linarith

/-- Lower bound on the mean distance of `sharpnessGraph2 Δ δ ℓ` when `3 ≤ δ`, `δ + 1 ≤ Δ`, and
`2 ≤ ℓ`. -/
theorem sharpnessGraph2_meanDist_ge {Δ δ ℓ : ℕ}
    (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ) (hℓ : 2 ≤ ℓ) :
    let n : ℝ := (Δ : ℝ) + (δ : ℝ) + ((ℓ : ℝ) - 1) * (2 * (δ : ℝ))
    let N : ℝ := n - (Δ : ℝ) + (δ : ℝ)
    (2 / 3) * (N * (N - 1) / (n * (n - 1))) * ((n + 2 * (Δ : ℝ)) / (δ : ℝ)) - 8 ≤
      (sharpnessGraph2 Δ δ ℓ).meanDist := by
  intro n N; let G := sharpnessGraph2 Δ δ ℓ
  have hconn : G.Connected := sharpnessGraph2_connected hδ (by omega)
  let V := (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))
  have hcard_r : (Fintype.card V : ℝ) = n := by
    rw [show Fintype.card V = Δ + δ + (ℓ - 1) * (2 * δ) by
      simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring, Nat.cast_add,
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast; ring
  let d0j (j : Fin (ℓ - 1)) : ℝ :=
    ∑ u : Fin δ ⊕ Fin Δ, ∑ v : Fin δ ⊕ Fin δ, (G.dist (Sum.inl u) (Sum.inr (j, v)) : ℝ)
  let dij (i j : Fin (ℓ - 1)) : ℝ :=
    ∑ u : Fin δ ⊕ Fin δ, ∑ v : Fin δ ⊕ Fin δ, (G.dist (Sum.inr (i, u)) (Sum.inr (j, v)) : ℝ)
  have hsum_full : 2 * ((∑ j : Fin (ℓ - 1), d0j j) +
      ∑ i : Fin (ℓ - 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ - 1) ↦ i.val < j.val),
        dij i j) ≤ ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
    have hcij : ∀ i j, dij i j = dij j i := fun i j ↦ by
      dsimp [dij]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [G.dist_comm]
    have hij_split : 2 * ∑ i : Fin (ℓ - 1), ∑ j ∈ Finset.univ.filter
        (fun j : Fin (ℓ - 1) ↦ i.val < j.val), dij i j ≤ ∑ i, ∑ j, dij i j := by
      have h12 : 2 * ∑ i : Fin (ℓ - 1), ∑ j ∈ Finset.univ.filter
          (fun j : Fin (ℓ - 1) ↦ i.val < j.val), dij i j =
          (∑ i, ∑ j, if i.val < j.val then dij i j else 0) +
          ∑ i, ∑ j, if j.val < i.val then dij i j else 0 := by
        rw [two_mul]; congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [exact (hcij j i).symm; rfl]
      rw [h12, ← Finset.sum_add_distrib]
      conv_lhs => arg 2; ext i; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hnn : 0 ≤ dij i j := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Nat.cast_nonneg _
      split_ifs <;> first | omega | (rw [add_zero]; done) | (rw [zero_add]; done) |
        (rw [add_zero]; exact hnn)
    dsimp only [V]; rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type (α₁ := Fin δ ⊕ Fin Δ) (α₂ := Fin (ℓ - 1) × (Fin δ ⊕ Fin δ)),
      Finset.sum_add_distrib, Fintype.sum_prod_type]
    rw [show (∑ u : Fin δ ⊕ Fin Δ, ∑ j : Fin (ℓ - 1), ∑ v : Fin δ ⊕ Fin δ,
          (G.dist (Sum.inl u) (Sum.inr (j, v)) : ℝ)) = ∑ j, d0j j from Finset.sum_comm,
      Finset.sum_congr rfl (fun j _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [G.dist_comm] :
        ∀ j ∈ Finset.univ, ∑ u : Fin δ ⊕ Fin δ, ∑ v : Fin δ ⊕ Fin Δ,
          (G.dist (Sum.inr (j, u)) (Sum.inl v) : ℝ) = d0j j),
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_comm :
        ∑ u : Fin δ ⊕ Fin δ, ∑ j : Fin (ℓ - 1), ∑ v : Fin δ ⊕ Fin δ,
          (G.dist (Sum.inr (_, u)) (Sum.inr (j, v)) : ℝ) = _)]
    linarith [hij_split, show 0 ≤ ∑ u : Fin δ ⊕ Fin Δ, ∑ v : Fin δ ⊕ Fin Δ,
      (G.dist (Sum.inl u) (Sum.inl v) : ℝ) from
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _]
  have hd0j_ge : ∀ j : Fin (ℓ - 1), (Δ + δ : ℝ) * (2 * (δ : ℝ)) * (4 * (j.val : ℝ) + 1) ≤ d0j j :=
    fun j ↦ (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul]; push_cast; ring : _ =
        ∑ _x : Fin δ ⊕ Fin Δ, ∑ _y : Fin δ ⊕ Fin δ, (4 * (j.val : ℝ) + 1))).trans
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        have hpot := sharpness2Pot_le_dist (Δ := Δ) (δ := δ) (ℓ := ℓ) hℓ
          (u := Sum.inl x) (v := Sum.inr (j, y)) hconn
        have := (sharpness2Pot_bounds (Δ := Δ) (δ := δ) (ℓ := ℓ) hℓ j y).1
        rw [show sharpness2Pot Δ δ ℓ (Sum.inl x) = 0 from rfl, Nat.dist_zero_left] at hpot
        dsimp [G]; exact_mod_cast (by omega : 4 * j.val + 1 ≤ _))
  have hdij_ge : ∀ i j : Fin (ℓ - 1), i.val < j.val →
      4 * (δ : ℝ) ^ 2 * (4 * ((j.val : ℝ) - (i.val : ℝ)) - 3) ≤ dij i j := fun i j _ ↦
    (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring : _ =
        ∑ _x : Fin δ ⊕ Fin δ, ∑ _y : Fin δ ⊕ Fin δ, (4 * ((j.val : ℝ) - (i.val : ℝ)) - 3))).trans
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        have hpot := sharpness2Pot_le_dist (Δ := Δ) (δ := δ) (ℓ := ℓ) hℓ
          (u := Sum.inr (i, x)) (v := Sum.inr (j, y)) hconn
        have := sharpness2Pot_bounds (Δ := Δ) (δ := δ) (ℓ := ℓ) hℓ i x
        have := sharpness2Pot_bounds (Δ := Δ) (δ := δ) (ℓ := ℓ) hℓ j y; unfold Nat.dist at hpot
        linarith [show 4 * (j.val : ℝ) + 1 ≤ (G.dist (Sum.inr (i, x)) (Sum.inr (j, y)) : ℝ) +
          (4 * (i.val : ℝ) + 4) by exact_mod_cast (by dsimp [G]; omega : 4 * j.val + 1 ≤ _)])
  have hW_low : 2 * ((Δ + δ : ℝ) * (2 * (δ : ℝ)) * (2 * ((ℓ : ℝ) - 1) ^ 2 - ((ℓ : ℝ) - 1)) +
      4 * (δ : ℝ) ^ 2 * (((ℓ : ℝ) - 1) * (((ℓ : ℝ) - 1) - 1) * (4 * ((ℓ : ℝ) - 1) - 5) / 6)) ≤
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
    have hsums := sharpness2_sum_cross_blocks_real (ℓ - 1)
    have hℓ_r : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast; rfl
    refine (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)).trans hsum_full
    · rw [← hℓ_r, ← hsums.1, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hd0j_ge j
    · rw [← hℓ_r, ← hsums.2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j h ↦ hdij_ge i j (Finset.mem_filter.mp h).2
  have hn_pos : (2 : ℝ) ≤ n := by
    have : (3 : ℝ) ≤ δ := (by exact_mod_cast hδ); have : (δ : ℝ) + 1 ≤ Δ := (by exact_mod_cast hΔ)
    have : (2 : ℝ) ≤ ℓ := (by exact_mod_cast hℓ); nlinarith
  rw [meanDist_eq_sum_univ_div, hcard_r, le_div_iff₀ (by nlinarith : 0 < n * (n - 1))]
  have hδ0 : (δ : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < δ) : (0 : ℝ) < δ).ne'
  have hn0 : n ≠ 0 := (by linarith); have hn1 : n - 1 ≠ 0 := (by linarith)
  calc ((2 / 3) * (N * (N - 1) / (n * (n - 1))) * ((n + 2 * (Δ : ℝ)) / (δ : ℝ)) - 8) *
        (n * (n - 1))
      = (N * (N - 1) * (n + 2 * (Δ : ℝ)) - 12 * (δ : ℝ) * n * (n - 1)) / (3 * (δ : ℝ) / 2) :=
        by field_simp; ring
    _ ≤ ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sharpness2_poly_nonneg hδ hΔ hℓ, hW_low]

/-- Existence of connected triangle-free graphs on `n` vertices with minimum degree `δ ≥ 3`,
maximum degree `Δ ≥ δ + 1`, and mean distance within `8` of the upper bound whenever
`n ≥ Δ + 3δ` and `(2 * δ) ∣ (n - Δ - δ)`. -/
theorem theo2_triangleFree_sharpness {n Δ δ : ℕ} (hδ : 3 ≤ δ) (hΔ : δ + 1 ≤ Δ)
    (hn : Δ + 3 * δ ≤ n) (hdvd : (2 * δ) ∣ (n - Δ - δ)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.CliqueFree 3 ∧ G.minDegree = δ ∧ G.maxDegree = Δ ∧
        let N : ℝ := (n : ℝ) - (Δ : ℝ) + (δ : ℝ)
        (2 / 3) * (N * (N - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (((n : ℝ) + 2 * (Δ : ℝ)) / (δ : ℝ)) - 8 ≤ G.meanDist := by
  let ℓ : ℕ := (n - Δ + δ) / (2 * δ); have h2δ_pos : 0 < 2 * δ := (by omega)
  have hdiv : ℓ = (n - Δ - δ) / (2 * δ) + 1 := by
    dsimp [ℓ]; rw [show n - Δ + δ = (n - Δ - δ) + 2 * δ by omega, Nat.add_div_right _ h2δ_pos]
  have hℓ_ge2 : 2 ≤ ℓ := by have := Nat.div_pos (by omega : 2 * δ ≤ n - Δ - δ) h2δ_pos; omega
  have hmul : (ℓ - 1) * (2 * δ) = n - Δ - δ :=
    by rw [show ℓ - 1 = (n - Δ - δ) / (2 * δ) by omega, Nat.div_mul_cancel hdvd]
  let V := (Fin δ ⊕ Fin Δ) ⊕ (Fin (ℓ - 1) × (Fin δ ⊕ Fin δ))
  have hcard : Fintype.card V = n := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : (ℓ - 1) * (δ + δ) = n - Δ - δ := (by rw [show δ + δ = 2 * δ by omega, hmul]); omega
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := (sharpnessGraph2 Δ δ ℓ).comap e.symm
  let iso : sharpnessGraph2 Δ δ ℓ ≃g G := { toEquiv := e, map_rel_iff' := by intro a b; simp [G] }
  have hmin := sharpnessGraph2_minDegree hδ hΔ hℓ_ge2
  have hmax := sharpnessGraph2_maxDegree hδ hΔ hℓ_ge2
  have hmean0 := sharpnessGraph2_meanDist_ge hδ hΔ hℓ_ge2; dsimp only at hmean0
  have hn_eq : (Δ : ℝ) + (δ : ℝ) + ((ℓ : ℝ) - 1) * (2 * (δ : ℝ)) = (n : ℝ) := by
    have hr : ((Δ + δ + (ℓ - 1) * (2 * δ) : ℕ) : ℝ) = n := congrArg Nat.cast (by omega)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ)] at hr
    push_cast at hr; exact hr
  rw [hn_eq, iso.meanDist_eq] at hmean0
  refine ⟨G, inferInstance, iso.connected_iff.mp (sharpnessGraph2_connected hδ (by omega)),
    fun s hs ↦ ?_, iso.minDegree_eq.symm.trans hmin, iso.maxDegree_eq.symm.trans hmax, hmean0⟩
  refine sharpnessGraph2_cliqueFree_three _ _ _ (s.map e.symm.toEmbedding) ⟨fun x hx y hy hxy ↦ by
    rw [Finset.coe_map, Set.mem_image] at hx hy; obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    simpa [G] using hs.isClique ha hb fun h ↦ hxy (by rw [h]), by simp [hs.card_eq]⟩

end Sharpness

end Papers.arxiv_2011_13970
