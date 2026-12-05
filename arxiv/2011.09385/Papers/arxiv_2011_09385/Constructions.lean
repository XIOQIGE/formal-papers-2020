module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Section 3 Graph and Directed-Cycle Constructions

Directed cycle matrices, one-vertex graph amalgamations (`wedgeSum`), and pinwheel graphs for
Cory Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph*
(`arXiv:2011.09385v1`), placed strictly inside `namespace Papers.arxiv_2011_09385`.

## Main declarations
- **Directed cycles**: `Papers.arxiv_2011_09385.directedCycleMatrix`.
- **One-vertex amalgamation**: `Papers.arxiv_2011_09385.wedgeInl`,
  `Papers.arxiv_2011_09385.wedgeInr`, `Papers.arxiv_2011_09385.wedgeSum`,
  `Papers.arxiv_2011_09385.wedgeSumInduceInlIso`,
  `Papers.arxiv_2011_09385.wedgeSumInduceInrIso`,
  `Papers.arxiv_2011_09385.wedgeSumDartEquiv`,
  `Papers.arxiv_2011_09385.card_edgeFinset_wedgeSum`,
  `Papers.arxiv_2011_09385.connected_wedgeSum`.
- **Pinwheel graphs**: `Papers.arxiv_2011_09385.pinwheelGraph`,
  `Papers.arxiv_2011_09385.degree_pinwheelGraph_inl`,
  `Papers.arxiv_2011_09385.degree_pinwheelGraph_inr`,
  `Papers.arxiv_2011_09385.connected_pinwheelGraph`,
  `Papers.arxiv_2011_09385.card_edgeFinset_pinwheelGraph`.

## Source correspondence

`arXiv:2011.09385v1` — Section 3 (Lemma 3.3, Corollary 3.2.1, Figures 2–3): `directedCycleMatrix`,
`wedgeSum`, `wedgeSumDartEquiv`, `card_edgeFinset_wedgeSum`, `pinwheelGraph`,
`degree_pinwheelGraph_inl`, `degree_pinwheelGraph_inr`, `connected_pinwheelGraph`,
`card_edgeFinset_pinwheelGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph

/-! ### 1. Directed Cycle Matrix -/

section DirectedCycle
/-- The `n × n` adjacency matrix of the directed `n`-cycle `0 → 1 → ⋯ → n - 1 → 0`. -/
def directedCycleMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j.val = (i.val + 1) % n then 1 else 0
theorem directedCycleMatrix_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    directedCycleMatrix R n = Matrix.of fun i j ↦ if j.val = (i.val + 1) % n then 1 else 0 := by
  rfl
@[simp, grind =] theorem directedCycleMatrix_apply (R : Type*) [Zero R] [One R] {n : ℕ}
    (i j : Fin n) :
    directedCycleMatrix R n i j = if j.val = (i.val + 1) % n then 1 else 0 := by rfl
@[simp, grind =] theorem map_directedCycleMatrix {R S F : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F) (n : ℕ) :
    (directedCycleMatrix R n).map f = directedCycleMatrix S n := by
  ext i j; simp only [Matrix.map_apply, directedCycleMatrix_apply]; split_ifs <;> simp
/-- Action of `directedCycleMatrix R n` on `v : Fin n → R` when `0 < n`. -/
@[simp, grind =] theorem directedCycleMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] {n : ℕ}
    (hn : 0 < n) (v : Fin n → R) (i : Fin n) :
    (directedCycleMatrix R n *ᵥ v) i = v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single_of_mem ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ (Finset.mem_univ _)]; · simp
  · intro j _ hj; have hne : j.val ≠ (i.val + 1) % n := fun h ↦ hj (Fin.ext h); simp [hne]
end DirectedCycle

/-! ### 2. One-Vertex Amalgamation (`wedgeSum`) -/

section WedgeSum
variable {V₁ V₂ : Type*}
/-- Canonical left vertex embedding `V₁ ↪ V₁ ⊕ {y : V₂ // y ≠ v₀}`. -/
def wedgeInl {v₀ : V₂} : V₁ ↪ V₁ ⊕ {y : V₂ // y ≠ v₀} := Function.Embedding.inl
theorem wedgeInl_def {v₀ : V₂} :
    (wedgeInl (V₁ := V₁) (v₀ := v₀)) = Function.Embedding.inl := by rfl
@[simp, grind =] theorem wedgeInl_apply {v₀ : V₂} (x : V₁) :
    (wedgeInl x : V₁ ⊕ {y : V₂ // y ≠ v₀}) = Sum.inl x := by rfl
/-- Canonical right vertex embedding `V₂ ↪ V₁ ⊕ {y : V₂ // y ≠ v₀}` sending `v₀ ↦ Sum.inl u₀`. -/
def wedgeInr (u₀ : V₁) (v₀ : V₂) [DecidableEq V₂] : V₂ ↪ V₁ ⊕ {y : V₂ // y ≠ v₀} where
  toFun y := if hy : y = v₀ then Sum.inl u₀ else Sum.inr ⟨y, hy⟩
  inj' y₁ y₂ h := by
    by_cases h1 : y₁ = v₀ <;> by_cases h2 : y₂ = v₀
    · exact h1.trans h2.symm
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simpa [h1, h2] using h
theorem wedgeInr_apply (u₀ : V₁) (v₀ : V₂) [DecidableEq V₂] (y : V₂) :
    wedgeInr u₀ v₀ y = if hy : y = v₀ then Sum.inl u₀ else Sum.inr ⟨y, hy⟩ := by rfl
@[simp, grind =] theorem wedgeInr_self (u₀ : V₁) (v₀ : V₂) [DecidableEq V₂] :
    wedgeInr u₀ v₀ v₀ = Sum.inl u₀ := by simp [wedgeInr_apply]
@[simp, grind =] theorem wedgeInr_of_ne (u₀ : V₁) (v₀ : V₂) [DecidableEq V₂] {y : V₂}
    (hy : y ≠ v₀) : wedgeInr u₀ v₀ y = Sum.inr ⟨y, hy⟩ := by simp [wedgeInr_apply, hy]
/-- The embedded vertex sets of `G₁` and `G₂` intersect solely at `Sum.inl u₀`. -/
theorem range_wedgeInl_inter_range_wedgeInr (u₀ : V₁) (v₀ : V₂) [DecidableEq V₂] :
    Set.range (wedgeInl (V₁ := V₁) (v₀ := v₀)) ∩ Set.range (wedgeInr u₀ v₀) = {Sum.inl u₀} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_range, wedgeInl_apply, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨u₀, rfl⟩, ⟨v₀, wedgeInr_self u₀ v₀⟩⟩⟩
  subst hx; by_cases h : y = v₀; · subst h; simpa using hy.symm
  · simp [h] at hy

section Graph
variable (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₀ : V₁) (v₀ : V₂)
/-- One-vertex amalgamation joining `G₁` at `u₀` with `G₂` at `v₀`. -/
def wedgeSum : SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ v₀}) where
  Adj
    | .inl x₁, .inl x₂ => G₁.Adj x₁ x₂ | .inr y₁, .inr y₂ => G₂.Adj y₁.val y₂.val
    | .inl x, .inr y => x = u₀ ∧ G₂.Adj v₀ y.val | .inr y, .inl x => x = u₀ ∧ G₂.Adj y.val v₀
  symm := ⟨by
    rintro (x₁ | y₁) (x₂ | y₂) h; exacts [h.symm, ⟨h.1, h.2.symm⟩, ⟨h.1, h.2.symm⟩, h.symm]⟩
  loopless := ⟨by rintro (x | y) h; exacts [G₁.irrefl h, G₂.irrefl h]⟩
theorem wedgeSum_def (z₁ z₂ : V₁ ⊕ {y : V₂ // y ≠ v₀}) :
    (wedgeSum G₁ G₂ u₀ v₀).Adj z₁ z₂ ↔ match z₁, z₂ with
      | .inl x₁, .inl x₂ => G₁.Adj x₁ x₂ | .inr y₁, .inr y₂ => G₂.Adj y₁.val y₂.val
      | .inl x, .inr y => x = u₀ ∧ G₂.Adj v₀ y.val
      | .inr y, .inl x => x = u₀ ∧ G₂.Adj y.val v₀ := by rfl
@[simp, grind =] theorem wedgeSum_adj_inl_inl (x₁ x₂ : V₁) :
    (wedgeSum G₁ G₂ u₀ v₀).Adj (Sum.inl x₁) (Sum.inl x₂) ↔ G₁.Adj x₁ x₂ := by rfl
@[simp, grind =] theorem wedgeSum_adj_inr_inr (y₁ y₂ : {y : V₂ // y ≠ v₀}) :
    (wedgeSum G₁ G₂ u₀ v₀).Adj (Sum.inr y₁) (Sum.inr y₂) ↔ G₂.Adj y₁.val y₂.val := by rfl
@[simp, grind =] theorem wedgeSum_adj_inl_inr (x : V₁) (y : {y : V₂ // y ≠ v₀}) :
    (wedgeSum G₁ G₂ u₀ v₀).Adj (Sum.inl x) (Sum.inr y) ↔ x = u₀ ∧ G₂.Adj v₀ y.val := by rfl
@[simp, grind =] theorem wedgeSum_adj_inr_inl (y : {y : V₂ // y ≠ v₀}) (x : V₁) :
    (wedgeSum G₁ G₂ u₀ v₀).Adj (Sum.inr y) (Sum.inl x) ↔ x = u₀ ∧ G₂.Adj y.val v₀ := by rfl
/-- Decidability of adjacency in `wedgeSum G₁ G₂ u₀ v₀`. -/
instance instDecidableRelWedgeSumAdj [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (wedgeSum G₁ G₂ u₀ v₀).Adj
  | .inl x₁, .inl x₂ => inferInstanceAs (Decidable (G₁.Adj x₁ x₂))
  | .inr y₁, .inr y₂ => inferInstanceAs (Decidable (G₂.Adj y₁.val y₂.val))
  | .inl x, .inr y => inferInstanceAs (Decidable (x = u₀ ∧ G₂.Adj v₀ y.val))
  | .inr y, .inl x => inferInstanceAs (Decidable (x = u₀ ∧ G₂.Adj y.val v₀))
/-- Induced graph isomorphism `(wedgeSum G₁ G₂ u₀ v₀).induce (Set.range wedgeInl) ≃g G₁`. -/
noncomputable def wedgeSumInduceInlIso :
    (wedgeSum G₁ G₂ u₀ v₀).induce (Set.range (wedgeInl (V₁ := V₁) (v₀ := v₀))) ≃g G₁ :=
  ({ toEquiv := Equiv.ofInjective (wedgeInl (V₁ := V₁) (v₀ := v₀)) wedgeInl.injective
     map_rel_iff' := fun {_ _} ↦ by simp [Equiv.ofInjective_apply] } :
    G₁ ≃g (wedgeSum G₁ G₂ u₀ v₀).induce (Set.range (wedgeInl (V₁ := V₁) (v₀ := v₀)))).symm

section WithDecidableV2
variable [DecidableEq V₂]
@[simp, grind =] theorem wedgeSum_adj_wedgeInr_iff (y₁ y₂ : V₂) :
    (wedgeSum G₁ G₂ u₀ v₀).Adj (wedgeInr u₀ v₀ y₁) (wedgeInr u₀ v₀ y₂) ↔ G₂.Adj y₁ y₂ := by
  by_cases h1 : y₁ = v₀ <;> by_cases h2 : y₂ = v₀
  · subst h1 h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]
/-- Induced graph isomorphism `(wedgeSum G₁ G₂ u₀ v₀).induce (Set.range (wedgeInr u₀ v₀)) ≃g G₂`. -/
noncomputable def wedgeSumInduceInrIso :
    (wedgeSum G₁ G₂ u₀ v₀).induce (Set.range (wedgeInr u₀ v₀)) ≃g G₂ :=
  ({ toEquiv := Equiv.ofInjective (wedgeInr u₀ v₀) (wedgeInr u₀ v₀).injective
     map_rel_iff' := fun {_ _} ↦ by simp [Equiv.ofInjective_apply] } :
    G₂ ≃g (wedgeSum G₁ G₂ u₀ v₀).induce (Set.range (wedgeInr u₀ v₀))).symm
/-- Canonical dart equivalence `(wedgeSum G₁ G₂ u₀ v₀).Dart ≃ G₁.Dart ⊕ G₂.Dart`. -/
def wedgeSumDartEquiv : (wedgeSum G₁ G₂ u₀ v₀).Dart ≃ G₁.Dart ⊕ G₂.Dart where
  toFun d := match d with
    | ⟨(.inl x₁, .inl x₂), h⟩ => .inl ⟨(x₁, x₂), h⟩
    | ⟨(.inr y₁, .inr y₂), h⟩ => .inr ⟨(y₁.val, y₂.val), h⟩
    | ⟨(.inl _, .inr y₂), h⟩ => .inr ⟨(v₀, y₂.val), h.2⟩
    | ⟨(.inr y₁, .inl _), h⟩ => .inr ⟨(y₁.val, v₀), h.2⟩
  invFun
    | .inl d₁ => ⟨(wedgeInl d₁.fst, wedgeInl d₁.snd), d₁.adj⟩
    | .inr d₂ => ⟨(wedgeInr u₀ v₀ d₂.fst, wedgeInr u₀ v₀ d₂.snd),
        (wedgeSum_adj_wedgeInr_iff G₁ G₂ u₀ v₀ d₂.fst d₂.snd).mpr d₂.adj⟩
  left_inv d := by
    rcases d with ⟨⟨x₁ | y₁, x₂ | y₂⟩, h⟩; · rfl
    · rcases h with ⟨rfl, _⟩; ext <;> simp [y₂.prop]
    · rcases h with ⟨rfl, _⟩; ext <;> simp [y₁.prop]
    · ext <;> simp [y₁.prop, y₂.prop]
  right_inv s := by
    rcases s with d₁ | ⟨⟨y₁, y₂⟩, hadj⟩; · rfl
    by_cases h1 : y₁ = v₀ <;> by_cases h2 : y₂ = v₀
    · exact False.elim (G₂.irrefl (h1 ▸ h2 ▸ hadj))
    · subst h1; simp [wedgeInr, h2]
    · subst h2; simp [wedgeInr, h1]
    · simp [wedgeInr, h1, h2]
@[simp, grind =] theorem wedgeSumDartEquiv_symm_inl_fst (d₁ : G₁.Dart) :
    ((wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inl d₁)).fst = Sum.inl d₁.fst := by rfl
@[simp, grind =] theorem wedgeSumDartEquiv_symm_inl_snd (d₁ : G₁.Dart) :
    ((wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inl d₁)).snd = Sum.inl d₁.snd := by rfl
@[simp, grind =] theorem wedgeSumDartEquiv_symm_inr_fst (d₂ : G₂.Dart) :
    ((wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inr d₂)).fst = wedgeInr u₀ v₀ d₂.fst := by rfl
@[simp, grind =] theorem wedgeSumDartEquiv_symm_inr_snd (d₂ : G₂.Dart) :
    ((wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inr d₂)).snd = wedgeInr u₀ v₀ d₂.snd := by rfl
@[simp, grind =] theorem wedgeSumDartEquiv_symm_inl_map_symm (d₁ : G₁.Dart) :
    (wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inl d₁.symm) =
      ((wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inl d₁)).symm := by rfl
@[simp, grind =] theorem wedgeSumDartEquiv_symm_inr_map_symm (d₂ : G₂.Dart) :
    (wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inr d₂.symm) =
      ((wedgeSumDartEquiv G₁ G₂ u₀ v₀).symm (Sum.inr d₂)).symm := by ext <;> rfl
@[simp, grind =] theorem wedgeSumDartEquiv_map_symm (d : (wedgeSum G₁ G₂ u₀ v₀).Dart) :
    wedgeSumDartEquiv G₁ G₂ u₀ v₀ d.symm =
      Sum.map Dart.symm Dart.symm (wedgeSumDartEquiv G₁ G₂ u₀ v₀ d) := by
  rcases d with ⟨⟨x₁ | y₁, x₂ | y₂⟩, h⟩ <;> rfl
/-- Edge count `#(wedgeSum G₁ G₂ u₀ v₀).edgeFinset = #G₁.edgeFinset + #G₂.edgeFinset`. -/
theorem card_edgeFinset_wedgeSum [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    #(wedgeSum G₁ G₂ u₀ v₀).edgeFinset = #G₁.edgeFinset + #G₂.edgeFinset := by
  have hcard := Fintype.card_congr (wedgeSumDartEquiv G₁ G₂ u₀ v₀)
  rw [Fintype.card_sum, (wedgeSum G₁ G₂ u₀ v₀).dart_card_eq_twice_card_edges,
    G₁.dart_card_eq_twice_card_edges, G₂.dart_card_eq_twice_card_edges] at hcard; omega
end WithDecidableV2
/-- One-vertex amalgamation of two connected graphs is connected. -/
theorem connected_wedgeSum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u₀ : V₁) (v₀ : V₂)
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) : (wedgeSum G₁ G₂ u₀ v₀).Connected := by
  classical
  have hwalk₁ : ∀ {a b : V₁} (w : G₁.Walk a b),
      (wedgeSum G₁ G₂ u₀ v₀).Walk (Sum.inl a) (Sum.inl b) := fun w ↦
    w.map ⟨Sum.inl, fun {x y} h ↦ h⟩
  have hwalk₂ : ∀ {a b : V₂} (w : G₂.Walk a b),
      (wedgeSum G₁ G₂ u₀ v₀).Walk (wedgeInr u₀ v₀ a) (wedgeInr u₀ v₀ b) := fun w ↦
    w.map ⟨wedgeInr u₀ v₀, fun {x y} h ↦ (wedgeSum_adj_wedgeInr_iff G₁ G₂ u₀ v₀ x y).mpr h⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl u₀, ?_⟩
  rintro (x | y)
  · obtain ⟨w⟩ := h₁ u₀ x; exact ⟨hwalk₁ w⟩
  · obtain ⟨w⟩ := h₂ v₀ y
    exact ⟨(hwalk₂ w).copy (wedgeInr_self u₀ v₀) (wedgeInr_of_ne u₀ v₀ y.prop)⟩
end Graph
end WedgeSum

/-! ### 3. Pinwheel Graphs (`pinwheelGraph`) -/

section PinwheelGraph
/-- The pinwheel graph formed by joining `p` cycles of length `k` at central vertex `Sum.inl ()`
on `Unit ⊕ (Fin p × Fin (k - 1))`. -/
def pinwheelGraph (p k : ℕ) : SimpleGraph (Unit ⊕ (Fin p × Fin (k - 1))) where
  Adj
    | .inl _, .inl _ => False | .inl _, .inr (_, j) => j.val = 0 ∨ j.val + 1 = k - 1
    | .inr (_, j), .inl _ => j.val = 0 ∨ j.val + 1 = k - 1
    | .inr (c₁, j₁), .inr (c₂, j₂) => c₁ = c₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
  symm := ⟨by rintro (_ | ⟨c₁, j₁⟩) (_ | ⟨c₂, j₂⟩) h; exacts [h, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by rintro (_ | ⟨_, j⟩) h; · exact h
                  · rcases h with ⟨_, h | h⟩ <;> omega⟩
theorem pinwheelGraph_def (p k : ℕ) (u v : Unit ⊕ (Fin p × Fin (k - 1))) :
    (pinwheelGraph p k).Adj u v ↔ match u, v with
      | .inl _, .inl _ => False | .inl _, .inr (_, j) => j.val = 0 ∨ j.val + 1 = k - 1
      | .inr (_, j), .inl _ => j.val = 0 ∨ j.val + 1 = k - 1
      | .inr (c₁, j₁), .inr (c₂, j₂) =>
          c₁ = c₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) := by rfl
/-- The central vertex of `pinwheelGraph p k` has no self-loop. -/
theorem pinwheelGraph_adj_inl_inl (p k : ℕ) (u v : Unit) :
    ¬ (pinwheelGraph p k).Adj (Sum.inl u) (Sum.inl v) := fun h ↦ (pinwheelGraph_def p k _ _).mp h
@[simp, grind =] theorem pinwheelGraph_adj_inl_inr (p k : ℕ) (u : Unit) (c : Fin p)
    (j : Fin (k - 1)) :
    (pinwheelGraph p k).Adj (Sum.inl u) (Sum.inr (c, j)) ↔ j.val = 0 ∨ j.val + 1 = k - 1 := by rfl
@[simp, grind =] theorem pinwheelGraph_adj_inr_inl (p k : ℕ) (c : Fin p) (j : Fin (k - 1))
    (u : Unit) :
    (pinwheelGraph p k).Adj (Sum.inr (c, j)) (Sum.inl u) ↔ j.val = 0 ∨ j.val + 1 = k - 1 := by rfl
@[simp, grind =] theorem pinwheelGraph_adj_inr_inr (p k : ℕ) (c₁ c₂ : Fin p) (j₁ j₂ : Fin (k - 1)) :
    (pinwheelGraph p k).Adj (Sum.inr (c₁, j₁)) (Sum.inr (c₂, j₂)) ↔
      c₁ = c₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) := by rfl

/-- Decidability of adjacency in `pinwheelGraph p k`. -/
instance instDecidableRelPinwheelGraphAdj (p k : ℕ) : DecidableRel (pinwheelGraph p k).Adj
  | .inl u, .inl v => isFalse (pinwheelGraph_adj_inl_inl p k u v)
  | .inl _, .inr (_, j) => inferInstanceAs (Decidable (j.val = 0 ∨ j.val + 1 = k - 1))
  | .inr (_, j), .inl _ => inferInstanceAs (Decidable (j.val = 0 ∨ j.val + 1 = k - 1))
  | .inr (c₁, j₁), .inr (c₂, j₂) =>
      inferInstanceAs (Decidable (c₁ = c₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)))

/-- For `3 ≤ k`, the central vertex `Sum.inl ()` of `pinwheelGraph p k` has degree `2 * p`. -/
theorem degree_pinwheelGraph_inl (p : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (pinwheelGraph p k).degree (Sum.inl ()) = 2 * p := by
  rw [← card_neighborFinset_eq_degree]
  let f : Fin p × Bool ↪ Unit ⊕ (Fin p × Fin (k - 1)) :=
    { toFun := fun ⟨c, b⟩ ↦ Sum.inr (c, if b then ⟨k - 2, by omega⟩ else ⟨0, by omega⟩)
      inj' := fun ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h ↦ by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, hj⟩
        cases b₁ <;> cases b₂ <;> first | rfl |
          (simp only [Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at hj; omega) }
  have hset : (pinwheelGraph p k).neighborFinset (Sum.inl ()) = Finset.univ.map f := by
    ext (⟨⟩ | ⟨c, j⟩); · simp [f]
    simp only [mem_neighborFinset, pinwheelGraph_adj_inl_inr, Finset.mem_map, Finset.mem_univ,
      true_and, Prod.exists, Bool.exists_bool, f]; refine ⟨?_, ?_⟩
    · rintro (hj | hj)
      · exact ⟨c, Or.inl (congrArg Sum.inr (Prod.ext rfl (Fin.ext hj.symm)))⟩
      · exact ⟨c, Or.inr (congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega))))⟩
    · rintro ⟨c', h | h⟩
      · change Sum.inr (c', ⟨0, _⟩) = Sum.inr (c, j) at h
        injection h with h; injection h with _ hj
        exact Or.inl (by simpa using congrArg Fin.val hj.symm)
      · change Sum.inr (c', ⟨k - 2, _⟩) = Sum.inr (c, j) at h
        injection h with h; injection h with _ hj
        have hv := congrArg Fin.val hj.symm; dsimp at hv; omega
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- For `3 ≤ k`, every outer petal vertex `Sum.inr (c, j)` of `pinwheelGraph p k` has degree `2`. -/
theorem degree_pinwheelGraph_inr {p k : ℕ} (hk : 3 ≤ k) (c : Fin p) (j : Fin (k - 1)) :
    (pinwheelGraph p k).degree (Sum.inr (c, j)) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  let prev : Unit ⊕ (Fin p × Fin (k - 1)) :=
    if j.val = 0 then Sum.inl () else Sum.inr (c, ⟨j.val - 1, by have := j.isLt; omega⟩)
  let next : Unit ⊕ (Fin p × Fin (k - 1)) :=
    if j.val + 1 = k - 1 then Sum.inl () else Sum.inr (c, ⟨min (j.val + 1) (k - 2), by omega⟩)
  have hne : prev ≠ next := by
    dsimp only [prev, next]; split_ifs with h0 h1; · omega
    · simp
    · simp
    · simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
      have := j.isLt; omega
  have hset : (pinwheelGraph p k).neighborFinset (Sum.inr (c, j)) = {prev, next} := by
    ext (⟨⟩ | ⟨c', j'⟩); · dsimp only [prev, next]; split_ifs <;> simp [*]
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [prev, next]; split_ifs with h0 h1; · omega
    · simp only [pinwheelGraph_adj_inr_inr, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, false_or]
      have := j.isLt
      exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc.symm, by omega⟩, fun ⟨hc, h⟩ ↦ ⟨hc.symm, Or.inl (by omega)⟩⟩
    · simp only [pinwheelGraph_adj_inr_inr, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, or_false]
      exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc.symm, by have := j'.isLt; omega⟩,
        fun ⟨hc, h⟩ ↦ ⟨hc.symm, Or.inr (by omega)⟩⟩
    · simp only [pinwheelGraph_adj_inr_inr, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      have := j.isLt
      exact ⟨fun ⟨hc, h⟩ ↦ by rcases h with h | h
                              exacts [Or.inr ⟨hc.symm, by omega⟩, Or.inl ⟨hc.symm, by omega⟩],
        fun h ↦ by rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
                   exacts [⟨hc.symm, Or.inr (by omega)⟩, ⟨hc.symm, Or.inl (by omega)⟩]⟩
  rw [hset, Finset.card_pair hne]
/-- The pinwheel graph `pinwheelGraph p k` is connected for all `p, k : ℕ`. -/
theorem connected_pinwheelGraph (p k : ℕ) : (pinwheelGraph p k).Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl (), ?_⟩
  have hreach : ∀ (c : Fin p) (m : ℕ) (hm : m < k - 1),
      (pinwheelGraph p k).Reachable (Sum.inl ()) (Sum.inr (c, ⟨m, hm⟩)) := by
    intro c m; induction m with
    | zero => intro hm; exact Adj.reachable (by simp)
    | succ m ih => intro hm; exact (ih (by omega)).trans (Adj.reachable (by simp))
  rintro (⟨⟩ | ⟨c, j⟩); exacts [Reachable.refl _, hreach c j.val j.isLt]
/-- For `3 ≤ k`, `pinwheelGraph p k` has `p * k` edges. -/
theorem card_edgeFinset_pinwheelGraph (p : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    #(pinwheelGraph p k).edgeFinset = p * k := by
  have hsum := (pinwheelGraph p k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
    degree_pinwheelGraph_inl p hk] at hsum
  have houter : ∑ x : Fin p × Fin (k - 1), (pinwheelGraph p k).degree (Sum.inr x) =
      p * (k - 1) * 2 := by simp [fun x : Fin p × Fin (k - 1) ↦ degree_pinwheelGraph_inr hk x.1 x.2]
  have hmul : 2 * p + p * (k - 1) * 2 = 2 * (p * k) := by
    calc 2 * p + p * (k - 1) * 2 = 2 * (p * (1 + (k - 1))) := by ring
      _ = 2 * (p * k) := by rw [Nat.add_sub_of_le (by omega : 1 ≤ k)]
  rw [houter] at hsum; omega
end PinwheelGraph

end Papers.arxiv_2011_09385
