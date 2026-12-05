module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Higgins, "Structural Equivalence
   in Graphs and Complete Skeletons", arXiv:2011.11839, https://arxiv.org/abs/2011.11839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.Fintype.Card

/-!
# Structural Equivalence of Vertices in Simple Graphs

This module formalizes Section 2 (first half) of Jonathan Higgins, *"Structural Equivalence in
Graphs and Complete Skeletons"* (`arXiv:2011.11839`):

1. **Structural equivalence**: two vertices `u, v : V` in `G : SimpleGraph V` are structurally
   equivalent (`StructurallyEquiv G u v`) when the vertex transposition `(u v)` lies in the
   automorphism group `G ≃g G`, equivalently `∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)` or
   `G.neighborSet u \ {v} = G.neighborSet v \ {u}`.
2. **Distance-neighborhood characterization**: for a finite connected graph with at least two
   vertices, `StructurallyEquiv G u v` holds if and only if the `i`-th neighborhoods satisfy
   `ithNeighborhood G i u \ {v} = ithNeighborhood G i v \ {u}` for all `1 ≤ i ≤ G.diam` (and
   two structurally equivalent vertices in a connected graph have distance at most `2`).
3. **Equivalence relation & pineapple witness**: `StructurallyEquiv G` forms an equivalence
   relation (`structuralEquivSetoid G`), partitioning the pineapple graph $K_4^2$ into three
   equivalence classes `{0, 1, 2}`, `{3}`, and `{4, 5}`.

## Main declarations

* `StructurallyEquiv`, `structurallyEquiv_def`, `structurallyEquiv_iff_exists_iso`,
  `structurallyEquiv_iff_neighborSet_sdiff`, `structurallyEquiv_iff_forall_ne`.
* `structuralEquivSetoid`, `structuralEquivClass`, `Iso.structurallyEquiv_iff`,
  `hasTwins_iff_exists_not_adj_structurallyEquiv`.
* `ithNeighborhood`, `structurallyEquiv_iff_forall_ithNeighborhood`,
  `StructurallyEquiv.dist_le_two`.
* `pineappleGraph`, `pineappleGraph_structurallyEquiv_iff`,
  `card_quotient_structuralEquivSetoid_pineappleGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph

section Definitions

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `u, v` of `G : SimpleGraph V` are structurally equivalent if the transposition
exchanging `u` and `v` lifts to an automorphism `φ : G ≃g G`. -/
def StructurallyEquiv (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ φ : G ≃g G, φ u = v ∧ φ v = u ∧ ∀ w : V, w ≠ u → w ≠ v → φ w = w

/-- Definitional expansion of `StructurallyEquiv`. -/
theorem structurallyEquiv_def (G : SimpleGraph V) (u v : V) :
    StructurallyEquiv G u v =
      (∃ φ : G ≃g G, φ u = v ∧ φ v = u ∧ ∀ w : V, w ≠ u → w ≠ v → φ w = w) :=
  rfl

/-- Logical characterization of `StructurallyEquiv`. -/
theorem structurallyEquiv_iff {u v : V} :
    StructurallyEquiv G u v ↔
      ∃ φ : G ≃g G, φ u = v ∧ φ v = u ∧ ∀ w : V, w ≠ u → w ≠ v → φ w = w :=
  Iff.rfl

/-- `Equiv.swap`-based automorphism characterization of `StructurallyEquiv`. -/
theorem structurallyEquiv_iff_exists_iso [DecidableEq V] {u v : V} :
    StructurallyEquiv G u v ↔ ∃ φ : G ≃g G, φ.toEquiv = Equiv.swap u v := by
  constructor
  · rintro ⟨φ, h1, h2, h3⟩
    refine ⟨φ, Equiv.ext fun w ↦ ?_⟩
    by_cases hwu : w = u
    · subst hwu; simp [h1]
    · by_cases hwv : w = v
      · subst hwv; simp [h2]
      · simp [h3 w hwu hwv, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  · rintro ⟨φ, hφ⟩
    have hfun : ∀ x : V, φ x = Equiv.swap u v x := fun x ↦ by
      rw [← hφ]; rfl
    refine ⟨φ, ?_, ?_, ?_⟩
    · simpa using hfun u
    · simpa using hfun v
    · intro w hwu hwv
      simpa [Equiv.swap_apply_of_ne_of_ne hwu hwv] using hfun w

/-- Explicit swap automorphism of `G` when `[DecidableEq V]`. -/
def StructurallyEquiv.toSwapIso [DecidableEq V] {u v : V} (h : StructurallyEquiv G u v) :
    G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' {x y} := by
    obtain ⟨φ, hφ⟩ := structurallyEquiv_iff_exists_iso.mp h
    have hx : (Equiv.swap u v) x = φ x := by rw [← hφ]; rfl
    have hy : (Equiv.swap u v) y = φ y := by rw [← hφ]; rfl
    change G.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ G.Adj x y
    rw [hx, hy]
    exact φ.map_rel_iff

@[simp]
theorem StructurallyEquiv.toSwapIso_toEquiv [DecidableEq V] {u v : V}
    (h : StructurallyEquiv G u v) :
    h.toSwapIso.toEquiv = Equiv.swap u v := rfl

@[simp]
theorem StructurallyEquiv.toSwapIso_apply [DecidableEq V] {u v x : V}
    (h : StructurallyEquiv G u v) :
    h.toSwapIso x = Equiv.swap u v x := rfl

/-- Explicit automorphism witnessing `StructurallyEquiv G u v` without requiring `DecidableEq`. -/
noncomputable def StructurallyEquiv.toIso {u v : V} (h : StructurallyEquiv G u v) : G ≃g G :=
  h.choose

theorem StructurallyEquiv.toIso_apply_left {u v : V} (h : StructurallyEquiv G u v) :
    h.toIso u = v := h.choose_spec.1

theorem StructurallyEquiv.toIso_apply_right {u v : V} (h : StructurallyEquiv G u v) :
    h.toIso v = u := h.choose_spec.2.1

theorem StructurallyEquiv.toIso_apply_of_ne {u v w : V} (h : StructurallyEquiv G u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : h.toIso w = w :=
  h.choose_spec.2.2 w hwu hwv

/-- Off-{u, v} neighbor characterization: `u` and `v` are structurally equivalent iff every
other vertex `w ∉ {u, v}` is adjacent to `u` iff it is adjacent to `v`. -/
@[simp, grind =]
theorem structurallyEquiv_iff_forall_ne {u v : V} :
    StructurallyEquiv G u v ↔ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := by
  classical
  rw [structurallyEquiv_iff_exists_iso]
  constructor
  · rintro ⟨φ, hφ⟩ w hwu hwv
    have hswap := φ.map_rel_iff (a := u) (b := w)
    have h1 : φ u = Equiv.swap u v u := by rw [← hφ]; rfl
    have h2 : φ w = Equiv.swap u v w := by rw [← hφ]; rfl
    rw [h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwv] at hswap
    exact hswap.symm
  · intro h
    refine ⟨⟨Equiv.swap u v, fun {x y} ↦ ?_⟩, rfl⟩
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu; subst hyu; simp
    · subst hxu
      by_cases hyv : y = v
      · subst hyv; simp [adj_comm]
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact (h y hyu hyv).symm
    · subst hyu
      by_cases hxv : x = v
      · subst hxv; simp [adj_comm]
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv]
        simpa only [adj_comm] using (h x hxu hxv).symm
    · by_cases hxv : x = v <;> by_cases hyv : y = v
      · subst hxv; subst hyv; simp
      · subst hxv
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact h y hyu hyv
      · subst hyv
        simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu hxv]
        simpa only [adj_comm] using h x hxu hxv
      · simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]

/-- Deleted-endpoint neighbor set characterization: `StructurallyEquiv G u v` holds iff
`G.neighborSet u \ {v} = G.neighborSet v \ {u}`. -/
theorem structurallyEquiv_iff_neighborSet_sdiff {u v : V} :
    StructurallyEquiv G u v ↔ G.neighborSet u \ {v} = G.neighborSet v \ {u} := by
  rw [structurallyEquiv_iff_forall_ne, Set.ext_iff]
  constructor
  · intro h w
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huw, hwv⟩
      have hwu : w ≠ u := fun heq ↦ G.loopless.irrefl u (heq ▸ huw)
      exact ⟨(h w hwu hwv).mp huw, hwu⟩
    · rintro ⟨hvw, hwu⟩
      have hwv : w ≠ v := fun heq ↦ G.loopless.irrefl v (heq ▸ hvw)
      exact ⟨(h w hwu hwv).mpr hvw, hwv⟩
  · intro h w hwu hwv
    have hw := h w
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hwv, hwu,
      not_false_eq_true, and_true] at hw
    exact hw

/-- Decidability of `StructurallyEquiv G u v` on finite vertex types with decidable adjacency. -/
instance instDecidableStructurallyEquiv [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) : Decidable (StructurallyEquiv G u v) :=
  decidable_of_iff' _ structurallyEquiv_iff_forall_ne

end Definitions

section EquivalenceRelation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Structural equivalence is reflexive. -/
theorem structurallyEquiv_refl (G : SimpleGraph V) (u : V) : StructurallyEquiv G u u :=
  ⟨RelIso.refl _, rfl, rfl, fun _ _ _ ↦ rfl⟩

/-- Structural equivalence is symmetric. -/
theorem structurallyEquiv_symm {u v : V} (h : StructurallyEquiv G u v) :
    StructurallyEquiv G v u := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ, h2, h1, fun w hwv hwu ↦ h3 w hwu hwv⟩

/-- Structural equivalence is transitive. -/
theorem structurallyEquiv_trans {u v w : V}
    (huv : StructurallyEquiv G u v) (hvw : StructurallyEquiv G v w) :
    StructurallyEquiv G u w := by
  by_cases huw : u = w
  · subst huw; exact structurallyEquiv_refl G u
  · rw [structurallyEquiv_iff_forall_ne] at huv hvw ⊢
    intro x hxu hxw
    by_cases hxv : x = v
    · subst hxv
      have h1 : G.Adj u w ↔ G.Adj x w := huv w (Ne.symm huw) hxw.symm
      have h2 : G.Adj x u ↔ G.Adj w u := hvw u hxu.symm huw
      constructor
      · intro hadj
        exact (h1.mp (h2.mp hadj.symm).symm).symm
      · intro hadj
        exact (h2.mpr (h1.mpr hadj.symm).symm).symm
    · exact (huv x hxu hxv).trans (hvw x hxv hxw)

/-- Structural equivalence forms an equivalence relation on the vertex set of `G`. -/
theorem structurallyEquiv_equivalence (G : SimpleGraph V) :
    Equivalence (StructurallyEquiv G) :=
  ⟨structurallyEquiv_refl G, fun h ↦ structurallyEquiv_symm h,
    fun h₁ h₂ ↦ structurallyEquiv_trans h₁ h₂⟩

/-- The `Setoid` on `V` defined by structural equivalence in `G`. -/
def structuralEquivSetoid (G : SimpleGraph V) : Setoid V where
  r := StructurallyEquiv G
  iseqv := structurallyEquiv_equivalence G

@[simp]
theorem structuralEquivSetoid_r {u v : V} :
    (structuralEquivSetoid G).r u v ↔ StructurallyEquiv G u v :=
  Iff.rfl

/-- The structural equivalence class of a vertex `v` in `G`. -/
def structuralEquivClass (G : SimpleGraph V) (v : V) : Set V :=
  {w : V | StructurallyEquiv G v w}

/-- Definitional expansion of `structuralEquivClass`. -/
theorem structuralEquivClass_def (G : SimpleGraph V) (v : V) :
    structuralEquivClass G v = {w : V | StructurallyEquiv G v w} :=
  rfl

@[simp, grind =]
theorem mem_structuralEquivClass_iff {v w : V} :
    w ∈ structuralEquivClass G v ↔ StructurallyEquiv G v w :=
  Iff.rfl

/-- Structural equivalence is preserved and reflected by graph isomorphisms. -/
theorem iso_structurallyEquiv_iff (e : G ≃g H) {u v : V} :
    StructurallyEquiv G u v ↔ StructurallyEquiv H (e u) (e v) := by
  rw [structurallyEquiv_iff_forall_ne, structurallyEquiv_iff_forall_ne]
  constructor
  · intro h y hyu hyv
    rw [← e.apply_symm_apply y, e.map_adj_iff, e.map_adj_iff]
    exact h (e.symm y) (fun hs ↦ hyu (by rw [← hs, e.apply_symm_apply]))
      (fun hs ↦ hyv (by rw [← hs, e.apply_symm_apply]))
  · intro h w hwu hwv
    rw [← e.map_adj_iff, ← e.map_adj_iff]
    exact h (e w) (e.injective.ne hwu) (e.injective.ne hwv)

/-- Quotient equivalence between structural equivalence classes along a graph isomorphism. -/
def isoStructuralEquivQuotientEquiv (e : G ≃g H) :
    Quotient (structuralEquivSetoid G) ≃ Quotient (structuralEquivSetoid H) where
  toFun := Quotient.map e fun _ _ h ↦ (iso_structurallyEquiv_iff e).mp h
  invFun := Quotient.map e.symm fun _ _ h ↦
    (iso_structurallyEquiv_iff e).mpr (by simpa using h)
  left_inv q := Quotient.inductionOn q fun v ↦
    congrArg (Quotient.mk (structuralEquivSetoid G)) (e.symm_apply_apply v)
  right_inv q := Quotient.inductionOn q fun w ↦
    congrArg (Quotient.mk (structuralEquivSetoid H)) (e.apply_symm_apply w)

/-- Equivalence class cardinality is preserved across isomorphic vertices. -/
theorem iso_card_structuralEquivClass (e : G ≃g H) (v : V) :
    Nat.card (structuralEquivClass G v) = Nat.card (structuralEquivClass H (e v)) := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, (iso_structurallyEquiv_iff e).mp hw⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨e.symm y, (iso_structurallyEquiv_iff e).mpr (by simpa using hy)⟩
      left_inv := fun ⟨w, _⟩ ↦ by simp
      right_inv := fun ⟨y, _⟩ ↦ by simp }

/-- In a complete graph, all vertices are structurally equivalent. -/
theorem structurallyEquiv_completeGraph (V : Type*) (u v : V) :
    StructurallyEquiv (completeGraph V) u v := by
  rw [structurallyEquiv_iff_forall_ne]
  intro w hwu hwv
  simp [hwu.symm, hwv.symm]

/-- Non-adjacent structurally equivalent vertices share exact open neighborhoods. -/
theorem StructurallyEquiv.neighborSet_eq_of_not_adj {u v : V}
    (h : StructurallyEquiv G u v) (hn : ¬ G.Adj u v) :
    G.neighborSet u = G.neighborSet v := by
  have hs := structurallyEquiv_iff_neighborSet_sdiff.mp h
  have h1 : G.neighborSet u \ {v} = G.neighborSet u :=
    Set.sdiff_singleton_eq_self (fun hv ↦ hn (Set.mem_ofPred.mp hv))
  have h2 : G.neighborSet v \ {u} = G.neighborSet v :=
    Set.sdiff_singleton_eq_self (fun hu ↦ hn (Set.mem_ofPred.mp hu).symm)
  rwa [h1, h2] at hs

/-- Link to `SimpleGraph.HasTwins`: `G.HasTwins` holds iff `G` has two distinct non-adjacent
structurally equivalent vertices. -/
theorem hasTwins_iff_exists_not_adj_structurallyEquiv :
    G.HasTwins ↔ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ StructurallyEquiv G u v := by
  rw [hasTwins_iff]
  constructor
  · rintro ⟨u, v, huv, hN⟩
    refine ⟨u, v, huv, not_adj_of_neighborSet_eq hN, ?_⟩
    rw [structurallyEquiv_iff_neighborSet_sdiff, hN]
    have hv : v ∉ G.neighborSet v := G.loopless.irrefl v
    have hu : u ∉ G.neighborSet v := hN ▸ (G.loopless.irrefl u)
    rw [Set.sdiff_singleton_eq_self hv, Set.sdiff_singleton_eq_self hu]
  · rintro ⟨u, v, huv, hn, heq⟩
    exact ⟨u, v, huv, heq.neighborSet_eq_of_not_adj hn⟩

/-- Link to `SimpleGraph.IsTwinFree`: `G.IsTwinFree` holds iff all distinct structurally
equivalent vertices are adjacent. -/
theorem isTwinFree_iff_forall_adj_of_structurallyEquiv :
    G.IsTwinFree ↔ ∀ ⦃u v : V⦄, u ≠ v → StructurallyEquiv G u v → G.Adj u v := by
  rw [isTwinFree_iff_not_hasTwins, hasTwins_iff_exists_not_adj_structurallyEquiv]
  push Not
  exact ⟨fun h u v huv heq ↦ by_contra fun hn ↦ h u v huv hn heq,
    fun h u v huv hn heq ↦ hn (h huv heq)⟩

end EquivalenceRelation

section DistanceNeighborhoods

variable {V : Type*} {G : SimpleGraph V}

/-- The `i`-th neighborhood `N^i(x)` of a vertex `x` in `G`: all vertices at graph distance `i`
from `x`. -/
def ithNeighborhood (G : SimpleGraph V) (i : ℕ) (x : V) : Set V :=
  {y : V | G.dist x y = i}

/-- Definitional expansion of `ithNeighborhood`. -/
theorem ithNeighborhood_def (G : SimpleGraph V) (i : ℕ) (x : V) :
    ithNeighborhood G i x = {y : V | G.dist x y = i} :=
  rfl

@[simp, grind =]
theorem mem_ithNeighborhood_iff {i : ℕ} {x y : V} :
    y ∈ ithNeighborhood G i x ↔ G.dist x y = i :=
  Iff.rfl

/-- Graph isomorphisms preserve `dist`. -/
private lemma iso_dist_eq {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    H.dist (e x) (e y) = G.dist x y := by
  by_cases hreach : G.Reachable x y
  · have hreach' : H.Reachable (e x) (e y) := hreach.map e.toHom
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      exact (H.dist_le (p.map e.toHom)).trans (by simp [hp])
    · obtain ⟨q, hq⟩ := hreach'.exists_walk_length_eq_dist
      have hq' := (G.dist_le ((q.map e.symm.toHom).copy (e.symm_apply_apply x)
        (e.symm_apply_apply y)))
      exact hq'.trans (by simp [hq])
  · have hreach' : ¬ H.Reachable (e x) (e y) := fun h ↦
      hreach ((h.map e.symm.toHom).elim fun p ↦ ⟨p.copy (e.symm_apply_apply x)
        (e.symm_apply_apply y)⟩)
    rw [G.dist_eq_zero_of_not_reachable hreach, H.dist_eq_zero_of_not_reachable hreach']

/-- Two structurally equivalent vertices in a connected graph have graph distance at most `2`. -/
theorem StructurallyEquiv.dist_le_two (hconn : G.Connected) {u v : V}
    (h : StructurallyEquiv G u v) : G.dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [dist_eq_one_iff_adj.mpr hadj]; omega
    · obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ huw _ =>
        have hwnu : w ≠ u := huw.ne.symm
        have hwnv : w ≠ v := fun heq ↦ hadj (heq ▸ huw)
        have hwv : G.Adj v w := (structurallyEquiv_iff_forall_ne.mp h w hwnu hwnv).mp huw
        exact (G.dist_le (Walk.cons huw (Walk.cons hwv.symm Walk.nil))).trans (by simp)

/-- Distance-neighborhood characterization (general finite-diameter form): in a graph
with at least two vertices and finite diameter `G.ediam ≠ ⊤`, two vertices `u, v` are structurally
equivalent iff `N^i(u) \ {v} = N^i(v) \ {u}` for all `1 ≤ i ≤ G.diam`. -/
theorem structurallyEquiv_iff_forall_ithNeighborhood_of_ediam_ne_top [Nontrivial V]
    (hdiam : G.ediam ≠ ⊤) {u v : V} :
    StructurallyEquiv G u v ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ G.diam →
        ithNeighborhood G i u \ {v} = ithNeighborhood G i v \ {u} := by
  constructor
  · intro h i hi _
    ext y
    simp only [Set.mem_sdiff, mem_ithNeighborhood_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hyv⟩
      have hyu : y ≠ u := by
        rintro rfl
        rw [G.dist_self] at hy
        omega
      have hswap := iso_dist_eq h.toIso u y
      rw [h.toIso_apply_left, h.toIso_apply_of_ne hyu hyv] at hswap
      exact ⟨hswap.trans hy, hyu⟩
    · rintro ⟨hy, hyu⟩
      have hyv : y ≠ v := by
        rintro rfl
        rw [G.dist_self] at hy
        omega
      have hswap := iso_dist_eq h.toIso v y
      rw [h.toIso_apply_right, h.toIso_apply_of_ne hyu hyv] at hswap
      exact ⟨hswap.trans hy, hyv⟩
  · intro h
    have hdiam1 : 1 ≤ G.diam := Nat.pos_of_ne_zero (G.diam_ne_zero_of_ediam_ne_top hdiam)
    have h1 := h 1 le_rfl hdiam1
    rw [structurallyEquiv_iff_neighborSet_sdiff]
    have hN (x : V) : G.neighborSet x = ithNeighborhood G 1 x := by
      ext y; simp [ithNeighborhood, dist_eq_one_iff_adj]
    rwa [hN u, hN v]

/-- Distance-neighborhood characterization for finite connected graphs (`[Finite V]`,
`[Nontrivial V]`): `u` and `v` are structurally equivalent iff `N^i(u) \ {v} = N^i(v) \ {u}` for
all `1 ≤ i ≤ G.diam`. -/
theorem structurallyEquiv_iff_forall_ithNeighborhood [Finite V] [Nontrivial V]
    (hconn : G.Connected) {u v : V} :
    StructurallyEquiv G u v ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ G.diam →
        ithNeighborhood G i u \ {v} = ithNeighborhood G i v \ {u} :=
  structurallyEquiv_iff_forall_ithNeighborhood_of_ediam_ne_top
    (connected_iff_ediam_ne_top.mp hconn)

end DistanceNeighborhoods

section PineappleWitness

/-- The pineapple graph $K_4^2$ on `Fin 6`: vertices `{0, 1, 2, 3}` form a $K_4$, and vertices
`{4, 5}` are pendant leaves attached to `3`. -/
def pineappleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u ≠ v) ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (u = 3 ∧ 4 ≤ v.val) ∨ (v = 3 ∧ 4 ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)
      (fun h2 ↦ h2.elim (fun h' ↦ Or.inr (Or.inr h')) (fun h' ↦ Or.inr (Or.inl h')))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelPineappleGraphAdj : DecidableRel pineappleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u ≠ v) ∧
    ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (u = 3 ∧ 4 ≤ v.val) ∨ (v = 3 ∧ 4 ≤ u.val))))

private lemma pineappleGraph_adj_check (u v : Fin 6) :
    (∀ w : Fin 6, w ≠ u → w ≠ v → (pineappleGraph.Adj u w ↔ pineappleGraph.Adj v w)) ↔
      (u.val ≤ 2 ∧ v.val ≤ 2) ∨ (u = 3 ∧ v = 3) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) := by
  revert u v
  decide

/-- Two vertices of `pineappleGraph` ($K_4^2$) are structurally equivalent iff they lie in the same
block among `{0, 1, 2}`, `{3}`, or `{4, 5}`. -/
theorem pineappleGraph_structurallyEquiv_iff (u v : Fin 6) :
    StructurallyEquiv pineappleGraph u v ↔
      (u.val ≤ 2 ∧ v.val ≤ 2) ∨ (u = 3 ∧ v = 3) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) := by
  rw [structurallyEquiv_iff_forall_ne]
  exact pineappleGraph_adj_check u v

private lemma pineappleGraph_block_eq_of_equiv :
    ∀ a b : Fin 6,
      ((a.val ≤ 2 ∧ b.val ≤ 2) ∨ (a = 3 ∧ b = 3) ∨ (4 ≤ a.val ∧ 4 ≤ b.val)) →
        (if a.val ≤ 2 then (0 : Fin 3) else if a = 3 then 1 else 2) =
          (if b.val ≤ 2 then 0 else if b = 3 then 1 else 2) := by
  decide

private lemma pineappleGraph_equiv_of_block_eq :
    ∀ a b : Fin 6,
      (if a.val ≤ 2 then (0 : Fin 3) else if a = 3 then 1 else 2) =
        (if b.val ≤ 2 then 0 else if b = 3 then 1 else 2) →
      ((a.val ≤ 2 ∧ b.val ≤ 2) ∨ (a = 3 ∧ b = 3) ∨ (4 ≤ a.val ∧ 4 ≤ b.val)) := by
  decide

/-- The pineapple graph $K_4^2$ has exactly `3` structural equivalence classes. -/
theorem card_quotient_structuralEquivSetoid_pineappleGraph :
    Nat.card (Quotient (structuralEquivSetoid pineappleGraph)) = 3 := by
  classical
  let f : Quotient (structuralEquivSetoid pineappleGraph) → Fin 3 :=
    Quotient.lift (fun v : Fin 6 ↦ if v.val ≤ 2 then 0 else if v = 3 then 1 else 2)
      fun a b hab ↦ pineappleGraph_block_eq_of_equiv a b
        ((pineappleGraph_structurallyEquiv_iff a b).mp hab)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ Quotient.sound ?_) hq
    exact (pineappleGraph_structurallyEquiv_iff a b).mpr
      (pineappleGraph_equiv_of_block_eq a b hab)
  have hf_surj : Function.Surjective f := by
    rintro i
    fin_cases i
    · exact ⟨Quotient.mk _ 0, by decide⟩
    · exact ⟨Quotient.mk _ 3, by decide⟩
    · exact ⟨Quotient.mk _ 4, by decide⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

end PineappleWitness

end Papers.arxiv_2011_11839
