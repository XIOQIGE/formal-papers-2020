module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "A type of algebraic
   structure related to sets of intervals", arXiv:2011.07399 (v1),
   https://arxiv.org/abs/2011.07399, DOI: https://doi.org/10.1007/s11083-021-09577-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2011_07399.AdjacencyGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Cycles of Autonomous Sets and the Cohort Structure Trichotomy

This module formalizes Section 4 (lines 580–672) of George M. Bergman, *A type of algebraic
structure related to sets of intervals* (`arXiv:2011.07399v1`), proving the clique property for
cycles of adjacent autonomous sets and the exact three-way structure theorem for the cohort under
any autonomous set in a finite patchwork, under standard Lean axioms.

## Main declarations

- `forall_isPatchworkAdjacent_mod_iff`, `adj_of_reachable_of_autonomous_cycle`,
  `adj_of_reachable_of_autonomous_cycle'`, `adj_of_reachable_of_isCycle`: autonomous cycle clique.
- `IsCompleteCohort`, `IsPathCohort`, `isPathCohort_iff_nonempty_iso_pathGraph`,
  `IsEdgelessCohort`, `cohort_trichotomy`: cohort predicates and exact trichotomy.
- `isEdgelessCohort_and_nonempty_nonCohort_minimal`, `fin4MixedEdgelessPatchwork`,
  `fin4MixedEdgelessPatchwork_univ_properties`: minimal and mixed edgeless cohort witnesses.

## Source correspondence

- `main.tex` (`arXiv:2011.07399v1`), Section 4, Lemma 12 and Theorem 13.
-/

public section

namespace Papers.arxiv_2011_07399

open Set SimpleGraph

section AutonomousCycles

variable {Ω : Type*}

private lemma adj_mk {P F : Set (Set Ω)} {u v : F} (hne : u.1 ≠ v.1)
    (h : IsPatchworkAdjacent P u.1 v.1) : (patchworkAdjacencyGraph P F).Adj u v :=
  patchworkAdjacencyGraph_adj.mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq), h⟩

private lemma adj_patchwork {P F : Set (Set Ω)} {u v : F}
    (h : (patchworkAdjacencyGraph P F).Adj u v) : IsPatchworkAdjacent P u.1 v.1 :=
  (patchworkAdjacencyGraph_adj.mp h).2

private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun heq ↦ h (congrArg Fin.val heq)

private lemma adj_cohort_of_three_neighbors {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {B : Set Ω} (hB : IsPatchworkAutonomous P B) {v X Y : patchworkCohort P B}
    (h3 : 3 ≤ {W : Set Ω | IsPatchworkAutonomous P W ∧ IsPatchworkAdjacent P v.1 W}.ncard)
    (hX : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable v X)
    (hY : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable v Y) (hne : X ≠ Y) :
    (patchworkAdjacencyGraph P (patchworkCohort P B)).Adj X Y := by
  obtain ⟨V₀, hV₀⟩ := v; have hV₀Aut := isPatchworkAutonomous_of_mem_patchworkCohort hV₀
  have hBv : B = leastAutonomousSuperset P V₀ :=
    (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin hV₀Aut
      (ne_univ_of_mem_patchworkCohort hV₀) hB).mp hV₀
  subst hBv; exact adj_of_reachable_of_three_autonomous_neighbors hP hPfin hV₀Aut h3 hX hY hne

/-- Equivalence between modular cyclic adjacency on `Fin n` (`n ≥ 1`) and consecutive adjacency
together with wrap-around adjacency from `n - 1` to `0`. -/
theorem forall_isPatchworkAdjacent_mod_iff {P : Set (Set Ω)} {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → Set Ω} :
    (∀ i : Fin n, IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) ↔
      (∀ (i : ℕ) (hi : i + 1 < n), IsPatchworkAdjacent P (A ⟨i, by omega⟩) (A ⟨i + 1, hi⟩)) ∧
        IsPatchworkAdjacent P (A ⟨n - 1, by omega⟩) (A ⟨0, by omega⟩) := by
  have hmod0 : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel hn, Nat.mod_self]
  refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa [Nat.mod_eq_of_lt hi] using h ⟨i, by omega⟩,
    by simpa [hmod0] using h ⟨n - 1, by omega⟩⟩, fun ⟨hcons, hwrap⟩ ⟨i, hi⟩ ↦ ?_⟩
  by_cases hi1 : i + 1 < n
  · simpa [Nat.mod_eq_of_lt hi1] using hcons i hi1
  · obtain rfl : i = n - 1 := by omega
    simpa [hmod0] using hwrap

/-- Every set in a cycle of adjacent autonomous sets (`n ≥ 3`) in a finite patchwork is proper. -/
theorem ne_univ_of_autonomous_cycle {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {n : ℕ} (hn : 3 ≤ n) {A : Fin n → Set Ω} (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hAdj : ∀ i : Fin n,
      IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) (i : Fin n) :
    A i ≠ Set.univ :=
  (leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
    hP hPfin (hAut i) (hAut ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (hAdj i)).1

/-- All autonomous sets in a cycle (`n ≥ 3`) share the same least autonomous strict superset. -/
theorem leastAutonomousSuperset_eq_of_autonomous_cycle {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {n : ℕ} (hn : 3 ≤ n) {A : Fin n → Set Ω}
    (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hAdj : ∀ i : Fin n,
      IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) (i : Fin n) :
    leastAutonomousSuperset P (A i) = leastAutonomousSuperset P (A ⟨0, by omega⟩) := by
  obtain ⟨k, hk⟩ := i; induction k with
  | zero => rfl
  | succ m ih =>
    have hm : m < n := by omega
    have hadjM : IsPatchworkAdjacent P (A ⟨m, hm⟩) (A ⟨m + 1, hk⟩) := by
      simpa [Nat.mod_eq_of_lt hk] using hAdj ⟨m, hm⟩
    exact (leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
      hP hPfin (hAut ⟨m, hm⟩) (hAut ⟨m + 1, hk⟩) hadjM).2.2.1.symm.trans (ih hm)

/-- Every autonomous set in a cycle (`n ≥ 3`) belongs to the cohort under
`leastAutonomousSuperset P (A ⟨0, _⟩)`. -/
theorem mem_patchworkCohort_of_autonomous_cycle {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {n : ℕ} (hn : 3 ≤ n) {A : Fin n → Set Ω}
    (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hAdj : ∀ i : Fin n,
      IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) (i : Fin n) :
    A i ∈ patchworkCohort P (leastAutonomousSuperset P (A ⟨0, by omega⟩)) :=
  leastAutonomousSuperset_eq_of_autonomous_cycle hP hPfin hn hAut hAdj i ▸
    (leastAutonomousSuperset_eq_of_isPatchworkAutonomous_of_adjacent
      hP hPfin (hAut i) (hAut ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (hAdj i)).2.2.2.1

/-- Every set in an autonomous cycle (`n ≥ 3`) is reachable from `A ⟨0, _⟩` in its cohort graph. -/
theorem reachable_of_autonomous_cycle {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {n : ℕ} (hn : 3 ≤ n) {A : Fin n → Set Ω} (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hAdj : ∀ i : Fin n,
      IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) (i : Fin n) :
    (patchworkAdjacencyGraph P
      (patchworkCohort P (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Reachable
      ⟨A ⟨0, by omega⟩, mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut hAdj _⟩
      ⟨A i, mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut hAdj i⟩ := by
  obtain ⟨k, hk⟩ := i; induction k with
  | zero => exact .rfl
  | succ m ih =>
    have hm : m < n := by omega
    have hadjM : IsPatchworkAdjacent P (A ⟨m, hm⟩) (A ⟨m + 1, hk⟩) := by
      simpa [Nat.mod_eq_of_lt hk] using hAdj ⟨m, hm⟩
    exact (ih hm).trans (adj_mk
      (hadjM.ne_of_nonempty_left (hAut ⟨m, hm⟩).nonempty) hadjM).reachable

private lemma three_le_ncard_autonomous_neighbors {P : Set (Set Ω)} (hPfin : P.Finite)
    {A C₁ C₂ C₃ : Set Ω} (hC₁ : IsPatchworkAutonomous P C₁) (hC₂ : IsPatchworkAutonomous P C₂)
    (hC₃ : IsPatchworkAutonomous P C₃) (hne12 : C₁ ≠ C₂) (hne13 : C₁ ≠ C₃) (hne23 : C₂ ≠ C₃)
    (hadj1 : IsPatchworkAdjacent P A C₁) (hadj2 : IsPatchworkAdjacent P A C₂)
    (hadj3 : IsPatchworkAdjacent P A C₃) :
    3 ≤ {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X}.ncard := by
  have hSub : ({C₁, C₂, C₃} : Set (Set Ω)) ⊆
      {X : Set Ω | IsPatchworkAutonomous P X ∧ IsPatchworkAdjacent P A X} := by
    rintro X (rfl | rfl | rfl); exacts [⟨hC₁, hadj1⟩, ⟨hC₂, hadj2⟩, ⟨hC₃, hadj3⟩]
  have hCard3 : ({C₁, C₂, C₃} : Set (Set Ω)).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hne12, hne13]),
      ncard_insert_of_notMem (by simp [hne23]), ncard_singleton]
  exact hCard3 ▸ ncard_le_ncard hSub (hPfin.subset fun X hX ↦ hX.1.mem)

/-- If `A₀, ..., A_{n-1}` (`n ≥ 3`) are distinct autonomous sets in a finite patchwork `P` forming
a cycle of adjacency, then in the adjacency graph of the cohort containing them, every two distinct
vertices in their connected component are adjacent. -/
theorem adj_of_reachable_of_autonomous_cycle {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {n : ℕ} (hn : 3 ≤ n) {A : Fin n → Set Ω} (hInj : Function.Injective A)
    (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hAdj : ∀ i : Fin n,
      IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    {X Y : patchworkCohort P (leastAutonomousSuperset P (A ⟨0, by omega⟩))}
    (hX : (patchworkAdjacencyGraph P (patchworkCohort P
      (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Reachable
      ⟨A ⟨0, by omega⟩, mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut hAdj _⟩ X)
    (hY : (patchworkAdjacencyGraph P (patchworkCohort P
      (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Reachable
      ⟨A ⟨0, by omega⟩, mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut hAdj _⟩ Y)
    (hne : X ≠ Y) :
    (patchworkAdjacencyGraph P
      (patchworkCohort P (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Adj X Y := by
  by_cases hn4 : 4 ≤ n
  · obtain ⟨hStepAdj, hWrapAdj⟩ := (forall_isPatchworkAdjacent_mod_iff (by omega)).mp hAdj
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩; let i₃ : Fin n := ⟨3, by omega⟩
    have hi01 : i₀ ≠ i₁ := fin_mk_ne _ _ (by decide)
    have hBAut := isPatchworkAutonomous_leastAutonomousSuperset hP hPfin (hAut i₀).nonempty
      (ne_univ_of_autonomous_cycle hP hPfin hn hAut hAdj i₀)
    have hMem := mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut hAdj
    have hDisj : ∀ i j : Fin n, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦
      pairwiseDisjoint_patchworkCohort P _ (hMem i) (hMem j) (hInj.ne hij)
    let F₁ : Set (Set Ω) := {A i₀, A i₁, A i₂}
    have hF₁Conn : (patchworkAdjacencyGraph P F₁).Preconnected := by
      have h01 := adj_mk (F := F₁) (u := ⟨A i₀, Or.inl rfl⟩) (v := ⟨A i₁, Or.inr (Or.inl rfl)⟩)
        (hInj.ne hi01) (hStepAdj 0 (by omega))
      have h12 := adj_mk (F := F₁) (u := ⟨A i₁, Or.inr (Or.inl rfl)⟩)
        (v := ⟨A i₂, Or.inr (Or.inr rfl)⟩) (hInj.ne (fin_mk_ne _ _ (by decide)))
        (hStepAdj 1 (by omega))
      have hR : ∀ u : F₁, (patchworkAdjacencyGraph P F₁).Reachable ⟨A i₁, Or.inr (Or.inl rfl)⟩ u :=
        by rintro ⟨Z, rfl | rfl | rfl⟩; exacts [h01.symm.reachable, .rfl, h12.reachable]
      exact fun u v ↦ (hR u).symm.trans (hR v)
    have hU₁Mem : ⋃₀ F₁ ∈ P := (mem_iff_exists_preconnected_autonomous hP hPfin).mpr
      ⟨F₁, by rintro Z (rfl | rfl | rfl) <;> exact hAut _, rfl, hF₁Conn⟩
    let F₂ : Set (Set Ω) := {Z | ∃ k : Fin n, k ≠ i₁ ∧ Z = A k}
    have hMemF₂ : ∀ k : Fin n, k ≠ i₁ → A k ∈ F₂ := fun k hk ↦ ⟨k, hk, rfl⟩
    have hReachF₂ : ∀ k : Fin n, (hk : k ≠ i₁) →
        (patchworkAdjacencyGraph P F₂).Reachable ⟨A k, hMemF₂ k hk⟩ ⟨A i₀, hMemF₂ i₀ hi01⟩ := by
      intro k hk; by_cases hk0 : k = i₀
      · subst hk0; exact .rfl
      · have hk2 : 2 ≤ k.val := by
          have h0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have h1 : k.val ≠ 1 := fun h ↦ hk (Fin.ext h); omega
        generalize hm : n - k.val = m
        induction m using Nat.strong_induction_on generalizing k with
        | _ m ih =>
          by_cases hlast : k.val = n - 1
          · have hadjW : IsPatchworkAdjacent P (A k) (A i₀) := by
              rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hlast]; exact hWrapAdj
            exact (adj_mk (hInj.ne hk0) hadjW).reachable
          · have hlt : k.val + 1 < n := by omega
            let k' : Fin n := ⟨k.val + 1, hlt⟩
            have hk'1 : k' ≠ i₁ := fin_mk_ne _ _ (by omega)
            have hk'0 : k' ≠ i₀ := fin_mk_ne _ _ (by omega)
            have hkk' : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; dsimp [k'] at this; omega
            exact (adj_mk (u := ⟨A k, hMemF₂ k hk⟩) (v := ⟨A k', hMemF₂ k' hk'1⟩)
              (hInj.ne hkk') (hStepAdj k.val hlt)).reachable.trans
              (ih (n - k'.val) (by dsimp [k']; omega) k' hk'1 hk'0 (by dsimp [k']; omega) rfl)
    have hF₂Conn : (patchworkAdjacencyGraph P F₂).Preconnected := by
      rintro ⟨_, k₁, hk₁, rfl⟩ ⟨_, k₂, hk₂, rfl⟩
      exact (hReachF₂ k₁ hk₁).trans (hReachF₂ k₂ hk₂).symm
    have hU₂Mem : ⋃₀ F₂ ∈ P := (mem_iff_exists_preconnected_autonomous hP hPfin).mpr
      ⟨F₂, by rintro _ ⟨k, -, rfl⟩; exact hAut k, rfl, hF₂Conn⟩
    have hov : Overlaps (⋃₀ F₁) (⋃₀ F₂) := overlaps_iff.mpr
      ⟨let ⟨x₀, hx₀⟩ := (hAut i₀).nonempty;
        ⟨x₀, subset_sUnion_of_mem (Or.inl rfl) hx₀, subset_sUnion_of_mem (hMemF₂ i₀ hi01) hx₀⟩,
        fun hsub ↦ let ⟨x₁, hx₁⟩ := (hAut i₁).nonempty
          let ⟨_, ⟨k, hk1, rfl⟩, hxk⟩ := mem_sUnion.mp
            (hsub (subset_sUnion_of_mem (Or.inr (Or.inl rfl)) hx₁))
          Set.disjoint_left.mp (hDisj i₁ k hk1.symm) hx₁ hxk,
        fun hsub ↦ by
          obtain ⟨x₃, hx₃⟩ := (hAut i₃).nonempty
          obtain ⟨Z, rfl | rfl | rfl, hxZ⟩ := mem_sUnion.mp
            (hsub (subset_sUnion_of_mem (hMemF₂ i₃ (fin_mk_ne _ _ (by decide))) hx₃))
          all_goals exact Set.disjoint_left.mp (hDisj _ _ (fin_mk_ne _ _ (by decide))) hx₃ hxZ⟩
    have hInterEq : ⋃₀ F₁ ∩ ⋃₀ F₂ = A i₀ ∪ A i₂ := Subset.antisymm
      (fun x ⟨hx₁, hx₂⟩ ↦ by
        obtain ⟨Z, rfl | rfl | rfl, hxZ⟩ := mem_sUnion.mp hx₁
        exacts [Or.inl hxZ, (let ⟨_, ⟨k, hk1, rfl⟩, hxk⟩ := mem_sUnion.mp hx₂
          (Set.disjoint_left.mp (hDisj i₁ k hk1.symm) hxZ hxk).elim), Or.inr hxZ])
      (union_subset (subset_inter (subset_sUnion_of_mem (Or.inl rfl))
          (subset_sUnion_of_mem (hMemF₂ i₀ hi01)))
        (subset_inter (subset_sUnion_of_mem (Or.inr (Or.inr rfl)))
          (subset_sUnion_of_mem (hMemF₂ i₂ (fin_mk_ne _ _ (by decide))))))
    have hadj02 : IsPatchworkAdjacent P (A i₀) (A i₂) := isPatchworkAdjacent_iff.mpr
      ⟨(hAut i₀).mem, (hAut i₂).mem, hDisj i₀ i₂ (fin_mk_ne _ _ (by decide)),
        hInterEq ▸ hP.inter_mem_of_overlaps hU₁Mem hU₂Mem hov⟩
    have h3 := three_le_ncard_autonomous_neighbors hPfin (hAut i₀) (hAut i₁) (hAut i₃)
      (hInj.ne hi01) (hInj.ne (fin_mk_ne _ _ (by decide))) (hInj.ne (fin_mk_ne _ _ (by decide)))
      hadj02.symm (hStepAdj 1 (by omega)).symm (hStepAdj 2 (by omega))
    have hReach02 := reachable_of_autonomous_cycle hP hPfin hn hAut hAdj i₂
    exact adj_cohort_of_three_neighbors hP hPfin hBAut (v := ⟨A i₂, hMem i₂⟩) h3
      (hReach02.symm.trans hX) (hReach02.symm.trans hY) hne
  · obtain rfl : n = 3 := by omega
    have hBAut := isPatchworkAutonomous_leastAutonomousSuperset hP hPfin (hAut 0).nonempty
      (ne_univ_of_autonomous_cycle hP hPfin (by omega) hAut hAdj 0)
    let a : Fin 3 → patchworkCohort P (leastAutonomousSuperset P (A 0)) :=
      fun i ↦ ⟨A i, mem_patchworkCohort_of_autonomous_cycle hP hPfin (by omega) hAut hAdj i⟩
    let G := patchworkAdjacencyGraph P (patchworkCohort P (leastAutonomousSuperset P (A 0)))
    let S : Set (patchworkCohort P (leastAutonomousSuperset P (A 0))) := {a 0, a 1, a 2}
    have hadjFin : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j) := by
      have h01 : G.Adj (a 0) (a 1) := adj_mk (hInj.ne (by decide)) (hAdj 0)
      have h12 : G.Adj (a 1) (a 2) := adj_mk (hInj.ne (by decide)) (hAdj 1)
      have h20 : G.Adj (a 2) (a 0) := adj_mk (hInj.ne (by decide)) (hAdj 2)
      intro i j hij; fin_cases i <;> fin_cases j <;> first
        | exact (hij rfl).elim | exact h01 | exact h01.symm
        | exact h12 | exact h12.symm | exact h20 | exact h20.symm
    by_cases hAllS : ∀ Z, G.Reachable (a 0) Z → Z ∈ S
    · rcases hAllS X hX with rfl | rfl | rfl <;> rcases hAllS Y hY with rfl | rfl | rfl
      all_goals first | exact (hne rfl).elim | exact hadjFin _ _ (by decide)
    · push Not at hAllS; obtain ⟨W, hReachW, hWnS⟩ := hAllS
      obtain ⟨u, huS, v, hvnS, hadjuv⟩ : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hReachW; induction hReachW with
        | refl => exact (hWnS (Or.inl rfl)).elim
        | @tail c d _ hadjcd ih => exact if hcS : c ∈ S then ⟨c, hcS, d, hWnS, hadjcd⟩ else ih hcS
      have hvNe : ∀ m : Fin 3, v.1 ≠ A m := fun m h ↦ hvnS (by
        have hvEq : v = a m := Subtype.ext h; fin_cases m <;> simp [S, hvEq])
      have hIdx : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → G.Adj (a i) v → G.Adj X Y :=
        fun i j k hij hik hjk hadjiv ↦
          let hR0i := reachable_of_autonomous_cycle hP hPfin (by omega) hAut hAdj i
          adj_cohort_of_three_neighbors hP hPfin hBAut (v := a i)
            (three_le_ncard_autonomous_neighbors hPfin (hAut j) (hAut k)
              (isPatchworkAutonomous_of_mem_patchworkCohort v.2) (hInj.ne hjk) (hvNe j).symm
              (hvNe k).symm (adj_patchwork (hadjFin i j hij)) (adj_patchwork (hadjFin i k hik))
              (adj_patchwork hadjiv)) (hR0i.symm.trans hX) (hR0i.symm.trans hY) hne
      rcases huS with rfl | rfl | rfl; exacts [
        hIdx 0 1 2 (by decide) (by decide) (by decide) hadjuv,
        hIdx 1 0 2 (by decide) (by decide) (by decide) hadjuv,
        hIdx 2 0 1 (by decide) (by decide) (by decide) hadjuv]

/-- Consecutive-plus-wraparound formulation of `adj_of_reachable_of_autonomous_cycle`. -/
theorem adj_of_reachable_of_autonomous_cycle' {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {n : ℕ} (hn : 3 ≤ n) {A : Fin n → Set Ω} (hInj : Function.Injective A)
    (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hCons : ∀ (i : ℕ) (hi : i + 1 < n), IsPatchworkAdjacent P (A ⟨i, by omega⟩) (A ⟨i + 1, hi⟩))
    (hWrap : IsPatchworkAdjacent P (A ⟨n - 1, by omega⟩) (A ⟨0, by omega⟩))
    {X Y : patchworkCohort P (leastAutonomousSuperset P (A ⟨0, by omega⟩))}
    (hX : (patchworkAdjacencyGraph P (patchworkCohort P
      (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Reachable
      ⟨A ⟨0, by omega⟩, mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut
        ((forall_isPatchworkAdjacent_mod_iff (by omega)).mpr ⟨hCons, hWrap⟩) _⟩ X)
    (hY : (patchworkAdjacencyGraph P (patchworkCohort P
      (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Reachable
      ⟨A ⟨0, by omega⟩, mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut
        ((forall_isPatchworkAdjacent_mod_iff (by omega)).mpr ⟨hCons, hWrap⟩) _⟩ Y)
    (hne : X ≠ Y) :
    (patchworkAdjacencyGraph P
      (patchworkCohort P (leastAutonomousSuperset P (A ⟨0, by omega⟩)))).Adj X Y :=
  adj_of_reachable_of_autonomous_cycle hP hPfin hn hInj hAut
    ((forall_isPatchworkAdjacent_mod_iff (by omega)).mpr ⟨hCons, hWrap⟩) hX hY hne

private lemma adj_cohort_of_autonomous_cycle {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {B : Set Ω} (hB : IsPatchworkAutonomous P B) {n : ℕ} (hn : 3 ≤ n)
    {A : Fin n → Set Ω} (hInj : Function.Injective A)
    (hAut : ∀ i : Fin n, IsPatchworkAutonomous P (A i))
    (hAdj : ∀ i : Fin n,
      IsPatchworkAdjacent P (A i) (A ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    {v X Y : patchworkCohort P B} (hv : v.1 = A ⟨0, by omega⟩)
    (hX : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable v X)
    (hY : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable v Y) (hne : X ≠ Y) :
    (patchworkAdjacencyGraph P (patchworkCohort P B)).Adj X Y := by
  have hvCoh : A ⟨0, by omega⟩ ∈ patchworkCohort P B := hv ▸ v.2
  have hB0 : B = leastAutonomousSuperset P (A ⟨0, by omega⟩) :=
    (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin
      (hAut ⟨0, by omega⟩) (ne_univ_of_mem_patchworkCohort hvCoh) hB).mp hvCoh
  subst hB0
  have hvEq : v = ⟨A ⟨0, by omega⟩,
      mem_patchworkCohort_of_autonomous_cycle hP hPfin hn hAut hAdj _⟩ := Subtype.ext hv
  rw [hvEq] at hX hY
  exact adj_of_reachable_of_autonomous_cycle hP hPfin hn hInj hAut hAdj hX hY hne

/-- If the adjacency graph of `patchworkCohort P B` (for an autonomous set `B` in a finite
patchwork `P`) contains a cycle walk based at `v`, then every two distinct vertices reachable from
`v` are adjacent. -/
theorem adj_of_reachable_of_isCycle {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite)
    {B : Set Ω} (hB : IsPatchworkAutonomous P B) {v : patchworkCohort P B}
    {c : (patchworkAdjacencyGraph P (patchworkCohort P B)).Walk v v} (hc : c.IsCycle)
    {X Y : patchworkCohort P B}
    (hX : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable v X)
    (hY : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable v Y) (hne : X ≠ Y) :
    (patchworkAdjacencyGraph P (patchworkCohort P B)).Adj X Y := by
  have hn : 3 ≤ c.length := hc.three_le_length
  have hDropLen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, c.length_support]; omega
  let A : Fin c.length → Set Ω := fun i ↦ (c.support.dropLast[i.val]'(by omega)).1
  have hInj : Function.Injective A := Subtype.val_injective.comp fun i j hij ↦
    Fin.ext ((hc.nodup_dropLast_support.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hij)
  have hAut : ∀ i : Fin c.length, IsPatchworkAutonomous P (A i) :=
    fun i ↦ isPatchworkAutonomous_of_mem_patchworkCohort (c.support.dropLast[i.val]'(by omega)).2
  have hA0 : A ⟨0, by omega⟩ = v.1 := by
    dsimp [A]; rw [List.getElem_dropLast (by omega), c.support_getElem_zero]
  have hAdj : ∀ i : Fin c.length, IsPatchworkAdjacent P (A i)
      (A ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) := by
    intro ⟨i, hi⟩
    have hiDarts : i < c.darts.length := by rw [c.length_darts]; exact hi
    have hfst : (c.darts[i]).fst.1 = A ⟨i, hi⟩ := congrArg Subtype.val (c.fst_darts_getElem hiDarts)
    have hsnd : (c.darts[i]).snd = c.support[i + 1]'(by rw [c.length_support]; omega) := by
      rw [c.snd_darts_getElem hiDarts, List.getElem_tail]
    have hadjDart := adj_patchwork c.darts[i].adj
    by_cases hi1 : i + 1 < c.length
    · have hsnd' : (c.darts[i]).snd.1 = A ⟨i + 1, hi1⟩ := by
        rw [hsnd]; dsimp [A]; rw [List.getElem_dropLast (by omega)]
      rw [hfst, hsnd'] at hadjDart; simpa [Nat.mod_eq_of_lt hi1] using hadjDart
    · have hiEq : i + 1 = c.length := by omega
      have hsnd' : (c.darts[i]).snd.1 = A ⟨0, by omega⟩ := by rw [hsnd, hA0]; simp [hiEq]
      rw [hfst, hsnd'] at hadjDart
      simpa [show (i + 1) % c.length = 0 by rw [hiEq, Nat.mod_self]] using hadjDart
  exact adj_cohort_of_autonomous_cycle hP hPfin hB hn hInj hAut hAdj hA0.symm hX hY hne

end AutonomousCycles

section CohortPredicates

variable {Ω : Type*}

/-- Case (i) of the cohort trichotomy: `patchworkCohort P B` has at least `3` members, every two
distinct members are adjacent in `P`, and `⋃₀ patchworkCohort P B = B`. -/
def IsCompleteCohort (P : Set (Set Ω)) (B : Set Ω) : Prop :=
  3 ≤ (patchworkCohort P B).ncard ∧
    (∀ ⦃X : Set Ω⦄, X ∈ patchworkCohort P B → ∀ ⦃Y : Set Ω⦄, Y ∈ patchworkCohort P B →
      X ≠ Y → IsPatchworkAdjacent P X Y) ∧ ⋃₀ patchworkCohort P B = B

theorem isCompleteCohort_def (P : Set (Set Ω)) (B : Set Ω) :
    IsCompleteCohort P B = (3 ≤ (patchworkCohort P B).ncard ∧
      (∀ ⦃X : Set Ω⦄, X ∈ patchworkCohort P B → ∀ ⦃Y : Set Ω⦄, Y ∈ patchworkCohort P B →
        X ≠ Y → IsPatchworkAdjacent P X Y) ∧ ⋃₀ patchworkCohort P B = B) := propext Iff.rfl

@[simp, grind =] theorem isCompleteCohort_iff {P : Set (Set Ω)} {B : Set Ω} :
    IsCompleteCohort P B ↔ 3 ≤ (patchworkCohort P B).ncard ∧
      (∀ ⦃X : Set Ω⦄, X ∈ patchworkCohort P B → ∀ ⦃Y : Set Ω⦄, Y ∈ patchworkCohort P B →
        X ≠ Y → IsPatchworkAdjacent P X Y) ∧ ⋃₀ patchworkCohort P B = B := Iff.rfl

/-- Case (ii) of the cohort trichotomy: `patchworkCohort P B` has at least `2` members, its members
form an induced path `A₀, ..., A_{n-1}` (`n ≥ 2`), and `⋃₀ patchworkCohort P B = B`. -/
def IsPathCohort (P : Set (Set Ω)) (B : Set Ω) : Prop :=
  2 ≤ (patchworkCohort P B).ncard ∧
    (∃ n : ℕ, 2 ≤ n ∧ ∃ A : Fin n → Set Ω, Function.Injective A ∧
      Set.range A = patchworkCohort P B ∧
      ∀ i j : Fin n, IsPatchworkAdjacent P (A i) (A j) ↔ |(i : ℤ) - (j : ℤ)| = 1) ∧
    ⋃₀ patchworkCohort P B = B

theorem isPathCohort_def (P : Set (Set Ω)) (B : Set Ω) :
    IsPathCohort P B = (2 ≤ (patchworkCohort P B).ncard ∧
      (∃ n : ℕ, 2 ≤ n ∧ ∃ A : Fin n → Set Ω, Function.Injective A ∧
        Set.range A = patchworkCohort P B ∧
        ∀ i j : Fin n, IsPatchworkAdjacent P (A i) (A j) ↔ |(i : ℤ) - (j : ℤ)| = 1) ∧
      ⋃₀ patchworkCohort P B = B) := propext Iff.rfl

@[simp, grind =] theorem isPathCohort_iff {P : Set (Set Ω)} {B : Set Ω} :
    IsPathCohort P B ↔ 2 ≤ (patchworkCohort P B).ncard ∧
      (∃ n : ℕ, 2 ≤ n ∧ ∃ A : Fin n → Set Ω, Function.Injective A ∧
        Set.range A = patchworkCohort P B ∧
        ∀ i j : Fin n, IsPatchworkAdjacent P (A i) (A j) ↔ |(i : ℤ) - (j : ℤ)| = 1) ∧
      ⋃₀ patchworkCohort P B = B := Iff.rfl

/-- Case (iii) of the cohort trichotomy: no two members of `patchworkCohort P B` are adjacent. -/
def IsEdgelessCohort (P : Set (Set Ω)) (B : Set Ω) : Prop :=
  ∀ ⦃X : Set Ω⦄, X ∈ patchworkCohort P B → ∀ ⦃Y : Set Ω⦄, Y ∈ patchworkCohort P B →
    ¬ IsPatchworkAdjacent P X Y

theorem isEdgelessCohort_def (P : Set (Set Ω)) (B : Set Ω) :
    IsEdgelessCohort P B = (∀ ⦃X : Set Ω⦄, X ∈ patchworkCohort P B →
      ∀ ⦃Y : Set Ω⦄, Y ∈ patchworkCohort P B → ¬ IsPatchworkAdjacent P X Y) := propext Iff.rfl

@[simp, grind =] theorem isEdgelessCohort_iff {P : Set (Set Ω)} {B : Set Ω} :
    IsEdgelessCohort P B ↔ ∀ ⦃X : Set Ω⦄, X ∈ patchworkCohort P B →
      ∀ ⦃Y : Set Ω⦄, Y ∈ patchworkCohort P B → ¬ IsPatchworkAdjacent P X Y := Iff.rfl

private lemma abs_sub_int_eq_one_iff {a b : ℕ} :
    |(a : ℤ) - (b : ℤ)| = 1 ↔ a + 1 = b ∨ b + 1 = a := by
  rcases le_total (a : ℤ) (b : ℤ) with hab | hba
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- Graph-isomorphism characterization of `IsPathCohort` via `SimpleGraph.pathGraph`. -/
theorem isPathCohort_iff_nonempty_iso_pathGraph {P : Set (Set Ω)} {B : Set Ω} :
    IsPathCohort P B ↔ 2 ≤ (patchworkCohort P B).ncard ∧
      Nonempty (patchworkAdjacencyGraph P (patchworkCohort P B) ≃g
        SimpleGraph.pathGraph (patchworkCohort P B).ncard) ∧
      ⋃₀ patchworkCohort P B = B := by
  classical
  rw [isPathCohort_iff]
  refine ⟨fun ⟨h2, ⟨n, _, A, hInj, hRange, hAdj⟩, hU⟩ ↦ ⟨h2, ?_, hU⟩,
    fun ⟨h2, ⟨iso⟩, hU⟩ ↦ ⟨h2, ?_, hU⟩⟩
  · have hCard : (patchworkCohort P B).ncard = n := by
      rw [← hRange, Set.ncard_range_of_injective hInj, Nat.card_fin]
    rw [hCard]
    let e : Fin n ≃ patchworkCohort P B := Equiv.ofBijective
      (fun i ↦ ⟨A i, hRange ▸ mem_range_self i⟩)
      ⟨fun i j h ↦ hInj (congrArg Subtype.val h), fun ⟨X, hX⟩ ↦
        let ⟨i, hi⟩ := hRange ▸ hX; ⟨i, Subtype.ext hi⟩⟩
    have heVal : ∀ i : Fin n, (e i).1 = A i := fun _ ↦ rfl
    refine ⟨{ toEquiv := e.symm, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    obtain ⟨i, rfl⟩ := e.surjective x; obtain ⟨j, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply, SimpleGraph.pathGraph_adj, patchworkAdjacencyGraph_adj,
      heVal, hAdj, abs_sub_int_eq_one_iff]
    exact ⟨fun h ↦ ⟨fun hij ↦ by cases e.injective hij; omega, h⟩, And.right⟩
  · set n := (patchworkCohort P B).ncard; let A : Fin n → Set Ω := fun i ↦ (iso.symm i).1
    have hRange : Set.range A = patchworkCohort P B := Set.ext fun X ↦
      ⟨by rintro ⟨i, rfl⟩; exact (iso.symm i).2, fun hX ↦ ⟨iso ⟨X, hX⟩, by simp [A]⟩⟩
    refine ⟨n, h2, A, Subtype.val_injective.comp iso.symm.injective, hRange, fun i j ↦ ?_⟩
    rw [abs_sub_int_eq_one_iff]; by_cases hij : i = j
    · subst hij; exact ⟨fun hadj ↦
        (hadj.ne_of_nonempty_left (nonempty_of_mem_patchworkCohort (iso.symm i).2) rfl).elim,
        by omega⟩
    · have hadjIso := iso.adj_iff_of_pathGraph (iso.symm i) (iso.symm j)
      simp only [RelIso.apply_symm_apply, patchworkAdjacencyGraph_adj] at hadjIso
      exact ⟨fun hadj ↦ hadjIso.mp ⟨iso.symm.injective.ne hij, hadj⟩, fun h ↦ (hadjIso.mpr h).2⟩

/-- `IsEdgelessCohort P B` holds iff `patchworkAdjacencyGraph P (patchworkCohort P B) = ⊥`. -/
theorem isEdgelessCohort_iff_patchworkAdjacencyGraph_eq_bot {P : Set (Set Ω)} {B : Set Ω} :
    IsEdgelessCohort P B ↔ patchworkAdjacencyGraph P (patchworkCohort P B) = ⊥ := by
  rw [isEdgelessCohort_iff, SimpleGraph.eq_bot_iff_forall_not_adj]
  exact ⟨fun h u v hadj ↦ h u.2 v.2 (adj_patchwork hadj), fun h X hX Y hY hadj ↦
    h ⟨X, hX⟩ ⟨Y, hY⟩ (adj_mk (hadj.ne_of_nonempty_left (nonempty_of_mem_patchworkCohort hX)) hadj)⟩

/-- In Case (i) (`IsCompleteCohort P B`), `B` has no non-cohort elements. -/
theorem IsCompleteCohort.patchworkNonCohort_eq_empty {P : Set (Set Ω)} {B : Set Ω}
    (h : IsCompleteCohort P B) : patchworkNonCohort P B = ∅ := by
  rw [patchworkNonCohort_def, (isCompleteCohort_iff.mp h).2.2, Set.sdiff_self]

/-- In Case (ii) (`IsPathCohort P B`), `B` has no non-cohort elements. -/
theorem IsPathCohort.patchworkNonCohort_eq_empty {P : Set (Set Ω)} {B : Set Ω}
    (h : IsPathCohort P B) : patchworkNonCohort P B = ∅ := by
  rw [patchworkNonCohort_def, (isPathCohort_iff.mp h).2.2, Set.sdiff_self]

/-- Cases (i) and (ii) of the cohort trichotomy are mutually exclusive. -/
theorem IsCompleteCohort.not_isPathCohort {P : Set (Set Ω)} {B : Set Ω}
    (hc : IsCompleteCohort P B) : ¬ IsPathCohort P B := by
  rw [isCompleteCohort_iff] at hc; rw [isPathCohort_iff]
  rintro ⟨-, ⟨n, _, A, hInj, hRange, hAdj⟩, -⟩
  have hCard : (patchworkCohort P B).ncard = n := by
    rw [← hRange, Set.ncard_range_of_injective hInj, Nat.card_fin]
  have hn3 : 3 ≤ n := hCard ▸ hc.1; let i₀ : Fin n := ⟨0, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  have hadj02 := hc.2.1 (hRange ▸ mem_range_self i₀) (hRange ▸ mem_range_self i₂)
    (hInj.ne (fin_mk_ne _ _ (by decide)))
  have habs := abs_sub_int_eq_one_iff.mp ((hAdj i₀ i₂).mp hadj02); dsimp [i₀, i₂] at habs; omega

/-- Cases (i) and (iii) of the cohort trichotomy are mutually exclusive. -/
theorem IsCompleteCohort.not_isEdgelessCohort {P : Set (Set Ω)} {B : Set Ω}
    (hc : IsCompleteCohort P B) : ¬ IsEdgelessCohort P B := by
  rw [isCompleteCohort_iff] at hc; rw [isEdgelessCohort_iff]; intro he
  have hFin : (patchworkCohort P B).Finite := by
    by_contra hInf; have := Set.Infinite.ncard hInf; omega
  obtain ⟨X, Y, hX, hY, hne⟩ := (Set.one_lt_ncard_iff hFin).mp (by omega)
  exact he hX hY (hc.2.1 hX hY hne)

/-- Cases (ii) and (iii) of the cohort trichotomy are mutually exclusive. -/
theorem IsPathCohort.not_isEdgelessCohort {P : Set (Set Ω)} {B : Set Ω}
    (hp : IsPathCohort P B) : ¬ IsEdgelessCohort P B := by
  rw [isPathCohort_iff] at hp; rw [isEdgelessCohort_iff]
  rintro he; obtain ⟨-, ⟨n, hn2, A, -, hRange, hAdj⟩, -⟩ := hp
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  exact he (hRange ▸ mem_range_self i₀) (hRange ▸ mem_range_self i₁)
    ((hAdj i₀ i₁).mpr (abs_sub_int_eq_one_iff.mpr (Or.inl rfl)))

end CohortPredicates

section CohortTrichotomy

variable {Ω : Type*}

/-- In a finite patchwork `P`, if the adjacency graph of `patchworkCohort P B` under an autonomous
set `B` has at least one edge (`¬ IsEdgelessCohort P B`), then it is connected, has `≥ 2` vertices,
and `⋃₀ patchworkCohort P B = B` (`patchworkNonCohort P B = ∅`). -/
theorem connected_and_sUnion_eq_of_not_isEdgelessCohort {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {B : Set Ω} (hB : IsPatchworkAutonomous P B)
    (hne : ¬ IsEdgelessCohort P B) :
    (patchworkAdjacencyGraph P (patchworkCohort P B)).Connected ∧
      2 ≤ (patchworkCohort P B).ncard ∧ ⋃₀ patchworkCohort P B = B ∧
      patchworkNonCohort P B = ∅ := by
  rw [isEdgelessCohort_iff] at hne; push Not at hne; obtain ⟨X₀, hX₀, Y₀, hY₀, hadj₀⟩ := hne
  have hCFin : (patchworkCohort P B).Finite :=
    hPfin.subset fun X hX ↦ mem_of_mem_patchworkCohort hX
  have hneXY : X₀ ≠ Y₀ := hadj₀.ne_of_nonempty_left (nonempty_of_mem_patchworkCohort hX₀)
  let x₀ : patchworkCohort P B := ⟨X₀, hX₀⟩
  have hadjG := adj_mk (u := x₀) (v := ⟨Y₀, hY₀⟩) hneXY hadj₀
  let K : Set (Set Ω) := Subtype.val ''
    {z : patchworkCohort P B | (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable x₀ z}
  have hKC : K ⊆ patchworkCohort P B := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have hx₀K : X₀ ∈ K := ⟨x₀, .rfl, rfl⟩; have hy₀K : Y₀ ∈ K := ⟨⟨Y₀, hY₀⟩, hadjG.reachable, rfl⟩
  have hReachK : ∀ z : patchworkCohort P B,
      (hz : (patchworkAdjacencyGraph P (patchworkCohort P B)).Reachable x₀ z) →
      (patchworkAdjacencyGraph P K).Reachable ⟨X₀, hx₀K⟩ ⟨z.1, ⟨z, hz, rfl⟩⟩ := by
    intro z hz; have hz' := (SimpleGraph.reachable_iff_reflTransGen x₀ z).mp hz
    induction hz' with
    | refl => exact .rfl
    | @tail b d hxb hadjbd ih =>
      have hbR := (SimpleGraph.reachable_iff_reflTransGen x₀ b).mpr hxb
      have hdR := hbR.trans hadjbd.reachable
      exact (ih hbR).trans (adj_mk (F := K) (u := ⟨b.1, ⟨b, hbR, rfl⟩⟩) (v := ⟨d.1, ⟨d, hdR, rfl⟩⟩)
        (fun h ↦ (patchworkAdjacencyGraph_adj.mp hadjbd).1 (Subtype.ext h))
        (patchworkAdjacencyGraph_adj.mp hadjbd).2).reachable
  have hKConn : (patchworkAdjacencyGraph P K).Preconnected := by
    rintro ⟨_, z₁, hz₁, rfl⟩ ⟨_, z₂, hz₂, rfl⟩; exact (hReachK z₁ hz₁).symm.trans (hReachK z₂ hz₂)
  let A := ⋃₀ K
  have hAP : A ∈ P := (mem_iff_exists_preconnected_autonomous hP hPfin).mpr
    ⟨K, fun Z hZ ↦ isPatchworkAutonomous_of_mem_patchworkCohort (hKC hZ), rfl, hKConn⟩
  have hX₀A : X₀ ⊂ A := ⟨subset_sUnion_of_mem hx₀K, fun hAX₀ ↦
    let ⟨y, hy⟩ := nonempty_of_mem_patchworkCohort hY₀
    Set.disjoint_left.mp hadj₀.disjoint (hAX₀ (subset_sUnion_of_mem hy₀K hy)) hy⟩
  have hAB : A ⊆ B := (sUnion_mono hKC).trans (sUnion_patchworkCohort_subset P B)
  have hAAut : IsPatchworkAutonomous P A := by
    by_contra hANaut
    have hexOv : ∃ A' ∈ P, Overlaps A A' := by
      by_contra! hno; exact hANaut (isPatchworkAutonomous_iff.mpr
        ⟨hAP, (nonempty_of_mem_patchworkCohort hX₀).mono hX₀A.subset, fun D hD ↦ hno D hD⟩)
    obtain ⟨A', hA'P, hov⟩ := hexOv
    have hBX₀ : B = leastAutonomousSuperset P X₀ :=
      (mem_patchworkCohort_iff_eq_leastAutonomousSuperset hP hPfin
        (isPatchworkAutonomous_of_mem_patchworkCohort hX₀)
        (ne_univ_of_mem_patchworkCohort hX₀) hB).mp hX₀
    obtain ⟨hLAAut, hAL, hLAMin⟩ :=
      leastAutonomousSuperset_spec hP hPfin hov.nonempty_left hov.ne_univ_left
    have hLAB : leastAutonomousSuperset P A = B := Subset.antisymm
      (hLAMin hB (ssubset_of_subset_of_ne hAB fun hEq ↦ hANaut (hEq ▸ hB)))
      (hBX₀ ▸ leastAutonomousSuperset_le hLAAut (hX₀A.trans hAL))
    have hLA'B : leastAutonomousSuperset P A' = B :=
      (leastAutonomousSuperset_eq_of_overlaps hP hPfin hAP hA'P hov).trans hLAB
    let K' := maxAutonomousSubsets P A'
    have hK'C : K' ⊆ patchworkCohort P B :=
      hLA'B ▸ maxAutonomousSubsets_subset_patchworkCohort hP hPfin hA'P
        hov.nonempty_right hov.ne_univ_right
    have hK'U : ⋃₀ K' = A' := (eq_sUnion_maxAutonomousSubsets hP hPfin hA'P).2
    have hK'Conn := connected_maxAutonomousSubsets_of_not_autonomous hP hPfin hA'P
      hov.nonempty_right fun hAut' ↦ hAut'.not_overlaps hAP hov.symm
    obtain ⟨p, hpA, hpA'⟩ := hov.nonempty_inter
    obtain ⟨M, hMK, hpM⟩ := mem_sUnion.mp hpA
    obtain ⟨M', hM'K', hpM'⟩ := mem_sUnion.mp (hK'U ▸ hpA')
    have hMK' : M ∈ K' := (by_contra fun hneM ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_patchworkCohort P B (hKC hMK) (hK'C hM'K') hneM) hpM hpM' : M = M') ▸ hM'K'
    obtain ⟨q, hqA', hqnA⟩ := hov.diff_nonempty_right
    obtain ⟨N, hNK', hqN⟩ := mem_sUnion.mp (hK'U ▸ hqA')
    let hom : patchworkAdjacencyGraph P K' →g patchworkAdjacencyGraph P (patchworkCohort P B) :=
      { toFun := fun v ↦ ⟨v.1, hK'C v.2⟩
        map_rel' := fun {_ _} hadj ↦
          adj_mk (fun h ↦ (patchworkAdjacencyGraph_adj.mp hadj).1 (Subtype.ext h))
            (patchworkAdjacencyGraph_adj.mp hadj).2 }
    obtain ⟨zM, hzMReach, hzMEq⟩ := hMK
    have hzM' : zM = (⟨M, hK'C hMK'⟩ : patchworkCohort P B) := Subtype.ext hzMEq
    have hNK : N ∈ K := ⟨(⟨N, hK'C hNK'⟩ : patchworkCohort P B),
      (hzM' ▸ hzMReach).trans ((hK'Conn.preconnected ⟨M, hMK'⟩ ⟨N, hNK'⟩).map hom), rfl⟩
    exact hqnA (subset_sUnion_of_mem hNK hqN)
  have hABEq : A = B := by_contra fun hneAB ↦
    hX₀A.ne (eq_of_mem_patchworkCohort_of_subset hX₀ hAAut
      (ssubset_of_subset_of_ne hAB hneAB) hX₀A.subset)
  have hUC : ⋃₀ patchworkCohort P B = B :=
    Subset.antisymm (sUnion_patchworkCohort_subset P B) (hABEq.symm.subset.trans (sUnion_mono hKC))
  have hCK : patchworkCohort P B ⊆ K := fun Z hZ ↦ by
    obtain ⟨z, hz⟩ := nonempty_of_mem_patchworkCohort hZ
    obtain ⟨M, hMK, hzM⟩ := mem_sUnion.mp (hABEq.symm ▸ subset_of_mem_patchworkCohort hZ hz)
    exact (by_contra fun hneZ ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_patchworkCohort P B hZ (hKC hMK) hneZ) hz hzM : Z = M) ▸ hMK
  have hGConn : (patchworkAdjacencyGraph P (patchworkCohort P B)).Connected :=
    { preconnected := fun u v ↦ by
        obtain ⟨u', hu'R, hu'Eq⟩ := hCK u.2; obtain ⟨v', hv'R, hv'Eq⟩ := hCK v.2
        exact ((Subtype.ext hu'Eq : u' = u) ▸ hu'R).symm.trans ((Subtype.ext hv'Eq : v' = v) ▸ hv'R)
      nonempty := ⟨x₀⟩ }
  have hPairCard : ({X₀, Y₀} : Set (Set Ω)).ncard = 2 := by
    rw [ncard_insert_of_notMem (by simp [hneXY]), ncard_singleton]
  exact ⟨hGConn, hPairCard ▸ ncard_le_ncard (by rintro Z (rfl | rfl); exacts [hX₀, hY₀]) hCFin,
    hUC, by rw [patchworkNonCohort_def, hUC, Set.sdiff_self]⟩

/-- In a finite patchwork `P`, every autonomous set `B` satisfies at least one of
`IsCompleteCohort P B`, `IsPathCohort P B`, or `IsEdgelessCohort P B`. -/
theorem isCompleteCohort_or_isPathCohort_or_isEdgelessCohort {P : Set (Set Ω)} (hP : IsPatchwork P)
    (hPfin : P.Finite) {B : Set Ω} (hB : IsPatchworkAutonomous P B) :
    IsCompleteCohort P B ∨ IsPathCohort P B ∨ IsEdgelessCohort P B := by
  classical
  by_cases hEdge : IsEdgelessCohort P B
  · exact Or.inr (Or.inr hEdge)
  · obtain ⟨hGConn, hCard2, hUC, -⟩ :=
      connected_and_sUnion_eq_of_not_isEdgelessCohort hP hPfin hB hEdge
    let C := patchworkCohort P B; let G := patchworkAdjacencyGraph P C
    have hCFin : C.Finite := hPfin.subset fun X hX ↦ mem_of_mem_patchworkCohort hX
    let _ : Fintype C := hCFin.fintype
    by_cases hBranch : ∃ v : C, 3 ≤ G.degree v
    · obtain ⟨v, hvDeg⟩ := hBranch
      have hSubN : Subtype.val '' ((G.neighborFinset v : Finset C) : Set C) ⊆
          {W : Set Ω | IsPatchworkAutonomous P W ∧ IsPatchworkAdjacent P v.1 W} := by
        rintro _ ⟨w, hw, rfl⟩; exact ⟨isPatchworkAutonomous_of_mem_patchworkCohort w.2,
          (patchworkAdjacencyGraph_adj.mp ((G.mem_neighborFinset v w).mp hw)).2⟩
      have hDegCard : (Subtype.val '' ((G.neighborFinset v : Finset C) : Set C)).ncard =
          G.degree v := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
          SimpleGraph.card_neighborFinset_eq_degree]
      have h3N := le_trans (hDegCard ▸ hvDeg)
        (ncard_le_ncard hSubN (hPfin.subset fun W hW ↦ hW.1.mem))
      have hCard3 : 3 ≤ C.ncard :=
        le_trans (hDegCard ▸ hvDeg) (ncard_le_ncard (by rintro _ ⟨w, -, rfl⟩; exact w.2) hCFin)
      exact Or.inl (isCompleteCohort_iff.mpr ⟨hCard3, fun X hX Y hY hneXY ↦
        (patchworkAdjacencyGraph_adj.mp (adj_cohort_of_three_neighbors hP hPfin hB h3N
          (hGConn.preconnected v ⟨X, hX⟩) (hGConn.preconnected v ⟨Y, hY⟩)
          (fun hEq ↦ hneXY (congrArg Subtype.val hEq)))).2, hUC⟩)
    · by_cases hAcyc : G.IsAcyclic
      · push Not at hBranch
        obtain ⟨iso⟩ := SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two ⟨hGConn, hAcyc⟩
          fun x ↦ Nat.lt_succ_iff.mp (hBranch x)
        have hCardEq : Fintype.card C = C.ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact Or.inr (Or.inl (isPathCohort_iff_nonempty_iso_pathGraph.mpr
          ⟨hCard2, ⟨hCardEq ▸ iso⟩, hUC⟩))
      · obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hAcyc
        have hCard3 : 3 ≤ C.ncard := by
          by_contra! hlt
          exact hAcyc (SimpleGraph.IsAcyclic.of_card_le_two (by
            rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
            exact_mod_cast Nat.le_of_lt_succ hlt))
        exact Or.inl (isCompleteCohort_iff.mpr ⟨hCard3, fun X hX Y hY hneXY ↦
          (patchworkAdjacencyGraph_adj.mp (adj_of_reachable_of_isCycle hP hPfin hB hc
            (hGConn.preconnected v ⟨X, hX⟩) (hGConn.preconnected v ⟨Y, hY⟩)
            (fun hEq ↦ hneXY (congrArg Subtype.val hEq)))).2, hUC⟩)

/-- Exact cohort structure trichotomy for a finite patchwork `P` and autonomous set `B ∈ P`:
exactly one of `IsCompleteCohort P B`, `IsPathCohort P B`, or `IsEdgelessCohort P B` holds. -/
theorem cohort_trichotomy {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite) {B : Set Ω}
    (hB : IsPatchworkAutonomous P B) :
    (IsCompleteCohort P B ∧ ¬ IsPathCohort P B ∧ ¬ IsEdgelessCohort P B) ∨
      (¬ IsCompleteCohort P B ∧ IsPathCohort P B ∧ ¬ IsEdgelessCohort P B) ∨
      (¬ IsCompleteCohort P B ∧ ¬ IsPathCohort P B ∧ IsEdgelessCohort P B) := by
  rcases isCompleteCohort_or_isPathCohort_or_isEdgelessCohort hP hPfin hB with hc | hp | he
  · exact Or.inl ⟨hc, hc.not_isPathCohort, hc.not_isEdgelessCohort⟩
  · exact Or.inr (Or.inl ⟨fun hc ↦ hc.not_isPathCohort hp, hp, hp.not_isEdgelessCohort⟩)
  · exact Or.inr (Or.inr ⟨fun hc ↦ hc.not_isEdgelessCohort he,
      fun hp ↦ hp.not_isEdgelessCohort he, he⟩)

end CohortTrichotomy

section EdgelessExamples

/-- Any set `B` with empty cohort satisfies `IsEdgelessCohort P B`. -/
theorem isEdgelessCohort_of_patchworkCohort_eq_empty {Ω : Type*} {P : Set (Set Ω)} {B : Set Ω}
    (hEmpty : patchworkCohort P B = ∅) : IsEdgelessCohort P B := by
  rw [isEdgelessCohort_iff, hEmpty]; intro _ h; exact h.elim

/-- Every minimal autonomous set `B` in `P` falls under `IsEdgelessCohort P B`, has empty cohort,
and consists entirely of non-cohort elements (so `(patchworkNonCohort P B).Nonempty`). -/
theorem isEdgelessCohort_and_nonempty_nonCohort_minimal {Ω : Type*} {P : Set (Set Ω)} {B : Set Ω}
    (hB : IsPatchworkAutonomous P B) (hmin : ∀ C, IsPatchworkAutonomous P C → ¬ C ⊂ B) :
    IsEdgelessCohort P B ∧ patchworkCohort P B = ∅ ∧
      patchworkNonCohort P B = B ∧ (patchworkNonCohort P B).Nonempty := by
  have hEmpty : patchworkCohort P B = ∅ := eq_empty_iff_forall_notMem.mpr fun C hC ↦
    hmin C (isPatchworkAutonomous_of_mem_patchworkCohort hC) (ssubset_of_mem_patchworkCohort hC)
  have hNonCoh : patchworkNonCohort P B = B := patchworkNonCohort_eq_self_of_minimal hmin
  exact ⟨isEdgelessCohort_of_patchworkCohort_eq_empty hEmpty, hEmpty, hNonCoh,
    hNonCoh.symm ▸ hB.nonempty⟩

/-- The finite patchwork on `Fin 4` generated by `{0}` and `{2}`, illustrating an autonomous set
falling under Case (iii) (`IsEdgelessCohort`) with both nonempty cohort and nonempty non-cohort. -/
def fin4MixedEdgelessPatchwork : Set (Set (Fin 4)) :=
  patchworkClosure ({{(0 : Fin 4)}, {(2 : Fin 4)}} : Set (Set (Fin 4)))

theorem fin4MixedEdgelessPatchwork_def :
    fin4MixedEdgelessPatchwork =
      patchworkClosure ({{(0 : Fin 4)}, {(2 : Fin 4)}} : Set (Set (Fin 4))) :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

/-- `fin4MixedEdgelessPatchwork` is explicitly `{∅, {0}, {2}, Set.univ}`. -/
@[simp, grind =] theorem fin4MixedEdgelessPatchwork_eq :
    fin4MixedEdgelessPatchwork = ({∅, {0}, {2}, Set.univ} : Set (Set (Fin 4))) := by
  have hDisj02 : ¬ Overlaps ({(0 : Fin 4)} : Set (Fin 4)) {2} := fun hov ↦ by
    obtain ⟨⟨_, h1, h2⟩, -⟩ := overlaps_iff.mp hov
    exact (by decide : (0 : Fin 4) ≠ 2) ((mem_singleton_iff.mp h1).symm.trans
      (mem_singleton_iff.mp h2))
  have hSPatch : IsPatchwork ({∅, {0}, {2}, Set.univ} : Set (Set (Fin 4))) := isPatchwork_iff.mpr
    ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl)), by
      rintro A (rfl | rfl | rfl | rfl) B (rfl | rfl | rfl | rfl) hov
      all_goals first
        | exact (not_overlaps_empty_left _ hov).elim | exact (not_overlaps_empty_right _ hov).elim
        | exact (not_overlaps_univ_left _ hov).elim | exact (not_overlaps_univ_right _ hov).elim
        | exact (not_overlaps_self _ hov).elim | exact (hDisj02 hov).elim
        | exact (hDisj02 hov.symm).elim⟩
  refine Subset.antisymm (patchworkClosure_minimal ?_ hSPatch) ?_
  · rintro A (rfl | rfl); exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  · rintro A (rfl | rfl | rfl | rfl)
    exacts [(isPatchwork_patchworkClosure _).empty_mem, subset_patchworkClosure _ (Or.inl rfl),
      subset_patchworkClosure _ (Or.inr rfl), (isPatchwork_patchworkClosure _).univ_mem]

/-- `fin4MixedEdgelessPatchwork` is a patchwork on `Fin 4`. -/
theorem isPatchwork_fin4MixedEdgelessPatchwork : IsPatchwork fin4MixedEdgelessPatchwork :=
  isPatchwork_patchworkClosure _

/-- `fin4MixedEdgelessPatchwork` is finite. -/
theorem finite_fin4MixedEdgelessPatchwork : fin4MixedEdgelessPatchwork.Finite := Set.toFinite _

/-- On `fin4MixedEdgelessPatchwork`, `Set.univ` is autonomous, falls under `IsEdgelessCohort`, and
simultaneously has a nonempty cohort (`{{0}, {2}}`) and nonempty non-cohort (`{1, 3}`). -/
theorem fin4MixedEdgelessPatchwork_univ_properties :
    IsPatchworkAutonomous fin4MixedEdgelessPatchwork Set.univ ∧
      IsEdgelessCohort fin4MixedEdgelessPatchwork Set.univ ∧
      patchworkCohort fin4MixedEdgelessPatchwork Set.univ = {{0}, {2}} ∧
      (patchworkCohort fin4MixedEdgelessPatchwork Set.univ).Nonempty ∧
      patchworkNonCohort fin4MixedEdgelessPatchwork Set.univ = {1, 3} ∧
      (patchworkNonCohort fin4MixedEdgelessPatchwork Set.univ).Nonempty := by
  have hAutUniv : IsPatchworkAutonomous fin4MixedEdgelessPatchwork Set.univ :=
    isPatchwork_fin4MixedEdgelessPatchwork.isPatchworkAutonomous_univ_iff.mpr ⟨0, trivial⟩
  have hCases : ∀ {X}, X ∈ fin4MixedEdgelessPatchwork →
      X = ∅ ∨ X = {0} ∨ X = {2} ∨ X = Set.univ := fun h ↦ by
    simpa [fin4MixedEdgelessPatchwork_eq] using h
  have hCohEq : patchworkCohort fin4MixedEdgelessPatchwork Set.univ = {{0}, {2}} := by
    ext X; rw [mem_patchworkCohort_iff]; simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hX ↦ ?_, ?_⟩
    · rcases hCases hX.1.1.mem with rfl | rfl | rfl | rfl
      exacts [(not_isPatchworkAutonomous_empty _ hX.1.1).elim, Or.inl rfl, Or.inr rfl,
        (hX.1.2.ne rfl).elim]
    · have hMax : ∀ x : Fin 4, ({x} : Set (Fin 4)) ∈ fin4MixedEdgelessPatchwork →
          Maximal (fun Z ↦ IsPatchworkAutonomous fin4MixedEdgelessPatchwork Z ∧ Z ⊂ Set.univ) {x} :=
        fun x hxM ↦ ⟨⟨isPatchworkAutonomous_singleton_of_mem hxM, subset_univ _, fun h ↦
          (by decide : (0 : Fin 4) ≠ 1) ((mem_singleton_iff.mp (h (mem_univ 0))).trans
            (mem_singleton_iff.mp (h (mem_univ 1))).symm)⟩,
          fun Y ⟨hYAut, hYSub⟩ hxY ↦ by
            rcases hCases hYAut.mem with rfl | rfl | rfl | rfl
            exacts [empty_subset _, singleton_subset_iff.mpr (mem_singleton_iff.mp (hxY rfl)).symm,
              singleton_subset_iff.mpr (mem_singleton_iff.mp (hxY rfl)).symm, (hYSub.ne rfl).elim]⟩
      rintro (rfl | rfl); exacts [hMax 0 (by simp), hMax 2 (by simp)]
  have hNot02 : ¬ IsPatchworkAdjacent fin4MixedEdgelessPatchwork {0} {2} := fun hadj ↦ by
    rcases hCases hadj.union_mem with hE | h0 | h2 | hU
    exacts [Set.Nonempty.ne_empty ⟨0, Or.inl rfl⟩ hE,
      (by decide : (2 : Fin 4) ≠ 0) (mem_singleton_iff.mp (h0 ▸ Or.inr rfl)),
      (by decide : (0 : Fin 4) ≠ 2) (mem_singleton_iff.mp (h2 ▸ Or.inl rfl)),
      (by simp : (1 : Fin 4) ∉ ({0} ∪ {2} : Set (Fin 4))) (hU ▸ trivial)]
  have hEdgeless : IsEdgelessCohort fin4MixedEdgelessPatchwork Set.univ := by
    rw [isEdgelessCohort_iff, hCohEq]; rintro X (rfl | rfl) Y (rfl | rfl) hadj
    exacts [hadj.ne_of_nonempty_left (singleton_nonempty 0) rfl, hNot02 hadj,
      hNot02 hadj.symm, hadj.ne_of_nonempty_left (singleton_nonempty 2) rfl]
  have hNonCohEq : patchworkNonCohort fin4MixedEdgelessPatchwork Set.univ = {1, 3} := by
    ext x; rw [mem_patchworkNonCohort_iff, hCohEq]; fin_cases x <;> simp
  exact ⟨hAutUniv, hEdgeless, hCohEq, hCohEq ▸ ⟨{0}, Or.inl rfl⟩,
    hNonCohEq, hNonCohEq ▸ ⟨1, Or.inl rfl⟩⟩

end EdgelessExamples

end Papers.arxiv_2011_07399
